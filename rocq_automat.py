import os
import re
import zipfile
import subprocess
import shutil
from pathlib import Path
import pandas as pd
import sys

RESULTS_DIR = "results_csv"
TESTFILE = "test.v"

# Regex patterns
TESTNAMEREGEX = re.compile(r"#>\s*(\S+)")
POINTSREGEX = re.compile(r"Possible points:\s*(\d+)")
TYPEREGEX = re.compile(r"Type:\s*(\w+)")
CLOSEDREGEX = re.compile(r"Closed under the global context")


def unzipFolder(zipPath: Path):
    targetDir = zipPath.with_suffix("")  # remove .zip
    if targetDir.exists():
        print(f"Removing existing folder: {targetDir}")
        shutil.rmtree(targetDir)
    print(f"Unpacking {zipPath.name} → {targetDir}")
    with zipfile.ZipFile(zipPath, "r") as zipRef:
        zipRef.extractall(targetDir)
    return targetDir


def runCommand(cmd, cwd):
    try:
        result = subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True, text=True, timeout=1200)
        return result.stdout + result.stderr
    except subprocess.TimeoutExpired as e:
        return (e.stdout or "") + "\nTIMEOUT\n" + (e.stderr or "")


def parse_output(output: str):
    results = {}
    orderedTestNames = []

    blocks = output.split("#>")
    for block in blocks[1:]:
        lines = block.strip().splitlines()
        if not lines:
            continue
        testName = lines[0].strip()
        if testName not in orderedTestNames:
            orderedTestNames.append(testName)

        points_match = POINTSREGEX.search(block)
        typeMatch = TYPEREGEX.search(block)
        closed_match = CLOSEDREGEX.search(block)
        points = int(points_match.group(1)) if points_match else 0

        # Test is correct only if Type: ok and Assumptions: Closed under global context
        if typeMatch and "ok" in typeMatch.group(1).lower() and closed_match:
            results[testName] = points
        else:
            results[testName] = 0

    results["Total"] = sum(results.values())
    return orderedTestNames, results


def process_student(studentDir: Path, testFileSource: Path):
    """Process one student folder."""
    # _CoqProject
    (studentDir / "_CoqProject").write_text("-Q . TT\n")

    # test.v
    test_v = studentDir / "test.v"
    with open(test_v, "w", encoding="utf-8") as f:
        f.write("From TT Require Import zadanie4.\n\n")
        f.write(testFileSource.read_text(encoding="utf-8"))

    # Makefile
    runCommand("rocq makefile -f _CoqProject *.v -o Makefile", studentDir)

    # Run test
    output = runCommand("make test.vo", studentDir)
    (studentDir / f"{studentDir.name}_output.txt").write_text(output, encoding="utf-8")

    # Parsing
    orderedTests, results = parse_output(output)
    return orderedTests, results


def main():
    script_dir = Path(__file__).resolve().parent
    zipFiles = list(script_dir.glob("*.zip"))
    if not zipFiles:
        print("No ZIP file was found in the script folder.")
        print("Place, for example, 'students.zip' in the same folder.")
        sys.exit(1)

    zipPath = zipFiles[0]
    studentsDir = unzipFolder(zipPath)
    testFile = script_dir / TESTFILE

    if not testFile.exists():
        print(f"File {testFile} was not found in the script folder.")
        sys.exit(1)

    resultsPath = script_dir / RESULTS_DIR
    if resultsPath.exists():
        shutil.rmtree(resultsPath)
    resultsPath.mkdir(exist_ok=True)

    allStudents = {}
    allTestsOrder = []

    # Test every student
    for studentDir in sorted(p for p in studentsDir.iterdir() if p.is_dir()):
        print(f"Testing student: {studentDir.name}")
        testOrder, results = process_student(studentDir, testFile)
        allStudents[studentDir.name] = results

        if not allTestsOrder:
            allTestsOrder = testOrder

        # CSV for student
        studentResults = pd.DataFrame([results])
        studentResults.index = [studentDir.name]
        studentResults.index.name = "Student"
        cols = [t for t in allTestsOrder if t in studentResults.columns] + ["Total"]
        studentResults = studentResults[cols]
        studentResults.to_csv(studentDir / f"{studentDir.name}.csv", encoding="utf-8")

    # Main CSV
    rows = []
    for student, results in allStudents.items():
        row = {"Student": student}
        for test in allTestsOrder:
            row[test] = results.get(test, 0)
        row["Total"] = results["Total"]
        rows.append(row)

    appResults = pd.DataFrame(rows)
    appResults = appResults[["Student"] + allTestsOrder + ["Total"]]
    appResults.to_csv(resultsPath / "allStudents.csv", index=False, encoding="utf-8")

    print(f"DONE! All results are saved in: {resultsPath.resolve()}")


if __name__ == "__main__":
    main()
