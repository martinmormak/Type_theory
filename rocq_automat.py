import os
import re
import zipfile
import subprocess
import shutil
from pathlib import Path
import pandas as pd

class Grader:
    POINTS_REGEX = re.compile(r"Possible points:\s*(\d+)")
    TYPE_REGEX = re.compile(r"Type:\s*(\w+)")
    CLOSED_REGEX = re.compile(r"Closed under the global context")

    def __init__(self, zip_path: Path, test_file: Path, results_dir: Path = Path("results_csv")):
        self.zip_path = zip_path
        self.test_file = test_file
        self.results_dir = results_dir
        self.students_dir = None
        self.all_students = {}
        self.all_tests_order = []

    def unzip_folder(self):
        target_dir = self.zip_path.with_suffix("")  # remove .zip
        if target_dir.exists():
            shutil.rmtree(target_dir)
        with zipfile.ZipFile(self.zip_path, "r") as zip_ref:
            zip_ref.extractall(target_dir)
        self.students_dir = target_dir
        return target_dir

    @staticmethod
    def run_command(cmd, cwd):
        try:
            result = subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True, text=True, timeout=1200)
            return result.stdout + result.stderr
        except subprocess.TimeoutExpired as e:
            return (e.stdout or "") + "\nTIMEOUT\n" + (e.stderr or "")

    @classmethod
    def parse_output(cls, output: str):
        results = {}
        ordered_test_names = []

        blocks = output.split("#>")
        for block in blocks[1:]:
            lines = block.strip().splitlines()
            if not lines:
                continue
            test_name = lines[0].strip()
            if test_name not in ordered_test_names:
                ordered_test_names.append(test_name)

            points_match = cls.POINTS_REGEX.search(block)
            type_match = cls.TYPE_REGEX.search(block)
            closed_match = cls.CLOSED_REGEX.search(block)
            points = int(points_match.group(1)) if points_match else 0

            if type_match and "ok" in type_match.group(1).lower() and closed_match:
                results[test_name] = points
            else:
                results[test_name] = 0

        results["Total"] = sum(results.values())
        return ordered_test_names, results

    def process_student(self, student_dir: Path):
        """Process one student folder."""
        (student_dir / "_CoqProject").write_text("-Q . TT\n")

        test_v = student_dir / "test.v"
        with open(test_v, "w", encoding="utf-8") as f:
           
            f.write("From TT Require Import zadanie4.\n")
            f.write("From TT Require Import zadanie3.\n")
            f.write("From TT Require Import zadanie2.\n")
            f.write("From TT Require Import zadanie1.\n\n")
            f.write(self.test_file.read_text(encoding="utf-8"))

        self.run_command("rocq makefile -f _CoqProject *.v -o Makefile", student_dir)
        output = self.run_command("make test.vo", student_dir)
        (student_dir / f"{student_dir.name}_output.txt").write_text(output, encoding="utf-8")

        ordered_tests, results = self.parse_output(output)
        return ordered_tests, results

    def grade_all_students(self):
        if self.results_dir.exists():
            shutil.rmtree(self.results_dir)
        self.results_dir.mkdir(exist_ok=True)

        for student_dir in sorted(p for p in self.students_dir.iterdir() if p.is_dir()):
            print(f"Testing student: {student_dir.name}")
            test_order, results = self.process_student(student_dir)
            self.all_students[student_dir.name] = results

            if not self.all_tests_order:
                self.all_tests_order = test_order

            student_results = pd.DataFrame([results], index=[student_dir.name])
            student_results.index.name = "Student"
            cols = [t for t in self.all_tests_order if t in student_results.columns] + ["Total"]
            student_results = student_results[cols]
            student_results.to_csv(student_dir / f"{student_dir.name}.csv", encoding="utf-8")

        # Main CSV
        rows = []
        for student, results in self.all_students.items():
            row = {"Student": student}
            for test in self.all_tests_order:
                row[test] = results.get(test, 0)
            row["Total"] = results["Total"]
            rows.append(row)

        app_results = pd.DataFrame(rows)
        app_results = app_results[["Student"] + self.all_tests_order + ["Total"]]
        app_results.to_csv(self.results_dir / "allStudents.csv", index=False, encoding="utf-8")
        print(f"DONE! All results saved in: {self.results_dir.resolve()}")

if __name__ == "__main__":
    script_dir = Path(__file__).resolve().parent
    zip_file = next(script_dir.glob("*.zip"))
    test_file = script_dir / "test.v"

    grader = Grader(zip_file, test_file)
    grader.unzip_folder()
    grader.grade_all_students()
