Definition add1 (n : nat) := n + 1.
Definition double (n : nat) := n * 2.
Definition square (n : nat) := n * n.
Definition max2 (a b : nat) := if a <=? b then b else a.
Fixpoint factorial (n : nat) := match n with 0 => 1 | S k => n * factorial k end.
