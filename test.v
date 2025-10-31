Set Warnings "-notation-overridden,-parsing".
From Coq Require Export String.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Arith.PeanoNat.
Require Import Init.Nat.
Require Import Stdlib.Lists.List.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* ===== import testovaneho suboru ===== *)
From TT Require Import zadanie4.

Parameter MISSING: Type.

Module Check.

Ltac check_type A B :=
    match type of A with
    | context[MISSING] => idtac "Missing:" A
    | ?T => first [unify T B; idtac "Type: ok" | idtac "Type: wrong - should be (" B ")"]
    end.

End Check.


Import Check.

Goal True.

idtac "----------------------------------------------------------".
idtac "-----------  Testy zadanie k prednaske 4  ----------------".
idtac "----------------------------------------------------------".
idtac " ".

idtac "-------------------  Úloha 4.1  -----------------------------".
idtac "#> silly_ex".
idtac "Possible points: 1".
check_type @silly_ex (forall p,
  (forall n, even n = true -> even (S n) = false) ->
  (forall n, even n = false -> odd n = true) ->
  even p = true ->
  odd (S p) = true).
idtac "Assumptions:".
Abort. Print Assumptions silly_ex. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.2  -----------------------------".
idtac "#> rev_exercise1".
idtac "Possible points: 1".
check_type @rev_exercise1 (forall (l l' : list nat),
  l = rev l' -> l' = rev l).
idtac "Assumptions:".
Abort. Print Assumptions rev_exercise1. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.3  -----------------------------".
idtac "#> injection_ex3".
idtac "Possible points: 1".
check_type @injection_ex3 (forall (X : Type) (x y z : X) (l j : list X),
  x :: y :: l = z :: j ->
  j = z :: l ->
  x = y).
idtac "Assumptions:".
Abort. Print Assumptions injection_ex3. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.4  -----------------------------".
idtac "#> discriminate_ex3".
idtac "Possible points: 1".
check_type @discriminate_ex3 (
  forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = [] ->
    x = z).
idtac "Assumptions:".
Abort. Print Assumptions discriminate_ex3. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.5  -----------------------------".
idtac "#> eqb_true".
idtac "Possible points: 1".
check_type @eqb_true (forall n m, n =? m = true -> n = m).
idtac "Assumptions:".
Abort. Print Assumptions eqb_true. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.6  -----------------------------".
idtac "#> plus_n_n_injective".
idtac "Possible points: 1".
check_type @plus_n_n_injective (forall n m,
  n + n = m + m ->
  n = m).
idtac "Assumptions:".
Abort. Print Assumptions plus_n_n_injective. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.7  -----------------------------".
idtac "#> nth_error_after_last".
idtac "Possible points: 1".
check_type @nth_error_after_last (forall (n : nat) (X : Type) (l : list X),
  length l = n ->
  nth_error l n = None).
idtac "Assumptions:".
Abort. Print Assumptions nth_error_after_last. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.8  -----------------------------".
idtac "#> bool_fn_applied_thrice".
idtac "Possible points: 1".
check_type @bool_fn_applied_thrice (
forall (f : bool -> bool) (b : bool),
  f (f (f b)) = f b
).
idtac "Assumptions:".
Abort. Print Assumptions bool_fn_applied_thrice. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.9  -----------------------------".
idtac "#> eqb_sym".
idtac "Possible points: 1".
check_type @eqb_sym (forall (n m : nat),
  (n =? m) = (m =? n)).
idtac "Assumptions:".
Abort. Print Assumptions eqb_sym. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.10  -----------------------------".
idtac "#> eqb_trans".
idtac "Possible points: 1".
check_type @eqb_trans (forall n m p,
  n =? m = true ->
  m =? p = true ->
  n =? p = true).
idtac "Assumptions:".
Abort. Print Assumptions eqb_trans. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.11  -----------------------------".
idtac "#> filter_exercise".
idtac "Possible points: 1".
check_type @filter_exercise (forall (X : Type) (test : X -> bool)
                                 (x : X) (l lf : list X),
  filter test l = x :: lf ->
  test x = true).
idtac "Assumptions:".
Abort. Print Assumptions filter_exercise. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.12  -----------------------------".
idtac "#> plus_is_O".
idtac "Possible points: 1".
check_type @plus_is_O (forall n m : nat, n + m = 0 -> n = 0 /\ m = 0).
idtac "Assumptions:".
Abort. Print Assumptions plus_is_O. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.13  -----------------------------".
idtac "#> and_commut".
idtac "Possible points: 1".
check_type @and_commut (forall P Q : Prop, P /\ Q -> Q /\ P).
idtac "Assumptions:".
Abort. Print Assumptions and_commut. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.14  -----------------------------".
idtac "#> and_assoc".
idtac "Possible points: 1".
check_type @and_assoc (forall P Q R : Prop, P /\ (Q /\ R) -> (P /\ Q) /\ R).
idtac "Assumptions:".
Abort. Print Assumptions and_assoc. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.15  -----------------------------".
idtac "#> mult_is_O".
idtac "Possible points: 1".
check_type @mult_is_O (forall n m, n * m = 0 -> n = 0 \/ m = 0).
idtac "Assumptions:".
Abort. Print Assumptions mult_is_O. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.16  -----------------------------".
idtac "#> or_commut".
idtac "Possible points: 1".
check_type @or_commut (forall P Q : Prop, P \/ Q -> Q \/ P).
idtac "Assumptions:".
Abort. Print Assumptions or_commut. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.17  -----------------------------".
idtac "#> contrapositive".
idtac "Possible points: 1".
check_type @contrapositive (forall (P Q : Prop), (P -> Q) -> (~Q -> ~P)).
idtac "Assumptions:".
Abort. Print Assumptions contrapositive. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.18  -----------------------------".
idtac "#> not_both_true_and_false".
idtac "Possible points: 1".
check_type @not_both_true_and_false (forall P : Prop, ~ (P /\ ~P)).
idtac "Assumptions:".
Abort. Print Assumptions not_both_true_and_false. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.19  -----------------------------".
idtac "#> de_morgan_not_or".
idtac "Possible points: 1".
check_type @de_morgan_not_or (forall (P Q : Prop), ~ (P \/ Q) -> ~P /\ ~Q).
idtac "Assumptions:".
Abort. Print Assumptions de_morgan_not_or. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.20  -----------------------------".
idtac "#> not_S_pred_n".
idtac "Possible points: 1".
check_type @not_S_pred_n (~(forall n : nat, S (pred n) = n)).
idtac "Assumptions:".
Abort. Print Assumptions not_S_pred_n. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.21  -----------------------------".
idtac "#> nil_is_not_cons".
idtac "Possible points: 1".
check_type @nil_is_not_cons (forall X (x : X) (xs : list X), ~ (nil = x :: xs)).
idtac "Assumptions:".
Abort. Print Assumptions nil_is_not_cons. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.22  -----------------------------".
idtac "#> iff_refl".
idtac "Possible points: 1".
check_type @iff_refl (forall P : Prop, P <-> P).
idtac "Assumptions:".
Abort. Print Assumptions iff_refl. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.23  -----------------------------".
idtac "#> iff_trans".
idtac "Possible points: 1".
check_type @iff_trans (forall P Q R : Prop,
  (P <-> Q) -> (Q <-> R) -> (P <-> R)).
idtac "Assumptions:".
Abort. Print Assumptions iff_trans. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.24  -----------------------------".
idtac "#> or_distributes_over_and".
idtac "Possible points: 1".
check_type @or_distributes_over_and (forall P Q R : Prop,
  P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R)).
idtac "Assumptions:".
Abort. Print Assumptions or_distributes_over_and. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.25  -----------------------------".
idtac "#> dist_not_exists".
idtac "Possible points: 1".
check_type @dist_not_exists (forall (X:Type) (P : X -> Prop),
  (forall x, P x) -> ~ (exists x, ~ P x)).
idtac "Assumptions:".
Abort. Print Assumptions dist_not_exists. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.26  -----------------------------".
idtac "#> dist_exists_or".
idtac "Possible points: 1".
check_type @dist_exists_or (forall (X:Type) (P Q : X -> Prop),
  (exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x)).
idtac "Assumptions:".
Abort. Print Assumptions dist_exists_or. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.27  -----------------------------".
idtac "#> leb_plus_exists".
idtac "Possible points: 1".
check_type @leb_plus_exists (forall n m, n <=? m = true -> exists x, m = n+x).
idtac "Assumptions:".
Abort. Print Assumptions leb_plus_exists. Goal True.
idtac " ".

idtac "-------------------  Úloha 4.28  -----------------------------".
idtac "#> plus_exists_leb".
idtac "Possible points: 1".
check_type @plus_exists_leb (forall n m, (exists x, m = n+x) -> n <=? m = true).
idtac "Assumptions:".
Abort. Print Assumptions plus_exists_leb. Goal True.
idtac " ".

Abort.
