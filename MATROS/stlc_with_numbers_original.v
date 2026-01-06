
(* ================================================================= *)
(** ** Zadanie: STLC s aritmetikou *)

(** Jednoducho typovaný λ-kalkul (STLC),
    rozšírime ho o konkrétny základný typ čísel a niekoľko
    konštánt a primitívnych operátorov. *)

Require Import Coq.Bool.Bool.
Require Import Coq.Arith.PeanoNat.
Require Import Init.Nat.
Require Import Coq.Lists.List.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
From Coq Require Import String.
From Coq Require Import FunctionalExtensionality.
Open Scope string_scope.
Module STLCArith.

(** K typom pridáme základný typ prirodzených čísel (a pre stručnosť
    odstránime booleovské typy). *)

Inductive ty : Type :=
  | Ty_Arrow : ty -> ty -> ty
  | Ty_Nat  : ty
  | Ty_Bool : ty.

(** K termom pridáme konštanty prirodzených čísel, spolu s
    funkciami successor, predecessor, násobenie a testovaním nulovosti. *)

Inductive tm : Type :=
  | tm_var   : string -> tm
  | tm_abs   : string -> ty -> tm -> tm
  | tm_app   : tm -> tm -> tm

  (* NAT *)
  | tm_const : nat -> tm
  | tm_succ  : tm -> tm
  | tm_pred  : tm -> tm
  | tm_mult  : tm -> tm -> tm
  | tm_eq    : tm -> tm -> tm
  | tm_if0   : tm -> tm -> tm -> tm

  (* BOOL *)
  | tm_true  : tm
  | tm_false : tm
  | tm_if    : tm -> tm -> tm -> tm
  | tm_and   : tm -> tm -> tm
  | tm_or    : tm -> tm -> tm
  | tm_not   : tm -> tm.

(* ================================================================= *)
(** * STLC rozšírený o aritmetiku *)
(** Termy:
       t ::= x                      (premenná)
           | \x:T,t                 (λ-abstrakcia)
           | t t                    (aplikácia)
           | n                      (konštanta prirodzeného čísla)
           | succ t                 (nasledovník)
           | pred t                 (predchodca)
           | t * t                  (násobenie)
           | if0 t then t else t    (podmienený výraz testujúci nulu)
           
           (BOOL)
           | if t then t else t     (podmienený výraz)
           | t && t                 (konjukcia)
           | t || t                 (disjunkcia)
           | t -> t                 (implikácia)
           | t <-> t                (ekvivalencia)

   Typy:
       T ::= Nat | T -> T

   - T -> T - typový konštruktor funkcie.
   - Nat - základný typ prirodzených čísel.
   - Konštanty a operácie: n, succ, pred, *, if0. *)


Declare Scope stlc_scope.
Delimit Scope stlc_scope with stlc.
Open Scope stlc_scope.

Declare Custom Entry stlc_ty.
Declare Custom Entry stlc_tm.

(** Konkrétna syntax *)
Notation "x" := x (in custom stlc_ty at level 0, x global) 
: stlc_scope.

Notation "<{{ x }}>" := x (x custom stlc_ty).

Notation "( t )" := 
t (in custom stlc_ty at level 0, t custom stlc_ty) 
: stlc_scope.
Notation "S -> T" := 
(Ty_Arrow S T) (in custom stlc_ty at level 99, right associativity) 
: stlc_scope.

Notation "$( t )" := 
t (in custom stlc_ty at level 0, t constr) : stlc_scope.


Notation "$( x )" := x (in custom stlc_tm at level 0, x constr, only parsing) : stlc_scope.
Notation "x" := x (in custom stlc_tm at level 0, x constr at level 0) : stlc_scope.
Notation "<{ e }>" := e (e custom stlc_tm at level 200) : stlc_scope.
Notation "( x )" := x (in custom stlc_tm at level 0, x custom stlc_tm) : stlc_scope.

Notation "x y" := (tm_app x y) (in custom stlc_tm at level 10, left associativity) : stlc_scope.
Notation "\ x : t , y" :=
  (tm_abs x t y) (in custom stlc_tm at level 200, x global,
                     t custom stlc_ty,
                     y custom stlc_tm at level 200,
                     left associativity).
Coercion tm_var : string >-> tm.
Arguments tm_var _%_string.

Notation "'Nat'" := Ty_Nat (in custom stlc_ty at level 0).
Notation "'succ' x" := (tm_succ x) (in custom stlc_tm at level 10,
                                     x custom stlc_tm at level 0) : stlc_scope.
Notation "'pred' x" := (tm_pred x) (in custom stlc_tm at level 10,
                                     x custom stlc_tm at level 0) : stlc_scope.
Notation "x * y" := (tm_mult x y) (in custom stlc_tm at level 95,
                                      right associativity) : stlc_scope.
Notation "'if0' x 'then' y 'else' z" :=
  (tm_if0 x y z) (in custom stlc_tm at level 0,
                    x custom stlc_tm at level 0,
                    y custom stlc_tm at level 0,
                    z custom stlc_tm at level 0) : stlc_scope.

Coercion tm_const : nat >-> tm.

Definition x : string := "x".
Definition y : string := "y".
Definition z : string := "z".
Hint Unfold x : core.
Hint Unfold y : core.
Hint Unfold z : core.

(* BOOL *)
Notation "'Bool'" := Ty_Bool (in custom stlc_ty at level 0).
Notation "x '&&' y" := (tm_and x y) (in custom stlc_tm at level 90,
                                      right associativity) : stlc_scope.
Notation "x '||' y" := (tm_or x y) (in custom stlc_tm at level 95,
                                      right associativity) : stlc_scope.
Notation "'if' x 'then' y 'else' z" :=
  (tm_if x y z) (in custom stlc_tm at level 0,
                    x custom stlc_tm at level 0,
                    y custom stlc_tm at level 0,
                    z custom stlc_tm at level 0) : stlc_scope.



(** Vašou úlohou dokončiť formalizáciu
definície a vlastností STLC rozšíreného o aritmetiku.

Konkrétne:
Vyplňte základné definície pre STLCArith, začínajúc pravidlami
a termami, ktoré sú rovnaké ako v STLC. Potom dokážte kľúčové
lemy a vety, ktoré poskytujeme. Budete musieť definovať a dokázať
pomocné lemy, ako predtým.

Bude potrebné doplniť aj "Reserved Notation", "Notation"
a "Hint Constructors".

Nápoveda: Ak sa vám zobrazí chyba "STLC.tm" namiesto termu "tm",
Rocq používa starú notáciu (napr. pre subst) namiesto novej
pre STLCArith, takže musíte prepísať starú notáciu predtým,
než ju budete môcť použiť.

Uistite sa, že Rocq akceptuje celý súbor pred odovzdaním. 
*)

Reserved Notation "'[' x ':=' s ']' t" 
    (in custom stlc_tm at level 5, x global, 
    s custom stlc_tm, t custom stlc_tm at next level, 
    right associativity).

(** ----------------------------------------------- **)
(** Úloha 1 ★ Doplnte definíciu substitúcie. *)

Fixpoint subst (x : string) (s : tm) (t : tm) : tm :=
(* NAHRADIŤ TENTO RIADOK S ":= vaša_definícia ." *)
  match t with
  | tm_var y =>
      if String.eqb x y then s else t
  | tm_abs y T t1 =>
      if String.eqb x y then t
      else tm_abs y T (subst x s t1)
  | tm_app t1 t2 =>
      tm_app (subst x s t1) (subst x s t2)
  | tm_const n =>
      tm_const n
  | tm_succ t1 =>
      tm_succ (subst x s t1)
  | tm_pred t1 =>
      tm_pred (subst x s t1)
  | tm_mult t1 t2 =>
      tm_mult (subst x s t1) (subst x s t2)
  | tm_eq t1 t2 =>
      tm_eq (subst x s t1) (subst x s t2)
  | tm_if0 t1 t2 t3 =>
      tm_if0 (subst x s t1) (subst x s t2) (subst x s t3)
  | tm_true =>
      tm_true
  | tm_false =>
      tm_false
  | tm_if t1 t2 t3 =>
      tm_if (subst x s t1) (subst x s t2) (subst x s t3)
  | tm_and t1 t2 =>
      tm_and (subst x s t1) (subst x s t2)
  | tm_or t1 t2 =>
      tm_or (subst x s t1) (subst x s t2)
  | tm_not t1 =>
      tm_not (subst x s t1)
  end
where "'[' x ':=' s ']' t" := (subst x s t) (in custom stlc_tm).
(** 
Po definícii funkcie je potrebné odstrániť bodku na konci 
a pridať nasledujúci riadok

where "'[' x ':=' s ']' t" := (subst x s t) (v custom stlc_tm).
*)

(** ----------------------------------------------- **)
(** Úloha 2 ★ Doplnte definíciu hodnoty. *)

Inductive value : tm -> Prop :=
  | v_abs : forall x T t, value (tm_abs x T t)
  | v_nat : forall n, value (tm_const n)
  | v_true : value tm_true
  | v_false : value tm_false.

  (* FILL IN HERE *)

Hint Constructors value : core.


Reserved Notation "t '-->' t'" (at level 40).

(** ----------------------------------------------- **)
(** Úloha 3 ★ Doplnte definíciu štrukturálnej operačnej sémantiky . *)

Inductive step : tm -> tm -> Prop :=
(* App   *)
  | ST_AppAbs : forall x T t v2,
      value v2 ->
      (tm_app (tm_abs x T t) v2) --> (subst x v2 t)
  | ST_App1 : forall t1 t1' t2,
      t1 --> t1' ->
      tm_app t1 t2 --> tm_app t1' t2
  | ST_App2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      tm_app v1 t2 --> tm_app v1 t2'
  
  (* Nat *)
  | ST_SuccNat : forall n,
      tm_succ (tm_const n) --> tm_const (S n)
  | ST_Succ : forall t t',
      t --> t' ->
      <{ succ t }> --> <{ succ t' }>
  | ST_PredNat : forall n,
      tm_pred (tm_const (S n)) --> tm_const n
  | ST_PredZero :
      tm_pred (tm_const 0) --> tm_const 0
  | ST_Pred : forall t t',
      t --> t' ->
      <{ pred t }> --> <{ pred t' }>
  | ST_MultNat : forall n1 n2,
      tm_mult (tm_const n1) (tm_const n2) --> tm_const (n1 * n2)
  | ST_Mult1 : forall t1 t1' t2,
      t1 --> t1' ->
      <{ t1 * t2 }> --> <{ t1' * t2 }>
  | ST_Mult2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      <{ v1 * t2 }> --> <{ v1 * t2' }>
  
  (* Equal *)
  | ST_EqNat : forall n1 n2,
      tm_eq (tm_const n1) (tm_const n2) -->
        if Nat.eqb n1 n2 then tm_true else tm_false
  | ST_Eq1 : forall t1 t1' t2,
      t1 --> t1' ->
      tm_eq t1 t2 --> tm_eq t1' t2
  | ST_Eq2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      tm_eq v1 t2 --> tm_eq v1 t2'
  | ST_If0Zero : forall t2 t3,
    tm_if0 (tm_const 0) t2 t3 --> t2
  | ST_If0NonZero : forall n t2 t3,
      tm_if0 (tm_const (S n)) t2 t3 --> t3
  | ST_If0 : forall t1 t1' t2 t3,
      t1 --> t1' ->
      <{ if0 t1 then t2 else t3 }> --> <{ if0 t1' then t2 else t3 }>
  
  (* Bool *)
  | ST_IfTrue : forall t2 t3,
      tm_if tm_true t2 t3 --> t2
  | ST_IfFalse : forall t2 t3,
      tm_if tm_false t2 t3 --> t3
  | ST_If : forall t1 t1' t2 t3,
      t1 --> t1' ->
      tm_if t1 t2 t3 --> tm_if t1' t2 t3
  | ST_AndTrue1 : forall t2,
      tm_and tm_true t2 --> t2
  | ST_AndFalse1 : forall t2,
      value t2 ->
      tm_and tm_false t2 --> tm_false
  | ST_AndFalse : forall t2,
    tm_and tm_false t2 --> tm_false
  | ST_And1 : forall t1 t1' t2,
      t1 --> t1' ->
      tm_and t1 t2 --> tm_and t1' t2
  | ST_And2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      tm_and v1 t2 --> tm_and v1 t2'
  | ST_NotTrue :
      tm_not tm_true --> tm_false
  | ST_NotFalse :
      tm_not tm_false --> tm_true
  | ST_Not : forall t1 t1',
      t1 --> t1' ->
      tm_not t1 --> tm_not t1'
  | ST_OrTrue1 : forall t2,
      tm_or tm_true t2 --> tm_true
  | ST_OrFalse1 : forall t2,
      tm_or tm_false t2 --> t2
  | ST_Or1 : forall t1 t1' t2,
      t1 --> t1' ->
      tm_or t1 t2 --> tm_or t1' t2
  | ST_Or2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      tm_or v1 t2 --> tm_or v1 t2'

  (* DOPLNIT *)
where "t '-->' t'" := (step t t').

Inductive multistep : tm -> tm -> Prop :=
  | multi_refl : forall t, multistep t t  
  | multi_tran : forall t1 t2 t3,
      step t1 t2 ->  
      multistep t2 t3 ->
      multistep t1 t3.
Notation "t1 '-->*' t2" := (multistep t1 t2) (at level 40).

Hint Constructors step : core.

(* Príklad *)
Example Nat_step_example : exists t,
<{(\x: Nat, \y: Nat, x * y ) $(3) $(2) }> -->* t.
Proof.  Admitted.


(* Typový systém *)
Definition total_map (A : Type) := string -> A.

Definition t_empty {A : Type} (v : A) : total_map A :=
  (fun _ => v).

Definition t_update {A : Type} (m : total_map A)
                    (x : string) (v : A) :=
  fun x' => if String.eqb x x' then v else m x'.

Notation "'_' '!->' v" := (t_empty v)
  (at level 100, right associativity).
Notation "x '!->' v ';' m" := 
        (t_update m x v)
        (at level 100, x constr, right associativity).

Definition partial_map (A : Type) := total_map (option A).

Definition empty {A : Type} : partial_map A :=
  t_empty None.

Definition update {A : Type} (m : partial_map A)
           (x : string) (v : A) :=
  (x !-> Some v ; m).

Notation "x '|->' v ';' m" := (update m x v)
  (at level 0, x constr, v at level 200, right associativity).

Notation "x '|->' v" := (update empty x v)
  (at level 0, x constr, v at level 200).

Definition includedin {A : Type} (m m' : partial_map A) :=
  forall x v, m x = Some v -> m' x = Some v.

Definition context := partial_map ty.

Reserved Notation "<{ Gamma '|--' t '\in' T }>"
(at level 0, Gamma custom stlc_tm at level 200, 
t custom stlc_tm, T custom stlc_ty).

(** ----------------------------------------------- **)
(** Úloha 4 ★ Doplnte definíciu substitúcie. *)

Inductive has_type : context -> tm -> ty -> Prop :=
  | T_Var : forall Gamma x T1,
      Gamma x = Some T1 ->
      <{ Gamma |-- x \in T1 }>
  | T_Abs : forall Gamma x T1 T2 t1,
      <{ x |-> T2 ; Gamma |-- t1 \in T1 }> ->
      <{ Gamma |-- \x:T2, t1 \in T2 -> T1 }>
  | T_App : forall T1 T2 Gamma t1 t2,
      <{ Gamma |-- t1 \in T2 -> T1 }> ->
      <{ Gamma |-- t2 \in T2 }> ->
      <{ Gamma |-- t1 t2 \in T1 }>
  
  (* NAT *)
  | T_Const : forall Gamma (n : nat),
      <{ Gamma |-- n \in Nat }>
  | T_Succ : forall Gamma t,
      <{ Gamma |-- t \in Nat }> ->
      <{ Gamma |-- succ t \in Nat }>
  | T_Pred : forall Gamma t,
      <{ Gamma |-- t \in Nat }> ->
      <{ Gamma |-- pred t \in Nat }>
  | T_Mult : forall Gamma t1 t2,
      <{ Gamma |-- t1 \in Nat }> ->
      <{ Gamma |-- t2 \in Nat }> ->
      <{ Gamma |-- t1 * t2 \in Nat }>
  | T_Eq : forall Gamma t1 t2,
      <{ Gamma |-- t1 \in Nat }> ->
      <{ Gamma |-- t2 \in Nat }> ->
      <{ Gamma |-- $(tm_eq t1 t2) \in Bool }>
  | T_If0 : forall Gamma t1 t2 t3 T,
      <{ Gamma |-- t1 \in Nat }> ->
      <{ Gamma |-- t2 \in T }> ->
      <{ Gamma |-- t3 \in T }> ->
      <{ Gamma |-- if0 t1 then t2 else t3 \in T }>

  (* BOOL *)
  | T_True : forall Gamma,
      <{ Gamma |-- tm_true \in Bool }>
  | T_False : forall Gamma,
      <{ Gamma |-- tm_false \in Bool }>
  | T_If : forall Gamma t1 t2 t3 T,
      <{ Gamma |-- t1 \in Bool }> ->
      <{ Gamma |-- t2 \in T }> ->
      <{ Gamma |-- t3 \in T }> ->
      <{ Gamma |-- if t1 then t2 else t3 \in T }> (* Oprava: t1 namiesto 1 *)
  | T_And : forall Gamma t1 t2,
      <{ Gamma |-- t1 \in Bool }> ->
      <{ Gamma |-- t2 \in Bool }> ->
      <{ Gamma |-- t1 && t2 \in Bool }>
  | T_Or : forall Gamma t1 t2,
      <{ Gamma |-- t1 \in Bool }> ->
      <{ Gamma |-- t2 \in Bool }> ->
      <{ Gamma |-- t1 || t2 \in Bool }>
  | T_Not : forall Gamma t1,
      <{ Gamma |-- t1 \in Bool }> ->
      <{ Gamma |-- $(tm_not t1) \in Bool }>

(** DOPLNIT *)

where "<{ Gamma '|--' t '\in' T }>" := 
  (has_type Gamma t T) : stlc_scope.

Hint Constructors has_type : core.
Hint Constructors has_type : core.

(* Príklad *)
Example Nat_typing_example :
   <{ empty |-- ( \x: Nat, \y: Nat, x * y ) $(3) $(2) \in Nat }>.
Proof.
 Admitted.



(* ================================================================= *)
(** ** Vety *)

(** ----------------------------------------------- **)
(** Úloha 5 ★ Dokážte nasledujúcu vetu. *)

Lemma weakening : forall Gamma Gamma' t T,
     includedin Gamma Gamma' ->
     <{ Gamma  |-- t \in T }> ->
     <{ Gamma' |-- t \in T }>.
Proof.
  intros Gamma Gamma' t T Hinc Htyp.
  generalize dependent Gamma'.
  induction Htyp; intros Gamma' Hinc.

  - (* T_Var *)
    apply T_Var.
    unfold includedin in Hinc.
    apply Hinc.
    assumption.
  
  - (* T_Abs *)
    apply T_Abs.
    apply IHHtyp.
    intros x T Hget.
    unfold t_update in Hget.  
    destruct (string_dec x x0) as [Heq | Hneq].
    --  (* x = x0*)
      inversion Hget.
      rewrite Heq.
      unfold update.
      unfold t_update.
      assert (x0 =? x0 = true) as Hx0.
      { apply String.eqb_refl. } 
      rewrite Hx0.
      reflexivity.      
      
    -- (* x <> x0 *)
      rewrite <- Hget.
      unfold update.
      unfold t_update.
      assert (x =? x0 = false) as Hx0.
      { apply String.eqb_neq. assumption. } 
      rewrite <- String.eqb_sym in Hx0. 
      rewrite Hx0.
      unfold includedin in Hinc.
      unfold update in Hget.
      unfold t_update in Hget.   
      rewrite Hx0 in Hget.
      assert (Hget' : Gamma' x = Some T).
      {
        apply Hinc with (x := x) (v := T).
        exact Hget.
      }
      rewrite Hget.
      rewrite Hget'.
      reflexivity.
  - (* T_App *)
    eapply T_App.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
  - (* T_Const *)
    apply T_Const.
  - (* T_Succ *)
    apply T_Succ.
    apply IHHtyp; assumption.
  - (* T_Pred *)
    apply T_Pred.
    apply IHHtyp; assumption.
  - (* T_Mult *)
    eapply T_Mult.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
  - (* T_Eq *)
    eapply T_Eq.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
  - (* T_If0 *)
    eapply T_If0.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
    + apply IHHtyp3; assumption.
  - (* T_True *)
    apply T_True.
  - (* T_False *)
    apply T_False.
  - (* T_If *)
    eapply T_If.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
    + apply IHHtyp3; assumption.
  - (* T_And *)
    eapply T_And.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
  - (* T_Or *)
    eapply T_Or.
    + apply IHHtyp1; assumption.
    + apply IHHtyp2; assumption.
  - (* T_Not *)
    apply T_Not.
    apply IHHtyp; assumption.
Qed.

Lemma t_update_lookup_for_the_same_key : forall (A : Type) (m : total_map A) x v,
  (x !-> v ; m) x = v.
Proof.
  intros A m x v.
  unfold t_update.
  rewrite String.eqb_refl.
  reflexivity.
Qed.

Lemma update_lookup_for_the_same_key : forall (A : Type) (m : partial_map A) x v,
  (x |-> v ; m) x = Some v.
Proof.
  intros. unfold update. rewrite t_update_lookup_for_the_same_key.
  reflexivity.
Qed.

Lemma weakening_empty : forall Gamma t T,
  <{ empty |-- t \in T }> ->
  <{ Gamma |-- t \in T }>.
Proof.
  intros Gamma t T H.
  eapply weakening with (Gamma := empty) (Gamma' := Gamma).
  - unfold includedin.
    intros x v Hget.
    inversion Hget.
  - assumption.
Qed.

Lemma lookup_after_distinct_update : forall (A : Type) (m : partial_map A) x y v,
  x <> y ->
  (y |-> v ; m) x = m x.
Proof.
  intros A m x y v Hneq.
  unfold update.
  unfold t_update.
  destruct (String.eqb y x) eqn:Heq.
  - apply String.eqb_eq in Heq. subst.
    contradiction.
  - reflexivity.
Qed.

Lemma t_update_shadowing : forall (A : Type) (m : total_map A) x v1 v2,
  (x !-> v2 ; x !-> v1 ; m) = (x !-> v2 ; m).
Proof.
  intros A m x v1 v2.
  unfold t_update.
  apply functional_extensionality.
  intros x0.
  destruct (String.eqb x x0) eqn:Heq.
  - (* x = x0 *)
    reflexivity.
  - (* x <> x0 *)
    reflexivity.
Qed.

Lemma update_shadowing : forall (A : Type) (m : partial_map A) x v1 v2,
  (x |-> v2 ; x |-> v1 ; m) = (x |-> v2 ; m).
Proof.
  intros A m x v1 v2.
  unfold update.
  rewrite t_update_shadowing.
  reflexivity.
Qed.

Lemma update_communication : forall (A : Type) (m : partial_map A) x y v1 v2,
  x <> y ->
  (x |-> v1 ; y |-> v2 ; m) = (y |-> v2 ; x |-> v1 ; m).
Proof.
  intros A m x y v1 v2 Hneq.
  unfold update.
  unfold t_update.
  apply functional_extensionality.
  intros x0.
  destruct (String.eqb_spec x x0) as [Hx1 | Hx1];
  destruct (String.eqb_spec y x0) as [Hx2 | Hx2].
  - (* x = x0, y = x0 *) 
    subst. contradiction.
  - (* x = x0, y <> x0 *)
    reflexivity.
  - (* x <> x0, y = x0 *)
    reflexivity.
  - (* x <> x0, y <> x0 *)
    reflexivity.
Qed.

Lemma substitution_preserves_typing :
  forall Gamma x t v T1 T2,
    <{ x |-> T2 ; Gamma |-- t \in T1 }> ->
    <{ empty |-- v \in T2 }>  ->
    <{ Gamma |-- [x:=v]t \in T1 }>.
Proof.
  intros Gamma x t v T1 T2 Ht Hv.
  generalize dependent Gamma.
  generalize dependent T1.
  induction t; intros T1 Gamma H; inversion H; clear H; subst; simpl; eauto.
  - (* var *)
    rename s into y. destruct (eqb_spec x y); subst. 
    + (* x=y *)
      rewrite update_lookup_for_the_same_key in H2.
      injection H2 as H2; subst.
      eapply weakening_empty. assumption.
    + (* x<>y *)
      apply T_Var. rewrite lookup_after_distinct_update in H2. 
      -- eauto. 
      -- eauto. 
  - (* abs *)
    rename s into y, t into S.
    destruct (eqb_spec x y); subst; apply T_Abs.
    + (* x=y *)
      rewrite update_shadowing in H5. assumption.
    + (* x<>y *)
      apply IHt.
      rewrite update_communication; auto.
Qed.


(** ----------------------------------------------- **)
(** Úloha 6 ★ Dokážte nasledujúcu vetu. *)

(* Zachovanie typu (Preservation) *)
(* Nápoveda: Bude potrebné definovať a dokázať tie isté pomocné vety, 
  ktoré sú dokazáné v STLC + Bool. *)
Theorem preservation : forall t t' T,
  <{ empty |-- t \in T }> ->
  t --> t'  ->
  <{ empty |-- t' \in T }>.
Proof with eauto.
  intros t t' T HT.
  generalize dependent t'.
  remember empty as Gamma.
  induction HT; intros t' HS; subst;
    try solve [inversion HS; subst; eauto].
  - inversion HS; subst...
    eapply substitution_preserves_typing...
    inversion HT1. assumption.
  - inversion HS; subst; eauto...
    destruct (Nat.eqb n1 n2) eqn:Heq.
    + apply T_True.
    + apply T_False.
Qed.

Lemma value_has_type_nat_is_const : forall t,
  value t -> <{ empty |-- t \in Nat }> -> exists n, t = tm_const n.
Proof.
  intros t Hval Htyp.
  destruct Hval; try solve [inversion Htyp].
  - (* v_abs *) inversion Htyp. exists n. reflexivity.
Qed.

Lemma if_progress_value_condition :
  forall t1 t2 t3 T,
    <{ empty |-- t1 \in Bool }> ->
    <{ empty |-- t2 \in T }> ->
    <{ empty |-- t3 \in T }> ->
    value t1 ->
    exists t', <{ if t1 then t2 else t3 }> --> t'.
Proof.
  intros t1 t2 t3 T Ht1 Ht2 Ht3 Hv1.
  destruct Hv1.
  - inversion Ht1. 
  - inversion Ht1. 
  - exists t2. apply ST_IfTrue.
  - exists t3. apply ST_IfFalse.
Qed.

Lemma bool_values : forall v,
  value v ->
  <{ empty |-- v \in Bool }> ->
  v = tm_true \/ v = tm_false.
Proof.
  intros v Hv Ht.
  inversion Hv; subst; try (solve [right; reflexivity] || solve [left; reflexivity]).
  inversion Ht. inversion Ht.
Qed.

Lemma canonical_forms_fun : forall t T1 T2,
  value t ->
  <{ empty |-- t \in T2 -> T1 }> ->
  exists x0 t12, t = <{ \ x0 : T2, t12 }>.
Proof.
  intros t T1 T2 Hv Ht.
  destruct Hv; try (inversion Ht).  
  exists x0, t. reflexivity.
Qed.



(** ----------------------------------------------- **)
(** Úloha 7 ★ Dokážte nasledujúcu vetu. *)

Theorem progress : forall t T,
  <{ empty |-- t \in T }> ->
  value t \/ exists t', t --> t'.
Proof.
  intros t T Ht.
  remember empty as Gamma.
  induction Ht; subst; eauto.

  (* T_Var *)
  - inversion H.

  (* T_App *)
  - right.
    destruct IHHt1 as [Hv1 | [t1' Hs1]]; auto.
    destruct IHHt2 as [Hv2 | [t2' Hs2]]; auto.
    + destruct (canonical_forms_fun t1 T1 T2 Hv1 Ht1) as [x0 [t12 Hfun]].
      exists <{ [x0 := t2] t12 }>.
      rewrite Hfun.  (* optional, just to match the left-hand side *)
      apply ST_AppAbs.
      apply Hv2.      (* t2 is a value *)




    + exists (tm_app t1 t2').
      apply ST_App2; assumption.

    + exists (tm_app t1' t2).
      apply ST_App1; assumption.


  (* T_Succ *)
  - destruct IHHt as [Hv | [t' Hs]]; auto.
    + inversion Hv; subst.
      right. inversion Ht. inversion Ht. inversion Ht. inversion Ht. 
      right. exists (tm_const (S n)). apply ST_SuccNat.
      inversion Ht. inversion Ht.
    + right. exists (tm_succ t'). constructor; auto.

  (* T_Pred *)
  - destruct IHHt as [Hv | [t' Hs]]; auto.
    + inversion Hv; subst. inversion Ht.
      destruct n.
      * right. exists (tm_const 0). constructor.
      * right. exists (tm_const n). constructor.
      * inversion Ht.
      * inversion Ht. 
    + inversion Ht; subst. inversion Ht. inversion Ht.
      * exfalso.
        simpl in H.
        rewrite <- H0 in H.
        discriminate.
      * right. 
        exists <{ pred t' }>.
        apply ST_Pred.
        exact Hs.

      * destruct n.
      --- (* n = 0 *)
        right. exists 0. apply ST_PredZero.
      --- (* n = S n0 *)
        right. exists n. apply ST_PredNat.
      * right. exists <{ pred t' }>.
        apply ST_Pred.
        assumption.
      * right. exists <{ pred t' }>.
        apply ST_Pred.
        assumption.
      * right. exists <{ pred t' }>.
        apply ST_Pred.
        assumption.
      * right.
        exists <{ pred t' }>.
        apply ST_Pred.
        assumption.
      * right.
        exists <{ pred t' }>.
        apply ST_Pred.
        assumption.

  (* T_Mult *)
  - destruct (IHHt1 eq_refl) as [Hval1 | [t1' Hstep1]].
    -- destruct (IHHt2 eq_refl) as [Hval2 | [t2' Hstep2]].
      + right.  
      destruct (value_has_type_nat_is_const t1 Hval1 Ht1) as [n1 ->].
      destruct (value_has_type_nat_is_const t2 Hval2 Ht2) as [n2 ->].
      exists (tm_const (n1 * n2)).
      apply ST_MultNat.

      + (* t2 can step *)
        right.
        exists <{ t1 * t2' }>.
        apply ST_Mult2.
        ++ exact Hval1.
        ++ exact Hstep2.
        
      -- right.
        exists <{ t1' * t2 }>.
        apply ST_Mult1.
        exact Hstep1.

    - destruct (IHHt1 eq_refl) as [Hval1 | [t1' Hstep1]].
      -- right.
        assert (Ht2_progress := IHHt2 eq_refl).
        destruct Ht2_progress as [Hval2 | [t2' Hstep2]].
        --- destruct Hval1; try solve [inversion Ht1].
            destruct Hval2; try solve [inversion Ht2].
            exists (if Nat.eqb n n0 then tm_true else tm_false).
            apply ST_EqNat.

        --- exists (tm_eq t1 t2').
            apply ST_Eq2; try constructor; assumption.

      -- destruct (IHHt2 eq_refl) as [Hval2 | [t2' Hstep2]].
        + right.
          exists (tm_eq t1' t2).
          apply ST_Eq1.
          exact Hstep1.
        + right.
          exists (tm_eq t1' t2).
          apply ST_Eq1.
          exact Hstep1.

  (* T_Eq *)
  - destruct IHHt1 as [Hv1 | [t1' Hs1]]; auto.
    destruct IHHt2 as [Hv2 | [t2' Hs2]]; auto.
    + right. destruct (value_has_type_nat_is_const t1 Hv1 Ht1) as [n Ht1'].  
      rewrite Ht1'.
      destruct n.
      -- (* t1 = 0 *)
        exists t2. apply ST_If0Zero.
      -- (* t1 = S n *)
        exists t3. apply ST_If0NonZero.
        
    + right. destruct (value_has_type_nat_is_const t1 Hv1 Ht1) as [n Ht1'].  
      rewrite Ht1'.
      destruct n.
      -- (* t1 = 0 *)
        exists t2. apply ST_If0Zero.
      -- (* t1 = S n *)
        exists t3. apply ST_If0NonZero. 
    + right.  exists <{ if0 t1' then t2 else t3 }>.
      apply ST_If0.
      assumption.

  (* T_If *)
  - destruct IHHt1 as [Hv1 | [t1' Hs1]]; auto.
    + right. eapply if_progress_value_condition; eauto.
    + right. exists <{ if t1' then t2 else t3 }>.
      apply ST_If.
      assumption.
      
  (* T_And *)    
  - right. 
    specialize (IHHt1 eq_refl).
    destruct IHHt1 as [Hv1 | [t1' Hs1]].
    + apply bool_values in Hv1 as [-> | ->].
      -- exists t2. apply ST_AndTrue1.
      -- exists tm_false. apply ST_AndFalse.
      -- assumption. 
    + exists (tm_and t1' t2).
      apply ST_And1.
      assumption.


  (* T_Or *)
  -  right. 
  specialize (IHHt1 eq_refl).
    destruct IHHt1 as [Hv1 | [t1' Hs1]].
    + apply bool_values in Hv1 as [-> | ->].
      -- exists tm_true. apply ST_OrTrue1.
      -- exists t2. apply ST_OrFalse1.
      -- assumption. 
    + exists (tm_or t1' t2).
      apply ST_Or1.
      assumption.
      
  (* T_Not *)
  - right. destruct (IHHt eq_refl) as [Hv | Hs].
      -- inversion Hv; subst; try (inversion Ht); subst.
        + exists tm_false. apply ST_NotTrue.
        + exists tm_true. apply ST_NotFalse.
      -- destruct Hs as [t1' Hs'].
         exists (tm_not t1'). 
         apply ST_Not.
         assumption.
Admitted.

End STLCArith.
