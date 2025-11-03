(*********************************************)
(**       Zadanie k prednáške 4             **)
(*********************************************)

(*        Import potrebných knižníc         *) 

Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Arith.PeanoNat.
Require Import Init.Nat.
Require Import Stdlib.Lists.List.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(*-------------------------------------------*)
(** Úlohy:                                   *)
(*-------------------------------------------*)


(** Úloha 1 ★  
    Dokážte, že z `even p = true` vyplýva `odd (S p) = true`.*)
Theorem silly_ex : forall p,
  (forall n, even n = true -> even (S n) = false) ->
  (forall n, even n = false -> odd n = true) ->
  even p = true ->
  odd (S p) = true.
Proof. 
  intros p H1 H2 H3.
  apply H2.              
  apply H1.              
  assumption.            
Qed.


Theorem l_app_nil : forall l :list nat, l++[]=l.
Proof.
intros. induction l.
- reflexivity.
- simpl. rewrite IHl. reflexivity.
Qed.

Theorem app_assoc: forall l1 l2 l3 :list nat, 
                    (l1++l2)++l3 = l1++(l2++l3).
Proof.
  intros.
  induction l1.
  - simpl. reflexivity.
  - simpl. rewrite IHl1. reflexivity.
Qed.

Lemma rev_app_distr : forall l1 l2 : list nat,
  rev (l1 ++ l2) = (rev l2) ++ (rev l1).
Proof.
  intros l1 l2.
  induction l1 as [| h t IH].
  - simpl. rewrite l_app_nil. reflexivity.
  - simpl.
    rewrite IH.
    rewrite app_assoc.
    reflexivity.
Qed.

Theorem rev_rev_l: forall l : list nat, rev (rev l) = l.
Proof.
  intro l.
  induction l.
  - simpl. reflexivity.
  - simpl. rewrite rev_app_distr. 
    rewrite IHl. simpl. reflexivity.
Qed.
(** Úloha 2 ★  
    Dokážte, že ak `l = rev l'`, potom aj `l' = rev l`. *)
Theorem rev_exercise1 : forall (l l' : list nat),
  l = rev l' -> l' = rev l.
Proof. 
  intros l l' H.
  rewrite H.                    
  rewrite rev_rev_l.      
  reflexivity.
Qed.



(** Úloha 3 ★  
    Dokážte, že z dvoch rovností zoznamov vyplýva `x = y`. *)
Example injection_ex3 : forall (X : Type) (x y z : X) (l j : list X),
  x :: y :: l = z :: j ->
  j = z :: l ->
  x = y.
Proof. 
  intros X x y z l j H1 H2.
  subst j.
  injection H1 as Hx.
  rewrite Hx.
  rewrite H.
  reflexivity.
Qed. 

(** Úloha 4 ★  
    Dokážte, že zoznam `x :: y :: l` sa nemôže rovnať prázdnemu zoznamu. *)
Example discriminate_ex3 :
  forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = [] ->
    x = z.
Proof. 
  intros X x y z l j H.
  discriminate H.
Qed.


(** Úloha 5 ★  
    Dokážte, že ak `n =? m = true`, potom `n = m`. *)
Theorem eqb_true : forall n m,
  n =? m = true -> n = m.
Proof.
  intros n.
  induction n as [| n' IH]; intros m H.
  - destruct m as [| m'].
    -- reflexivity.
    -- discriminate H.
  - destruct m as [| m'].
    -- discriminate H.
    -- simpl in H.
      apply f_equal. apply IH. exact H.
Qed.


Lemma plus_n_Sm : forall n m : nat,
  S (n + m) = n + (S m).
Proof.
  intro n.
  intro m.
  induction n as [|n' IH].
  - simpl. reflexivity. 
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem plus_n_n_injective : forall n m,
  n + n = m + m ->
  n = m.
Proof.
  induction n as [| n' IH].
  - destruct m as [| m'].
    -- reflexivity.
    -- discriminate.
  -  intros m H. destruct m as [| m'].
    -- discriminate.
    -- simpl in H.
      rewrite <- plus_n_Sm in H.
      rewrite <- plus_n_Sm in H.
      inversion H.
      f_equal.
      apply IH.
      assumption.
Qed.


(** Úloha 7 ★  
    Dokážte, že ak `length l = n`, potom `nth_error l n = None`. *)
Theorem nth_error_after_last: forall (n : nat) (X : Type) (l : list X),
  length l = n ->
  nth_error l n = None.
Proof.
  intros n X l.
  generalize dependent l. 
  induction n as [| n' IH]; intros l H.
  - destruct l as [| x xs].
    -- simpl. reflexivity.
    -- simpl. discriminate.
  - destruct l as [| x xs].
    -- simpl. discriminate.
    -- simpl. apply IH. simpl. inversion H. reflexivity.
Qed.


(** Úloha 8 ★  
    Dokážte, že pre ľubovoľnú booleovskú funkciu `f` platí `f (f (f b)) = f b`. *)
Theorem bool_fn_applied_thrice :
  forall (f : bool -> bool) (b : bool),
  f (f (f b)) = f b.
Proof.
  intros f b.
  destruct b.
  -  destruct (f true) eqn:FT.
   -- rewrite FT. rewrite FT. reflexivity.
   -- destruct (f false) eqn:FTT.
    --- exact FT.
    --- exact FTT.
 - destruct (f false) eqn:FF.
  -- destruct (f true) eqn:FFT.
    --- exact FFT.
    --- exact FF.
   -- rewrite FF. exact FF.  
Qed.



(** Úloha 9 ★  
    Dokážte symetriu `eqb`: `(n =? m) = (m =? n)`. *)
Theorem eqb_sym : forall n m : nat,
  (n =? m) = (m =? n).
Proof.
  induction n as [| n' IH]. intros m.
  -  simpl. destruct m.
    -- simpl. reflexivity.
    -- simpl. reflexivity.
  -  simpl. destruct m.
    -- simpl. reflexivity.
    -- simpl. apply IH.
Qed.


(** Úloha 10 ★  
    Dokážte tranzitivitu `eqb`: ak `n =? m = true` a `m =? p = true`,
    potom `n =? p = true`. *)
Theorem eqb_trans : forall n m p,
  n =? m = true ->
  m =? p = true ->
  n =? p = true.
Proof.
  induction n as [| n' IH].
  - intros m p Hnm Hmp.
    destruct m as [| m'].
    -- simpl in Hmp. exact Hmp.
    -- discriminate.
  - intros m p Hnm Hmp.
    destruct m as [| m'].
    -- simpl in Hnm. discriminate.
    -- destruct p as [| p'].
      --- simpl in Hmp. discriminate.
      --- simpl in Hnm.
          simpl in Hmp.
          simpl.
          apply IH with (m := m').
          exact Hnm.
          exact Hmp.
Qed.



(** Úloha 11 ★  
    Dokážte, že ak `filter test l = x :: lf`, tak `test x = true`. *)
Theorem filter_exercise : forall (X : Type) (test : X -> bool)
                                 (x : X) (l lf : list X),
  filter test l = x :: lf ->
  test x = true.
Proof.
  intros X test x l lf H.
  induction l as [| y l' IH].
  - simpl in H. discriminate.
  - simpl in H.
    destruct (test y) eqn:Hy.
    -- inversion H. subst. assumption.
    -- apply IH. assumption.
Qed.


(** Úloha 12 ★  
    Dokážte, že ak `n + m = 0`, potom `n = 0` a `m = 0`. *)
Example plus_is_O :
  forall n m : nat, n + m = 0 -> n = 0 /\ m = 0.
Proof.
 intros n m H.
  destruct n as [| n'].
  - split.
    -- reflexivity.
    -- exact H.
  - discriminate.
Qed.


(** Úloha 13 ★  
    Dokážte komutatívnosť konjunkcie: `P /\ Q -> Q /\ P`. *)
Theorem and_commut : forall P Q : Prop,
  P /\ Q -> Q /\ P.
Proof.
  intros P Q H.
  split. apply H. apply H.
Qed.


(** Úloha 14 ★  
    Dokážte asociativitu konjunkcie: `P /\ (Q /\ R) -> (P /\ Q) /\ R`. *)
Theorem and_assoc : forall P Q R : Prop,
  P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
  intros P Q R H.
  destruct H .
  split.
  - split. 
    -- assumption.
    -- apply H0.
  - apply H0.
Qed.

(** Úloha 15 ★  
    Dokážte, že ak `n * m = 0`, potom `n = 0 \/ m = 0`. *)
Lemma mult_is_O :
  forall n m, n * m = 0 -> n = 0 \/ m = 0.
Proof.
  intros n m H.
  destruct n as [| n'].
  - left. reflexivity.
  - destruct m as [| m'].
    -- right. reflexivity.
    -- simpl in H. discriminate. 
Qed.

(** Úloha 16 ★  
    Dokážte komutatívnosť disjunkcie: `P \/ Q -> Q \/ P`. *)
Theorem or_commut : forall P Q : Prop,
  P \/ Q -> Q \/ P.
Proof.
  intros P Q H.
  destruct H as [HP | HQ].
  - right. exact HP.
  - left. exact HQ.
Qed.



(** Úloha 17 ★  
    Dokážte kontrapozíciu: `(P -> Q) -> (~Q -> ~P)`. *)
Theorem contrapositive : forall (P Q : Prop),
  (P -> Q) -> (~Q -> ~P).
Proof.
  intros P Q H HnQ HP.
  apply HnQ.
  apply H.
  apply HP.
Qed.


(** Úloha 18 ★  
    Dokážte, že nemožno mať `P` aj `~P` zároveň: `~ (P /\ ~P)`. *)
Theorem not_both_true_and_false : forall P : Prop,
  ~ (P /\ ~P).
Proof. 
  intros P.
  intros [HP HnP].
  apply HnP.
  exact HP.
Qed.

(** Úloha 19 ★  
    Dokážte De Morganov zákon: `~ (P \/ Q) -> ~P /\ ~Q`. *)
Theorem de_morgan_not_or : forall (P Q : Prop),
    ~ (P \/ Q) -> ~P /\ ~Q.
Proof.
  intros P Q H.
  split.
  - intros HP. apply H. left. exact HP.
  - intros HQ. apply H. right. exact HQ.
Qed.

(** Úloha 20 ★  
    Dokážte, že neplatí `forall n, S (pred n) = n`. *)
Lemma not_S_pred_n : ~(forall n : nat, S (pred n) = n).
Proof. 
  intros H.
  specialize (H 0).
  simpl in H.
  discriminate H.
Qed.


(** Úloha 21 ★  
    Dokážte, že prázdny zoznam nie je tvaru `x :: xs`. *)
Theorem nil_is_not_cons : forall X (x : X) (xs : list X), ~ (nil = x :: xs).
Proof.
  intros X x xs.
  intros H.
  discriminate H.
Qed.


(** Úloha 22 ★  
    Dokážte, že ekvivalencia je reflexívna: `P <-> P`. *)
Theorem iff_refl : forall P : Prop,
  P <-> P.
Proof. 
  intros P.
  split.
  - intros HP. exact HP.
  - intros HP. exact HP.
Qed.


(** Úloha 23 ★  
    Dokážte tranzitivitu ekvivalencie:  
    ak `P <-> Q` a `Q <-> R`, potom `P <-> R`. *)
Theorem iff_trans : forall P Q R : Prop,
  (P <-> Q) -> (Q <-> R) -> (P <-> R).
Proof.
  intros P Q R H1 H2.
  split.
  - intros HP.
    apply H2.
    apply H1.
    exact HP.
  - intros HR.
    apply H1.
    apply H2.
    exact HR.
Qed.


(** Úloha 24 ★  
    Dokážte distribučný zákon: `P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R)`. *)
Theorem or_distributes_over_and : forall P Q R : Prop,
  P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Proof.   
  intros P Q R.
  split.
  - intros H.
    split.
    -- destruct H as [HP | [HQ HR]].
      --- left. exact HP.
      --- right. exact HQ.
    -- destruct H as [HP | [HQ HR]].
      --- left. exact HP.
      --- right. exact HR.
  - intros H.
    destruct H as [H1 H2].
    destruct H1 as [HP | HQ].
    -- left. exact HP.
    -- destruct H2 as [HP' | HR].
      --- left. exact HP'.
      --- right. split. 
       ---- assumption.
       ---- assumption.
Qed.


(** Úloha 25 ★  
    Dokážte, že ak `P x` platí pre všetky `x`, tak neexistuje `x`, pre ktorý `~P x`. *)
Theorem dist_not_exists : forall (X:Type) (P : X -> Prop),
  (forall x, P x) -> ~ (exists x, ~ P x).
Proof.  
  intros X P H.
  intros [x HnP].
  apply HnP.
  apply H.
Qed.


(** Úloha 26 ★  
    Dokážte, že existencia disjunkcie sa rozdeľuje:  
    `(exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x)`. *)
Theorem dist_exists_or : forall (X:Type) (P Q : X -> Prop),
  (exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x).
Proof. 
  intros X P Q.
  split.
  - intros [x H].
    destruct H as [HP | HQ].
    -- left. exists x. exact HP.
    -- right. exists x. exact HQ.
  - intros H.
    destruct H as [H1 | H2].
    -- destruct H1 as [x HP].
      exists x. left. exact HP.
    -- destruct H2 as [x HQ].
      exists x. right. exact HQ.
Qed.


(** Úloha 27 ★  
    Dokážte, že ak `n <=? m = true`, potom existuje `x` s `m = n + x`. *)
Theorem leb_plus_exists : forall n m, n <=? m = true -> exists x, m = n + x.
Proof.
  intros n m H.
  generalize dependent m.
  induction n as [| n' IH].
  - intros m H.
    exists m.
    reflexivity.
  - intros m H.
    destruct m as [| m'].
    -- simpl in H. discriminate H.
    -- simpl in H.
      apply IH in H.
      destruct H as [x Hx].
      exists x.
      rewrite Hx. reflexivity.
Qed.


(** Úloha 28 ★  
    Dokážte, že ak `m = n + x` pre nejaké `x`, potom `n <=? m = true`. *)
Theorem plus_exists_leb : forall n m, (exists x, m = n + x) -> n <=? m = true.
Proof.
  intros n m H.
  destruct H as [x Hx].
  generalize dependent m.
  induction n as [| n' IH]; intros m Hx.
  - rewrite Hx. simpl. reflexivity.
  - destruct m as [| m'].
    -- simpl in Hx. discriminate Hx.
    -- apply IH. simpl in Hx. inversion Hx. reflexivity.
Qed.

