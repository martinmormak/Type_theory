(*********************************************)
(**       Zadanie k prednáške 4             **)
(*********************************************)

(*        Import potrebných knižníc         *) 

Require Import Coq.Bool.Bool.
Require Import Coq.Arith.PeanoNat.
Require Import Init.Nat.
Require Import Coq.Lists.List.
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
  Admitted.
  
  (*Z predchadzajuceho zadania*)
  Fixpoint rev l:list nat :=
  match l with 
  | [] => []
  | hd::tl => (rev tl)++[hd]
  end.
  
  Notation "[]" := nil.
  Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).
  Notation "x :: l" := (cons x l) 
                       (at level 60, right associativity).
  
  Fixpoint append (l1 l2: list nat) : list nat :=
  match l1 with
  | [] => l2
  | head::tail => head::(append tail l2)
  end.
  
  Notation "x ++ y" := (append x y) 
                       (at level 60, right associativity). 
  
  Fixpoint reverse l:list nat :=
  match l with 
  | [] => []
  | hd::tl => (reverse tl)++[hd]
  end.
  
  Theorem l_app_nil : forall l, l++[]=l.
  Proof.
  intros. induction l.
  - reflexivity.
  - simpl. rewrite IHl. reflexivity.
  Admitted.
  
  Theorem app_assoc: forall l1 l2 l3, 
                      (l1++l2)++l3 = l1++(l2++l3).
  Proof.
  intros.
  Set Printing Parentheses.
  induction l1.
  - simpl. reflexivity.
  - simpl. rewrite IHl1. reflexivity.
  Admitted.
  
  Lemma rev_app_distr : forall (l1 l2 : list nat),
    rev (l1 ++ l2) = (rev l2) ++ (rev l1).
  Proof.
    intros l1 l2.
    induction l1 as [| h t IH].
    - simpl. rewrite l_app_nil. reflexivity.
    - simpl.
      rewrite IH.
      rewrite app_assoc.
      reflexivity.
  Admitted.
  
  Theorem rev_rev_l: forall l, rev (rev l) = l.
  Proof.
  intros.
  induction l.
  - simpl. reflexivity.
  - simpl. rewrite rev_app_distr. 
    rewrite IHl. simpl. reflexivity.
  Admitted.
  
  (** Úloha 2 ★  
      Dokážte, že ak `l = rev l'`, potom aj `l' = rev l`. *)
  Theorem rev_exercise1 : forall (l l' : list nat),
    l = rev l' -> l' = rev l.
  Proof. 
    intros l l' H.
    rewrite H.
    rewrite rev_rev_l.
    reflexivity.
  Admitted.
  
  (** Úloha 3 ★  
      Dokážte, že z dvoch rovností zoznamov vyplýva `x = y`. *)
  Example injection_ex3 : forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = z :: j ->
    j = z :: l ->
    x = y.
  Proof. 
    intros X x y z l j H1 H2.
    injection H1 as H3 H4.
    rewrite H2 in H4.
    injection H4 as H5.
    rewrite H5.
    rewrite <- H3.
    reflexivity.
  Admitted.
  
  (** Úloha 4 ★  
      Dokážte, že zoznam `x :: y :: l` sa nemôže rovnať prázdnemu zoznamu. *)
  Example discriminate_ex3 :
    forall (X : Type) (x y z : X) (l j : list X),
      x :: y :: l = [] ->
      x = z.
  Proof. 
    intros X x y z l j H.
    (* rovnosť konstanta vs cons je nemožná *)
    discriminate H.
  Admitted.
  
  (** Úloha 5 ★  
      Dokážte, že ak `n =? m = true`, potom `n = m`. *)
  Theorem eqb_true : forall n m,
    n =? m = true -> n = m.
  Proof. 
    induction n as [| n' IH].
    - intros m H.
      destruct m as [| m'].
      + reflexivity.
      + simpl in H.
        discriminate H.
    - intros m H.
      destruct m as [| m'].
      + simpl in H.
        discriminate H.
      + simpl in H.
        apply IH in H.
        rewrite H.
        reflexivity.
  Qed.
  
  (** Úloha 6 ★  
      Dokážte, že ak `n + n = m + m`, potom `n = m`. *)
  Theorem plus_n_n_injective : forall n m,
    n + n = m + m ->
    n = m.
  Proof. 
    induction n as [| n' IHn];
    induction m as [| m' IHm].
    - intro H.
      reflexivity.
    - simpl.
      intro H.
      discriminate H.
    - simpl.
      intro H.
      discriminate H.
    - simpl.
      intro H.
      injection H as H.
      rewrite <- plus_n_Sm in H.
      rewrite <- plus_n_Sm in H.
      injection H as H.
      apply IHn in H.
      rewrite H.
      reflexivity.  (*Rovnosť so sebou samým*)
  Admitted.
  
  Print nth_error.
  
  (** Úloha 7 ★  
      Dokážte, že ak `length l = n`, potom `nth_error l n = None`. *)
  Theorem nth_error_after_last: forall (n : nat) (X : Type) (l : list X),
    length l = n ->
    nth_error l n = None.
  Proof. 
    intros n X l.
    generalize dependent n.
    induction l as [| x xs IH]; intros n H.
    - simpl in H.
      rewrite <- H.
      simpl.
      reflexivity.
    - simpl in H.
      destruct n.
      + discriminate H.
      + simpl.
        apply IH.
        injection H as H.
        rewrite H.
        reflexivity.
  Admitted.
  
  (** Úloha 8 ★  
      Dokážte, že pre ľubovoľnú booleovskú funkciu `f` platí `f (f (f b)) = f b`. *)
  Theorem bool_fn_applied_thrice :
    forall (f : bool -> bool) (b : bool),
    f (f (f b)) = f b.
  Proof. 
    intros f b.
    destruct (f true) eqn:Ft;
    destruct (f false) eqn:Ff;
    destruct b;
    simpl;
    repeat (rewrite Ft || rewrite Ff); (*in loop apply one of rewrite*)
    reflexivity.
  Admitted.
  
  (** Úloha 9 ★  
      Dokážte symetriu `eqb`: `(n =? m) = (m =? n)`. *)
  Theorem eqb_sym : forall (n m : nat),
    (n =? m) = (m =? n).
  Proof. 
    intro n.
    induction n as [| n' IH]; intros m.
    - destruct m as [| m'].
      + simpl.
        reflexivity.
      + simpl.
        reflexivity.
    - destruct m as [| m'].
      + simpl.
        reflexivity.
      + simpl.
        apply IH.
  Admitted.
  
  (** Úloha 10 ★  
      Dokážte tranzitivitu `eqb`: ak `n =? m = true` a `m =? p = true`,
      potom `n =? p = true`. *)
  Theorem eqb_trans : forall n m p,
    n =? m = true ->
    m =? p = true ->
    n =? p = true.
  Proof. 
    induction n;
    destruct m, p.
    - reflexivity.
    - intros H1 H2.
      discriminate H2.
    - intros H1 H2.
      discriminate H1.
    - intros H1 H2.
      discriminate H1.
    - intros H1 H2.
      discriminate H1.
    - intros H1 H2.
      discriminate H1.
    - intros H1 H2.
      discriminate H2.
    - simpl.
      apply IHn.
  Admitted.
  
  (** Úloha 11 ★  
      Dokážte, že ak `filter test l = x :: lf`, tak `test x = true`. *)
  Theorem filter_exercise : forall (X : Type) (test : X -> bool)
                                   (x : X) (l lf : list X),
    filter test l = x :: lf ->
    test x = true.
  Proof. 
    intros X test x l lf.
    generalize dependent x.
    generalize dependent lf.
    induction l as [| a l' IH]; intros lf x H.
    - simpl in H.
      discriminate H.
    - simpl in H.
      destruct (test a) eqn:Ta.
      + injection H as H.
        rewrite <- H.
        assumption.
      + apply IH with (lf := lf) in H.
        assumption.
  Admitted.
  
  (** Úloha 12 ★  
      Dokážte, že ak `n + m = 0`, potom `n = 0` a `m = 0`. *)
  Example plus_is_O :
    forall n m : nat, n + m = 0 -> n = 0 /\ m = 0.
  Proof. 
    intros n m H.
    destruct n.
    - simpl in H.
      split.
      + reflexivity.
      + rewrite H.
        reflexivity.
    - simpl in H.
      discriminate H.
  Admitted.
  
  (** Úloha 13 ★  
      Dokážte komutatívnosť konjunkcie: `P /\ Q -> Q /\ P`. *)
  Theorem and_commut : forall P Q : Prop,
    P /\ Q -> Q /\ P.
  Proof. 
    intros P Q [HP HQ].
    split; assumption.
  Admitted.
  
  (** Úloha 14 ★  
      Dokážte asociativitu konjunkcie: `P /\ (Q /\ R) -> (P /\ Q) /\ R`. *)
  Theorem and_assoc : forall P Q R : Prop,
    P /\ (Q /\ R) -> (P /\ Q) /\ R.
  Proof. 
    intros P Q R [HP [HQ HR]].
    split.
    - split; assumption.
    - assumption.
  Admitted.
  
  (** Úloha 15 ★  
      Dokážte, že ak `n * m = 0`, potom `n = 0 \/ m = 0`. *)
  Lemma mult_is_O :
    forall n m, n * m = 0 -> n = 0 \/ m = 0.
  Proof. 
    intros n m H.
    destruct n.
    - left.
      reflexivity.
    - simpl in H.
      destruct m.
      + right.
        reflexivity.
      + simpl in H.
        discriminate H.
  Admitted.
  
  (** Úloha 16 ★  
      Dokážte komutatívnosť disjunkcie: `P \/ Q -> Q \/ P`. *)
  Theorem or_commut : forall P Q : Prop,
    P \/ Q  -> Q \/ P.
  Proof. 
    intros P Q [HP | HQ].
    - right.
      assumption.
    - left.
      assumption.
  Admitted.
  
  (** Úloha 17 ★  
      Dokážte kontrapozíciu: `(P -> Q) -> (~Q -> ~P)`. *)
  Theorem contrapositive : forall (P Q : Prop),
    (P -> Q) -> (~Q -> ~P).
  Proof. 
    intros P Q HPQ HNQ HP.
    apply HNQ.
    apply HPQ.
    assumption.
  Admitted.
  
  (** Úloha 18 ★  
      Dokážte, že nemožno mať `P` aj `~P` zároveň: `~ (P /\ ~P)`. *)
  Theorem not_both_true_and_false : forall P : Prop,
    ~ (P /\ ~P).
  Proof. 
    intros P [HP HNP].
    apply HNP.
    assumption.
  Admitted.
  
  (** Úloha 19 ★  
      Dokážte De Morganov zákon: `~ (P \/ Q) -> ~P /\ ~Q`. *)
  Theorem de_morgan_not_or : forall (P Q : Prop),
      ~ (P \/ Q) -> ~P /\ ~Q.
  Proof. 
    intros P Q H.
    split.
    - intros HP.
      apply H.
      left.
      assumption.
    - intros HQ.
      apply H.
      right.
      assumption.
  Admitted.
  
  (** Úloha 20 ★  
      Dokážte, že neplatí `forall n, S (pred n) = n`. *)
  Lemma not_S_pred_n : ~(forall n : nat, S (pred n) = n).
  Proof. 
    unfold not.
    intro H.
    specialize (H 0).
    simpl in H.
    discriminate H.
  Admitted.
  
  (** Úloha 21 ★  
      Dokážte, že prázdny zoznam nie je tvaru `x :: xs`. *)
  Theorem nil_is_not_cons : forall X (x : X) (xs : list X), ~ (nil = x :: xs).
  Proof. 
    intros S s xs H.
    discriminate H.
  Admitted.
  
  (** Úloha 22 ★  
      Dokážte, že ekvivalencia je reflexívna: `P <-> P`. *)
  Theorem iff_refl : forall P : Prop,
    P <-> P.
  Proof. 
    intro P.
    split; intro H; assumption.
  Admitted.
  
  (** Úloha 23 ★  
      Dokážte tranzitivitu ekvivalencie:  
      ak `P <-> Q` a `Q <-> R`, potom `P <-> R`. *)
  Theorem iff_trans : forall P Q R : Prop,
    (P <-> Q) -> (Q <-> R) -> (P <-> R).
  Proof. 
    intros P Q R [H1 H1'] [H2 H2'].
    split; intro H.
    - apply H2.
      apply H1.
      assumption.
    - apply H1'.
      apply H2'.
      assumption.
  Admitted.
  
  (** Úloha 24 ★  
      Dokážte distribučný zákon: `P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R)`. *)
  Theorem or_distributes_over_and : forall P Q R : Prop,
    P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
  Proof. 
    intros P Q R.
    split.
    - intros [HP | [HQ HR]].
      + split;
        left;
        assumption.
      + split;
        right;
        assumption.
    - intros [[HP | HQ][HP' | HR]].
      + left;
        assumption.
      + left;
        assumption.
      + left;
        assumption.
      + right;
        split;
        assumption.
  Admitted.
  
  (** Úloha 25 ★  
      Dokážte, že ak `P x` platí pre všetky `x`, tak neexistuje `x`, pre ktorý `~P x`. *)
  Theorem dist_not_exists : forall (X:Type) (P : X -> Prop),
    (forall x, P x) -> ~ (exists x, ~ P x).
  Proof. 
     intros X P H1 [x H2]. 
     apply H2.
     apply H1.
  Admitted.
  
  (** Úloha 26 ★  
      Dokážte, že existencia disjunkcie sa rozdeľuje:  
      `(exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x)`. *)
  Theorem dist_exists_or : forall (X:Type) (P Q : X -> Prop),
    (exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x).
  Proof. 
    intros X P Q.
    split.
    - intros [ x [HP | HQ]].
      + left.
        exists x.
        assumption.
      + right.
        exists x.
        assumption.
    - intros [[x HX] | [x HX]].
      + exists x.
        left.
        assumption.
      + exists x.
        right.
        assumption.
  Admitted.
  
  (** Úloha 27 ★  
      Dokážte, že ak `n <=? m = true`, potom existuje `x` s `m = n + x`. *)
  Theorem leb_plus_exists : forall n m, n <=? m = true -> exists x, m = n+x.
  Proof. 
    intro n.
    induction n as [|n' IHn];
    intro m.
    - simpl.
      intro H.
      exists m.
      reflexivity.
    - destruct m as [|m'].
      + simpl.
        intro H.
        discriminate H.
      + simpl.
        intro H.
        apply IHn in H as [x Hx].
        exists x.
        simpl.
        rewrite Hx.
        reflexivity.
  Admitted.
  
  Theorem plus_n_O : forall n : nat,
    n = n + 0.
  Proof.
    induction n as [| n' IH].
    - simpl.
      reflexivity.  (*Rovnosť so sebou samým*)
    - simpl.
      rewrite <- IH.  (*Nahradenie ale v opacnom smere prava strana sa prepise za ľavú*)
      reflexivity.  (*Rovnosť so sebou samým*)
  Admitted.
  
  Theorem leb_refl : forall n:nat,
    (n <=? n) = true.
  Proof.
    induction n as [| n IH]. (*Indukcia na n*)
    - simpl.
      reflexivity.  (*Rovnosť so sebou samým*)
    - simpl.
      rewrite IH. (*Indukčný krok*)
      reflexivity.  (*Rovnosť so sebou samým*)
  Admitted.
  
  Lemma n_le_n_O : forall n, (n <=? n + 0) = true.
  Proof.
    intro n.
    rewrite <- plus_n_O.
    rewrite leb_refl.
    reflexivity.  (*Rovnosť so sebou samým*)
  Admitted.
  
  Lemma n_le_n_S_x : forall n x, (n <=? n + S x) = true.
  Proof.
    induction n as [| n' IH];
    intro x.
    - simpl.
      reflexivity.  (*Rovnosť so sebou samým*)
    - simpl.
      rewrite IH.
      reflexivity.  (*Rovnosť so sebou samým*)
  Admitted.
  
  (** Úloha 28 ★  
      Dokážte, že ak `m = n + x` pre nejaké `x`, potom `n <=? m = true`. *)
  Theorem plus_exists_leb : forall n m, (exists x, m = n+x) -> n <=? m = true.
  Proof. 
    intros n m [x H].
    rewrite H.
    induction n as [|n' IHn].
    - simpl.
      reflexivity.
    - simpl.
      destruct x as [|x'].
      + rewrite n_le_n_O.
        reflexivity.
      + rewrite n_le_n_S_x.
        reflexivity.
  Admitted.
  
  