(** Every partial identification reaches a checked plan, modulo
    permutations preserving the two displayed triple systems. *)
From Coq Require Import List Arith NArith Bool Lia Permutation.
Require Export PairOrbit73.
Import ListNotations. Local Open Scope nat_scope.

Lemma width_bound73 i : width73 i<=7.
Proof. unfold width73;destruct (_ || _);lia. Qed.
Lemma in_base73 x i : In x (base73 i) <-> x<width73 i.
Proof. unfold base73;rewrite in_seq;lia. Qed.
Definition matching73 i (t:line73) :=
 length t=6 /\ (forall x,In x t -> x=7 \/ x<width73 i) /\ NoDup (filter (fun x=>x<?7) t).

Lemma match_in73 i t : matching73 i t -> In t (partial73 6 (base73 i)).
Proof.
 intros (L&Q&N). pose proof (width_bound73 i) as Z. replace 6 with (length t) at 1 by lia.
 assert (M:forall x,In x t -> x<7 -> In x (base73 i)).
 { intros x X B. specialize (Q x X);unfold base73;apply in_seq;lia. }
 clear L. generalize dependent (base73 i). induction t as [|x t IH];intros W M.
 - simpl;auto.
 - cbn [length partial73]. apply in_flat_map;exists x;split.
   + destruct (Nat.eq_dec x 7);[left;auto|right;apply M;[left;auto|specialize (Q x (in_eq _ _));lia]].
   + apply in_map. apply IH.
     * intros y Y. exact (Q y (in_cons _ _ _ Y)).
     * cbn [filter] in N. destruct (x<?7);[inversion N|];auto.
     * intros y Y E. apply in_in_remove;[|apply M;auto;right;auto].
       intro J;subst. cbn [filter] in N.
       rewrite (proj2 (Nat.ltb_lt _ _) E) in N. inversion N as [|? ? D B];subst.
       apply D,filter_In;split;auto. apply Nat.ltb_lt;auto.
Qed.

Lemma branch_spec73 x y V : In y (branch73 x V) <->
 exists z,In z V /\ hd 8 z=x /\ tl z=y.
Proof.
 unfold branch73;rewrite in_map_iff. split.
 - intros (z&E&J). apply filter_In in J as (J&H). apply Nat.eqb_eq in H;eauto.
 - intros (z&J&H&E). exists z;split;auto. apply filter_In;split;auto;apply Nat.eqb_eq;auto.
Qed.
Lemma cover_sound73 n W V : covered73 n W V=true ->
 (forall v,In v V -> length v=n) ->
 forall t,In t W -> length t=n -> (forall x,In x t -> x<=7) -> In t V.
Proof.
 revert W V. induction n as [|n IH];intros [|w W] V C H t I L K;try contradiction.
 - destruct t;[|discriminate]. destruct V as [|v V];[discriminate|].
   specialize (H v (in_eq _ _));destruct v;[left;auto|discriminate].
 - destruct t as [|x t];[discriminate|].
   assert (E:In x (7::seven73)).
   { specialize (K x (in_eq _ _)).
     destruct (Nat.eq_dec x 7) as [->|Y];[left;auto|right;change (In x (seq 0 7));apply in_seq;lia]. }
   change (forallb (fun x=>covered73 n (branch73 x (w::W)) (branch73 x V)) (7::seven73)=true) in C.
   rewrite forallb_forall in C;specialize (C _ E).
   assert (M:forall v,In v (branch73 x V) -> length v=n).
   { intros v J;apply branch_spec73 in J as (u&J&_&<-);specialize (H u J);destruct u;cbn in *;lia. }
   assert (B:In t (branch73 x (w::W))) by (apply branch_spec73;exists (x::t);auto).
   pose proof (IH _ _ C M t B ltac:(cbn in L;lia) ltac:(intros;apply K;right;auto)) as A.
   apply branch_spec73 in A as (z&J&D&T);specialize (H z J);destruct z;[discriminate|].
   cbn in D,T;subst;auto.
Qed.
