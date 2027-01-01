(** The four-group cut with threshold eleven on every group. *)
Require Export SharedPairs.
From Sunflower Require Import Sunflower F23.
Import ListNotations. Local Open Scope Z_scope.

Theorem upper_bound_4_3_80 : UpperBound 4 3 80.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_79. Qed.

Definition room22 A B := 11<=mass A /\ 11<=mass B /\ 22<=mass A+mass B-lack A B.
Lemma clean11 A B : Regular 4 A -> Regular 4 B -> room22 A B ->
 exists X Y,part80 X A /\ part80 Y B /\ length X=11%nat /\ length Y=11%nat /\
 Disjoint (points X) (points Y).
Proof.
 intros U V (H&I&J). destruct (prune80 B 11 _ (simple _ U) ltac:(lia) ltac:(lia)) as (X&P&L&R).
 pose proof (clean_count B X) as T. rewrite (lack_flip B X) in T.
 assert (M:(11<=length (isolated B X))%nat) by (unfold mass,row in *;lia).
 destruct (take_rows _ _ (reg_filter _ _ _ V) M) as (W&K&N).
 exists X,(firstn 11 (isolated B X)). split;auto. split.
 - split;[apply simple,W|intros y Y;apply N,iso_spec in Y;tauto].
 - split;[unfold mass in L;lia|]. split;auto. intros z S Q.
   apply in_points in S as [x [A1 A2]];apply in_points in Q as [y [B1 B2]].
   apply N,iso_spec in B1 as [_ E]. apply (E x A1 z);auto.
Qed.
Theorem path11 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 room22 P B -> room22 A Q -> False.
Proof.
 intros H J K X Y.
 destruct (clean11 _ _ (left80 _ _ H) (left80 _ _ K) X) as (p&b&I&L&LP&LB&D).
 destruct (clean11 _ _ (left80 _ _ J) (left80 _ _ (rev80 _ _ K)) Y) as (a&q&M&N&LA&LQ&E).
 apply (no_path_ge11 _ _ _ _ (keep80 _ _ _ _ H I M) (keep80 _ _ _ _ J M L)
   (keep80 _ _ _ _ K L N));auto using Disjoint_sym;lia.
Qed.
Definition cut11 P A B Q :=
 11<=mass P -> 11<=mass A -> 11<=mass B -> 11<=mass Q ->
 mass P+mass B-21<=lack P B \/ mass A+mass Q-21<=lack A Q.
Theorem circuit_cut11 F a b c d e : Regular 4 F -> circuit F a b c d e ->
 cut11 (corners F c d) (corners F d e) (corners F e a) (corners F a b).
Proof.
 intros U P. pose proof (next_circuit _ _ _ _ _ _ P) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S.
 pose proof (path11 _ _ _ _ (corner_join _ _ _ _ _ _ U P)
    (corner_join _ _ _ _ _ _ U R) (corner_join _ _ _ _ _ _ U S)).
 unfold room22,cut11 in *;lia.
Qed.
