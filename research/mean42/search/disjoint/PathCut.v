(** A four-group inequality for actual five-cycles, at any order. *)
Require Export SeventyNine.
From Sunflower Require Import IotaRate Counting.
Import ListNotations. Local Open Scope Z_scope.

Lemma left80 A B : joined80 A B -> Regular 4 A.
Proof.
 intros [U J]. eapply reg_sub;[exact U|apply (NoDup_app_remove_r A B),simple,U|apply incl_appl,incl_refl].
Qed.
Theorem path_obstruction P A B Q :
 joined80 P A -> joined80 A B -> joined80 B Q -> good80 P B -> good80 A Q -> False.
Proof.
 intros H J K X Y.
 assert (R:good80 Q A) by (unfold good80 in *;rewrite lack_flip;lia).
 destruct (cut80 _ _ (left80 _ _ H) (left80 _ _ K) X) as (p&b&I&L&LP&LB&D).
 destruct (cut80 _ _ (left80 _ _ (rev80 _ _ K)) (left80 _ _ J) R) as (q&a&N&M&LQ&LA&E).
 destruct (square_from_path _ _ _ _ (keep80 _ _ _ _ H I M) (keep80 _ _ _ _ J M L)
    (keep80 _ _ _ _ K L N) LP LA LB LQ D E) as (S&W&T&V).
 exact (no_square80 _ _ _ W T V).
Qed.

Lemma corner_join F a b c d e : Regular 4 F -> circuit F a b c d e ->
 joined80 (corners F c d) (corners F d e).
Proof.
 intros U P. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (I:incl (corners F c d++corners F d e) (miss d F)).
 { intros r R;rewrite in_app_iff,!corner_in,!adj_one in R;apply in_DisjointFrom;tauto. }
 split.
 - apply (reg_sub 4 (miss d F));[apply reg_filter,U| |exact I].
   apply NoDup_app_disjoint;[apply NoDup_filter,simple,U|apply NoDup_filter,simple,U|].
   intros v V W. apply corner_in in V,W. destruct V as (V&L&_);destruct W as (_&_&R).
   pose proof (adj_edge _ _ _ _ U V C E ce);lia.
 - intros v w V W. apply (apart_inter 3 F d U D);auto.
Qed.
Definition diagonal_cut P A B Q :=
 12<=mass P -> 12<=mass A -> 12<=mass B -> 12<=mass Q ->
 mass P+mass B-22<=lack P B \/ mass A+mass Q-22<=lack A Q.
Theorem circuit_cut F a b c d e : Regular 4 F -> circuit F a b c d e ->
 diagonal_cut (corners F c d) (corners F d e) (corners F e a) (corners F a b).
Proof.
 intros U P. pose proof (next_circuit _ _ _ _ _ _ P) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S.
 pose proof (path_obstruction _ _ _ _ (corner_join _ _ _ _ _ _ U P)
    (corner_join _ _ _ _ _ _ U R) (corner_join _ _ _ _ _ _ U S)).
 unfold good80,diagonal_cut in *;lia.
Qed.
