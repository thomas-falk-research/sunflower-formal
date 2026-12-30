(** Bounding one row, before any averaging. *)
Require Export SplitThirty.
From Sunflower Require Import LinkCombine.
Import ListNotations. Local Open Scope nat_scope.

Definition upper_row z m p:=1+Profiles.pairs p+Profiles.tr z+28+3*m.
Definition ceiling_test T P z m :=
 let valid:=allowed_counts T z m in
 forallb (fun p=>if valid p then upper_row z m p<=?54 else true) P.
Definition all_rows T P:=forallb (fun z=>forallb (ceiling_test T P z) (seq 0 5)) Profiles.labels.
Lemma ceiling_table : all_rows Profiles.codes Profiles.tuples=true.
Proof. exact (eq_refl true <: all_rows Profiles.codes Profiles.tuples=true). Qed.
Lemma lookup_ceiling T P : all_rows T P = true ->
 forall z m p, In z Profiles.labels -> m <= 4 -> In p P -> allowed_counts T z m p = true ->
 upper_row z m p <= 54.
Proof.
 unfold all_rows. rewrite forallb_forall. intros H z m p Hz Hm Hp Ha.
 specialize (H _ Hz). rewrite forallb_forall in H.
 specialize (H m ltac:(apply in_seq;lia)). unfold ceiling_test in H. cbv zeta in H.
 rewrite forallb_forall in H. specialize (H _ Hp). rewrite Ha in H. apply Nat.leb_le; exact H.
Qed.
Lemma row_rule z m p : compatible z m p -> upper_row z m p<=54.
Proof.
 intros (J&M&P&A). exact (lookup_ceiling _ _ ceiling_table z m p J M P A).
Qed.
Lemma single_mark F R x : Regular 4 F -> In R F -> In x R ->
 s F R x<= if marked F R x then 10 else 7.
Proof.
 intros U I X. pose proof (singleton_bound _ _ _ U I X).
 unfold marked. destruct (orb _ _) eqn:M;auto. apply orb_false_iff in M as [_ M].
 apply Nat.leb_gt in M. lia.
Qed.
Theorem per_row54 F R : Regular 4 F -> In R F -> length (Meeting R F)<=54.
Proof.
 intros U I. destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 pose proof (row_rule _ _ _ (get_compatible _ _ _ _ _ _ _ _ U I H O L N K)) as B.
 destruct (recover _ _ _ _ _ _ _ U I H N) as (_&_&_&_&G).
 unfold upper_row in B. destruct O as (M1&M2&M3&M4).
 frame_split H.
 pose proof (single_mark F R a U I ltac:(apply inside;auto)) as W.
 pose proof (single_mark F R b U I ltac:(apply inside;auto)) as X.
 pose proof (single_mark F R c U I ltac:(apply inside;auto)) as Y.
 pose proof (single_mark F R d U I ltac:(apply inside;auto)) as Z.
 rewrite <-M1 in W;rewrite <-M2 in X;rewrite <-M3 in Y;rewrite <-M4 in Z.
 destruct m as [|[|[|[|[|m]]]]];cbn [Nat.ltb Nat.leb] in W,X,Y,Z;lia.
Qed.
Theorem meeting54 : MeetingBound 4 54.
Proof. intros F R U D S I. apply per_row54;[split;auto|auto]. Qed.
