(** Three complementary inequalities for the exceptional degree counts. *)
Require Import Ten Remaining.
Require MixABound MixBBound MixCBound.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Theorem profile_limits F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> margins (exceptional_hist F).
Proof.
 intros U L B S. assert (J:incl (exceptions F) (points F)).
 { intros x I. apply exceptional_points in I;tauto. }
 pose proof (MixABound.star_bound _ U B) as P.
 pose proof (MixBBound.star_bound _ U B) as Q.
 pose proof (MixCBound.star_bound _ U B) as T.
 unfold MixABound.losses10 in P. rewrite (distribution MixABound.loss10 F _ B J) in P.
 unfold MixBBound.losses10 in Q. rewrite (distribution MixBBound.loss10 F _ B J) in Q.
 unfold MixCBound.losses10 in T. rewrite (distribution MixCBound.loss10 F _ B J) in T.
 assert (D:mass F=69) by (unfold mass;rewrite L;auto).
 rewrite S,D in P,Q,T. split;[exact P|split;[exact Q|exact T]].
Qed.

Theorem ten_profiles F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=10 -> In (profile F) remaining10.
Proof. intros U L B S E. apply membership;auto using profile_limits. Qed.

Corollary ten_mixed F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=10 ->
 number_at F (exceptions F) 13=0 /\
 0<number_at F (exceptions F) 15 /\ 0<number_at F (exceptions F) 16.
Proof.
 intros U L B S E. pose proof mix_test as X.
 rewrite forallb_forall in X. specialize (X _ (ten_profiles _ U L B S E)).
 unfold must_mix,profile,exceptional_hist,hist in X.
 rewrite !andb_true_iff,!Z.ltb_lt,Z.eqb_eq in X. tauto.
Qed.

Corollary mean_outside F : Regular 4 F -> length F=69%nat -> in_band F ->
 (~margins (exceptional_hist F) \/ (mass (exceptions F)=10 /\ ~In (profile F) remaining10)) ->
 total_meetings F<=42*mass F.
Proof.
 intros U L B H. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 destruct H as [N|[E N]];exfalso;apply N;auto using profile_limits,ten_profiles.
Qed.

Definition range_frontier F := ten_frontier F /\ (in_band F ->
 margins (exceptional_hist F) /\
 (mass (exceptions F)=10 -> In (profile F) remaining10)).
Theorem range_reduction : mean42_at69 <-> forall F, ~range_frontier F.
Proof.
 rewrite ten_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [H _].
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   split;auto using profile_limits,ten_profiles.
Qed.
Corollary conditional_range68 : IotaAtMost 4 27 -> (forall F,~range_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_ten68 I). apply ten_reduction,range_reduction,H. Qed.
Print Assumptions ten_profiles.
Print Assumptions range_reduction.
Print Assumptions conditional_range68.
