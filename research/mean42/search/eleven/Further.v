(** Additional consequences of the marked-link argument. *)
Require Import Eleven Filtered11 Ten Remaining Range.
Require BandDBound BandEBound BandFBound BandGBound.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Theorem further_limits F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> extra_limits (exceptional_hist F).
Proof.
 intros U L B S. assert (J:incl (exceptions F) (points F)).
 { intros x I. apply exceptional_points in I;tauto. }
 assert (D:mass F=69) by (unfold mass;rewrite L;auto).
 pose proof (BandDBound.marked_bound _ U B) as P.
 pose proof (BandEBound.marked_bound _ U B) as Q.
 pose proof (BandFBound.marked_bound _ U B) as R.
 pose proof (BandGBound.marked_bound _ U B) as T.
 unfold BandDBound.losses11 in P. rewrite (distribution BandDBound.loss11 F _ B J) in P.
 unfold BandEBound.losses11 in Q. rewrite (distribution BandEBound.loss11 F _ B J) in Q.
 unfold BandFBound.losses11 in R. rewrite (distribution BandFBound.loss11 F _ B J) in R.
 unfold BandGBound.losses11 in T. rewrite (distribution BandGBound.loss11 F _ B J) in T.
 rewrite S,D in P,Q,R,T. split;[exact P|split;[exact Q|split;[exact R|exact T]]].
Qed.

Theorem eleven_profiles F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=11 -> In (profile F) remaining11.
Proof.
 intros U L B S E. apply filter_In. split.
 - apply prior11;auto using profile_limits.
 - apply check11. exact (further_limits _ U L B S).
Qed.
Corollary eleven_mixed F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=11 ->
 number_at F (exceptions F) 13<=1 /\ number_at F (exceptions F) 14<=5 /\
 1<=number_at F (exceptions F) 15<=9 /\ 1<=number_at F (exceptions F) 16<=7.
Proof.
 intros U L B S E. pose proof requirements11 as X.
 rewrite forallb_forall in X. specialize (X _ (eleven_profiles _ U L B S E)).
 unfold need11,profile,exceptional_hist,hist in X. cbn [fst] in X.
 rewrite !andb_true_iff,!Z.leb_le in X. tauto.
Qed.

Definition further_frontier F := eleven_frontier F /\ (in_band F ->
 extra_limits (exceptional_hist F) /\ (mass (exceptions F)=11 -> In (profile F) remaining11)).
Theorem further_reduction : mean42_at69 <-> forall F, ~further_frontier F.
Proof.
 rewrite eleven_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[[H _] _] _].
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   split;auto using further_limits,eleven_profiles.
Qed.
Corollary conditional_further68 : IotaAtMost 4 27 -> (forall F,~further_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_eleven68 I). apply eleven_reduction,further_reduction,H. Qed.
Print Assumptions further_limits.
Print Assumptions eleven_profiles.
Print Assumptions eleven_mixed.
Print Assumptions further_reduction.
Print Assumptions conditional_further68.
