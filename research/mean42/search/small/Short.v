(** Keep the degree of the split points in the global inequalities. *)
Require Import Ten Remaining Further AllProfiles.
Require ShortHBound ShortIBound ShortJBound Expected.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Theorem short_limits F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 ->
 let h:=exceptional_hist F in let x:=number_at F (split_points F) 13 in
 20160+408*x<=score 3372 2352 2100 1680 h /\
 20160+252*x<=score 1344 2352 2100 1680 h /\
 20160+840*x<=score 2280 3360 2100 1680 h.
Proof.
 intros U L B S. assert (J:incl (exceptions F) (points F)).
 { intros x I. apply exceptional_points in I;tauto. }
 assert (D:mass F=69) by (unfold mass;rewrite L;auto).
 pose proof (ShortHBound.short_bound _ U B) as P.
 pose proof (ShortIBound.short_bound _ U B) as Q.
 pose proof (ShortJBound.short_bound _ U B) as R.
 unfold ShortHBound.losses11 in P. rewrite (distribution ShortHBound.loss11 F _ B J) in P.
 unfold ShortIBound.losses11 in Q. rewrite (distribution ShortIBound.loss11 F _ B J) in Q.
 unfold ShortJBound.losses11 in R. rewrite (distribution ShortJBound.loss11 F _ B J) in R.
 rewrite S,D in P,Q,R. split;[exact P|split;[exact Q|exact R]].
Qed.

Theorem all_profiles F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 ->
 11<=mass (exceptions F)<=18 /\ In (profile F) (survivors (mass (exceptions F))).
Proof.
 intros U L B S. destruct (earlier_coverage _ U L B S) as [E I].
 split;auto. apply filter_In. split;auto.
 pose proof (short_limits _ U L B S) as [P [Q R]].
 unfold passes_short,profile. cbn [fst snd]. unfold hist.
 rewrite !andb_true_iff,!Z.leb_le. auto.
Qed.

Theorem degree13_limits F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 ->
 let x:=number_at F (split_points F) 13 in
 let a:=number_at F (exceptions F) 13 in
 10+x<=mass (exceptions F) /\ 9+a+x<=mass (exceptions F).
Proof.
 intros U L B S. destruct (all_profiles _ U L B S) as [E I].
 pose proof (low_points _ _ E I) as T.
 unfold low_point_test,profile,exceptional_hist,hist in T.
 rewrite andb_true_iff,!Z.leb_le in T. exact T.
Qed.

Corollary mean_short F : Regular 4 F -> length F=69%nat -> in_band F ->
 let n:=mass (exceptions F) in let x:=number_at F (split_points F) 13 in
 let a:=number_at F (exceptions F) 13 in
 n<=10 \/ n<10+x \/ n<9+a+x -> total_meetings F<=42*mass F.
Proof.
 intros U L B. cbv zeta. intro H.
 destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 destruct (all_profiles _ U L B S) as [E I].
 destruct (degree13_limits _ U L B S) as [P Q];lia.
Qed.

Definition short_frontier F := further_frontier F /\ (in_band F ->
 11<=mass (exceptions F)<=18 /\ In (profile F) (survivors (mass (exceptions F)))).
Theorem short_reduction : mean42_at69 <-> forall F, ~short_frontier F.
Proof.
 rewrite further_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[[[H _] _] _] _].
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   exact (all_profiles _ U L B S).
Qed.
Corollary conditional_short68 : IotaAtMost 4 27 -> (forall F,~short_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_further68 I). apply further_reduction,short_reduction,H. Qed.

Definition compare_mean : Expected.unresolved short_frontier := short_reduction.
Definition compare_bound : Expected.conditional short_frontier := conditional_short68.
Fail Definition dropped_hypothesis :
 (forall F,~short_frontier F) -> Expected.final_bound := conditional_short68.
Print Assumptions short_limits.
Print Assumptions all_profiles.
Print Assumptions degree13_limits.
Print Assumptions mean_short.
Print Assumptions short_reduction.
Print Assumptions conditional_short68.
