(** Interface of checkpoint 79755dc9, now derived from the stronger result.
    The two pricing certificates are independently replayable at their commits. *)
Require Export Six.
From Sunflower Require Import IotaRate.
Local Open Scope Z_scope.
Theorem exterior_compatibility F : Regular 4 F -> in_band F ->
 96000*mass F-336000*mass (points F)<=143969*mass (exceptions F).
Proof.
 intros U B. pose proof (Six.exterior_compatibility _ U B). unfold mass in *;lia.
Qed.
Theorem at_least_five F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 5<=mass (exceptions F).
Proof. intros U L B S. pose proof (at_least_six _ U L B S). lia. Qed.
Theorem mean_with_four F : Regular 4 F -> length F=69%nat ->
 in_band F -> mass (exceptions F)<=4 -> total_meetings F<=42*mass F.
Proof. intros U L B S. apply mean_with_five;auto;lia. Qed.
Definition five_frontier F := frontier69 F /\
 (in_band F -> 5<=mass (exceptions F) /\
  (forall x, In x (exceptions F) -> (mx F x<=8)%nat) /\
  5760+108*mass (overlaps F)<=414*tally (Energy.deg F) (exceptions F)-3360*mass (exceptions F)).
Theorem five_reduction : mean42_at69 <-> forall F, ~five_frontier F.
Proof.
 rewrite reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [(U&L&_) (_&_&_&_&W)]. destruct (W B) as [S _].
   split;[apply at_least_five;auto|]. split.
   + intros x I. apply split_peak;auto. apply exceptional_points in I;tauto.
   + pose proof (compatibility _ U B). assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Corollary no_four F : Regular 4 F -> length F=69%nat ->
 in_band F -> mass (points F)=18 -> mass (exceptions F)=4 -> False.
Proof. intros U L B S E. pose proof (at_least_five _ U L B S). lia. Qed.
Corollary conditional_five68 : IotaAtMost 4 27 -> (forall F,~five_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply five_reduction,H]. Qed.
Check exterior_compatibility. Print Assumptions exterior_compatibility.
Check at_least_five. Print Assumptions at_least_five.
Check no_four. Print Assumptions no_four.
Check mean_with_four. Print Assumptions mean_with_four.
Check five_reduction. Print Assumptions five_reduction.
Check conditional_five68. Print Assumptions conditional_five68.
