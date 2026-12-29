(** The strongest of the twenty earlier candidates misses the new
    necessary inequality by three integer units. *)
Require Import Ten Remaining Range ElevenBound Slack.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition marked_score := Remaining.score 3084 4284 4341 4572.
Theorem marked_limit F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 43992<=marked_score (exceptional_hist F).
Proof.
 intros U L B S. assert (J:incl (exceptions F) (points F)).
 { intros x I. apply exceptional_points in I;tauto. }
 pose proof (marked_bound _ U B) as P.
 unfold losses11 in P. rewrite (Remaining.distribution loss11 F _ B J) in P.
 assert (D:mass F=69) by (unfold mass;rewrite L;auto).
 rewrite S,D in P. exact P.
Qed.

Theorem tight_impossible F : ~tight_case F.
Proof.
 intros (U&L&B&S&E). pose proof (marked_limit _ U L B S) as T.
 rewrite E in T. vm_compute in T. congruence.
Qed.

Lemma ceiling10 : forallb (fun p=>marked_score (fst p)<=?43989) remaining10=true.
Proof. exact (eq_refl true <: forallb (fun p=>marked_score (fst p)<=?43989) remaining10=true). Qed.

Theorem no_ten F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=10 -> False.
Proof.
 intros U L B S E. pose proof ceiling10 as C.
 rewrite forallb_forall in C. specialize (C _ (ten_profiles _ U L B S E)).
 apply Z.leb_le in C. change (marked_score (exceptional_hist F)<=43989) in C.
 pose proof (marked_limit _ U L B S). lia.
Qed.

Theorem at_least_eleven F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 11<=mass (exceptions F).
Proof.
 intros U L B S. pose proof (at_least_ten _ U L B S).
 pose proof (no_ten _ U L B S). lia.
Qed.

Corollary mean_with_ten F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=10 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_eleven _ U L B S);lia.
Qed.

Definition eleven_frontier F := range_frontier F /\ (in_band F ->
 11<=mass (exceptions F) /\ 43992<=marked_score (exceptional_hist F)).
Theorem eleven_reduction : mean42_at69 <-> forall F, ~eleven_frontier F.
Proof.
 rewrite range_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[H _] _].
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   split;auto using at_least_eleven,marked_limit.
Qed.
Corollary conditional_eleven68 : IotaAtMost 4 27 -> (forall F,~eleven_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_ten68 I). apply ten_reduction,eleven_reduction,H. Qed.
Print Assumptions tight_impossible.
Print Assumptions no_ten.
Print Assumptions at_least_eleven.
Print Assumptions mean_with_ten.
Print Assumptions eleven_reduction.
Print Assumptions conditional_eleven68.
