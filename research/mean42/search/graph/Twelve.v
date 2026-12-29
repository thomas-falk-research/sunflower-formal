(** All exceptional degrees are allowed. No meeting threshold is used
    until the corollary for unrestricted support. *)
Require Import StampBound Ten Remaining Further AllProfiles Short.
Require Expected.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Theorem graph_budget F : Regular 4 F -> in_band F ->
 728*mass F-2550*mass (points F)<=391*mass (exceptions F).
Proof.
 intros U B. pose proof (replacement_bound F U B) as H.
 assert (C:tally (losses11 F) (exceptions F)<=mass (exceptions F)*2346).
 { apply sum_below. intros x _. unfold losses11,loss11.
   repeat destruct (_ <=? _)%nat;repeat destruct (_ =? _)%nat;lia. }
 lia.
Qed.

Theorem graph_score F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 25992<=score 2341 2340 2346 2340 (exceptional_hist F).
Proof.
 intros U L B S. pose proof (replacement_bound F U B) as H.
 assert (J:incl (exceptions F) (points F)).
 { intros x I. apply exceptional_points in I;tauto. }
 unfold losses11 in H. rewrite (distribution loss11 F _ B J) in H.
 assert (M:mass F=69) by (unfold mass;rewrite L;reflexivity).
 rewrite M,S in H. exact H.
Qed.

Theorem twelve_exceptions F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 12<=mass (exceptions F).
Proof.
 intros U L B S. pose proof (graph_budget _ U B) as T.
 assert (M:mass F=69) by (unfold mass;rewrite L;reflexivity). lia.
Qed.

Corollary mean_with_eleven F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=11 -> total_meetings F<=42*mass F.
Proof.
 intros U L B E. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (twelve_exceptions _ U L B S);lia.
Qed.

Definition passes_graph (p:hist4*hist4) := 25992<=?score 2341 2340 2346 2340 (fst p).
Definition residual n := filter passes_graph (survivors n).

Theorem graph_profiles F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 ->
 12<=mass (exceptions F)<=18 /\ In (profile F) (residual (mass (exceptions F))).
Proof.
 intros U L B S. destruct (all_profiles _ U L B S) as [[_ H] J].
 split;[split;auto;apply twelve_exceptions;auto|]. apply filter_In;split;auto.
 apply Z.leb_le. exact (graph_score F U L B S).
Qed.

Theorem eleven_slice : length (survivors 11)=121%nat /\ residual 11=[].
Proof. vm_compute. split;reflexivity. Qed.

Definition graph_frontier F := short_frontier F /\ (in_band F ->
 12<=mass (exceptions F)<=18 /\ In (profile F) (residual (mass (exceptions F)))).

Theorem graph_reduction : mean42_at69 <-> forall F, ~graph_frontier F.
Proof.
 rewrite short_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [H _]. destruct H as [[[[H _] _] _] _].
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   exact (graph_profiles _ U L B S).
Qed.
Corollary conditional_graph68 : IotaAtMost 4 27 -> (forall F,~graph_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_short68 I). apply short_reduction,graph_reduction,H. Qed.
Definition compare_mean : Expected.unresolved graph_frontier := graph_reduction.
Definition compare_bound : Expected.conditional graph_frontier := conditional_graph68.
Fail Definition missing_iota :
 (forall F,~graph_frontier F) -> Expected.final_bound := conditional_graph68.
