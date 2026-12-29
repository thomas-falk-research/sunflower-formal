(** A second schedule improves the cost of degree-13 exceptions.
    Its bound holds independently of the uniform lower bound of twelve. *)
Require Import LowMarkBound Ten Remaining Further AllProfiles Short Twelve.
Require Expected.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Theorem low_score F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 28584<=score 1388 2788 2399 2388 (exceptional_hist F).
Proof.
 intros U L B S. pose proof (LowMarkBound.replacement_bound F U B) as H.
 assert (J:incl (exceptions F) (points F)).
 { intros x I. apply exceptional_points in I;tauto. }
 unfold LowMarkBound.losses11 in H. rewrite (distribution LowMarkBound.loss11 F _ B J) in H.
 assert (M:mass F=69) by (unfold mass;rewrite L;reflexivity).
 rewrite M,S in H. exact H.
Qed.

Definition passes_low (p:hist4*hist4) := 28584<=?score 1388 2788 2399 2388 (fst p).
Definition left_after_marks n := filter passes_low (residual n).
Theorem marked_profiles F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 ->
 12<=mass (exceptions F)<=18 /\ In (profile F) (left_after_marks (mass (exceptions F))).
Proof.
 intros U L B S. destruct (graph_profiles _ U L B S) as [T I].
 split;auto. apply filter_In;split;auto. apply Z.leb_le. exact (low_score F U L B S).
Qed.

Theorem next_slices :
 (length (residual 12),length (left_after_marks 12))=(281,184)%nat /\
 (length (residual 13),length (left_after_marks 13))=(304,295)%nat.
Proof. vm_compute;split;reflexivity. Qed.

Definition marked_frontier F := graph_frontier F /\ (in_band F ->
 In (profile F) (left_after_marks (mass (exceptions F)))).

Theorem marked_reduction : mean42_at69 <-> forall F, ~marked_frontier F.
Proof.
 rewrite graph_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[H _] _]. destruct H as [[[[H _] _] _] _].
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   exact (proj2 (marked_profiles _ U L B S)).
Qed.
Corollary conditional_marked68 : IotaAtMost 4 27 -> (forall F,~marked_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_graph68 I). apply graph_reduction,marked_reduction,H. Qed.
Definition compare_mean : Expected.unresolved marked_frontier := marked_reduction.
Definition compare_bound : Expected.conditional marked_frontier := conditional_marked68.
Fail Definition missing_iota :
 (forall F,~marked_frontier F) -> Expected.final_bound := conditional_marked68.
