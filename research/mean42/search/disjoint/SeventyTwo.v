(** Order 73 is impossible without any ground-set restriction.
    The surplus-and-lock argument was proposed in the review of
    b9f34b80. The proof here uses maximality for the frame partition. *)
Require Export Exact46 FrameLocks FrameCost.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope Z_scope.

Theorem exclude_graph73 F : basic_floorH F 27 -> mass F=73 -> False.
Proof.
 intros U N. assert (R:noWagnerH F 27).
 { split;[exact U|]. split;[lia|]. split;[lia|].
   intros a b c d x y z t. apply (no_fullH F 27);auto.
   split;auto;lia. }
 destruct (groupsH _ _ R) as (A&B&C&D&E&W).
 exact (no_groupsH _ _ _ _ _ _ U N W).
Qed.

Local Open Scope nat_scope.
Theorem exclude73 F : Regular 4 F -> length F=73 -> False.
Proof.
 intros U N. apply (exclude_graph73 F);[|unfold mass;lia].
 split;[exact U|]. split;[unfold mass;lia|]. intros v V.
 pose proof (cap46_at73 _ U N v V).
 pose proof (meeting_disjoint_partition v F);unfold mass,miss;lia.
Qed.

Theorem g4_72 : GAtMost 4 72.
Proof.
 intros F U D N. destruct (le_dec (length F) 72);auto.
 destruct (take_rows F 73 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude73 _ Y L).
Qed.

Theorem upper_bound_4_3_73 : UpperBound 4 3 73.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_72. Qed.
