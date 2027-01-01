(** Unrestricted four-uniform families, three petals. *)
Require Export G79Count.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Theorem exclude79 F : Regular 4 F -> length F=79 -> False.
Proof.
 intros U L. destruct (groups79 _ (conj U L)) as (A&B&C&D&E&W).
 exact (no_wheel79 _ _ _ _ _ _ (conj U L) W).
Qed.
Theorem g4_78 : GAtMost 4 78.
Proof.
 intros F U D N. destruct (le_dec (length F) 78);auto.
 destruct (take_rows F 79 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude79 _ Y L).
Qed.
Theorem upper_bound_4_3_79 : UpperBound 4 3 79.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_78. Qed.
