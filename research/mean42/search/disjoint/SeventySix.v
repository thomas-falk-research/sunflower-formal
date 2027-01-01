(** Three petals, rank four. *)
Require Export Prices77.
From Sunflower Require Import Sunflower IotaRate F23.

Theorem exclude77 F : Regular 4 F -> length F=77%nat -> False.
Proof.
 intros V L. assert (U:at77 F) by (split;auto).
 destruct (groups77 _ U) as (A&B&C&D&E&W).
 exact (no_groups77 _ _ _ _ _ _ U W).
Qed.

Theorem g4_76 : GAtMost 4 76.
Proof.
 intros F U D N. destruct (le_dec (length F) 76);auto.
 destruct (take_rows F 77 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude77 _ Y L).
Qed.
Theorem upper_bound_4_3_77 : UpperBound 4 3 77.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_76. Qed.
