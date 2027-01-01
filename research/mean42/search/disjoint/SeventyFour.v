(** The unrestricted order-75 exclusion. *)
Require Export Prices75.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Theorem exclude75 F : Regular 4 F -> length F=75 -> False.
Proof.
 intros U L.
 assert (H:at75 F) by (split;[exact U|split;[exact L|apply cap47_at75;auto;lia]]).
 destruct (groups75 _ H) as (A&B&C&D&E&P).
 exact (no_groups75 _ _ _ _ _ _ H P).
Qed.

Theorem g4_74 : GAtMost 4 74.
Proof.
 intros F U D N. destruct (le_dec (length F) 74);auto.
 destruct (take_rows F 75 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude75 _ Y L).
Qed.

Theorem upper_bound_4_3_75 : UpperBound 4 3 75.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_74. Qed.
