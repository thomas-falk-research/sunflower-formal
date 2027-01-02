(** Order 74 is impossible without a restriction on the ground set. *)
Require Export PairGoal47 TwoGroups73.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Theorem exclude74 F : Regular 4 F -> length F=74 -> False.
Proof.
 intros U N. destruct (exact47_at74 _ U N) as (R&I&M).
 destruct (two_demands47 _ _ U I ltac:(lia) M) as (a&b&c&d&H&_&X&Y&Z&T).
 assert (K:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H).
   exact (Permutation_app_comm [a;b] [c;d]). }
 exact (two_groups73 _ _ _ _ _ _ U N I M K X Y Z T).
Qed.

Theorem g4_73 : GAtMost 4 73.
Proof.
 intros F U D N. destruct (le_dec (length F) 73);auto.
 destruct (take_rows F 74 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude74 _ Y L).
Qed.

Theorem upper_bound_4_3_74 : UpperBound 4 3 74.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_73. Qed.
