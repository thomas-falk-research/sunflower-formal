(** Necessary sizes at a root meeting at least 49 rows. *)
Require Export Scoring.
Import ListNotations. Local Open Scope nat_scope.

Definition pair_need49 a b := if a+b =? 20 then 14 else if a+b =? 19 then 15 else 18.
Definition two_big49 (a b c d:nat) p :=
 (9<=?a)&&(a<=?b)&&(b<=?10)&&(6<=?c)&&(pair_need49 a b <=? c+d+Profiles.v p).
Lemma sizes_table49 :
 high_scores (any_order two_big49) 48 Profiles.codes Profiles.tuples=true.
Proof. vm_compute;reflexivity. Qed.
