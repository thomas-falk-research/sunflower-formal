(** A stronger demand for the 10+10 branch leaves at least 34 rows
    avoiding the pair even at order 69. *)
Require Export PairGoal47.
Import ListNotations. Local Open Scope nat_scope.

Definition big69 a b c d p :=
 (9<=?a)&&(a<=?b)&&(b<=?10)&&(need47 a b<=?c+d+Profiles.v p)&&
 (32<=?a+b+(c+d+Profiles.v p)).
Definition route69 := any_order (either big69 (either
 (fun a b c d p=>demands47 a b c d (Profiles.i p))
 (fun a b c d p=>if (a<=?b)&&(b<=?c)&&(c<=?d) then small_six47 ([a;b;c;d],p) else false))).
Lemma route_checked69 : high_scores route69 46 Profiles.codes Profiles.tuples=true.
Proof. vm_compute;reflexivity. Qed.
