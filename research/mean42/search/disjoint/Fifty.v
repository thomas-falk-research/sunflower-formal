Require Export Graph51.
Local Open Scope nat_scope.
Definition fan (a b c d:nat) p:=
 (a=?10)&&(9<=?b)&&(9<=?c)&&(2<=?v p)&&(2<=?Profiles.u p)&&(0<?Profiles.k p).
Definition square_test (a b c d:nat) p:=
 (a=?10)&&(b=?10)&&(9<=?c)&&(9<=?d)&&(0<?v p)&&(0<?i p)&&(2<=?Profiles.u p)&&(2<=?j p).
Definition final_test:=any_order (either fork (either fan square_test)).
Lemma table50 : high_scores final_test 50 Profiles.codes Profiles.tuples=true.
Proof. exact (eq_refl true <: high_scores final_test 50 Profiles.codes Profiles.tuples=true). Qed.
