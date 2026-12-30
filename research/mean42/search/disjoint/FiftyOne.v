Require Export Ranking.
Lemma table51 : high_scores (any_order fork) 51 Profiles.codes Profiles.tuples=true.
Proof. exact (eq_refl true <: high_scores (any_order fork) 51 Profiles.codes Profiles.tuples=true). Qed.
