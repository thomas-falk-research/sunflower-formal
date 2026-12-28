Require Export Extend.
Lemma no_failed_16 : sweep 0 0 && sweep 1 0 && sweep 0 1 && sweep 1 1 = true.
Proof. exact (eq_refl true <: sweep 0 0 && sweep 1 0 && sweep 0 1 && sweep 1 1 = true). Qed.
