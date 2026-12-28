Require Export SignalDefs.
Lemma cert_blocks : forallb audit_quotes catalogue=true.
Proof. exact (eq_refl true <: forallb audit_quotes catalogue=true). Qed.
Lemma cert_rows : all_rows labels tuples=true.
Proof. exact (eq_refl true <: all_rows labels tuples=true). Qed.
