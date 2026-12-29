Require Export ElevenDefs.
Lemma cert_blocks : forallb audit_quotes catalogue=true.
Proof. exact (eq_refl true <: forallb audit_quotes catalogue=true). Qed.
