Require Export ElevenDefs.
Lemma cert_rows : table_ok labels tuples=true.
Proof. exact (eq_refl true <: table_ok labels tuples=true). Qed.
