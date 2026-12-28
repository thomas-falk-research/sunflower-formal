(** Closed computations, replayed by the recursive checker. *)
Require Export PeakDefs.
Lemma cert_blocks (mode:tariff) : forallb (audit_quotes mode) catalogue=true.
Proof. destruct mode;vm_compute;reflexivity. Qed.
Lemma cert_rows (mode:tariff) : table_ok mode labels tuples=true.
Proof. destruct mode;vm_compute;reflexivity. Qed.
