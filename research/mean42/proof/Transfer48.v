(** The interface in Bridge.v is discharged here for arbitrary finite families. *)
Require Export Encoding.
From Sunflower Require Import IotaRate.
Import ListNotations.
Local Open Scope nat_scope.

Theorem transfer_proved : Bridge.Transfer.
Proof.
 intros F U D N. assert (K:Regular 4 F) by (split;auto).
 exists (weights F). split;[apply weights_valid|intros R I;apply encode_root];auto.
Qed.
Theorem covers_four : CoversFour.
Proof. exact (bridge transfer_proved). Qed.

Theorem average48 F :
 Uniform 4 F -> Distinct F -> ~ ContainsKSunflower 3 F ->
 (tally (fun R=>mass (Meeting R F)) F <= 48 * mass F)%Z.
Proof. intros U D N. exact (weighted_mean _ (transfer_proved _ U D N)). Qed.

Theorem root48 F :
 Uniform 4 F -> Distinct F -> ~ ContainsKSunflower 3 F ->
 F<>[] -> exists R, In R F /\ length (Meeting R F)<=48.
Proof. intros U D N. exact (small_root _ (covers_four _ U D N)). Qed.

(** These corollaries retain their explicitly stated hypotheses. *)
Corollary with_descent : LinkDescent 4 21 54 -> GAtMost 4 68.
Proof. exact (via_descent transfer_proved). Qed.
Corollary with_iota : IotaAtMost 4 27 -> GAtMost 4 75.
Proof. exact (conditional_75 covers_four). Qed.
Check transfer_proved. Print Assumptions transfer_proved.
Check average48. Print Assumptions average48.
Check root48. Print Assumptions root48.
Check with_descent. Print Assumptions with_descent.
Check with_iota. Print Assumptions with_iota.
