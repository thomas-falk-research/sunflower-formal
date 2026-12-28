(** The five explicit, individually imposed price tests from frontier.py.
    This result is about inequalities. It has no realizability hypothesis. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Theorem saturated_barrier S p A B C D :
  0<S -> S<=3*A+2*B+C+2*D ->
  C<=3*p -> B<=3*p -> 2*D<=2*p -> 2*A<=2*p ->
  S<=14*p /\ 8*S<128*p.
Proof. lia. Qed.
Check saturated_barrier.
Print Assumptions saturated_barrier.
