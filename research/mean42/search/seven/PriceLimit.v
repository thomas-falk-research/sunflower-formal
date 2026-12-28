(** Arithmetic diagnostic for the five specified pricing constraints.
    This statement neither asserts nor assumes realization by a family. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Theorem uniform_debit_limit S p U V W X :
  0 < S ->
  2*S <= 4*U + 2*V + W + 2*X ->
  2*U <= 2*p ->
  U+W <= 2*p ->
  V <= 3*p ->
  X <= 3*p ->
  2*S <= 17*p /\ 10*S < 112*p.
Proof. lia. Qed.

Check uniform_debit_limit.
Print Assumptions uniform_debit_limit.
