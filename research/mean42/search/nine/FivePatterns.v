(** Unconditional rooted classification. Neither a bound on the size of the
    support nor any assumption on the other degrees is needed. *)
Require Export Shape Batch0 Batch1 Batch2 Batch3.
Import ListNotations. Local Open Scope nat_scope.
Definition negatives:=batch0++batch1++batch2++batch3.
Lemma combine W X : forallb inspect_root W=true -> forallb inspect_root X=true ->
 forallb inspect_root (W++X)=true.
Proof. intros A B. rewrite forallb_app,A,B;auto. Qed.
Local Opaque inspect_root.
Lemma checked_negatives : forallb inspect_root negatives=true.
Proof.
 exact (combine batch0 _ passed0 (combine batch1 _ passed1 (combine batch2 batch3 passed2 passed3))).
Qed.
Lemma covered3 : coverage negatives=true.
Proof. exact (eq_refl true <: coverage negatives=true). Qed.
Theorem roots16 F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 splitb F x=false -> Energy.deg F x=16%Z ->
 five (pigment F R a) (pigment F R b) (pigment F R c)
      (pair F R x a) (pair F R x b) (pair F R x c)=true.
Proof.
 intros G I H E B. unfold Energy.deg,mass in B.
 exact (classify_with negatives checked_negatives F R x G I ltac:(lia) E a b c covered3 H).
Qed.
Print Assumptions roots16.
