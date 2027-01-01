(** A 76-row example would have to evade the three cover tests. *)
Require Export PayPair49 Order76.
Import ListNotations. Local Open Scope nat_scope.

Definition domain49 F R a b := supp F R a ++ supp F R b.
Lemma domain_away49 F R a b : Disjoint R (domain49 F R a b).
Proof.
 assert (K:forall x,Disjoint R (supp F R x)).
 { intros x t T J. apply in_points in J as (U&V&W).
   exact (proj1 (restore F R x U ltac:(exists U;split;auto using SetEq_refl)) t T W). }
 intros t T J;apply in_app_iff in J as [J|J];[exact (K a t T J)|exact (K b t T J)].
Qed.

Theorem uncovered76 F : Regular 4 F -> length F=76 ->
 exists R a b, In R F /\ length (Meeting R F)=49 /\ In a R /\ In b R /\ a<>b /\
  9<=s F R a /\ s F R a<=s F R b /\ s F R b<=10 /\
  ~exhausted49 F R a b (domain49 F R a b).
Proof.
 intros U G. destruct (pair_obligation76 _ U G) as (R&a&b&c&d&I&M&H&X&Y&Z&L&O&K&N).
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 exists R,a,b. split;[exact I|]. split;[exact M|].
 split;[apply P;auto|]. split;[apply P;auto|]. split;[exact AB|].
 split;[exact X|]. split;[exact Y|]. split;[exact Z|].
 apply (obstruction49 _ _ _ _ _ _ _ U I H X L O ltac:(lia) ltac:(lia));
 [apply incl_appl,incl_refl|apply domain_away49].
Qed.
