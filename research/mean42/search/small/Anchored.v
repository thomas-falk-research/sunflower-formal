(** Completion graphs with an ordered distinguished edge. The chart
    sends that edge to (0,1). All witnesses are checked permutations. *)
Require Export PairTypes.
Import ListNotations. Local Open Scope nat_scope.
Definition listed K := if in_dec (list_eq_dec N.eq_dec) K pair_types then true else false.
Definition fits G a b p :=
 is_permb p && (pinv p a =? 0) && (pinv p b =? 1) &&
 listed (key (rmapF (pinv p) G)).
Definition place G n a b :=
 existsb (fun t=>fits G a b (a::b::t)) (perms (strip a (strip b (seq 0 n)))).
Definition anchors D u :=
 if forallb (memb u) D then
   let G:=map (strip u) D in
   forallb (fun R=>forallb (fun a=>forallb (fun b=>(a=?b)||place G (nl D) a b) R) R) G
 else true.
Definition audit_pair K := let D:=fam K in forallb (anchors D) (points D).
Lemma pair_cover : forallb audit_pair catalogue=true.
Proof. exact (eq_refl true <: forallb audit_pair catalogue=true). Qed.

(** A replacement vertex is the other neighbour of an endpoint.
    Record 0 for absence or else its degree, and test whether the
    endpoints have a common neighbour. *)
Definition others G a b := strip b (points (Lx a G)).
Definition extra_degree G a b :=
 match others G a b with []=>0 | z::_=>length (starF z G) end.
Definition description K :=
 let G:=fam K in
 (length G,extra_degree G 0 1,extra_degree G 1 0,
  existsb (fun z=>memb z (others G 1 0)) (others G 0 1)).
Definition compare_type K T :=
 let '(q,x,y,b):=description K in let '(q',x',y',b'):=description T in
 if (q=?q')&&(x=?x')&&(y=?y')&&Bool.eqb b b'
 then if list_eq_dec N.eq_dec K T then true else false else true.
Lemma descriptions_unique : forallb (fun K=>forallb (compare_type K) pair_types) pair_types=true.
Proof. vm_compute. reflexivity. Qed.
Theorem unique_type K T : In K pair_types -> In T pair_types ->
 description K=description T -> K=T.
Proof.
 intros I J E. pose proof descriptions_unique as A. rewrite forallb_forall in A.
 specialize (A _ I). rewrite forallb_forall in A. specialize (A _ J).
 unfold compare_type in A. rewrite E in A. destruct (description T) as [[[q x] y] b].
 rewrite !Nat.eqb_refl in A. destruct b;destruct (list_eq_dec N.eq_dec K T);auto;discriminate.
Qed.
Example number_of_types : length pair_types=25.
Proof. reflexivity. Qed.
