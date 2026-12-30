Require Export Limited SixBound.
Import ListNotations. Local Open Scope nat_scope.
Definition cut4 a b c d F :=
 filter (fun r=>disjointb a r || disjointb b r || disjointb c r || disjointb d r) F.
Lemma cut4_in a b c d F r : In r (cut4 a b c d F) <->
 In r F /\ (Disjoint a r \/ Disjoint b r \/ Disjoint c r \/ Disjoint d r).
Proof. unfold cut4;rewrite filter_In,!orb_true_iff,!disjointb_correct;tauto. Qed.
Lemma cut4_thin F a b c d e : corner5 F a b c d e -> thin5 (cut4 a b c d F) a b c d e.
Proof.
 intros (U&O&J&N).
 destruct (circuit_members _ _ _ _ _ _ O) as (A&B&C&D&E).
 destruct O as (I&ac&bd&ce&da&eb).
 split;[|intros r V;apply cut4_in in V;tauto].
 split;[apply reg_filter,U|]. split.
 - split;[intros z Q;apply cut4_in;split;auto|auto].
   destruct Q as [<-|[<-|[<-|[<-|[<-|[]]]]]];auto 7 using Disjoint_sym.
 - split;auto. intros (p&q&r&s&t&(K&V)&W);apply N;exists p,q,r,s,t;split;auto.
   split;auto. intros z Z;apply K,cut4_in in Z;tauto.
Qed.
Lemma keep4 F a b c d r : Regular 4 F -> In r [a;b;c;d] ->
 num r F<=num r (cut4 a b c d F).
Proof.
 intros U I. unfold num;apply NoDup_incl_length.
 - apply NoDup_filter,simple,U.
 - intros z Z;apply in_DisjointFrom in Z as [Z J];apply in_DisjointFrom;split;auto.
   apply cut4_in;split;auto. destruct I as [<-|[<-|[<-|[<-|[]]]]];auto.
Qed.
Local Open Scope Z_scope.
Lemma cut4_bound F a b c d e : thin5 F a b c d e ->
 (num a F+num c F+num d F<=56)%nat.
Proof.
 intro H. pose proof (thin_bound _ _ _ _ _ _ H).
 pose proof (bound_ab _ _ _ _ _ _ (proj1 H)).
 pose proof (bound_bc _ _ _ _ _ _ (proj1 H)).
 pose proof (bound_cd _ _ _ _ _ _ (proj1 H)).
 pose proof (proj1 H) as (U&O&_).
 destruct (circuit_members _ _ _ _ _ _ O) as (A&B&C&D&E).
 destruct O as (_&ac&bd&ce&da&eb).
 assert (J:tally (fun r=>adj a r+adj b r+adj c r+adj d r) F<=
  tally (fun r=>1+twice5 a b r+twice5 b c r+twice5 c d r) F).
 { apply sum_lte;intros r V.
   pose proof (adj_edge F r a c U V A C ac);pose proof (adj_edge F r b d U V B D bd).
   pose proof (adj_edge F r d a U V D A da).
   unfold twice5,adj in *. destruct (disjointb a r),(disjointb b r),(disjointb c r),
     (disjointb d r);cbn [andb Pentagon.bit] in *;lia. }
 rewrite !linear_add,linear_const,!count_adj,!count_both in J.
 pose proof (meeting_disjoint_partition b F). unfold num,mass,miss in *;lia.
Qed.
Local Open Scope nat_scope.
Theorem exclude11213 F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 target5 a b c d e -> ~seven_choice F -> False.
Proof.
 intros U L P T H.
 pose proof (cut4_bound _ _ _ _ _ _ (cut4_thin F a b c d e (conj U (conj P (conj T H))))) as K.
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (keep4 _ a b c d a U ltac:(simpl;auto)).
 pose proof (keep4 _ a b c d c U ltac:(simpl;auto)).
 pose proof (keep4 _ a b c d d U ltac:(simpl;auto)).
 pose proof (floor19 _ U L) as Y.
 pose proof (Y _ A);pose proof (Y _ C);pose proof (Y _ D);lia.
Qed.
