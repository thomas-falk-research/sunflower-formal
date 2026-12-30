Require Export TicketSix.
Import ListNotations. Local Open Scope nat_scope.
Section Indexed.
Context {avoid : Family}.
Lemma fee_bound F g W L z : numbered_for avoid F g W L -> valid6 W L z=true ->
 length (earns6 F g W z)<=worth6 z.
Proof.
 intros H Y;destruct z as [p|p|p t].
 - exact (pass_bound _ _ _ _ _ H Y).
 - apply (meet_bound _ _ _ _ _ H),seedb_spec,Y.
 - cbn [valid6] in Y. rewrite !andb_true_iff,seedb_spec,containsb_true_iff,memb_true_iff in Y.
   destruct Y as [[[B T] D] K];apply nodupb_NoDup in D.
   destruct H as (U&N&NW&(h&J)&S);destruct (S _ B) as (Q&I&a&A&E).
   assert (M:incl (earns6 F g W (Cell6 p t)) (cell F a (rmap g t))).
   { intros r Z;apply filter_In in Z as (R&Z);apply cell_in;split;auto.
     cbn [pay6] in Z;apply face_spec in Z.
     eapply SetEq_trans;[apply (project_core _ _ _ _ _ _ J I E)|apply SetEq_map,Z]. }
   eapply Nat.le_trans;[apply NoDup_incl_length;[apply NoDup_filter,simple,U|exact M]|].
   assert (Y:incl (rmap g t) a).
   { intros y Z;apply (proj1 E);apply in_rmap_iff in Z as (i&Z&->);apply in_map,T,Z. }
   pose proof (rmap_NoDup _ _ J _ D) as R.
   cbn [worth6]. rewrite <-(map_length g t). fold (rmap g t).
   rewrite <-(map_length g t) in K;fold (rmap g t) in K.
   destruct (rmap g t) as [|x [|y [|w l]]];cbn [length In] in K;try lia.
   + change (ct F a [x]<=10). assert (X:In x a) by (apply Y;left;auto).
     rewrite single_length;auto;apply singleton_bound;auto.
   + change (pair F a x y<=3). apply pair_cap;auto.
     * apply Y;left;auto.
     * apply Y;right;left;auto.
     * inversion R;subst;simpl in *;intuition congruence.
Qed.
Lemma bonus_lower F g W L p : numbered_for avoid F g W L -> In p L ->
 1<=length (earns6 F g W (Pass6 p)).
Proof.
 intros (U&N&NW&(h&J)&S) Y;destruct (S _ Y) as (Q&I&a&A&E).
 assert (V:In a (earns6 F g W (Pass6 p))).
 { apply filter_In;split;auto;apply (contains_pull _ _ _ _ I),(proj1 E). }
 destruct (earns6 F g W (Pass6 p));[contradiction|simpl;lia].
Qed.
Local Open Scope Z_scope.
Fixpoint cost6 z q := match z with
 | []=>0 | p::t=>Pentagon.bit (pay6 p q)+cost6 t q end.
Fixpoint total6 z := match z with
 | []=>0 | p::t=>Z.of_nat (worth6 p)+total6 t end.
Lemma upper_six F g W L z : numbered_for avoid F g W L -> forallb (valid6 W L) z=true ->
 tally (fun r=>cost6 z (pull g r W)) F<=total6 z.
Proof.
 intro H;induction z as [|p t IH];intro P.
 - cbn [cost6 total6];rewrite linear_const;lia.
 - cbn [forallb] in P;apply andb_true_iff in P as [A B];specialize (IH B).
   cbn [cost6 total6];rewrite linear_add,counted.
   pose proof (fee_bound _ _ _ _ _ H A);unfold earns6,mass in *;lia.
Qed.
Lemma lower_six F g W L z : numbered_for avoid F g W L -> forallb (seedb L) z=true ->
 mass z<=tally (fun r=>cost6 (map Pass6 z) (pull g r W)) F.
Proof.
 intro H;induction z as [|p t IH];intro P.
 - cbn [map cost6];rewrite linear_const;unfold mass;cbn [length];lia.
 - cbn [forallb] in P;apply andb_true_iff in P as [A B];specialize (IH B).
   cbn [map cost6];rewrite linear_add,counted. apply seedb_spec in A.
   pose proof (bonus_lower _ _ _ _ _ H A);unfold earns6,mass in *;cbn [length];lia.
Qed.
End Indexed.
