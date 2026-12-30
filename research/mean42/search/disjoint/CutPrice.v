Require Export NewLabels ApplySix.
Import ListNotations. Local Open Scope nat_scope.

Record offer_cut := OfferCut {
 pivot_trace : row;
 prior_cuts : Family;
 paths_cut : list Family;
 fees_cut : list fee6;
 extras_cut : Family;
 rate_cut : Z
}.
Definition pivot_row n p := p++seq n (4-length p).
Definition check_cut avoid n L c :=
 let p:=pivot_trace c in
 cg_nodupb p &&
 @check_on avoid (seq 0 n) (seq 0 (n+(4-length p))) (pivot_row n p::L)
  (paths_cut c) (prior_cuts c) (fees_cut c) (extras_cut c) (rate_cut c).
Definition omits F g n gone := forall r, In r F ->
 forall p,In p gone -> ~SetEq (pull g r (seq 0 n)) p.
Lemma unpack_hit base blocks q : hits_on base blocks q=true ->
 exists p, In p blocks /\ SetEq (inter base q) p.
Proof. intro T. apply existsb_exists in T as (p&I&T);exists p;split;auto;apply seteqf_correct,T. Qed.
Lemma restrict_labels H X g f r n :
 length H=n -> label6 H g -> label6 (H++X) f ->
 SetEq (pull g r (seq 0 n)) (inter (seq 0 n) (pull f r (seq 0 (n+length X)))).
Proof.
 intros L G J. apply equiv;intro i.
 rewrite in_inter_iff,!ipull. destruct (in_dec Nat.eq_dec i (seq 0 n)) as [A|A];[|tauto].
 pose proof (sub_numbers6 _ _ _ _ G J i ltac:(rewrite L;auto)) as V.
 rewrite V. apply in_seq in A.
 assert (Z:In i (seq 0 (n+length X))) by (apply in_seq;lia).
 tauto.
Qed.
Local Opaque check_on.
Lemma cut_price avoid n F g H L c :
 length H=n -> label6 H g -> numbered_for avoid F g (seq 0 n) L ->
 length F=69 -> check_cut avoid n L c=true -> omits F g n (prior_cuts c) ->
 forall r,In r F -> ~SetEq (pull g r (seq 0 n)) (pivot_trace c).
Proof.
 intros D G N M K O r R E.
 unfold check_cut in K. apply andb_true_iff in K as (A&K);apply nodupb_NoDup in A.
 subst n.
 destruct (add_numbers6 _ _ _ _ _ _ N G R E A) as (X&f&Y&J&P).
 rewrite Y in P.
 destruct (force_on (seq 0 (length H)) _ _ _ _ _ _ _ _ _ P M K) as (s&S&T).
 destruct (unpack_hit _ _ _ T) as (p&I&V).
 apply (O _ S _ I). eapply SetEq_trans;[apply (restrict_labels _ _ _ _ _ _ eq_refl G J)|].
 rewrite Y;exact V.
Qed.
Fixpoint check_order gone cert := match cert with
 | [] => true
 | c::cs => forallb (seedb gone) (prior_cuts c) && check_order (pivot_trace c::gone) cs
 end.
Theorem check_order_sound avoid n F g H L cert gone :
 length H=n -> label6 H g -> numbered_for avoid F g (seq 0 n) L ->
 length F=69 -> forallb (check_cut avoid n L) cert=true ->
 check_order gone cert=true -> omits F g n gone ->
 omits F g n (map pivot_trace cert).
Proof.
 intros D G N M. revert gone. induction cert as [|c cs IH];intros gone K J O.
 - intros r R p [].
 - cbn [forallb] in K;cbn [check_order] in J.
   apply andb_true_iff in K as (A&B);apply andb_true_iff in J as (P&Q).
   assert (U:omits F g n (prior_cuts c)).
   { intros r R p I. apply (O _ R),seedb_spec. rewrite forallb_forall in P;auto. }
   pose proof (cut_price _ _ _ _ _ _ _ D G N M A U) as C.
   assert (V:omits F g n (pivot_trace c::gone)).
   { intros r R p [<-|I];[apply C,R|apply (O _ R _ I)]. }
   intros r R p [<-|I];[apply C,R|exact (IH _ B Q V _ R _ I)].
Qed.
