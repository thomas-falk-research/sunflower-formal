Require Export CutPrice.
Import ListNotations. Local Open Scope nat_scope.

Definition seed_paths (L:Family) := match L with
 | [a;b;c;d;e] => [[a;b;c;d];[b;c;d;e];[c;d;e;a];[d;e;a;b];[e;a;b;c]]
 | _ => [] end.
Definition domain avoid n L gone :=
 filter (fun q=>@all6 avoid L (seed_paths L) q && negb (hits_on (seq 0 n) gone q))
 (subs_le 4 (seq 0 n)).
Definition extra_domain avoid n L gone := filter (fun q=>negb (seedb L q)) (domain avoid n L gone).

Lemma projected_row avoid F g W L r :
 numbered_for avoid F g W L -> In r F -> In (pull g r W) (subs_le 4 W).
Proof.
 intros (U&_&T&(h&E)&_) I.
 destruct (member_size _ _ U _ I) as (L1&L2).
 apply filter_in_subs_le. rewrite <-L1,<-(map_length g).
 apply NoDup_incl_length;[apply (rmap_NoDup _ _ E),NoDup_filter,T|].
 intros z Y;apply in_map_iff in Y as (i&<-&Q);apply ipull in Q;tauto.
Qed.
Lemma domain_sound avoid n F g L gone :
 numbered_for avoid F g (seq 0 n) L -> omits F g n gone ->
 forall r,In r F -> In (pull g r (seq 0 n)) (domain avoid n L gone).
Proof.
 intros N O r R. apply filter_In;split;[exact (projected_row _ _ _ _ _ _ N R)|].
 apply andb_true_iff;split;[apply (all6_sound _ _ _ _ _ _ N R)|].
 apply negb_true_iff,Bool.not_true_iff_false;intro H.
 destruct (unpack_hit _ _ _ H) as (p&I&E). apply (O r R p I).
 eapply SetEq_trans;[|exact E];apply equiv;intro x;rewrite in_inter_iff,ipull;tauto.
Qed.
Definition priced avoid n L cert :=
 forallb (check_cut avoid n L) cert=true /\ check_order [] cert=true.
Theorem trace_cut avoid n F g H L cert :
 length H=n -> label6 H g -> numbered_for avoid F g (seq 0 n) L ->
 length F=69 -> priced avoid n L cert ->
 omits F g n (map pivot_trace cert) /\
 forall r,In r F -> In (pull g r (seq 0 n)) L \/
 In (pull g r (seq 0 n)) (extra_domain avoid n L (map pivot_trace cert)).
Proof.
 intros D G N M (T&O).
 pose proof (check_order_sound _ _ _ _ _ _ _ _ D G N M T O ltac:(intros r R p [])) as Q.
 split;auto;intros r R.
 destruct (in_dec (list_eq_dec Nat.eq_dec) (pull g r (seq 0 n)) L) as [I|I];auto.
 right;apply filter_In;split;[apply (domain_sound _ _ _ _ _ _ N Q r R)|].
 apply negb_true_iff,Bool.not_true_iff_false;rewrite seedb_spec;auto.
Qed.
