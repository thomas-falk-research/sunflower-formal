Require Export ProjectSix.
Import ListNotations. Local Open Scope nat_scope.
Definition label6 H g := (exists h,forall i,h (g i)=i) /\
 (forall i, i<length H -> g i=nth i H 0).
Lemma number6 H : NoDup H -> exists g,label6 H g.
Proof.
 intro N. set (W:=seq 0 (nl [H])).
 assert (I:incl H W).
 { intros x X;apply in_seq;split;[lia|apply nl_bound;apply in_concat;exists H;split;[left;auto|auto]]. }
 set (p:=H++setminus W H).
 assert (M:Permutation W p).
 { apply NoDup_Permutation.
   - apply seq_NoDup.
   - apply cat_nodup;auto;[apply NoDup_filter,seq_NoDup|].
     intros x X T;apply in_setminus_iff in T;tauto.
   - intro x;unfold p;rewrite in_app_iff,in_setminus_iff.
     specialize (I x). destruct (in_dec Nat.eq_dec x H);tauto. }
 pose proof (Permutation_length M) as L;unfold W in L;rewrite seq_length in L.
 assert (P:is_permb p=true) by (apply seq_is_permb;rewrite <-L;auto).
 exists (pf p);split;[exists (pinv p);apply pinv_pf,P|].
 intros i J;unfold pf. assert (K:i<length p) by (unfold p;rewrite app_length;lia).
 rewrite (proj2 (Nat.ltb_lt _ _) K);unfold p;apply app_nth1;auto.
Qed.
Lemma numbers6 H g : label6 H g -> rmap g (seq 0 (length H))=H.
Proof.
 intros (J&G);unfold rmap;apply (nth_ext _ _ 0 0).
 - rewrite map_length,seq_length;auto.
 - intros i I;rewrite map_length,seq_length in I.
   rewrite (nth_indep _ 0 (g 0)) by (rewrite map_length,seq_length;auto).
   rewrite map_nth,seq_nth;auto.
Qed.
Lemma sub_numbers6 H X g f : label6 H g -> label6 (H++X) f ->
 forall i,In i (seq 0 (length H)) -> f i=g i.
Proof.
 intros [_ A] [_ B] i J;apply in_seq in J.
 rewrite A,B,app_nth1;try rewrite app_length;lia.
Qed.
