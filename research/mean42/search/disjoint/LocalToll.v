Require Export Thin.
Import ListNotations. Local Open Scope nat_scope.
Lemma pay_subset L Y H W n : Regular 3 L -> SubFamilySetEq (miss Y L) H ->
 SubFamilySetEq H (miss Y L) -> incl W (points H) -> Trace.price H W n=true ->
 length (touch W (touch Y L))<=n.
Proof.
 intros Reg C E X P.
 apply andb_true_iff in P as [U V]. apply Nat.leb_le in U.
 rewrite forallb_forall in V. eapply Nat.le_trans;[|exact U].
 apply (charge (project H)).
 - intros S J. apply in_Meeting in J as [J J1]. apply filter_In. split.
   + exact (shadow _ _ _ Reg C E _ J).
   + apply negb_true_iff,Bool.not_true_iff_false. rewrite disjf_correct.
     intros D;apply J1. intros x M N. apply (D x);[apply in_tr;split|];auto;apply X,M.
 - intros t T. pose proof (V _ T) as Bk.
   apply filter_In in T as [T _]. apply filter_In in T as [T _].
   pose proof (cap_once _ _ _ t Reg E (subs_le_elem_NoDup 2 _ _ (points_NoDup H) T) Bk) as Cap.
   unfold touch,Meeting in *. rewrite filter_filter_comm.
   eapply Nat.le_trans; [|exact Cap]. apply length_filter_impl.
   intros S _ J. apply andb_true_iff in J as [J _]. apply seteqf_correct in J. apply containsb_true_iff.
   intros x K. apply (proj1 J) in K. apply in_tr in K;tauto.
Qed.
Lemma map_payment L Y K g h W n :
 Regular 3 L -> Tolls.names (miss Y L) K g h -> incl W (points (fam K)) ->
 Trace.price (fam K) W n=true -> length (touch (rmap g W) (touch Y L))<=n.
Proof.
 intros (U&R&F) (X&Z&A&B) I P.
 destruct (inverse_cover _ _ _ _ X Z A B) as [S T].
 rewrite <-(proj1 (rel_parts h g Z Y L)) in S,T.
 destruct (relabel_preserves h g Z 3 3 L U R F) as (U'&R'&_&F').
 pose proof (pay_subset _ _ _ _ _ (conj U' (conj R' F')) S T I P) as Q.
 rewrite <- (rmapF_length h),<-(proj2 (rel_parts h g Z _ _)),
   (rmap_left_inverse g h X),<-(proj2 (rel_parts h g Z _ _)).
 exact Q.
Qed.
