(** An intersecting family with a small transversal count off one point. *)
Require Export Short35.
Import ListNotations. Local Open Scope nat_scope.
Definition guard K y :=
 setnodupb (fam K) && qualified (fam K) [y] 4 &&
 (length (covers_in (fam K) [y] 4) <=? length (starF y (fam K))).
Lemma guard_star G K g h p : SetNoDup G -> SetNoDup (fam K) -> Tolls.names G K g h ->
 length (starF (g p) G)=length (starF p (fam K)).
Proof.
 intros U M (X&Z&E&D).
 rewrite (star_equal (g p) G (rmapF g (fam K)) U (ltac:(apply SetNoDup_map;[exact M|intros;apply (proj1 (rmap_SetEq_iff g h X _ _));assumption])) E D).
 assert (Q:forall a,memb (g p) (rmap g a)=memb p a).
 { intro a;apply boolProp;rewrite !memb_true_iff,in_rmap_iff. split.
   - intros (y&Y&A);apply (relabel_inj g h X) in A;subst;auto.
   - intro Y;exists p;auto. }
 unfold starF,rmapF. clear E D M. generalize (fam K). intro L;induction L;cbn [map filter];auto.
 rewrite Q;destruct (memb p a);simpl;auto.
Qed.
Lemma guard_count H G K g h y : Regular 4 H -> Tolls.names G K g h ->
 qualified (fam K) [y] 4=true ->
 (forall R,In R H -> meets G R /\ ~In (g y) R) ->
 length H<=length (covers_in (fam K) [y] 4).
Proof.
 intros U N Q E.
 assert (T:forall R,In R H -> In (cut K h R) (covers_in (fam K) [y] 4) /\
               SetEq (rmap g (cut K h R)) R).
 { intros R I. destruct (E _ I) as (A&B).
   destruct (named_cut _ _ _ _ _ N A) as (W&X&_&J).
   pose proof (NoDup_incl_length W X) as L. unfold rmap in L;rewrite map_length in L.
   pose proof (proj1 (member_size _ _ U _ I)) as D.
   assert (V:In (cut K h R) (covers_in (fam K) [y] 4)).
   { assert (P4:length (cut K h R)<=4) by lia.
     apply filter_In;split;[apply filter_in_subs_le;exact P4|]. apply andb_true_iff;split.
     - apply disjf_correct. intros z [<-|[]] P;apply B,X,in_map,P.
     - apply forallb_forall;intros a M;apply negb_true_iff,Bool.not_true_iff_false;
       rewrite disjf_correct;auto. }
   unfold qualified in Q;rewrite forallb_forall in Q;specialize (Q _ V).
   apply Nat.leb_le in Q. split;auto. apply Subset_eq_length_SetEq;auto.
   unfold rmap;rewrite map_length;lia. }
 apply (encode_bound H (cut K h));[apply U|intros a I;apply (T _ I)|].
 intros a b X Y Z. pose proof (proj2 (T _ X)) as W. rewrite Z in W.
 eapply SetEq_trans;[apply SetEq_sym,W|apply (T _ Y)].
Qed.

Theorem guarded_subfamily F x G K g h y : Regular 4 F -> Intersecting F ->
 maximal F x -> Regular 3 G -> incl G (Lx x F) -> Tolls.names G K g h ->
 guard K y=true -> length F<=2*length (starF x F).
Proof.
 intros U J M V I P Q. unfold guard in Q. rewrite !andb_true_iff,Nat.leb_le in Q.
 destruct Q as ((D&A)&B). apply setnodupb_correct in D.
 pose proof (guard_star _ _ _ _ y (proj1 (proj2 V)) D P) as E.
 set (Z:=outside x F). set (H:=outside (g y) Z).
 assert (C:length H<=length (covers_in (fam K) [y] 4)).
 { apply (guard_count H G K g h y);[apply reg_filter,reg_filter,U|auto|auto|].
   intros R W. apply filter_In in W as [W N]. apply negb_true_iff,memb_false_iff in N.
   split;auto. intros T T1;apply (all_outside _ _ _ J W),I,T1. }
 assert (S:length (starF (g y) G)<=length (starF (g y) (Lx x F))).
 { apply NoDup_incl_length;[apply NoDup_filter,SetNoDup_NoDup,V|].
   intros T W;apply filter_In in W;apply filter_In;intuition. }
 rewrite Lx_eq,through_map in S. specialize (M (g y)).
 pose proof (Permutation_length (star_order (g y) _ _ (part_perm (memb x) F))) as R.
 pose proof (filter_length (memb x) F) as L.
 pose proof (filter_length (memb (g y)) Z) as L'.
 change (length (starF x F)+length Z=length F) in L.
 change (length (starF (g y) Z)+length H=length Z) in L'.
 unfold Z,outside,starF in *. rewrite filter_app,app_length in R.
 destruct (Nat.eqb x (g y));lia.
Qed.
