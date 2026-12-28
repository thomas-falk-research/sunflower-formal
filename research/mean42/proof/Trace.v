Require Export Core.
Import ListNotations.
Definition project H := LinkLP.tr (points H).
Definition openTr H := filter (fun t=> negb (witnessedb t H)) (subs_le 2 (points H)).
Definition paid H A := filter (fun t=> negb (disjf t A)) (openTr H).
Definition backed H t := (length t =? 2) && existsb (subsetf t) H.
Definition price H A b := (length (paid H A) <=? b) && forallb (backed H) (paid H A).
Definition Key H A b := In A H /\ price H A b = true.
Lemma shadow L Y H :
 Regular 3 L -> SubFamilySetEq (miss Y L) H -> SubFamilySetEq H (miss Y L) ->
 forall S, In S (touch Y L) -> In (project H S) (openTr H).
Proof.
 intros Reg X Z S HS.
 pose proof (points_SetEq _ _ X Z) as E.
 apply filter_In. split.
 - apply filter_in_subs_le.
   pose proof HS as J. apply in_Meeting in J as [I D].
   destruct (member_size 3 L Reg S I) as [K U].
   assert (disjointb Y S=false) as B by (destruct (disjointb Y S) eqn:Q;[apply disjointb_correct in Q;contradiction|reflexivity]).
   apply disjointb_false_iff in B as (r&A&C).
   assert (Q:incl (project H S) (rem_elt r S)).
   { intros x G. apply in_tr in G as [G V]. apply in_rem_iff. split;auto.
     intro He. subst x. apply (proj2 E) in G. apply in_points in G as (W&W1&W2).
     apply in_DisjointFrom in W1 as [_ W3]. eapply W3;eauto. }
   pose proof (NoDup_incl_length (tr_NoDup _ _ (points_NoDup H)) Q).
   rewrite length_rem_elt_in in H0 by assumption. unfold project in H0. rewrite K in H0;exact H0.
 - apply negb_true_iff, Bool.not_true_iff_false. intro W.
   apply (witnessed_no_member L Y (proj2 (proj2 Reg)) S HS).
   eapply witnessedb_transfer;[|exact Z|exact W].
   split;intros x G;apply in_tr in G;apply in_tr;split;try tauto;
    [apply (proj2 E)|apply (proj1 E)];tauto.
Qed.
Lemma projection_hit H A B S :
 In A H -> SetEq A B ->
 (~Disjoint B S <-> ~Disjoint (project H S) A).
Proof.
 intros I E. rewrite (eq_dis B A S S (SetEq_sym E) (SetEq_refl _)).
 rewrite (flip_dis A S). unfold project.
 rewrite <- (Disjoint_tr_iff _ _ _ (member_Subset_points H A I));tauto.
Qed.
Lemma cap_once L Y H t :
 Regular 3 L -> SubFamilySetEq H (miss Y L) ->
 NoDup t -> backed H t=true ->
 length (filter (containsb t) (touch Y L)) <= 1.
Proof.
 intros [U [D N]] C J Q. unfold backed in Q. apply andb_true_iff in Q as [M Q].
 apply Nat.eqb_eq in M. apply existsb_exists in Q as (A&I&V).
 apply subsetf_correct in V. destruct (C _ I) as (B&G&W).
 apply in_DisjointFrom in G as [G E].
 pose proof (@top_link_degree_three_uniform L t U D J M N) as K.
 unfold deg in K.
 assert (A1: In B (filter (containsb t) L)).
 { apply filter_In. split;auto. apply containsb_true_iff.
   intros x X;apply (proj1 W),V,X. }
 assert (A2:NoDup (B::filter (containsb t) (touch Y L))).
 { constructor.
   - intros H1. apply filter_In in H1 as [H1 _]. apply in_Meeting in H1;tauto.
   - apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,D. }
 assert (A3:incl (B::filter (containsb t) (touch Y L)) (filter (containsb t) L)).
 { intros P [<-|Q];auto. apply filter_In in Q as [Q X]. apply in_Meeting in Q.
   apply filter_In;tauto. }
 pose proof (NoDup_incl_length A2 A3). simpl in H0. lia.
Qed.
Lemma charge {X:Type} (a:X->list nat) (M:list X) T :
 (forall x, In x M -> In (a x) T) ->
 (forall t, In t T -> length (filter (fun x=>seteqf t (a x)) M)<=1) ->
 length M <= length T.
Proof.
 revert M. induction T as [|t T IH]; intros M H V.
 - destruct M;[reflexivity|specialize (H _ (in_eq _ _));contradiction].
 - set (p:=fun x=>seteqf t (a x)).
   set (Q:=filter (fun x=>negb (p x)) M).
   assert (D:length Q <= length T).
   { apply IH.
     - intros x I. apply filter_In in I as [I E]. specialize (H _ I).
       destruct H as [H|H];auto. unfold p in E. rewrite H in E.
       assert (seteqf (a x) (a x)=true) by (apply seteqf_correct,SetEq_refl).
       rewrite H0 in E;discriminate.
     - intros r I. unfold Q. rewrite filter_filter_comm.
       eapply Nat.le_trans; [|exact (V r (or_intror I))]. apply length_filter_impl. intros w _ G. apply andb_true_iff in G;tauto. }
   pose proof (Counting.count_partition p M) as E. unfold Counting.count in E.
   specialize (V t (in_eq _ _)). unfold Q,p in *. simpl. lia.
Qed.
Lemma usable L Y H A b :
 Regular 3 L -> SubFamilySetEq (miss Y L) H -> SubFamilySetEq H (miss Y L) ->
 Key H A b ->
 exists B, In B (miss Y L) /\ length (touch B (touch Y L)) <= b.
Proof.
 intros Reg C E [I P]. destruct (E A I) as (B&G&W).
 exists B. split;auto. apply andb_true_iff in P as [U V]. apply Nat.leb_le in U.
 rewrite forallb_forall in V. eapply Nat.le_trans;[|exact U].
 apply (charge (project H)).
 - intros S J. apply in_Meeting in J as [J J1]. apply filter_In. split.
   + exact (shadow _ _ _ Reg C E _ J).
   + apply negb_true_iff,Bool.not_true_iff_false. rewrite disjf_correct.
     apply (proj1 (projection_hit _ _ _ S I W)),J1.
 - intros t T. pose proof (V _ T) as Bk.
   apply filter_In in T as [T _]. apply filter_In in T as [T _].
   pose proof (cap_once _ _ _ t Reg E (subs_le_elem_NoDup 2 _ _ (points_NoDup H) T) Bk) as Cap.
   unfold touch,Meeting in *. rewrite (filter_filter_comm _ (fun x=>negb (disjointb B x))).
   
   eapply Nat.le_trans; [|exact Cap]. apply length_filter_impl.
   intros S _ J. apply andb_true_iff in J as [J _]. apply seteqf_correct in J. apply containsb_true_iff.
   intros x X. apply (proj1 J) in X. apply in_tr in X;tauto.
Qed.
