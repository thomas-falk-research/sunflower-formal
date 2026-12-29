(** Transfer prices from one marked representative to every incidence
    of the actual exceptional link. *)
Require Export RepCover SlotAudit.
Import ListNotations. Local Open Scope Z_scope.
Lemma slot_agrees high D A f g : (forall x,In x A -> f x=g x) -> slot high D A f=slot high D A g.
Proof.
 destruct A as [|b [|c [|d [|z P]]]];try reflexivity.
 intros E. unfold slot,slot_at. rewrite (E b),(E c),(E d) by (simpl;auto);auto.
Qed.
Lemma slot_book high reps K f : forallb (audit_slots high) reps=true -> In K reps ->
 tally (fun A=>slot high (fam K) A f) (fam K)<=slot_limit high /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> slot high (fam K) A f=slot_at high (fam K) b c d f.
Proof.
 intros P I. rewrite forallb_forall in P.
 specialize (P _ I). apply andb_true_iff in P as [P W]. split.
 - destruct (can_paint (points (fam K)) f) as (g&J&E).
   rewrite forallb_forall in P. specialize (P _ J). apply Z.leb_le in P. rewrite tally_image in P.
   eapply Z.le_trans;[|exact P]. apply Z.eq_le_incl,sum_same.
   intros A L. apply slot_agrees. intros x X. symmetry. apply E,in_points. exists A;auto.
 - intros A b c d J Q.
   rewrite forallb_forall in W;specialize (W _ J).
   rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
   rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
   rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
   rewrite (proj2 (seteqf_correct _ _) Q),forallb_forall in W.
   destruct (can_paint A f) as (g&G&E). specialize (W _ G). apply Z.eqb_eq in W.
   rewrite <-(slot_agrees high _ _ _ _ E),W. apply (slot_agrees high _ [b;c;d]).
   intros x X. apply E,(proj2 Q),X.
Qed.

Lemma slot_correct high F R a b c d D g h :
 Regular 4 F -> In R F -> Frame R a b c d -> (forall x:nat,g(h x)=x) ->
 chart F R a D h [h b;h c;h d] ->
 slot_at high D (h b) (h c) (h d) (fun i=>splitb F (g i)) =
 (if high then cost16 else cost15) (splitb F b) (splitb F c) (splitb F d)
       (pigment F R b) (pigment F R c) (pigment F R d)
       (pair F R a b) (pair F R a c) (pair F R a d).
Proof.
 intros U I H Z C. frame_split H.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 unfold slot_at. cbv zeta. rewrite !Z.
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)).
 rewrite (proj1 (SetEq_mask _ _) B1),(proj1 (SetEq_mask _ _) B2),(proj1 (SetEq_mask _ _) B3).
 destruct high; [unfold cost16,pattern|unfold cost15,pattern]; rewrite !(nz_relabel h g Z),!(mask_relabel h g Z);reflexivity.
Qed.

Lemma cost_from_reps high degree book reps C F x :
 verify_maps degree reps book C=true -> forallb (audit_slots high) reps=true ->
 Regular 4 F -> length (starF x F)=degree -> covers15 (Lx x F) book ->
 tally (fun R=>local_fee high F R x) (starF x F)<=slot_limit high.
Proof.
 intros Cert Good U B W. pose proof (Lx_reg x _ U) as G.
 assert (Len:length (Lx x F)=degree) by (rewrite Lx_eq,map_length;auto).
 destruct (reindex_rep _ _ _ _ _ G Len Cert W)
   as (K&g&h&I&Z&V&S&R1&R2).
 destruct (slot_book high reps K (fun i=>splitb F (g i)) Good I) as [T Q].
 eapply Z.le_trans;[|exact T]. unfold fam at 2.
 rewrite <- (tsum_perm (fun A=>slot high (fam K) A (fun i=>splitb F (g i))) _ _ (Permutation_map bits S)).
 unfold rmapF. rewrite Lx_eq,!tally_image. apply sum_lte. intros R J.
 destruct (proj1 (filter_In _ _ _) J) as (M&X). apply memb_true_iff in X.
 pose proof (order_perm F R) as P0. fold (TriOrder.ordered F R) in P0.
 destruct (member_size _ _ U R M) as [L0 N0]. pose proof (Permutation_length P0) as G0.
 pose proof (Permutation_in _ P0 X) as V0.
 destruct (strip_info _ _ (Permutation_NoDup P0 N0) V0) as [ND E0].
 unfold local_fee.
 destruct (strip x (TriOrder.ordered F R)) as [|b [|c [|d [|z W0]]]] eqn:S0;try (cbn [length] in E0;lia).
 assert (F1:Frame R x b c d).
 { split.
   - constructor;auto. rewrite <-S0,in_strip. tauto.
   - rewrite <-S0. split;intros y0 Pt.
     + apply (Permutation_in _ P0) in Pt. destruct (Nat.eq_dec x y0);[left;auto|right;apply in_strip;split;congruence].
     + eapply Permutation_in;[apply Permutation_sym;exact P0|].
       destruct Pt as [<-|Pt];[auto|apply in_strip in Pt;tauto]. }
 assert (Y:SetEq (rmap h (strip x R)) [h b;h c;h d]) by
  (exact (SetEq_map h _ _ (frame_peel _ _ _ _ _ F1))).
 rewrite (Q _ (h b) (h c) (h d)).
 - apply Z.eq_le_incl. symmetry. apply (slot_correct high _ _ _ _ _ _ _ g _ U M F1 Z).
   exact (whole_chart _ _ _ _ _ _ _ X (proj1 (proj2 G)) V Z Y R1 R2).
 - apply in_map. eapply Permutation_in;[exact S|]. apply in_map. apply in_map. apply link_in;auto.
 - eapply SetEq_trans;[apply bits_seteq|exact Y].
Qed.
Print Assumptions cost_from_reps.
