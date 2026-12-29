(** Transfer the checked local sums, using the actual ordered row at
    each occurrence of the exceptional centre. *)
Require Export FullChart Audit15 StarOrder.
Import ListNotations. Local Open Scope Z_scope.

Lemma totals15 K : In K leaves15 ->
 (length K=15%nat /\ NoDup K) /\
 tally (root15 (fam K)) (fam K)<=848 /\
 forall A b c d,In A (fam K) -> SetEq A [b;c;d] ->
 root15 (fam K) A=read15 (fam K) b c d.
Proof.
 intro I. pose proof approved15 as P. rewrite forallb_forall in P. specialize (P _ I).
 unfold audit15 in P. rewrite !andb_true_iff,!Nat.eqb_eq,Z.leb_le in P.
 destruct P as [[[H J] T] W]. split;[split;auto|split;auto].
 - apply NoDup_incl_NoDup with (nodup N.eq_dec K);auto using NoDup_nodup;try lia.
   intros x X. apply nodup_In in X;auto.
 - intros A b c d L Q. rewrite forallb_forall in W;specialize (W _ L).
   rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
   rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
   rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
   rewrite (proj2 (seteqf_correct _ _) Q) in W. apply Z.eqb_eq,W.
Qed.

Lemma read_correct F R a b c d D g h :
 Regular 4 F -> In R F -> Frame R a b c d -> (forall x:nat,g(h x)=x) ->
 chart F R a D h [h b;h c;h d] ->
 read15 D (h b) (h c) (h d) =
 fee15 (pigment F R b) (pigment F R c) (pigment F R d)
       (pair F R a b) (pair F R a c) (pair F R a d).
Proof.
 intros U I H Z C. frame_split H.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 unfold read15. cbv zeta.
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)).
 rewrite (proj1 (SetEq_mask _ _) B1),(proj1 (SetEq_mask _ _) B2),(proj1 (SetEq_mask _ _) B3).
 unfold fee15,pattern. rewrite !(nz_relabel h g Z),!(mask_relabel h g Z);reflexivity.
Qed.

Lemma cost_from_book F x : Regular 4 F -> length (starF x F)=15%nat ->
 covers15 (Lx x F) leaves15 ->
 tally (fun R=>local15 F R x) (starF x F)<=848.
Proof.
 intros U B W. pose proof (Lx_reg x _ U) as G.
 assert (Len:length (Lx x F)=15%nat) by (rewrite Lx_eq,map_length;auto).
 destruct (reindex _ _ G Len (fun K Y=>proj1 (totals15 K Y)) W)
   as (K&g&h&I&Z&V&S&R1&R2).
 destruct (totals15 K I) as [_ [T Q]].
 eapply Z.le_trans;[|exact T]. unfold fam at 2.
 rewrite <- (tsum_perm (root15 (fam K)) _ _ (Permutation_map bits S)).
 unfold rmapF. rewrite Lx_eq,!tally_image. apply sum_lte. intros R J.
 destruct (proj1 (filter_In _ _ _) J) as (M&X). apply memb_true_iff in X.
 pose proof (order_perm F R) as P0. fold (TriOrder.ordered F R) in P0.
 destruct (member_size _ _ U R M) as [L0 N0]. pose proof (Permutation_length P0) as G0.
 pose proof (Permutation_in _ P0 X) as V0.
 destruct (strip_info _ _ (Permutation_NoDup P0 N0) V0) as [ND E0].
 unfold local15.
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
 - apply Z.eq_le_incl. symmetry. apply (read_correct _ _ _ _ _ _ _ g _ U M F1 Z).
   exact (whole_chart _ _ _ _ _ _ _ X (proj1 (proj2 G)) V Z Y R1 R2).
 - apply in_map. eapply Permutation_in;[exact S|]. apply in_map. apply in_map. apply link_in;auto.
 - eapply SetEq_trans;[apply bits_seteq|exact Y].
Qed.
