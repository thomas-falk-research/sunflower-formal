Require Export ColourBook ColourTable.
Import ListNotations. Local Open Scope Z_scope.
Definition reward F R x b c d :=
 rate (splitb F b) (splitb F c) (splitb F d)
   (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R x b) (pair F R x c) (pair F R x d).
Definition pay F R x :=
 if splitb F x then
   match strip x (sorted_by (splitb F) R) with
   | [b;c;d]=>reward F R x b c d
   | _=> -6000 end
 else -due (k F R x).
Lemma rate_agrees F R a b c d D g h :
 Regular 4 F -> In R F -> Frame R a b c d -> (forall x:nat,g(h x)=x) ->
 chart F R a D h [h b;h c;h d] ->
 base_rate D (h b) (h c) (h d) (fun t=>splitb F (g t)) = reward F R a b c d.
Proof.
 intros U I H Z C. frame_split H. unfold base_rate,reward. cbv zeta. rewrite !Z.
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)).
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 apply SetEq_mask in B1,B2,B3. rewrite B1,B2,B3. unfold rate,pattern.
 rewrite !(nz_relabel h g Z),!(mask_relabel h g Z). reflexivity.
Qed.
Theorem colour_component F x C : Regular 4 F -> splitb F x=true ->
 incl C (starF x F) -> PB 3 (map (strip x) C) ->
 (forall R, In R C -> view F R x=map (strip x) C) ->
 credit_block (length C) <= tally (fun R=>pay F R x) C.
Proof.
 intros U T J P Q. set (H:=map (strip x) C) in *.
 destruct (census_complete H P) as (K&E&(g&h&I&Z&A&B)&D).
 destruct (inverse_cover _ _ _ _ I Z A B) as [R1 R2].
 assert (S:Permutation (map rowmask (rmapF h H)) K).
 { apply NoDup_Permutation.
   - apply NoDup_mask_of_Distinct,(rmapF_Distinct h g Z),P.
   - rewrite <- (map_mask_fam K). apply NoDup_mask_of_Distinct,(template K E).
   - intro i. rewrite <- (map_mask_fam K),!in_map_iff. split;intros (W&<-&L).
     + destruct (R1 W L) as (Y&G&F1). exists Y. split;[symmetry;apply SetEq_mask|];auto.
     + destruct (R2 W L) as (Y&G&F1). exists Y. split;[symmetry;apply SetEq_mask|];auto. }
 destruct (rate_book K (fun t=>splitb F (g t)) E) as [V W].
 unfold H in D. rewrite map_length in D. rewrite <-D.
 eapply Z.le_trans;[exact V|]. apply Z.eq_le_incl.
 unfold fam at 2.
 rewrite <- (tsum_perm (fun A=>read_rate (fam K) A (fun t=>splitb F (g t))) _ _ (Permutation_map bits S)).
 unfold rmapF,H. rewrite !tally_image. apply sum_same. intros R G.
 destruct (proj1 (filter_In _ _ _) (J _ G)) as (M&X). apply memb_true_iff in X.

 pose proof (part_perm (splitb F) R) as P0. fold (sorted_by (splitb F) R) in P0.
 destruct (member_size _ _ U R M) as [L0 N0]. pose proof (Permutation_length P0) as G0.
 pose proof (Permutation_in _ P0 X) as V0.
 destruct (strip_info _ _ (Permutation_NoDup P0 N0) V0) as [ND E0].
 unfold pay. rewrite T.
 destruct (strip x (sorted_by (splitb F) R)) as [|b [|c [|d [|z W0]]]] eqn:S0;try (cbn [length] in E0;lia).
 assert (F1:Frame R x b c d).
 { split.
   - constructor;auto. rewrite <-S0,in_strip. tauto.
   - rewrite <-S0. split;intros y0 J0.
     + apply (Permutation_in _ P0) in J0. destruct (Nat.eq_dec x y0);[left;auto|right;apply in_strip;split;congruence].
     + eapply Permutation_in;[apply Permutation_sym;exact P0|].
       destruct J0 as [<-|J0];[auto|apply in_strip in J0;tauto]. }
 assert (Y:SetEq (rmap h (strip x R)) [h b;h c;h d]) by
  (exact (SetEq_map h _ _ (frame_peel _ _ _ _ _ F1))).
 rewrite (W _ (h b) (h c) (h d)).
 - apply (rate_agrees _ _ _ _ _ _ _ g _ U M F1 Z).
   apply (mk_chart _ _ _ _ g);[auto|rewrite Q by auto;apply P|apply template,E|auto|auto|
    rewrite Q by auto;exact R1|rewrite Q by auto;exact R2].
 - apply in_map. eapply Permutation_in;[exact S|]. apply in_map. apply in_map. apply in_map,G.
 - eapply SetEq_trans;[apply bits_seteq|exact Y].
Qed.
Definition col_account F x := tally (fun R=>pay F R x) (starF x F).
Theorem col_account_split F x : Regular 4 F -> In x (points F) -> splitb F x=true ->
 1000*Energy.deg F x-14282<=col_account F x.
Proof.
 intros U I E. apply in_points in I as (A&I&J).
 pose proof (link_in _ _ _ I J) as K. pose proof (Lx_reg x F U) as T.
 pose proof (proj1 (split_spec _ _) E) as G.
 pose proof (separate_blocks _ _ T K G) as O.
 set (Y:=strip x A) in *. set (p:=fun R=>disjointb Y (strip x R)).
 set (C:=filter p (starF x F)). set (D:=filter (fun R=>negb (p R)) (starF x F)).
 assert (X:map (strip x) C=miss Y (Lx x F)) by (exact (pull_rows (disjointb Y) x F)).
 assert (Z:map (strip x) D=touch Y (Lx x F)) by (exact (pull_rows (fun B=>negb (disjointb Y B)) x F)).
 assert (P:PB 3 (map (strip x) C)) by (rewrite X;apply (apart_PB 2 _ _ T K)).
 assert (Q:PB 3 (map (strip x) D)).
 { rewrite Z. assert (R:Regular 3 (touch Y (Lx x F))) by (apply reg_filter,T).
   destruct R as (W&H&V). split;[auto|]. split;[auto|]. split;[apply G,K|auto]. }
 assert (W:forall R, In R (starF x F) -> In (strip x R) (Lx x F)) by
   (intros;rewrite Lx_eq;apply in_map;auto).
 assert (L:credit_block (length C)<=tally (fun R=>pay F R x) C).
 { apply (colour_component _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite X. unfold view.
   destruct (O _ (W _ V)) as [(_&_&H)|(H&_)];[auto|].
   apply filter_In in H as [_ H]. unfold p in B. rewrite B in H;discriminate. }
 assert (N:credit_block (length D)<=tally (fun R=>pay F R x) D).
 { apply (colour_component _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite Z. unfold view.
   destruct (O _ (W _ V)) as [(H&_)|(_&_&H)];[|auto].
   apply filter_In in H as [_ H]. unfold p in B. rewrite H in B;discriminate. }
 assert (M:Permutation (starF x F) (C++D)) by apply part_perm.
 unfold col_account,Energy.deg,mass. rewrite (tsum_perm _ _ _ M),tsum_app,(Permutation_length M),app_length.
 unfold credit_block in *. lia.
Qed.
Print Assumptions col_account_split.
