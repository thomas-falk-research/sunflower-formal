Require Export PeakCheck.
Import ListNotations. Local Open Scope Z_scope.
Section Peak.
Variable mode : tariff.
Lemma quote_agrees D A f g : (forall x,In x A -> f x=g x) -> read_quote mode D A f=read_quote mode D A g.
Proof.
 destruct A as [|b [|c [|d [|z P]]]];try reflexivity.
 intros E. unfold read_quote,quote_at,selected_cells. rewrite (E b),(E c),(E d) by (simpl;auto);auto.
Qed.
Lemma quote_book K f : In K catalogue ->
 target_block mode (length K)<=tally (fun A=>read_quote mode (fam K) A f) (fam K) /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> read_quote mode (fam K) A f=quote_at mode (fam K) b c d f.
Proof.
 intro I. pose proof (cert_blocks mode) as P. rewrite forallb_forall in P.
 specialize (P _ I). apply andb_true_iff in P as [P W]. split.
 - destruct (can_paint (points (fam K)) f) as (g&J&E).
   rewrite forallb_forall in P. specialize (P _ J). apply Z.leb_le in P. rewrite tally_image in P.
   eapply Z.le_trans;[exact P|]. apply Z.eq_le_incl,sum_same.
   intros A L. apply quote_agrees. intros x X. apply E,in_points. exists A;auto.
 - intros A b c d J Q.
   rewrite forallb_forall in W;specialize (W _ J).
   rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
   rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
   rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
   rewrite (proj2 (seteqf_correct _ _) Q),forallb_forall in W.
   destruct (can_paint A f) as (g&G&E). specialize (W _ G). apply Z.eqb_eq in W.
   rewrite <-(quote_agrees _ _ _ _ E),W. apply (quote_agrees _ [b;c;d]).
   intros x X. apply E,(proj2 Q),X.
Qed.


Local Open Scope nat_scope.
Lemma access_table zs ps : table_ok mode zs ps=true ->
 forall z p,In z zs -> In p ps -> exterior_masks mode z p=true.
Proof.
 unfold table_ok. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.
Lemma nonneg_debit k : (0<=debit mode k)%Z.
Proof. unfold debit. destruct mode,(8<=?k),(7<=?k),(6<=?k);lia. Qed.
Lemma exterior_table z p m : In z labels -> In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (bill4 mode z p a b c d<=bonus z p a b c d)%Z.
Proof.
 intros I J. cbv zeta. intros E G.
 pose proof (access_table _ _ (cert_rows mode) _ _ I J) as Q.
 unfold exterior_masks in Q. rewrite !andb_true_iff in Q.
 destruct m as [|m].
 - unfold bill4,estimate,bonus. cbn [andb Nat.ltb Nat.leb].
   repeat match goal with |- context [debit mode ?x] =>
     let H:=fresh in pose proof (nonneg_debit x) as H; generalize dependent (debit mode x); intros
   end. lia.
 - assert (T:exterior_cut mode z p (0<?S m) (1<?S m) (2<?S m) (3<?S m)=true).
   { destruct m as [|[|[|m]]];cbn [Nat.ltb Nat.leb];tauto. }
   unfold exterior_cut in T. rewrite E,G in T. apply Z.leb_le,T.
Qed.
Lemma exterior_raw z p m : In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (bill4 mode z p a b c d<=bonus z p a b c d)%Z.
Proof.
 intro J. cbv zeta. destruct (canon z) as (g&N&I).
 pose proof (exterior_table _ _ m I J) as T. cbv zeta in T.
 unfold edges_ok,slots_ok,bill4,estimate,consistent,edge_ok,distinct_forces,offer,fresh_label,bonus,
   ordinaryRate,novelRate,pattern,ka,kb,kc,kd in T.
 rewrite (paint_tr _ N) in T. unfold occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne g N),!(paint_eq g N) in T. exact T.
Qed.


Local Open Scope Z_scope.
Definition reward4 F R x b c d :=
 offer mode (pigment F R x) (splitb F b) (splitb F c) (splitb F d)
   (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R x b) (pair F R x c) (pair F R x d).
Definition pay4 F R x :=
 if splitb F x then
   match strip x (sorted_by (splitb F) R) with
   | [b;c;d]=>reward4 F R x b c d
   | _=> -6000 end
 else -debit mode (length (starF x F)-8)%nat.
Lemma quote_le F R a b c d D g h :
 Regular 4 F -> In R F -> Frame R a b c d -> (forall x:nat,g(h x)=x) ->
 chart F R a D h [h b;h c;h d] ->
 quote_at mode D (h b) (h c) (h d) (fun t=>splitb F (g t)) <= reward4 F R a b c d.
Proof.
 intros U I H Z C. frame_split H.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 unfold quote_at,reward4,offer. cbv zeta. rewrite !Z.
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)).
 unfold ordinaryRate,novelRate,pattern.
 rewrite (proj1 (SetEq_mask _ _) B1),(proj1 (SetEq_mask _ _) B2),(proj1 (SetEq_mask _ _) B3).
 rewrite !(nz_relabel h g Z),!(mask_relabel h g Z).
 destruct (fresh_label _ _ _ _) eqn:P.
 - unfold fresh_label in P. rewrite !andb_true_iff,!negb_true_iff in P.
   destruct P as [[[N X] Y] W].
   destruct (alive F R a U I ltac:(apply inside;auto) N) as (q&T&_).
   match goal with |- (if ?p then _ else _) <= _ => assert (O:p=true) end.
   { apply (may_choose _ _ _ _ _ (h q)).
     - exact (avoids_ink F R a b q g h _ U I ltac:(apply inside;auto) Z T X B1).
     - exact (avoids_ink F R a c q g h _ U I ltac:(apply inside;auto) Z T Y B2).
     - exact (avoids_ink F R a d q g h _ U I ltac:(apply inside;auto) Z T W B3).
     - intros A J. rewrite !in_app_iff in J. destruct J as [J|[J|J]].
       + exact (shared_exterior _ _ _ _ _ _ _ _ _ _ _ U I H Z C T A J).
       + exact (shared_exterior _ _ _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) Z C T A J).
       + exact (shared_exterior _ _ _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) Z C T A J). }
   rewrite O. apply Z.le_min_r.
 - destruct (possible _ _ _ _ _);[apply Z.le_min_l|reflexivity].
Qed.
Theorem exterior_component F x C : Regular 4 F -> splitb F x=true ->
 incl C (starF x F) -> PB 3 (map (strip x) C) ->
 (forall R, In R C -> view F R x=map (strip x) C) ->
 target_block mode (length C) <= tally (fun R=>pay4 F R x) C.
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
 destruct (quote_book K (fun t=>splitb F (g t)) E) as [V W].
 unfold H in D. rewrite map_length in D. rewrite <-D.
 eapply Z.le_trans;[exact V|].
 unfold fam at 2.
 rewrite <- (tsum_perm (fun A=>read_quote mode (fam K) A (fun t=>splitb F (g t))) _ _ (Permutation_map bits S)).
 unfold rmapF,H. rewrite !tally_image. apply sum_lte. intros R G.
 destruct (proj1 (filter_In _ _ _) (J _ G)) as (M&X). apply memb_true_iff in X.

 pose proof (part_perm (splitb F) R) as P0. fold (sorted_by (splitb F) R) in P0.
 destruct (member_size _ _ U R M) as [L0 N0]. pose proof (Permutation_length P0) as G0.
 pose proof (Permutation_in _ P0 X) as V0.
 destruct (strip_info _ _ (Permutation_NoDup P0 N0) V0) as [ND E0].
 unfold pay4. rewrite T.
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
 - apply (quote_le _ _ _ _ _ _ _ g _ U M F1 Z).
   apply (mk_chart _ _ _ _ g);[auto|rewrite Q by auto;apply P|apply template,E|auto|auto|
    rewrite Q by auto;exact R1|rewrite Q by auto;exact R2].
 - apply in_map. eapply Permutation_in;[exact S|]. apply in_map. apply in_map. apply in_map,G.
 - eapply SetEq_trans;[apply bits_seteq|exact Y].
Qed.
Definition ext_account F x := tally (fun R=>pay4 F R x) (starF x F).
Theorem ext_account_split F x : Regular 4 F -> in_band F -> In x (points F) -> splitb F x=true ->
 600*(Energy.deg F x-14)<=ext_account F x.
Proof.
 intros U BandHyp I E. pose proof I as Support. apply in_points in I as (A&I&J).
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
 assert (L:target_block mode (length C)<=tally (fun R=>pay4 F R x) C).
 { apply (exterior_component _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite X. unfold view.
   destruct (O _ (W _ V)) as [(_&_&H)|(H&_)];[auto|].
   apply filter_In in H as [_ H]. unfold p in B. rewrite B in H;discriminate. }
 assert (N:target_block mode (length D)<=tally (fun R=>pay4 F R x) D).
 { apply (exterior_component _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite Z. unfold view.
   destruct (O _ (W _ V)) as [(H&_)|(_&_&H)];[|auto].
   apply filter_In in H as [_ H]. unfold p in B. rewrite H in B;discriminate. }
 assert (M:Permutation (starF x F) (C++D)) by apply part_perm.
 unfold ext_account,Energy.deg,mass. rewrite (tsum_perm _ _ _ M),tsum_app,(Permutation_length M),app_length.
 assert (B:(length C+length D<=16)%nat).
 { specialize (BandHyp x Support). unfold Energy.deg,mass in BandHyp.
   rewrite (Permutation_length M),app_length in BandHyp;lia. }
 assert (P0:0<=shift mode) by (unfold shift;destruct mode;lia).
 unfold target_block in *.
 destruct (Nat.leb_spec (length C) 6),(Nat.leb_spec 10 (length C)),
          (Nat.leb_spec (length D) 6),(Nat.leb_spec 10 (length D));lia.
Qed.
End Peak.
Print Assumptions ext_account_split.
