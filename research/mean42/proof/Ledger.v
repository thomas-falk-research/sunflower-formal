Require Export Rates.
Import ListNotations. Local Open Scope Z_scope.

Definition sorted_by (f:nat->bool) R :=
 filter f R ++ filter (fun x=>negb (f x)) R.
Definition quote F R a b c d :=
 fee3 (pigment F R b) (pigment F R c) (pigment F R d)
    (pair F R a b) (pair F R a c) (pair F R a d).
Definition fee F f R x :=
 if f x:bool then
   match strip x (sorted_by f R) with
   | [b;c;d] => quote F R x b c d
   | _=> -720
   end
 else -174.
Lemma fee_bound F f R x : fee F f R x<=120.
Proof.
 unfold fee. destruct (f x);[|lia].
 destruct (strip x (sorted_by f R)) as [|b [|c [|d [|z P]]]];try lia.
 apply Z.le_min_l.
Qed.
Lemma quote_exists F f R x : Regular 4 F -> In R F -> In x R -> f x=true ->
 exists b c d, Frame R x b c d /\ fee F f R x=quote F R x b c d.
Proof.
 intros U I X T. pose proof (part_perm f R) as P. fold (sorted_by f R) in P.
 destruct (member_size _ _ U R I) as [L N]. pose proof (Permutation_length P) as G.
 pose proof (Permutation_NoDup P N) as K.
 pose proof (Permutation_in _ P X) as V.
 destruct (strip_info _ _ K V) as [ND E].
 unfold fee. rewrite T.
 destruct (strip x (sorted_by f R)) as [|b [|c [|d [|z W]]]] eqn:Z;try (cbn [length] in E;lia).
 exists b,c,d. split;[|auto]. split.
 - constructor;auto. rewrite <-Z,in_strip. tauto.
 - rewrite <-Z. split;intros y J.
   + apply (Permutation_in _ P) in J. destruct (Nat.eq_dec x y);[left;auto|right;apply in_strip;split;congruence].
   + eapply Permutation_in;[apply Permutation_sym;exact P|].
     destruct J as [<-|J];[auto|apply in_strip in J;tauto].
Qed.
Definition basis D b c d :=
 let Y:=[b;c;d] in
 fee3 (rowmask (ink D Y [c;d])) (rowmask (ink D Y [b;d])) (rowmask (ink D Y [b;c]))
    (ct D Y [b]) (ct D Y [c]) (ct D Y [d]).
Definition entry_cost D A :=
 match A with [b;c;d]=>basis D b c d | _=> -720 end.
Definition allowance n := 240*(Z.of_nat n-7).
Definition audit_block K :=
 let D:=fam K in
 (allowance (length K)<=?tally (entry_cost D) D) &&
 forallb (fun A=>forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then entry_cost D A=?basis D b c d else true) A) A) A) D.
Lemma audited : forallb audit_block catalogue=true.
Proof. exact (eq_refl true <: forallb audit_block catalogue=true). Qed.
Lemma book K : In K catalogue ->
 allowance (length K)<=tally (entry_cost (fam K)) (fam K) /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> entry_cost (fam K) A=basis (fam K) b c d.
Proof.
 intro I. pose proof audited as P. rewrite forallb_forall in P.
 specialize (P _ I). apply andb_true_iff in P as [P W]. split;[apply Z.leb_le,P|].
 intros A b c d J Q.
 rewrite forallb_forall in W;specialize (W _ J).
 rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
 rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
 rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
 rewrite (proj2 (seteqf_correct _ _) Q) in W. apply Z.eqb_eq,W.
Qed.
Lemma basis_agrees F R a b c d D g h :
 Regular 4 F -> In R F -> Frame R a b c d -> (forall x:nat,g(h x)=x) ->
 chart F R a D h [h b;h c;h d] ->
 basis D (h b) (h c) (h d) = quote F R a b c d.
Proof.
 intros U I H Z C. frame_split H. unfold basis. cbv zeta.
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)).
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 apply SetEq_mask in B1,B2,B3. rewrite B1,B2,B3. unfold fee3,pattern.
 rewrite !(nz_relabel h g Z),!(mask_relabel h g Z). reflexivity.
Qed.
Theorem component F f x C : Regular 4 F -> f x=true ->
 incl C (starF x F) -> PB 3 (map (strip x) C) ->
 (forall R, In R C -> view F R x=map (strip x) C) ->
 allowance (length C) <= tally (fun R=>fee F f R x) C.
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
 destruct (book K E) as [V W]. unfold H in D. rewrite map_length in D. rewrite <-D.
 eapply Z.le_trans;[exact V|]. apply Z.eq_le_incl.
 unfold fam at 2.
 rewrite <- (tsum_perm (entry_cost (fam K)) _ _ (Permutation_map bits S)).
 unfold rmapF,H. rewrite !tally_image. apply sum_same. intros R G.
 destruct (proj1 (filter_In _ _ _) (J _ G)) as (M&X). apply memb_true_iff in X.
 destruct (quote_exists _ _ _ _ U M X T) as (b&c&d&F1&L). rewrite L.
 assert (Y:SetEq (rmap h (strip x R)) [h b;h c;h d]) by
  (exact (SetEq_map h _ _ (frame_peel _ _ _ _ _ F1))).
 rewrite (W _ (h b) (h c) (h d)).
 - apply (basis_agrees _ _ _ _ _ _ _ g _ U M F1 Z).
   apply (mk_chart _ _ _ _ g);[auto|rewrite Q by auto;apply P|apply template,E|auto|auto|
    rewrite Q by auto;exact R1|rewrite Q by auto;exact R2].
 - apply in_map. eapply Permutation_in;[exact S|]. apply in_map. apply in_map. apply in_map,G.
 - eapply SetEq_trans;[apply bits_seteq|exact Y].
Qed.
Print Assumptions component.
