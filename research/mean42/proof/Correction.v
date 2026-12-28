(** Balance the adjustments over all occurrences of a fixed neighbour y.
    The same y must be used throughout the component. *)
Require Export Across Increments.
Import ListNotations. Local Open Scope Z_scope.
Definition at_slot (y b c d:nat) a e g i j k :=
 if Nat.eqb y d then fix3 a e g i j k else
 if Nat.eqb y c then fix3 a g e i k j else
 if Nat.eqb y b then fix3 e g a j k i else 0.
Definition bump F R x y b c d :=
 at_slot y b c d (pigment F R b) (pigment F R c) (pigment F R d)
  (pair F R x b) (pair F R x c) (pair F R x d).
Definition bonus F R x y :=
 if splitb F x then
   match strip x (sorted_by (splitb F) R) with
   | [b;c;d] => bump F R x y b c d
   | _=>0 end
 else 0.
Lemma bonus_cap F R x y : bonus F R x y<=14.
Proof.
 unfold bonus. destruct (splitb F x);[|lia].
 destruct (strip x (sorted_by (splitb F) R)) as [|b [|c [|d [|e P]]]];try lia.
 unfold bump,at_slot. destruct (Nat.eqb y d),(Nat.eqb y c),(Nat.eqb y b);try lia;apply Z.le_min_l.
Qed.
Definition sample D y b c d :=
 let Y:=[b;c;d] in
 at_slot y b c d (rowmask (ink D Y [c;d])) (rowmask (ink D Y [b;d])) (rowmask (ink D Y [b;c]))
    (ct D Y [b]) (ct D Y [c]) (ct D Y [d]).
Definition entry_fix D y A :=
 match A with [b;c;d]=>sample D y b c d | _=>0 end.
Definition audit_fix K :=
 let D:=fam K in
 forallb (fun y=>0<=?tally (entry_fix D y) D) (points D) &&
 forallb (fun A=>forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then forallb (fun y=>entry_fix D y A=?sample D y b c d) A
   else true) A) A) A) D.
Lemma audited_fix : forallb audit_fix catalogue=true.
Proof. exact (eq_refl true <: forallb audit_fix catalogue=true). Qed.
Lemma outside_fix D y A : ~In y A -> entry_fix D y A=0.
Proof.
 destruct A as [|b [|c [|d [|z P]]]];try reflexivity.
 unfold entry_fix,sample,at_slot. simpl In. destruct (Nat.eqb_spec y d),(Nat.eqb_spec y c),(Nat.eqb_spec y b);intuition congruence.
Qed.
Lemma fix_book K y : In K catalogue ->
 0<=tally (entry_fix (fam K) y) (fam K) /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> entry_fix (fam K) y A=sample (fam K) y b c d.
Proof.
 intro I. pose proof audited_fix as P. rewrite forallb_forall in P.
 specialize (P _ I). apply andb_true_iff in P as [P W]. split.
 - destruct (in_dec Nat.eq_dec y (points (fam K))) as [J|J].
   + rewrite forallb_forall in P. apply Z.leb_le,P,J.
   + rewrite (tally_const _ _ 0);[lia|]. intros A L. apply outside_fix. intro H.
     apply J,in_points. exists A;auto.
 - intros A b c d J Q. destruct (in_dec Nat.eq_dec y A) as [L|L].
   2:{ rewrite outside_fix by auto. symmetry. change (entry_fix (fam K) y [b;c;d]=0).
       apply outside_fix. intro H;apply L,(proj2 Q),H. }
   rewrite forallb_forall in W;specialize (W _ J).
   rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
   rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
   rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
   rewrite (proj2 (seteqf_correct _ _) Q),forallb_forall in W. apply Z.eqb_eq,W,L.
Qed.
Lemma sample_agrees y F R a b c d D g h :
 Regular 4 F -> In R F -> Frame R a b c d -> (forall x:nat,g(h x)=x) ->
 chart F R a D h [h b;h c;h d] ->
 sample D (h y) (h b) (h c) (h d) = bump F R a y b c d.
Proof.
 intros U I H Z C. frame_split H. unfold sample. cbv zeta.
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)).
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 apply SetEq_mask in B1,B2,B3. rewrite B1,B2,B3. unfold bump,at_slot,fix3,pattern.
 assert (E:forall i j,Nat.eqb (h i) (h j)=Nat.eqb i j).
 { intros i j. apply boolProp;rewrite !Nat.eqb_eq;split;[intro L;rewrite <-(Z i),<-(Z j),L;auto|congruence]. }
 rewrite !E.
 rewrite !(nz_relabel h g Z),!(mask_relabel h g Z). reflexivity.
Qed.
Theorem correction F x y C : Regular 4 F -> splitb F x=true ->
 incl C (starF x F) -> PB 3 (map (strip x) C) ->
 (forall R, In R C -> view F R x=map (strip x) C) ->
 0 <= tally (fun R=>bonus F R x y) C.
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
 destruct (fix_book K (h y) E) as [V W].
 eapply Z.le_trans;[exact V|]. apply Z.eq_le_incl.
 unfold fam at 2.
 rewrite <- (tsum_perm (entry_fix (fam K) (h y)) _ _ (Permutation_map bits S)).
 unfold rmapF,H. rewrite !tally_image. apply sum_same. intros R G.
 destruct (proj1 (filter_In _ _ _) (J _ G)) as (M&X). apply memb_true_iff in X.

 pose proof (part_perm (splitb F) R) as P0. fold (sorted_by (splitb F) R) in P0.
 destruct (member_size _ _ U R M) as [L0 N0]. pose proof (Permutation_length P0) as G0.
 pose proof (Permutation_in _ P0 X) as V0.
 destruct (strip_info _ _ (Permutation_NoDup P0 N0) V0) as [ND E0].
 unfold bonus. rewrite T.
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
 - apply (sample_agrees y _ _ _ _ _ _ _ g _ U M F1 Z).
   apply (mk_chart _ _ _ _ g);[auto|rewrite Q by auto;apply P|apply template,E|auto|auto|
    rewrite Q by auto;exact R1|rewrite Q by auto;exact R2].
 - apply in_map. eapply Permutation_in;[exact S|]. apply in_map. apply in_map. apply in_map,G.
 - eapply SetEq_trans;[apply bits_seteq|exact Y].
Qed.
Print Assumptions correction.
