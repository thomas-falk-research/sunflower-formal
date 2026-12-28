Require Export Lift.
Import ListNotations. Local Open Scope Z_scope.

Definition token j := 13+5*sign j+lift sign j.
Lemma token_sum L : pairsum token L =
  8*mass L*mass L+10*ordered L+pairsum (lift sign) L.
Proof.
 assert (H:forall A, tally (kernel token A) L =
    13*mass L+5*tally (kernel sign A) L+tally (kernel (lift sign) A) L).
 { intro A. unfold kernel,token,mass. induction L;cbn [tally length];[reflexivity|].
   rewrite Nat2Z.inj_succ. lia. }
 assert (X:forall U, tally (fun A=>tally (kernel token A) L) U =
   13*mass L*mass U+5*tally (fun A=>tally (kernel sign A) L) U+
   tally (fun A=>tally (kernel (lift sign) A) L) U).
 { intro U. induction U as [|A U IH];[unfold mass;cbn;lia|].
   cbn [tally]. rewrite H,IH. unfold mass. cbn [length]. rewrite Nat2Z.inj_succ. ring. }
 unfold pairsum at 1. rewrite X. fold (pairsum sign L). rewrite sign_sum.
 unfold pairsum. ring.
Qed.
Lemma second_layer L : Regular 3 L -> pairsum (lift sign) L<=0.
Proof.
 intro U. rewrite (lift_exact 3) by assumption.
 transitivity (mass (points L)*0);[|lia]. apply sum_below. intros x J.
 assert (V:Regular 2 (Lx x L)) by (exact (reg_link _ _ [x] U ltac:(repeat constructor;auto))).
 pose proof (mantel 1 _ V). rewrite sign_sum. nia.
Qed.
Lemma even_order n F : Regular (S n) F -> exists p,ordered F=2*p.
Proof.
 induction F as [|X F IH];intro U;[exists 0;reflexivity|].
 pose proof (SetNoDup_NoDup (proj1 (proj2 U))) as N.
 destruct (IH (reg_sub _ _ F U (ltac:(inversion N;auto)) (incl_tl _ (incl_refl _)))) as (p&W).
 exists (mass (miss X F)+p). unfold ordered in *. cbn [tally]. rewrite add_column,W.
 assert (D:disjointb X X=false).
 { apply Bool.not_true_iff_false;rewrite disjointb_correct. destruct (positive_row _ _ _ U (in_eq _ _)) as (x&I).
   intro H;apply (H x I I). }
 assert (E:miss X (X::F)=miss X F) by (unfold miss,DisjointFrom;cbn [filter];rewrite D;auto).
 rewrite E. ring.
Qed.
Definition singles d m := Z.min (2*(d*m/2)) (2*m*(d-m)).
Definition budget d m := 4*d*d + 5*singles d m.
Definition credit F x := budget (deg F x) (peakZ F x).
Lemma singles_upper L : Regular 3 L ->
  ordered L <= singles (mass L) (Z.of_nat (peak L)).
Proof.
 intro U. apply Z.min_glb.
 - destruct (even_order 2 _ U) as (p&H).
   assert (Q:ordered L<=mass L*Z.of_nat (peak L)).
   { destruct L as [|A G] eqn:K;[reflexivity|]. rewrite <-K in *.
     destruct (choose_win L ltac:(rewrite K;discriminate)) as [Y W].
     rewrite (peak_eq _ _ W). apply charge_ceiling;[assumption|apply incl_refl]. }
   rewrite H. apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.div_le_lower_bound;nia.
 - pose proof (mantel 2 L U). nia.
Qed.
Lemma token_upper F x : Regular 4 F ->
 pairsum token (Lx x F) <= 2*credit F x.
Proof.
 intro U. pose proof (Lx_reg x F U) as V. pose proof (singles_upper _ V).
 pose proof (second_layer _ V).
 rewrite token_sum. unfold credit,deg,budget,peakZ,mx.
 assert (He:mass (Lx x F) = mass (starF x F)) by (unfold mass;rewrite Lx_eq,map_length;auto).
 rewrite <-He. lia.
Qed.
Lemma token_row F A : Regular 4 F -> In A F ->
  18*mass (Meeting A F)+2 <= tally (kernel (lift token) A) F.
Proof.
 intros U I. destruct (member_size _ _ U A I) as [S N].
 assert (K:forall L, 18*mass (Meeting A L)+2*Z.of_nat (ct L A A) <=
    tally (kernel (lift token) A) L).
 { intro L. induction L as [|B L IH];[reflexivity|].
   rewrite cnt_cons. unfold mass,Meeting in *. cbn [tally filter]. unfold kernel at 1.
   pose proof (NoDup_incl_length (@inter_NoDup A B N) (@inter_Subset_l A B)) as E.
   destruct (face A A B) eqn:Q.
   - apply face_spec in Q.
     pose proof (length_seteq_NoDup _ _ (@inter_NoDup A B N) N Q) as D.
     rewrite D,S. change (lift token 4) with 20. change (bit true) with 1%nat.
     destruct (negb (disjointb A B));cbn [length];lia.
   - change (bit false) with 0%nat. destruct (disjointb A B) eqn:M.
     + apply disjointb_correct in M. rewrite (@Disjoint_inter_empty _ _ M).
       change (lift token (length (@nil nat))) with 0. cbn [negb]. lia.
     + apply disjointb_false_iff in M as (x&J&G).
       assert (X:In x (inter A B)) by (apply in_inter_iff;auto).
       assert (D:18<=lift token (length (inter A B))).
       { destruct (inter A B) as [|a [|b [|c [|d [|e r]]]]];[contradiction| | | | |cbn in E;lia];
         vm_compute;discriminate || reflexivity. }
       cbn [negb length]. lia. }
 specialize (K F). rewrite (full_ct _ _ U I) in K. lia.
Qed.
Theorem global_dual F : Regular 4 F ->
  9*total_meetings F + mass F <= tally (credit F) (points F).
Proof.
 intro U.
 assert (V:18*total_meetings F+2*mass F<=pairsum (lift token) F).
 { unfold total_meetings,pairsum.
   assert (G:forall L,incl L F -> 18*tally (fun R=>mass (Meeting R F)) L +2*mass L <=
     tally (fun A=>tally (kernel (lift token) A) F) L).
   { induction L as [|A L IH];intros J;[reflexivity|].
     specialize (IH (fun x I=>J _ (or_intror I))). pose proof (token_row _ _ U (J A (in_eq _ _))).
     cbn [tally]. unfold mass in *. cbn [length]. lia. }
   apply G,incl_refl. }
 rewrite (lift_exact 4 _ _ U) in V.
 assert (K:forall P,tally (fun x=>pairsum token (Lx x F)) P<=2*tally (credit F) P).
 { induction P as [|x P IH];[reflexivity|]. pose proof (token_upper F x U). cbn [tally]. lia. }
 specialize (K (points F)). lia.
Qed.
Check global_dual. Print Assumptions global_dual.
