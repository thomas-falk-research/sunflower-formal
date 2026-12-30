Require Export MustTip.
Import ListNotations. Local Open Scope nat_scope.
Lemma single_ceiling F a b c d e x : thin5 F a b c d e -> large F b x ->
 In x a /\ s F b x<10.
Proof.
 intros H G.
 assert (Q:(~In x a \/ 10<=s F b x) -> False).
 2:{ destruct (in_dec Nat.eq_dec x a);[split;auto;lia|tauto]. }
 intro K. pose proof (tips_in _ _ _ _ _ _ _ H G K) as I.
 destruct (tips_shape _ _ _ _ _ _ (proj1 H)) as (v&t&w&V&T&VC&VD&TD&WD&N).
 unfold tips in I;rewrite V,T in I.
 destruct (split_design _ _ _ v t w G ltac:(apply I;simpl;auto) ltac:(apply I;simpl;auto)
   ltac:(apply I;simpl;auto) ltac:(congruence) ltac:(congruence) N)
   as (l&P&L&J&Z).
 destruct (expand_one _ _ _ _ G P) as (r&R&W&X&M&Y).
 pose proof G as (_&_&X1&_). destruct (avoid_cd _ _ _ _ _ _ _ H G) as [A1 A2].
 pose proof (proj1 H) as (U&O&_).
 destruct (circuit_members _ _ _ _ _ _ O) as (A&B&C&D&E).
 destruct O as (_&_&bd&_).
 assert (DR:~Disjoint d r).
 { intro H1;destruct Z;[apply (H1 _ TD)|apply (H1 _ WD)];auto. }
 assert (AR:Disjoint a r).
 { destruct (proj2 H _ R) as [S|[S|[S|S]]];auto;exfalso.
   - apply (S _ X1 X).
   - apply (S _ VC (M _ L)).
   - apply DR,S. }
 pose proof (need_two _ _ _ _ _ _ _ (proj1 H) R W AR) as R2.
 assert (I1:incl (inter d r) (inter [t;w] l)).
 { intros z S;apply in_inter_iff in S as [ZD ZR].
   destruct (Y _ ZR) as [->|ZL];[exfalso;apply (bd _ X1 ZD)|].
   apply in_inter_iff;split;auto. rewrite <-T;apply in_setminus_iff;split;auto.
   intro ZC;apply (A1 z);[apply in_inter_iff;auto|apply (support_in _ _ _ _ P);auto]. }
 assert (I2:incl [t;w] (inter d r)).
 { apply NoDup_length_incl;[|exact R2|].
   - apply inter_NoDup,(member_size _ _ U _ D).
   - intros z S;apply I1,in_inter_iff in S;tauto. }
 assert (I3:incl [t;w] l) by (intros z S;apply I2,I1,in_inter_iff in S;tauto).
 exfalso;destruct J;[apply H0|apply H0];apply I3;simpl;auto.
Qed.
Theorem thin_bound F a b c d e : thin5 F a b c d e -> length (Meeting b F)<=47.
Proof.
 intro H. pose proof (proj1 H) as (U&O&(AB&_)&_).
 destruct (circuit_members _ _ _ _ _ _ O) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U O) as (_&Z&_).
 rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in Z.
 destruct Z as (x&X&Y). apply row47;auto.
 exists x;split;auto;intros y J.
 destruct (le_dec (s F b y) 8);[destruct Nat.eq_dec;lia|].
 destruct (single_ceiling _ _ _ _ _ _ y H ltac:(unfold large;auto;repeat first [assumption|split|lia])) as [V L].
 assert (T:In y [x]) by (apply (proj1 (one_meet _ _ _ AB X Y)),in_inter_iff;auto).
 destruct T as [->|[]];destruct Nat.eq_dec;lia.
Qed.
