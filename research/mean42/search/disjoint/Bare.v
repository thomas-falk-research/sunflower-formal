Require Export Tip SplitPair Row47.
Import ListNotations. Local Open Scope nat_scope.
Definition thin5 F a b c d e := corner5 F a b c d e /\
 forall r, In r F -> Disjoint a r \/ Disjoint b r \/ Disjoint c r \/ Disjoint d r.
Lemma need_two F a b c d e r : corner5 F a b c d e -> In r F ->
 width b r=1 -> Disjoint a r -> 2<=width d r.
Proof.
 intros H R W X. pose proof H as (U&P&(AB&BC&CD&DE&EA)&N).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (I&ac&bd&ce&da&eb).
 destruct (le_dec 2 (width d r));auto.
 assert (V:width d r=1).
 { pose proof (triangle _ U _ _ _ D A R da X) as Y.
   pose proof (hit_width r d Y) as G;rewrite (width_sym _ _ _ U R D) in G;lia.  }
 destruct (disjointb e r) eqn:J.
 - apply disjointb_correct in J.
   assert (Q:circuit F a b r d e).
   { split;[intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];auto|auto 8 using Disjoint_sym]. }
   exfalso;apply (no_low5 _ _ _ _ _ _ Q N);unfold sides.
   rewrite (width_sym _ _ _ U R D),AB,W,V,DE,EA;auto.
 - destruct (tip _ _ _ _ _ _ H) as (t&T&Y&Z).
   destruct (Z _ X ltac:(rewrite <-disjointb_correct;congruence)) as [G K].
   assert (M:~Disjoint b r).
   { intro M. unfold width in W. destruct (inter b r) as [|u l] eqn:S;try discriminate.
     assert (V1:In u (inter b r)) by (rewrite S;left;auto).
     apply in_inter_iff in V1;apply (M u);tauto. }
   exfalso. apply (Link23.three_sunflower _ (proj2 (proj2 U)) d e r [t] D E R).
   + intros [P _]. assert (O:incl d (inter d e)) by (intros i J1;apply in_inter_iff;auto).
     destruct (member_size _ _ U _ D) as [L Q].
     pose proof (NoDup_incl_length Q O);unfold width in DE;lia.
   + intros [_ P]. apply M;intros z S L;apply (bd _ S (P _ L)).
   + intros [_ P]. apply M;intros z S L;apply (eb _ (P _ L) S).
   + apply one_meet;auto.
   + apply one_meet;auto.
   + apply one_meet;auto.
Qed.
Lemma support_away F b x : Disjoint b (supp F b x).
Proof.
 intros z I J. apply in_points in J as (r&R&T).
 destruct (restore F b x r) as [D _];[exists r;split;auto;apply SetEq_refl|exact (D _ I T)].
Qed.
Lemma takes_one F b x r : In r F -> width b r=1 -> In x b -> In x r ->
 incl (setminus r b) (supp F b x).
Proof.
 intros I M X Y. pose proof (proj1 (one_meet _ _ _ M X Y)) as V.
 intros z J;apply in_setminus_iff in J as [Z L].
 apply in_points;exists (strip x r);split;[|apply in_strip;intuition congruence].
 apply in_DisjointFrom;split;[apply link_in;auto|].
 intros q S T;apply in_strip in S,T. specialize (V q ltac:(apply in_inter_iff;tauto)).
 simpl in V;intuition congruence.
Qed.
Lemma expand_one F b x l : large F b x -> present (singletons F b x) l ->
 exists r,In r F /\ width b r=1 /\ In x r /\ incl l r /\ (forall y,In y r -> y=x \/ In y l).
Proof.
 intros (U&B&X&_) P. destruct (restore _ _ _ _ P) as (D&r&R&K).
 exists r;split;auto. split.
 - assert (Y:SetEq (inter b r) [x]).
   { apply equiv;intro y;rewrite in_inter_iff,K;simpl.
     specialize (D y);intuition congruence. }
   exact (same_len (inter b r) [x] (@inter_NoDup _ _ (proj2 (member_size _ _ U _ B)))
     ltac:(repeat constructor;simpl;tauto) (proj1 (equiv _ _) Y)).
 - split;[apply K;auto|]. split;[intros y I;apply K;auto|intro y;apply K].
Qed.
Lemma pair_one F b x u v : large F b x -> In u (supp F b x) -> In v (supp F b x) -> u<>v ->
 exists r,In r F /\ width b r=1 /\ In x r /\ In u r /\ In v r /\
 (forall y,In y r -> y=x \/ In y (supp F b x)).
Proof.
 intros H I J N. destruct (proj1 (all_pairs _ _ _ [u;v] H
   ltac:(repeat constructor;simpl;intuition congruence) eq_refl
   ltac:(intros y [<-|[<-|[]]];auto))) as (z&_&P).
 destruct (expand_one _ _ _ _ H P) as (r&R&W&X&V&K).
 exists r;split;auto;split;auto;split;auto;split;[apply V;simpl;auto|].
 split;[apply V;simpl;auto|]. intros y Y;apply K in Y;destruct Y;auto.
 right;apply (support_in _ _ _ _ P);auto.
Qed.
Lemma touches_a F a b c d e x : corner5 F a b c d e -> large F b x ->
 exists y,In y a /\ In y (supp F b x).
Proof.
 intros H G. pose proof H as (U&P&(AB&BC&_)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 pose proof G as (_&_&X&_). destruct (member_size _ _ U _ A) as (LA&NA).
 destruct (member_size _ _ U _ D) as (LD&ND).
 destruct (in_dec Nat.eq_dec x a) as [Y|Y].
 - rewrite (width_sym _ _ _ U A B) in AB.
   pose proof (takes_one _ _ _ _ A AB X Y) as T.
   pose proof (split_len a b) as L. rewrite (width_sym _ _ _ U B A) in AB.
   unfold width in AB. destruct (setminus a b) as [|z l] eqn:J;[simpl in L;lia|].
   exists z;split;[|apply T;left;auto]. assert (Z:In z (setminus a b)) by (rewrite J;left;auto).
   apply in_setminus_iff in Z;tauto.
 - set (S:=supp F b x).
   assert (L:2<=length (setminus S d)).
   { pose proof (split_len S d).
     assert (I:incl (inter S d) d) by (intros z Z;apply in_inter_iff in Z;tauto).
     pose proof (NoDup_incl_length (@inter_NoDup S d (points_NoDup _)) I).
     unfold S in *;pose proof (six_points _ _ _ G);lia. }
   assert (N:NoDup (setminus S d)) by (apply NoDup_filter,points_NoDup).
   destruct (setminus S d) as [|u [|v l]] eqn:K;try (simpl in L;lia).
   assert (J:In u (setminus S d) /\ In v (setminus S d)) by (rewrite K;simpl;auto).
   rewrite !in_setminus_iff in J;destruct J as [[I1 I2] [J1 J2]].
   inversion N as [|? ? Q ?];subst.
   destruct (pair_one _ _ _ u v G I1 J1 ltac:(intro;subst;apply Q;left;auto)) as (r&R&W&T&Z1&Z2&M).
   destruct (disjointb a r) eqn:V.
   + apply disjointb_correct in V. pose proof (need_two _ _ _ _ _ _ _ H R W V) as W1.
     rewrite (width_sym _ _ _ U D R) in W1.
     assert (NN:NoDup [x;u;v]).
     { pose proof (support_away F b x x X) as NX. unfold S in *.
       repeat constructor;simpl in Q |- *;intuition congruence. }
     assert (II:incl [x;u;v] (setminus r d)).
     { intros z [<-|[<-|[<-|[]]]];apply in_setminus_iff;split;auto;exact (bd _ X). }
     pose proof (NoDup_incl_length NN II) as W2;cbn [length] in W2.
     pose proof (split_len r d);destruct (member_size _ _ U _ R) as (LR&_);unfold width in W1;lia.
   + apply disjointb_false_iff in V as (y&YA&YR). exists y;split;auto.
     destruct (M _ YR);congruence || assumption.
Qed.
