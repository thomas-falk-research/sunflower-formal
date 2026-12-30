Require Export Bare.
Import ListNotations. Local Open Scope nat_scope.
Definition tips b c d := setminus (setminus c d) b ++ setminus d c.
Lemma tips_shape F a b c d e : corner5 F a b c d e ->
 exists v t w, setminus (setminus c d) b=[v] /\ setminus d c=[t;w] /\
 In v c /\ ~In v d /\ In t d /\ In w d /\ t<>w.
Proof.
 intros (U&P&(_&BC&CD&_)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&_).
 destruct (member_size _ _ U _ C) as (L1&N1),(member_size _ _ U _ D) as (L2&N2).
 assert (K:SetEq (inter (setminus c d) b) (inter c b)).
 { apply equiv;intro z;rewrite !in_inter_iff,in_setminus_iff.
   specialize (bd z);tauto. }
 assert (W:width (setminus c d) b=1).
 { rewrite (width_sym _ _ _ U B C) in BC. rewrite <-BC;apply same_len;[nd|nd|apply equiv,K]. }
 assert (J:width d c=2) by (rewrite (width_sym _ _ _ U D C);auto).
 pose proof (split_len c d);pose proof (split_len d c);pose proof (split_len (setminus c d) b).
 unfold width in *. assert (N:NoDup (setminus d c)) by nd.
 destruct (setminus (setminus c d) b) as [|v [|z h]] eqn:V;cbn [length] in *;try lia.
 destruct (setminus d c) as [|t [|w [|z h]]] eqn:T;cbn [length] in *;try lia.
 assert (I:In v (setminus (setminus c d) b)) by (rewrite V;simpl;auto).
 assert (R:In t (setminus d c) /\ In w (setminus d c)) by (rewrite T;simpl;auto).
 rewrite !in_setminus_iff in I,R. inversion N;subst.
 exists v,t,w;repeat split;try tauto;intro;subst;intuition.
Qed.
Lemma tips_nd F a b c d e : corner5 F a b c d e -> NoDup (tips b c d) /\ length (tips b c d)=3.
Proof.
 intro H. destruct (tips_shape _ _ _ _ _ _ H) as (v&t&w&V&T&I&N&J&K&Q).
 unfold tips;rewrite V,T;split;[repeat constructor;simpl;intuition congruence|auto].
Qed.
Lemma avoid_cd F a b c d e x : thin5 F a b c d e -> large F b x ->
 Disjoint (inter c d) (supp F b x) /\ ~In x c.
Proof.
 intros (H&Y) G. pose proof H as (U&P&(_&BC&CD&_)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&_).
 pose proof G as (_&_&X&_).
 destruct (touches_a _ _ _ _ _ _ _ H G) as (u&I&J).
 assert (V:Disjoint (inter c d) (supp F b x)).
 { intros v W Z;apply in_inter_iff in W as [M N].
   destruct (pair_one _ _ _ _ _ G J Z ltac:(intro;subst;apply (ac _ I M))) as (r&R&_&L&T&K&_).
   destruct (Y _ R) as [Y1|[Y1|[Y1|Y1]]];[apply (Y1 _ I T)|apply (Y1 _ X L)|apply (Y1 _ M K)|apply (Y1 _ N K)]. }
 split;auto. intro K. pose proof (takes_one _ _ _ _ C BC X K) as T.
 assert (L:exists z,In z (inter c d)).
 { unfold width in CD;destruct (inter c d);[discriminate|eexists;left;auto]. }
 destruct L as (z&Z);apply (V _ Z),T,in_setminus_iff;apply in_inter_iff in Z;split;[tauto|].
 intro J1;apply (bd z J1);tauto.
Qed.
Lemma avoidance F a b c d e x l : thin5 F a b c d e -> large F b x ->
 present (singletons F b x) l -> Disjoint (tips b c d) l -> In x a /\ incl l a.
Proof.
 intros H G P Z.
 destruct (avoid_cd _ _ _ _ _ _ _ H G) as [J K].
 destruct (expand_one _ _ _ _ G P) as (r&R&W&X&I&Y).
 pose proof (support_in _ _ _ _ P) as S.
 pose proof (proj1 H) as (U&Q&_). destruct Q as (_&_&bd&_).
 pose proof G as (_&_&X1&_).
 assert (M:Disjoint d r).
 { intros z A B. destruct (Y _ B) as [->|L];[exact (bd _ X1 A)|].
   destruct (in_dec Nat.eq_dec z c) as [C|C].
   - apply (J z);[apply in_inter_iff;auto|auto].
   - apply (Z z);[apply in_or_app;right;apply in_setminus_iff;auto|auto]. }
 assert (N:Disjoint c r).
 { intros z A B. destruct (Y _ B) as [->|L];[contradiction|].
   apply (Z z);[apply in_or_app;left;rewrite !in_setminus_iff;repeat split;auto|auto].
   - intro D;apply (M _ D B).
   - intro D;apply (support_away F b x _ D (S _ L)). }
 destruct (miss_cd _ _ _ _ _ _ _ (proj1 H) R N M);[subst;auto|lia].
Qed.
