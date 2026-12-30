Require Export GridCount.
Import ListNotations. Local Open Scope nat_scope.
Definition host F c d:=filter (fun R=>seedb [c] R || disjointb d R) F.
Lemma in_host F c d R : In R (host F c d) <-> In R F /\ (c=R \/ Disjoint d R).
Proof.
 unfold host;rewrite filter_In,orb_true_iff,seedb_spec,disjointb_correct;simpl;tauto.
Qed.
Lemma cross_point c d x : length c=4 -> width c d=3 -> In x c -> ~In x d ->
 setminus c d=[x].
Proof.
 intros L W H N. assert (Q:In x (setminus c d)) by (apply in_setminus_iff;auto).
 pose proof (split_len c d). unfold width in W.
 destruct (setminus c d) as [|u [|v t]];simpl in *;try lia;intuition congruence.
Qed.
Lemma host_count F a b c d e x y : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 width c d=3 -> In x b -> In x c -> In y d -> In y e ->
 17<=s (host F c d) c x+length (free F b c d e).
Proof.
 intros U L P T X1 X2 Y1 Y2. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&_&BD&_).
 pose proof (cross_point c d x (proj1 (member_size _ _ U _ C)) T X2 (BD _ X1)) as Z.
 assert (Q:incl (miss d F) (cell (host F c d) c [x] ++ high F b x ++ high F e y ++ free F b c d e)).
 { intros R I;apply in_DisjointFrom in I as [I M]. rewrite !in_app_iff.
   destruct (disjointb c R) eqn:V.
   - apply disjointb_correct in V. right.
     destruct (le_dec 3 (width R b)) as [O|O].
     + left. apply (touches_high _ _ _ _ U B X1 I (V x X2)).
       change (3<=ov b R);rewrite (ov_swap b R);[auto|apply (member_size _ _ U _ B)|apply (member_size _ _ U _ I)].
     + right;destruct (le_dec 3 (width e R)) as [G|G].
       * left;exact (touches_high _ _ _ _ U E Y2 I (M y Y1) G).
       * right;apply in_free;repeat split;auto;lia.
   - left. apply cell_in;split;[apply in_host;auto|].
     apply disjointb_false_iff in V as (p&H&K).
     assert (S:forall v, In v (inter c R) -> In v [x]).
     { intros v B1. rewrite <-Z;apply in_inter_iff in B1;apply in_setminus_iff;split;[tauto|].
       intro B2;apply (M v);tauto. }
     split;[exact S|]. intros v [<-|[]].
     specialize (S p ltac:(apply in_inter_iff;auto));destruct S as [->|[]];apply in_inter_iff;auto. }
 pose proof (NoDup_incl_length (NoDup_filter _ (simple _ U)) Q) as Bound.
 rewrite !app_length in Bound. pose proof (floor19 _ U L d D) as M.
 pose proof (ht_cap _ _ _ U B X1). pose proof (ht_cap _ _ _ U E Y2).
 rewrite <-single_length by auto. unfold ct;unfold num,miss,DisjointFrom in M;unfold ht in *;lia.
Qed.
Lemma supported B E R :
 NoDup R -> length R=4 -> Disjoint E B -> width R B=2 -> width E R=2 -> NoDup E ->
 incl R (B++E).
Proof.
 intros N L D P Q W.
 assert (X:NoDup (inter R B++inter E R)).
 { apply cat_nodup;[nd|nd|]. intros z Z1 Z2;sets_in;apply (D z);tauto. }
 assert (Y:incl R (inter R B++inter E R)).
 { apply NoDup_length_incl;[nd|rewrite app_length;unfold width in *;lia|intros z Z;sets_in;tauto]. }
 intros z Z;apply Y in Z;sets_in;tauto.
Qed.
Lemma host_box F a b c d e x : Regular 4 F -> circuit F a b c d e ->
 width c d=3 -> In x b -> In x c ->
 (forall R, In R (free F b c d e) -> width R b=2 /\ width e R=2) ->
 box F (host F c d) (free F b c d e) c x b e.
Proof.
 intros U P T X1 X2 W. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&_&BD&_&_&EB).
 pose proof (cross_point c d x (proj1 (member_size _ _ U _ C)) T X2 (BD _ X1)) as Z.
 assert (I:In c (host F c d)) by (apply in_host;auto).
 assert (J:In (strip x b) (singletons (host F c d) c x)).
 { apply in_DisjointFrom;split;[apply link_in;[apply in_host;auto using Disjoint_sym|auto]|].
   intros t M N;apply in_strip in M,N.
   assert (K:In t (setminus c d)) by (apply in_setminus_iff;split;[tauto|exact (BD t (proj1 N))]).
   rewrite Z in K;simpl in K;intuition congruence. }
 unfold box. split;[auto|]. split;[apply reg_filter,U|].
 split;auto. split;auto. split;auto. split;auto. split;auto. split;auto.
 split;[apply NoDup_filter,NoDup_filter,simple,U|].
 split;[intros R K;apply in_free in K;tauto|]. split.
 - intros R K. destruct (W _ K) as [V Y]. apply in_free in K as (K&_&K1&_).
   destruct (member_size _ _ U _ K) as [L N]. split;[exact (K1 x X2)|].
   split;auto. apply supported;auto. apply (member_size _ _ U _ E).
 - intros S M. destruct (restore _ _ _ _ M) as (Q&V&V1&V2).
   apply in_host in V1 as [V1 [V3|V3]].
   + destruct M as (G&K&K1). apply in_DisjointFrom in K as [K _].
     destruct (positive_row _ _ _ (Lx_reg x _ (reg_filter 4 F (fun R=>seedb [c] R || disjointb d R) U)) K) as (p&H).
     apply (proj2 K1) in H. exfalso. apply (Q p);[rewrite V3;apply V2;auto|auto].
   + split.
     * exists V;split;auto. split;[apply V2;auto|intros z Z1;apply V2;auto].
     * intros R K G. apply in_free in K as (K&K1&K2&_).
       apply (triangle _ U R d V K D V1 (@Disjoint_sym _ _ K1) V3).
       intros z Q1 Q2;apply V2 in Q1 as [->|Q1];[apply (K2 _ X2 Q2)|apply (G _ Q1 Q2)].
Qed.
