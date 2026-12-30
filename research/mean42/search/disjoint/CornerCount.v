Require Export Choice7.
Import ListNotations. Local Open Scope nat_scope.
Lemma three_limit F t : Regular 4 F -> NoDup t -> length t=3 ->
 length (filter (containsb t) F)<=2.
Proof.
 intros U N L. exact (@top_link_degree_at_most_two 4 F t ltac:(lia) (proj1 U)
 (proj1 (proj2 U)) N L (proj2 (proj2 U))).
Qed.
Lemma shared F s t r k : Regular 4 F -> In s F -> In t F -> In r F ->
 s<>t -> NoDup k -> length k=3 -> incl k s -> incl k t -> incl k r -> r=s \/ r=t.
Proof.
 intros U S T R D N L a b c.
 destruct (list_eq_dec Nat.eq_dec r s),(list_eq_dec Nat.eq_dec r t);auto.
 assert (J:incl [s;t;r] (filter (containsb k) F)).
 { intros z [<-|[<-|[<-|[]]]];apply filter_In;rewrite containsb_true_iff;auto. }
 assert (NN:NoDup [s;t;r]) by (repeat constructor;simpl;intuition congruence).
 pose proof (NoDup_incl_length NN J).
 pose proof (three_limit _ _ U N L);simpl in H;lia.
Qed.
Lemma fills3 F s t r : Regular 4 F -> In s F -> width s t=1 ->
 Disjoint t r -> 3<=width s r -> incl (setminus s t) r.
Proof.
 intros U I W D H. destruct (member_size _ _ U _ I) as (L&N).
 assert (J:incl (inter s r) (setminus s t)).
 { intros z X;apply in_inter_iff in X;apply in_setminus_iff;split;[tauto|].
   intro K;apply (D z);tauto. }
 assert (E:SetEq (inter s r) (setminus s t)).
 { apply Subset_eq_length_SetEq;[nd|auto|].
   pose proof (NoDup_incl_length (@inter_NoDup _ _ N) J).
   pose proof (split_len s t);unfold width in *;lia. }
 intros z X;apply (proj2 E) in X;apply in_inter_iff in X;tauto.
Qed.
Lemma ae_only F a b c d e r : corner5 F a b c d e -> In r F ->
 (incl (setminus a b) r \/ incl (setminus e d) r) -> r=a \/ r=e.
Proof.
 intros H I K. destruct (full_three5 _ _ _ _ _ _ H) as [EQ EF].
 destruct H as (U&P&(_&_&_&_&M)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U P) as (N&_).
 inversion N as [|? ? V ?];subst.
 apply (shared _ _ _ _ (inter e a) U A E I);[intro;subst;apply V;simpl;auto| |auto| | |].
 - apply inter_NoDup,(member_size _ _ U _ E).
 - intros z Z;apply in_inter_iff in Z;tauto.
 - intros z Z;apply in_inter_iff in Z;tauto.
 - rewrite EQ,EF in K. intros z Z;destruct K as [K|K];apply K;auto.
   apply in_inter_iff in Z;apply in_inter_iff;tauto.
Qed.
Lemma miss_cd F a b c d e r : corner5 F a b c d e -> In r F ->
 Disjoint c r -> Disjoint d r -> r=a \/ 3<=width b r.
Proof.
 intros H R X Y. pose proof H as (U&P&(_&BC&CD&DE&_)&N).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U P) as (_&_&_&_&Z&_).
 destruct P as (I&_&bd&ce&_&eb).
 assert (Q:circuit F r b c d e).
 { split;[intros z [<-|K];[auto|apply I;right;auto]|auto 8 using Disjoint_sym]. }
 destruct (one_three5 _ _ _ _ _ _ U Q N BC CD DE) as [V|V].
 - right;rewrite (width_sym _ _ _ U B R);auto.
 - destruct (ae_only _ _ _ _ _ _ _ H R) as [J|J];auto.
   + right;apply (fills3 _ _ _ _ U E);auto. rewrite (width_sym _ _ _ U E D);auto.
   + subst;contradiction.
Qed.
Lemma bound_cd F a b c d e : corner5 F a b c d e -> length (common F c d)<=2.
Proof.
 intros H. pose proof H as (U&P&(_&BC&_)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U P) as (_&_&Z&_).
 assert (I:incl (b::common F c d) (a::filter (containsb (setminus b c)) F)).
 { intros r [<-|J];[right;apply filter_In;split;auto;apply containsb_true_iff;
   intros z K;apply in_setminus_iff in K;tauto|].
   apply in_DisjointFrom in J as [J X];apply in_DisjointFrom in J as [J Y].
   destruct (miss_cd _ _ _ _ _ _ _ H J X Y) as [->|V];[left;auto|].
   right;apply filter_In;split;auto;apply containsb_true_iff,(fills3 _ _ _ _ U B BC X V). }
 assert (K:NoDup (b::common F c d)).
 { constructor;[intro W;apply in_DisjointFrom in W as [_ W];apply Z,Disjoint_sym,W|
   apply NoDup_filter,NoDup_filter,simple,U]. }
 destruct (member_size _ _ U _ B) as (L&M).
 pose proof (NoDup_incl_length K I);cbn [length] in H0.
 pose proof (split_len b c);unfold width in BC.
 pose proof (three_limit F (setminus b c) U ltac:(nd) ltac:(lia));lia.
Qed.
Lemma miss_bc F a b c d e r : corner5 F a b c d e -> In r F ->
 Disjoint b r -> Disjoint c r -> r=e.
Proof.
 intros H R X Y. pose proof H as (U&P&(AB&BC&CD&_)&N).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U P) as (_&Z&_).
 destruct P as (I&ac&bd&ce&da&eb).
 assert (Q:circuit F a b c d r).
 { split;[intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];auto|auto 8 using Disjoint_sym]. }
 assert (V:3<=width r a).
 { pose proof (complement_le _ _ _ _ U D Y).
   rewrite (width_sym _ _ _ U D C) in H0.
   destruct (proj2 (Pentagon.classify _ _ _ _ _ _ U Q)) as (k&[J|[J|[J|[J|[J|J]]]]]&K).
   6:{ exfalso;apply N;exists a,b,c,d,r;split;auto. exists k;auto. }
   all: subst k;unfold sides in K;cbn [orbit rotations map seq skipn firstn rev app In] in K;
    repeat destruct K as [K|K];try contradiction;injection K;lia. }
 rewrite (width_sym _ _ _ U R A) in V.
 destruct (ae_only _ _ _ _ _ _ _ H R (or_introl (fills3 _ _ _ _ U A AB X V))) as [->|J];auto using Disjoint_sym.
 exfalso;apply Z,Disjoint_sym,X.
Qed.
Lemma bound_bc F a b c d e : corner5 F a b c d e -> length (common F b c)<=1.
Proof.
 intro H. assert (I:incl (common F b c) [e]).
 { intros r J;apply in_DisjointFrom in J as [J X];apply in_DisjointFrom in J as [J Y].
   rewrite (miss_bc _ _ _ _ _ _ _ H J X Y);left;auto. }
 assert (K:NoDup (common F b c)) by (apply NoDup_filter,NoDup_filter,simple,(proj1 H)).
 exact (NoDup_incl_length K I).
Qed.
