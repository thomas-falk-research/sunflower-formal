(** Every row of a genuine next cell passes both incremental tests. *)
Require Export RootPack49.
Import ListNotations. Local Open Scope nat_scope.

Lemma through49 F R b X i :
 SetEq R root4 -> wide_row49 b -> SetEq b X -> In X F -> In i b ->
 In (strip i X) (touch (strip i R) (Lx i F)).
Proof.
 intros E (j&k&A&B&D&J&K) M I P;apply in_Meeting.
 split;[apply link_in;auto;apply M,P|]. intro H.
 destruct (Nat.eq_dec j i) as [V|V].
 - apply (H k);apply in_strip;split;try congruence;[apply (root_mem49 _ _ E),B|apply M,K].
 - apply (H j);apply in_strip;split;auto;[apply (root_mem49 _ _ E),A|apply M,J].
Qed.

Lemma no_block49 F R S x y : marked49 F R S -> length S=4 ->
 present F x -> wide_row49 x -> present F y -> wide_row49 y ->
 blocked49 S x y=false.
Proof.
 intros (U&I&E&K) L (X&J&M) A (Y&Q&N) B.
 unfold blocked49. destruct (inter x y) as [|i [|j Z]] eqn:W;auto.
 apply Bool.not_true_iff_false;rewrite Nat.leb_le;intro H.
 assert (T:i<4) by (destruct (lt_dec i 4);auto;rewrite nth_overflow in H by lia;lia).
 rewrite K in H by auto.
 assert (P:In i (inter x y)) by (rewrite W;left;auto).
 apply in_inter_iff in P as [P O].
 apply (cross_inter _ _ (Lx_reg _ _ U) (link_in i _ _ I (proj2 (root_mem49 _ _ E) T)) H
  _ _ (through49 _ _ _ _ _ E A M J P) (through49 _ _ _ _ _ E B N Q O)).
 intros t V Z. apply in_strip in V as [V C];apply in_strip in Z as [Z _].
 assert (G:In t (inter x y)) by (apply in_inter_iff;split;[apply M,V|apply N,Z]).
 rewrite W in G;destruct G as [<-|[]];auto.
Qed.

Definition inside49 n b := forall t,In t b -> t<n.
Lemma add_ok49 F R S n L B : marked49 F R S -> length S=4 -> based49 F n B ->
 SetNoDup L -> (forall b,In b L -> present F b /\ wide_row49 b /\ inside49 n b) ->
 (forall x y,In x L -> In y B -> ~SetEq x y) ->
 exists G,add49 S L B=Some G /\ based49 F n G /\ incl G (L++B).
Proof.
 intros U V J D. revert B J. induction D as [|x L M D IH];intros B J P Z.
 - exists B;split;[auto|split;[auto|apply incl_refl]].
 - destruct (P x (in_eq _ _)) as (W&A&K). destruct W as (X&I&E).
   assert (Y:existsb (blocked49 S x) B=false).
   { apply Bool.not_true_iff_false;rewrite existsb_exists;intros (y&Q&H).
     destruct (J y Q) as (Q1&Q2&_).
     rewrite (no_block49 _ _ _ _ _ U V (proj1 (P x (in_eq _ _))) A Q1 Q2) in H;discriminate. }
   assert (C:conflict49 x B=false).
   { apply (safe_add49 _ _ _ _ _ (proj1 U) J I).
     - intros t _;apply equiv,E.
     - intros b O H;apply (Z x b (in_eq _ _) O);eapply SetEq_trans;eauto. }
   assert (J1:based49 F n (x::B)) by (intros b [<-|Q];[apply P;left;auto|apply J,Q]).
   destruct (IH _ J1) as (G&T&R1&R2).
   + intros b Q;apply P;right;auto.
   + intros b y Q [<-|H];[intro O;apply (M b Q),SetEq_sym,O|apply Z;auto;right;auto].
   + exists G. cbn [add49];rewrite Y,C,T;split;[auto|]. split;auto.
     intros b Q;apply R2 in Q;rewrite in_app_iff in *;cbn in *;tauto.
Qed.

Definition traces49 t b := SetEq (inter root4 b) t.
Lemma base_bundle49 n k u t m L :
 4<=n -> NoDup t -> incl t root4 -> size49 t m ->
 In u (subs_le k (seq 4 (n-4))) -> In L (bundle49 t m (u++seq n (k-length u))) ->
 SetNoDup L /\ forall b,In b L -> wide_row49 b /\ inside49 (n+(k-length u)) b /\ traces49 t b.
Proof.
 intros N D H A V I.
 assert (R0:forall i,In i root4 <-> i<4) by (intro i;apply root_mem49,SetEq_refl).
 assert (T:forall i,In i t -> i<4) by (intros i K;apply R0,H,K).
 assert (B:forall i,In i u -> 4<=i<n).
 { intros i K;pose proof (subs_le_Subset _ _ _ V i K) as Q;apply in_seq in Q;lia. }
 set (P:=u++seq n (k-length u)).
 assert (Q:NoDup P).
 { apply nodup_app;[apply (subs_le_elem_NoDup _ _ _ (seq_NoDup _ _) V)|apply seq_NoDup|].
   intros i J K;apply B in J;apply in_seq in K;lia. }
 assert (O:forall i,In i P -> 4<=i<n+(k-length u)).
 { intros i K;apply in_app_iff in K as [K|K];[apply B in K|apply in_seq in K];lia. }
 assert (Z:forall x,In x P -> ~In x t) by (intros x W G;apply O in W;apply T in G;lia).
 destruct (bundle_rows49 _ _ _ _ Q Z I) as [M J].
 split;auto. intros b K;destruct (J b K) as (q&->&Y). split.
 - unfold size49 in A. destruct t as [|x [|y t]];cbn [length] in A;try lia.
   exists x,y. inversion D;subst. repeat split;try apply T;try apply in_or_app;cbn [In] in *;intuition congruence.
 - split.
   + intros i X;apply in_app_iff in X as [X|X];[apply T in X|apply Y,O in X];lia.
   + apply equiv;intro x;rewrite in_inter_iff,in_app_iff,R0.
     specialize (T x). specialize (O x);specialize (Y x);intuition lia.
Qed.
Lemma trace_diff49 t x y : traces49 t x -> ~traces49 t y -> ~SetEq x y.
Proof.
 unfold traces49;intros H J E;apply J. rewrite equiv in H,E;apply equiv;intro i.
 rewrite <-H,!in_inter_iff,E;tauto.
Qed.
