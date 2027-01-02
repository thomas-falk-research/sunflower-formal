(** Transport all four types of certificate, including the complementary
    root pair which has at most two free positions. *)
Require Export Representation73 MissTickets.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma one_single73 F R a S : 7<=s F R a -> incl (supp F R a) S ->
 exists X, In X F /\ (forall t,In t X -> t=a \/ In t S).
Proof.
 intros A K. change (7<=length (singletons F R a)) in A.
 destruct (singletons F R a) as [|w l] eqn:E;[simpl in A;lia|].
 assert (H:present (singletons F R a) w).
 { exists w;split;[rewrite E;left;auto|apply equiv;tauto]. }
 destruct (proj2 (restore _ _ _ _ H)) as (X&I&J).
 exists X;split;auto. intros t T;apply J in T;destruct T;auto.
 right;apply K,(support_in _ _ _ _ H);auto.
Qed.

Lemma pair_project73 F R a b c d f L : Regular 4 F -> Frame R a b c d ->
 coords73 R f L -> incl (cell F R [c;d]) (rest49 F a b) /\
 (forall W, In W (cell F R [c;d]) -> number73 (project73 f L W)<=2).
Proof.
 intros U T (J&N&I&D).
 destruct (frame_facts _ _ _ _ _ T) as (AB&AC&AD&BC&BD&CD&P).
 split.
 - intros w K;apply filter_In in K as (K&Q);apply face_spec in Q as (Q&_).
   apply in_rest49;split;auto. split;intro Z.
   + specialize (Q a ltac:(apply in_inter_iff;split;[apply P|];auto));cbn in Q;intuition.
   + specialize (Q b ltac:(apply in_inter_iff;split;[apply P|];auto));cbn in Q;intuition.
 - intros w K;apply filter_In in K as (K&Q);apply face_spec in Q as (_&Q).
   pose proof (Q c (in_eq _ _)) as X. pose proof (Q d (in_cons _ _ _ (in_eq _ _))) as Y.
   apply in_inter_iff in X,Y. rewrite (projected_size73 _ _ _ J N I).
   assert (M:NoDup (c::d::inter (rmap f L) w)).
   { constructor.
     - intros [E|E];[congruence|apply in_inter_iff in E;apply (D c);tauto].
     - constructor;[intro E;apply in_inter_iff in E;apply (D d);tauto|].
       apply inter_NoDup,(local_nd73 _ _ J _ (incl_refl _)),N. }
   assert (V:incl (c::d::inter (rmap f L) w) w).
   { intros x [<-|[<-|Z]];try tauto;apply in_inter_iff in Z;tauto. }
   pose proof (NoDup_incl_length M V) as H;cbn [length] in H.
   pose proof (proj1 (member_size _ _ U w K));lia.
Qed.

Theorem reject73 F R a b c d i j t k C f :
 Regular 4 F -> In R F -> Frame R a b c d -> 7<=s F R a ->
 target73 i j All73<=length (rest49 F a b) ->
 target73 i j Short73<=s F R c+s F R d+pair F R c d ->
 target73 i j Tiny73<=pair F R c d ->
 linked73 F R a b i j t f ->
 check_plan73 i j (t,k,C)=true -> False.
Proof.
 intros U R1 D1 XA N1 Y1 T1 (J&G&H&J1) V.
 destruct (frame_facts _ _ _ _ _ D1) as (E&_&_&_&_&_&O).
 assert (A:In a R) by (apply O;auto). assert (B:In b R) by (apply O;auto).
 set (L:=points_pair73 i t) in *.
 change (masks_ok73 L C &&
   (fold_right Nat.add 0 (map (pay_pair73 (lhs73 i) (rhs73 j t)) C) <? target73 i j k)
   && witness_test73 (lhs73 i) (rhs73 j t) k C L=true) in V.
 rewrite !andb_true_iff,Nat.ltb_lt in V;destruct V as ((M&N)&K).
 set (n:=fold_right Nat.add 0 (map (pay_pair73 (lhs73 i) (rhs73 j t)) C)) in *.
 pose proof (apply_paid73 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as P.
 assert (D2:NoDup (rest49 F a b)) by (apply NoDup_filter,simple,U).
 assert (Pay:forall X,NoDup X -> incl X (rest49 F a b) ->
   (forall W,In W X -> applies73 k (project73 f L W)=true) -> length X<=n).
 { intros X DX IX S. apply (paid_bound49 _ _ _ _ _ U A B E DX IX).
   apply P;auto. }
 destruct k.
 - pose proof (Pay _ D2 (incl_refl _) ltac:(intros;reflexivity));lia.
 - assert (V:length (Meeting R (rest49 F a b))<=n).
   { apply Pay;[apply NoDup_filter,D2|intros w I;apply filter_In in I;tauto|].
     intros w I;apply in_Meeting in I as (I&T). apply in_rest49 in I as (I&_).
     destruct J as (Q&D&W&Z). apply Nat.leb_le,(full_project73 _ _ _ R);auto.
     exact (proj1 (member_size _ _ U _ I)). }
   rewrite (meet_rest49 _ _ _ _ _ _ D1) in V;lia.
 - assert (V:length (Meeting (rmap f L) (rest49 F a b))<=n).
   { apply Pay;[apply NoDup_filter,D2|intros w I;apply filter_In in I;tauto|].
     intros w I;apply in_Meeting in I as (_&T);apply meets_project73,T. }
   destruct (one_single73 _ _ _ _ XA J1) as (X&IX&L1).
   pose proof (two_group34 _ _ b _ _ [] U IX L1 (NoDup_nil _) (incl_nil_l _) ltac:(contradiction)) as Z.
   change (length (rest49 F a b)+0<=34+length (Meeting (rmap f L) (rest49 F a b))) in Z.
   cbn [target73] in N,N1. destruct (slim73 i j);lia.
 - destruct (pair_project73 _ _ _ _ _ _ _ _ U D1 J) as (I&Y).
   assert (V:length (cell F R [c;d])<=n).
   { apply Pay;[apply NoDup_filter,simple,U|auto|].
     intros w R2;apply Nat.leb_le,Y,R2. }
   unfold pair,ct in T1;lia.
Qed.
