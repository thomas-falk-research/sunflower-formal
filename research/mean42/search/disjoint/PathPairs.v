Require Export PathProjection Exterior.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition takes80 S a b r := memb a (inter r S) && memb b (inter r S).
Definition bucket80 F S a b:=filter (takes80 S a b) F.
Definition mult80 F S a b:=length (bucket80 F S a b).
Lemma in_bucket F S a b r : In r (bucket80 F S a b) <->
 In r F /\ In a (inter r S) /\ In b (inter r S).
Proof. unfold bucket80,takes80;rewrite filter_In,andb_true_iff,!memb_true_iff;tauto. Qed.
Lemma positive_mult F S a b : 0<mult80 F S a b ->
 exists r, In r F /\ In a (inter r S) /\ In b (inter r S).
Proof.
 unfold mult80. destruct (bucket80 F S a b) as [|r L] eqn:E;[simpl;lia|].
 intros;exists r;apply in_bucket;rewrite E;left;auto.
Qed.
Lemma mult_app A B S a b :
 mult80 (A++B) S a b=mult80 A S a b+mult80 B S a b.
Proof. unfold mult80,bucket80;rewrite filter_app,app_length;auto. Qed.
Lemma six_cap80 F S a b : Regular 4 F -> a<>b -> mult80 F S a b<=6.
Proof.
 intros U N. unfold mult80. apply (both_points _ a b);[apply reg_filter,U|auto|].
 intros r R;apply in_bucket in R as (_&H&K);apply in_inter_iff in H,K;tauto.
Qed.
Lemma tail_two80 F S a b x : Regular 4 F -> a<>b -> ~In x S ->
 length (starF x (bucket80 F S a b))<=2.
Proof.
 intros U N L. destruct (reg_filter _ _ (takes80 S a b) U) as (V&D&T).
 set (K:=bucket80 F S a b).
 destruct (in_dec Nat.eq_dec a S) as [A|A].
 2:{ assert (E:K=[]).
     { destruct K as [|r R] eqn:E;auto.
       assert (I:In r (bucket80 F S a b)) by (change (In r K);rewrite E;auto using in_eq).
       apply in_bucket in I as (_&H&_);apply in_inter_iff in H;tauto. }
     rewrite E;simpl;lia. }
 assert (X:In b S \/ K=[]).
 { destruct K as [|r R] eqn:E;auto.
   assert (I:In r (bucket80 F S a b)) by (change (In r K);rewrite E;auto using in_eq).
   apply in_bucket in I as (_&_&H);apply in_inter_iff in H;tauto. }
 destruct X as [B| ->];[|simpl;lia].
 assert (J:NoDup [a;b;x]) by (repeat constructor;simpl;intuition congruence).
 pose proof (@top_link_degree_at_most_two 4 K [a;b;x] ltac:(lia) V D J eq_refl T) as Q.
 eapply Nat.le_trans;[|exact Q]. apply NoDup_incl_length.
 - apply NoDup_filter. apply NoDup_filter,simple,U.
 - intros r R. apply filter_In in R as [I H]. apply memb_true_iff in H.
   apply filter_In;split;auto. apply containsb_true_iff.
   apply in_bucket in I as (_&M&O). apply in_inter_iff in M,O.
   intros t [<-|[<-|[<-|[]]]];tauto.
Qed.

Lemma opposite_four F S a b c d : Regular 4 F -> Intersecting F -> side_two F S ->
 NoDup [a;b;c;d] -> 0<mult80 F S c d -> mult80 F S a b<=4.
Proof.
 intros U J V N H.
 destruct (positive_mult _ _ _ _ H) as (r&R&C&D).
 assert (G:Disjoint [a;b] [c;d] /\ a<>b /\ c<>d).
 { inversion N;subst. repeat match goal with | H:NoDup (_::_) |- _ => inversion H;subst;clear H end.
   unfold Disjoint;simpl in *;intuition congruence. }
 destruct G as (G&AB&CD). pose proof (split_len r S) as T.
 rewrite (V r R),(proj1 (member_size _ _ U _ R)) in T.
 destruct (setminus r S) as [|x [|y [|z L]]] eqn:E;try discriminate.
 assert (X:~In x S) by (assert (I:In x (setminus r S)) by (rewrite E;simpl;auto);
  apply in_setminus_iff in I;tauto).
 assert (Y:~In y S) by (assert (I:In y (setminus r S)) by (rewrite E;simpl;auto);
  apply in_setminus_iff in I;tauto).
 pose proof (tail_two80 _ _ _ _ _ U AB X) as Q.
 pose proof (tail_two80 _ _ _ _ _ U AB Y) as P.
 set (K:=bucket80 F S a b).
 assert (W:incl K (starF x K++starF y K)).
 { intros v I. pose proof I as I'. apply in_bucket in I as (I&A&B).
   destruct (meet_witness _ _ (J r v R I)) as (t&M&O).
   assert (Z:~In t S).
   { intro Z. apply (G t);simpl.
     - destruct (pair_either _ _ _ (V _ I) A B AB t (proj2 (in_inter_iff _ _ _) (conj O Z)));auto.
     - destruct (pair_either _ _ _ (V _ R) C D CD t (proj2 (in_inter_iff _ _ _) (conj M Z)));auto. }
   assert (L:In t (setminus r S)) by (apply in_setminus_iff;auto).
   rewrite E in L;apply in_app_iff;unfold starF;rewrite !filter_In,!memb_true_iff.
   destruct L as [<-|[<-|[]]];auto. }
 assert (ND:NoDup K) by (apply NoDup_filter,simple,U).
 pose proof (NoDup_incl_length ND W) as I. rewrite app_length in I.
 change (length K<=4). fold K in P,Q;unfold row in *;lia.
Qed.

Lemma crossing_zero A B S a b c d : side_two A S -> side_two B S ->
 (forall r s,In r A -> In s B -> ~Disjoint (inter r S) (inter s S)) ->
 NoDup [a;b;c;d] -> mult80 A S a b=0 \/ mult80 B S c d=0.
Proof.
 intros V W J N.
 destruct (Nat.eq_dec (mult80 A S a b) 0);auto.
 destruct (Nat.eq_dec (mult80 B S c d) 0);auto.
 destruct (positive_mult A S a b ltac:(lia)) as (r&R&P&Q).
 destruct (positive_mult B S c d ltac:(lia)) as (s&T&X&Y).
 exfalso. destruct (meet_witness _ _ (J r s R T)) as (x&L&M).
 assert (G:a<>b /\ c<>d /\ a<>c /\ a<>d /\ b<>c /\ b<>d).
 { repeat match goal with | H:NoDup (_::_) |- _ => inversion H;subst;clear H end.
   simpl in *;intuition congruence. }
 destruct G as (AB&CD&G).
 destruct (pair_either _ _ _ (V _ R) P Q AB _ L),(pair_either _ _ _ (W _ T) X Y CD _ M);
  intuition congruence.
Qed.
Definition complementary x y z t :=
 x+y+(z+t)<=8 /\ (x+y+(z+t)=8 -> x+y=0 \/ x+y=8).
Lemma pair_split80 A B S a b c d : square80 A B S -> NoDup [a;b;c;d] ->
 complementary (mult80 A S a b) (mult80 A S c d) (mult80 B S a b) (mult80 B S c d).
Proof.
 intros [[U J] [LA [LB [V H]]]] N.
 assert (G:NoDup [c;d;a;b] /\ a<>b /\ c<>d).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   simpl in *;split;[repeat constructor;simpl;intuition congruence|intuition]. }
 destruct G as (M&AB&CD).
 assert (R:side_two A S) by (intros r I;apply V,in_app_iff;auto).
 assert (T:side_two B S) by (intros r I;apply V,in_app_iff;auto).
 pose proof (crossing_zero _ _ _ _ _ _ _ R T H N).
 pose proof (crossing_zero _ _ _ _ _ _ _ R T H M).
 pose proof (six_cap80 _ S _ _ U AB);pose proof (six_cap80 _ S _ _ U CD).
 pose proof (opposite_four _ _ _ _ _ _ U J V N);pose proof (opposite_four _ _ _ _ _ _ U J V M).
 rewrite !mult_app in *. unfold complementary;lia.
Qed.
Lemma bucket_cover A S a b c d : Regular 4 A -> side_two A S -> NoDup [a;b;c;d] ->
 incl S [a;b;c;d] ->
 mult80 A S a b+mult80 A S c d+(mult80 A S a c+mult80 A S b d)+
 (mult80 A S a d+mult80 A S b c)=length A.
Proof.
 intros U V N I. apply Nat2Z.inj. rewrite !Nat2Z.inj_add.
 change (mass (bucket80 A S a b)+mass (bucket80 A S c d)+
    (mass (bucket80 A S a c)+mass (bucket80 A S b d))+
    (mass (bucket80 A S a d)+mass (bucket80 A S b c))=mass A)%Z.
 unfold bucket80. rewrite <-!counted,<-!linear_add.
 replace (mass A) with (tally (fun _=>1%Z) A) by (rewrite linear_const;ring).
 apply sum_same;intros r R.
 assert (K:incl (inter r S) [a;b;c;d]) by (intros x X;apply I;apply in_inter_iff in X;tauto).
 assert (P:NoDup (inter r S)) by (apply inter_NoDup;apply (member_size _ _ U _ R)).
 pose proof (count_inside _ _ N P K) as Q. unfold mass in Q;rewrite (V _ R) in Q.
 cbn [tally] in Q. unfold pt,Pentagon.bit in Q. unfold takes80,Pentagon.bit.
 destruct (memb a (inter r S)),(memb b (inter r S)),(memb c (inter r S)),(memb d (inter r S));
  simpl in *;try reflexivity;lia.
Qed.
