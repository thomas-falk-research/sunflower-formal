(** Concentration of degree surplus up to the dihedral action. *)
Require Export WagnerCharge.
Import ListNotations. Local Open Scope Z_scope.

Definition peak78 F := exists a b c d x y z t, tight78 F a b c d x y z t /\
 5<=gain78 F a /\ gain78 F a+gain78 F x=10.

Lemma pair78 F a b c d x y z t : tight78 F a b c d x y z t ->
 gain78 F a+gain78 F x=10 -> peak78 F.
Proof.
 intros W L. destruct (Z_le_dec 5 (gain78 F a)).
 - exists a,b,c,d,x,y,z,t;auto.
 - exists x,t,y,z,a,c,d,b. split;[apply mirror78,turn78,W|lia].
Qed.
Lemma focus78 F a b c d x y z t : at78 F -> tight78 F a b c d x y z t ->
 gain78 F a+gain78 F x+gain78 F y=10 -> peak78 F.
Proof.
 intros U W L. destruct W as [P [S Q]].
 assert (W':tight78 F a b c d x y z t) by (split;auto).
 destruct P as [P _]. open_frame8 P.
 apply (gain78_range _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold profit8 in S. unfold loss8 in Q.
 assert (I:gain78 F b=0 /\ gain78 F c=0 /\ gain78 F d=0 /\ gain78 F z=0 /\ gain78 F t=0) by lia.
 destruct I as (I&J&K&M&N). rewrite I,J,K,M,N in Q.
 assert (F1:2*gain78 F x*gain78 F y<=4) by nia.
 destruct (Z.eq_dec (gain78 F y) 0).
 - apply (pair78 _ _ _ _ _ _ _ _ _ W');lia.
 - apply (pair78 _ _ _ _ _ _ _ _ _ (mirror78 _ _ _ _ _ _ _ _ _ W')).
   assert (1<=gain78 F y) by lia. destruct (Z.eq_dec (gain78 F x) 0);[lia|].
   assert (1<=gain78 F x) by lia. nia.
Qed.
Lemma attain78 F n a b c d x y z t : at78 F -> budget8 F n ->
 full8 F a b c d x y z t -> n<=profit8 F a b c d x y z t -> peak78 F.
Proof.
 intros U W V K.
 pose proof (sum_lte _ _ _ (charge78 _ _ _ _ _ _ _ _ _ _ U W V K)) as Q.
 rewrite cost_sum78 in Q by exact U. pose proof (gain78_total _ U) as G.
 pose proof (start78 _ U _ _ _ _ _ _ _ _ V) as L.
 assert (P:=proj1 V). open_frame8 P. apply (gain78_range _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold profit8 in L,Q.
 destruct (sharp8 (gain78 F a) (gain78 F b) (gain78 F c) (gain78 F d)
    (gain78 F x) (gain78 F y) (gain78 F z) (gain78 F t)
    (proj1 A) (proj1 B) (proj1 C) (proj1 D) (proj1 X) (proj1 Y) (proj1 Z) (proj1 T)
    L (Z.le_trans _ _ _ G Q)) as (S&M&R).
 assert (P0:tight78 F a b c d x y z t) by (unfold tight78,profit8;auto).
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (turn78 _ _ _ _ _ _ _ _ _ P6) as P7.
 destruct R as [R|[R|[R|[R|[R|[R|[R|R]]]]]]].
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P0 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P1 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P2 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P3 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P4 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P5 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P6 R).
 - exact (focus78 _ _ _ _ _ _ _ _ _ U P7 R).
Qed.
Theorem maximum78 F a b c d x y z t : at78 F -> full8 F a b c d x y z t -> ~ ~ peak78 F.
Proof.
 intros U V N.
 assert (B:forall k:nat,budget8 F (10-Z.of_nat k)).
 { intro k;induction k as [|k IH];[apply start78;auto|].
   intros a1 b1 c1 d1 x1 y1 z1 t1 P;rewrite Nat2Z.inj_succ.
   destruct (Z_le_dec (10-Z.of_nat k) (profit8 F a1 b1 c1 d1 x1 y1 z1 t1)) as [K|K];[|lia].
   exfalso;apply N;exact (attain78 _ _ _ _ _ _ _ _ _ _ U IH P K). }
 pose proof (B 11%nat _ _ _ _ _ _ _ _ V).
 pose proof (profit8_min _ _ _ _ _ _ _ _ _ U (proj1 V));lia.
Qed.
