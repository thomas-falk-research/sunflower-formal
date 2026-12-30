Require Export MarkedCovers EightSeeds.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Local Opaque left7.
Lemma covered_block L Y K g h :
 Regular 3 L -> In K left7 -> Tolls.names (miss Y L) K g h ->
 let B:=miss (rmap g (base K)) (touch Y L) in
 PB 3 B /\ incl B L /\ Disjoint (rmap g (base K)) (points B) /\
 length (touch Y L)<=length B+loss7 K.
Proof.
 intros U I P B.
 destruct (small_good _ I) as (M&Q&_).
 pose proof (map_payment _ _ _ _ _ _ _ U P (base_in K) Q) as T.
 pose proof (dec_sum (rmap g (base K)) (touch Y L)) as Eq.
 change (length B+length (touch (rmap g (base K)) (touch Y L))=length (touch Y L)) in Eq.
 assert (IB:incl B L).
 { intros A V;apply in_DisjointFrom in V as [V _];apply in_Meeting in V;tauto. }
 assert (Sep:Disjoint (rmap g (base K)) (points B)).
 { intros x X R;apply in_points in R as (A&H&J). apply in_DisjointFrom in H as [_ H];exact (H x X J). }
 split;[|auto;repeat split;auto;lia].
 apply (pb_part L B U IB);[apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,U|].
 assert (G:exists A,In A (fam (small K))).
 { unfold fam;destruct (small K);[simpl in M;lia|eexists;left;reflexivity]. }
 destruct G as [A IA]. destruct P as (_&_&_&V).
 destruct (V _ (in_map (rmap g) _ _ (small_in _ _ IA))) as (D&D1&D2).
 apply in_DisjointFrom in D1 as [D1 _].
 assert (AB:incl B (miss D L)).
 { intros S H;apply in_DisjointFrom;split;auto. intros x X Z.
   apply (proj2 D2) in X. apply in_rmap_iff in X as (y&W&->).
   apply (Sep (g y));[apply in_map,in_points;exists A;auto|apply in_points;exists S;auto]. }
 intros R S R1 S1;apply (apart_inter 2 _ _ U D1);auto.
Qed.
Theorem eliminate_seven F x : Regular 4 F -> Intersecting F -> maximal F x ->
 13<=length (starF x F)<=16 -> 35<=length F -> mx F x<>7.
Proof.
 intros U J M D N E. set (L:=Lx x F).
 assert (W:length L=length (starF x F)) by (unfold L;rewrite Lx_eq,map_length;auto).
 destruct (choose_win L ltac:(intro O;rewrite O in W;simpl in W;lia)) as [Y V].
 assert (K7:num Y L=7) by (rewrite <-(peak_eq _ _ V);exact E).
 destruct (peak_seven _ _ _ U J M D N (proj1 V) K7) as (K&g&h&I&P).
 destruct (covered_block _ _ _ _ _ (Lx_reg _ _ U) I P) as (PB&IB&Sep&Cost).
 set (B:=miss (rmap g (base K)) (touch Y L)) in *.
 destruct (census_complete _ PB) as (C&IC&(u&v&NC)&Z).
 pose proof (dec_sum Y L) as W1.
 assert (BB:length B<=length (touch Y L)).
 { apply NoDup_incl_length;[apply SetNoDup_NoDup,PB|intros a A;apply in_DisjointFrom in A;tauto]. }
 cbv zeta in Cost,IB,Sep,Z. fold L B in Cost,IB,Sep,Z.
 destruct (prices_ok K C (length (starF x F)) I IC D ltac:(lia) ltac:(lia)) as (p&A1&A2&Pay).
 set (G:=outside x F). set (H:=miss (rmap u p) G).
 assert (UG:Regular 4 G) by (apply reg_filter,U).
 assert (UH:Regular 4 H) by (apply reg_filter,UG).
 pose proof (Tolls.toll F x _ _ _ _ _ p _ (proj1 (proj2 PB)) IB IC NC M (simple _ UG) (incl_refl _)) as O.
 destruct P as (X&X'&_&A).
 assert (H1:length H<=residual7 K C p).
 { apply (constrained_pairs H K g h B C u v p UH I X X' NC Sep A1 A2).
   intros T T1;apply in_DisjointFrom in T1 as [T1 V1].
   pose proof (all_outside _ _ _ J T1) as P.
   split;[|split;[intros a Ia;apply P,IB,Ia|auto]].
   intros R R1 R2. destruct (A _ R1) as (R'&R3&R4). apply in_DisjointFrom in R3 as [R3 _].
   apply (P _ R3). intros z J1 J2;apply (R2 z);auto;apply (proj2 R4),J1. }
 pose proof (filter_length (memb x) F) as Count.
 change (length (starF x F)+length G=length F) in Count. fold G H in O;lia.
Qed.
