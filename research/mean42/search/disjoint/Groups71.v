Require Export Reprice71.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem reject_at71 F R a b c d i j t k C f :
 Regular 4 F -> In R F -> Frame R a b c d -> 7<=s F R a ->
 25+load46 i j<=length (rest49 F a b) ->
 load46 i j<=s F R c+s F R d+pair F R c d ->
 (14<=load46 i j -> 1<=pair F R c d) ->
 linked73 F R a b i j t f ->
 valid71 i j t k C=true -> False.
Proof.
 intros U R1 D1 XA N1 Y1 T1 (J&G&H&J1) V.
 destruct (frame_facts _ _ _ _ _ D1) as (E&_&_&_&_&_&O).
 assert (A:In a R) by (apply O;auto). assert (B:In b R) by (apply O;auto).
 set (L:=points_pair73 i t) in *.
 unfold valid71 in V;rewrite !andb_true_iff in V;destruct V as ((M&K)&N).
 unfold fits71,amount72 in N.
 set (n:=fold_right Nat.add 0 (map (pay_pair73 (lhs73 i) (rhs73 j t)) C)) in *.
 pose proof (apply_paid73 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as P.
 assert (D2:NoDup (rest49 F a b)) by (apply NoDup_filter,simple,U).
 assert (Pay:forall X,NoDup X -> incl X (rest49 F a b) ->
   (forall W,In W X -> applies73 k (project73 f L W)=true) -> length X<=n).
 { intros X DX IX S. apply (paid_bound49 _ _ _ _ _ U A B E DX IX).
   apply P;auto. }
 destruct k.
 - apply Nat.ltb_lt in N. pose proof (clash_bound79 _ _ _ _ _ _ _ _ _ U R1 A B E J G H M K _ N);lia.
 - apply Nat.ltb_lt in N.
   assert (V:length (Meeting R (rest49 F a b))<=n).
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
   apply Nat.ltb_lt in N;lia.
 - apply andb_true_iff in N as [S Z];apply Nat.eqb_eq in Z;apply Nat.leb_le in S;specialize (T1 S).
   destruct (pair_project73 _ _ _ _ _ _ _ _ U D1 J) as (I&Y).
   assert (V:length (cell F R [c;d])<=n).
   { apply Pay;[apply NoDup_filter,simple,U|auto|].
     intros w R2;apply Nat.leb_le,Y,R2. }
   unfold pair,ct in T1;lia.
Qed.

Theorem strong_at71 F R a b c d : Regular 4 F -> length F=71 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 7<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 17<=s F R a+s F R b<=19 ->
 31<=s F R a+s F R b+(s F R c+s F R d+pair F R c d) ->
 (s F R a+s F R b=17 -> 1<=pair F R c d) -> False.
Proof.
 intros U N I M H X Y Z V Q T0.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg a F U) (link_in _ _ _ I A)))
   as (K&CK&(g&h&G)&Ea).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg b F U) (link_in _ _ _ I B)))
   as (L&CL&(u&v&W)&Eb).
 change (length K=s F R a) in Ea. change (length L=s F R b) in Eb.
 destruct (identify46 _ _ CK CL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (i&j&J&->&->).
 destruct (indices46 _ _ J) as (VI&VJ&WJ).
 assert (S:matching73 i (overlap73 i h u)).
 { apply overlap_matching73.
   - intros x y D. apply (f_equal g) in D;rewrite !(proj1 (proj2 G)) in D;exact D.
   - intros x y D. apply (f_equal v) in D;rewrite !(proj1 W) in D;exact D. }
 destruct (all_plans71 i j J _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2).
 pose proof (assembled73 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VI VJ WJ G W P1 Q1 E C1) as T.
 pose proof (rest_partition49 _ _ _ _ _ H F).
 pose proof (meeting_disjoint_partition R F). unfold miss in *.
 refine (reject_at71 _ _ _ _ _ _ _ _ _ _ _ _ U I H X _ _ _ T C2).
 - unfold load46;lia.
 - unfold load46;lia.
 - unfold load46;intros;apply T0;lia.
Qed.

Theorem seven_nine_at71 F R a b c d : Regular 4 F -> length F=71 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 s F R a=7 -> s F R b=9 ->
 15<=s F R c+s F R d+pair F R c d -> 1<=pair F R c d -> False.
Proof.
 intros U N I M H X Y V T0.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg a F U) (link_in _ _ _ I A)))
   as (K&CK&(g&h&G)&Ea).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg b F U) (link_in _ _ _ I B)))
   as (L&CL&(u&v&W)&Eb).
 change (length K=s F R a) in Ea. change (length L=s F R b) in Eb.

 destruct (catalog79 _ _ CK CL ltac:(lia) ltac:(lia)) as (i&J&->&->).
 assert (VI:valid_index73 i).
 { unfold valid_index73;rewrite in_seq;cbn [seven79 In] in J;lia. }
 assert (VJ:valid_index73 70) by (unfold valid_index73;rewrite in_seq;lia).
 assert (S:matching73 i (overlap73 i h u)).
 { apply overlap_matching73.
   - intros x y D. apply (f_equal g) in D;rewrite !(proj1 (proj2 G)) in D;exact D.
   - intros x y D. apply (f_equal v) in D;rewrite !(proj1 W) in D;exact D. }
 destruct (covered79_at71 i J _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2).
 pose proof (assembled73 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VI VJ eq_refl G W P1 Q1 E C1) as T.
 pose proof (rest_partition49 _ _ _ _ _ H F).
 pose proof (meeting_disjoint_partition R F). unfold miss in *.
 refine (reject_at71 _ _ _ _ _ _ _ _ _ _ _ _ U I H ltac:(lia) _ _ _ T C2).
 all:unfold load46;change (length (pick73 70)=s F R b) in Eb;lia.
Qed.
