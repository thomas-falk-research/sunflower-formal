(** Exclude score 47 at order 72, where the root has only
    25 disjoint neighbors. *)
Require Export Reprice72.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem reject_at72 F R a b c d i j t k C f :
 Regular 4 F -> In R F -> Frame R a b c d -> 7<=s F R a ->
 total_at72 i j<=length (rest49 F a b) ->
 target73 i j Short73<=s F R c+s F R d+pair F R c d ->
 target73 i j Tiny73<=pair F R c d ->
 linked73 F R a b i j t f ->
 check_plan73 i j (t,k,C)=true -> cheap72 i j t k C=true -> False.
Proof.
 intros U R1 D1 XA N1 Y1 T1 (J&G&H&J1) V Cheap.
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
 - change ((if n <? total_at72 i j then true else
      star72 (lhs73 i) (rhs73 j t) C (total_at72 i j))=true) in Cheap.
   destruct (Nat.ltb_spec n (total_at72 i j)).
   + pose proof (Pay _ D2 (incl_refl _) ltac:(intros;reflexivity));lia.
   + pose proof (intersect_bound72 _ _ _ _ _ _ _ _ _ U R1 A B E J G H M K _ Cheap);lia.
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
   cbn [target73] in N. unfold total_at72 in N1.
   destruct (slim73 i j);lia.
 - destruct (pair_project73 _ _ _ _ _ _ _ _ U D1 J) as (I&Y).
   assert (V:length (cell F R [c;d])<=n).
   { apply Pay;[apply NoDup_filter,simple,U|auto|].
     intros w R2;apply Nat.leb_le,Y,R2. }
   unfold pair,ct in T1;lia.
Qed.

Theorem two_groups72 F R a b c d : Regular 4 F -> length F=72 -> In R F ->
 length (Meeting R F)=47 -> Frame R a b c d ->
 7<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 ((s F R a+s F R b=17 /\ 15<=s F R c+s F R d+pair F R c d /\ 1<=pair F R c d) \/
  (s F R a+s F R b=18 /\ 14<=s F R c+s F R d+pair F R c d)) -> False.
Proof.
 intros U N I M H X Y Z V.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg a F U) (link_in _ _ _ I A)))
   as (K&CK&(g&h&G)&Ea).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg b F U) (link_in _ _ _ I B)))
   as (L&CL&(u&v&W)&Eb).
 change (length K=s F R a) in Ea. change (length L=s F R b) in Eb.
 destruct (identify73 _ _ CK CL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (i&j&J&->&->).
 destruct (indices73 _ _ J) as (VI&VJ&WJ).
 assert (S:matching73 i (overlap73 i h u)).
 { apply overlap_matching73.
   - intros x y D. apply (f_equal g) in D;rewrite !(proj1 (proj2 G)) in D;exact D.
   - intros x y D. apply (f_equal v) in D;rewrite !(proj1 W) in D;exact D. }
 destruct (all_at72 i j J _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2&C3).
 pose proof (assembled73 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VI VJ WJ G W P1 Q1 E C1) as T.
 pose proof (rest_partition49 _ _ _ _ _ H F).
 pose proof (meeting_disjoint_partition R F). unfold miss in *.
 refine (reject_at72 _ _ _ _ _ _ _ _ _ _ _ _ U I H X _ _ _ T C2 C3).
 all:unfold target73,total_at72,slim73;destruct (Nat.eqb_spec (length (pick73 i)+length (pick73 j)) 17);lia.
Qed.

Theorem exclude_score47_at72 F R : Regular 4 F -> length F=72 -> In R F ->
 length (Meeting R F)=47 -> False.
Proof.
 intros U N I M.
 destruct (two_demands47 _ _ U I ltac:(lia) M) as (a&b&c&d&H&_&X&Y&Z&T).
 assert (K:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H).
   exact (Permutation_app_comm [a;b] [c;d]). }
 exact (two_groups72 _ _ _ _ _ _ U N I M K X Y Z T).
Qed.

Theorem cap46_at72 F : Regular 4 F -> length F=72 ->
 forall R, In R F -> length (Meeting R F)<=46.
Proof.
 intros U N R I. pose proof (cap47_at69 _ U ltac:(lia) R I).
 pose proof (exclude_score47_at72 _ _ U N I);lia.
Qed.

Theorem exact46_at72 F : Regular 4 F -> length F=72 ->
 exists R, In R F /\ length (Meeting R F)=46.
Proof.
 intros U N. destruct (score_window69 _ U ltac:(lia)) as (R&I&D&H).
 pose proof (cap46_at72 _ U N R I);exists R;split;auto;lia.
Qed.
