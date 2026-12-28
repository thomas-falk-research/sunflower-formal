(** Saturated pair completions. Every component of the edge-intersection
    graph has exactly three members, and there are two such components. *)
Require Export Rebate.
From Sunflower Require Import CensusDemo.
Import ListNotations. Local Open Scope nat_scope.

Lemma pair_graph_cap G x : Regular 2 G -> length (starF x G)<=2.
Proof.
 intros (U&D&T).
 pose proof (@top_link_degree_at_most_two 2 G [x] ltac:(lia) U D
   ltac:(repeat constructor;auto) eq_refl T) as P.
 rewrite <-length_link in P. change (length (Lx x G)<=2) in P.
 rewrite Lx_eq,map_length in P. exact P.
Qed.

Lemma touching_ends G a b : In [a;b] G ->
 length (touch [a;b] G)+1<=length (starF a G)+length (starF b G).
Proof.
 assert (H: length (touch [a;b] G)+length (starF b (starF a G))=
             length (starF a G)+length (starF b G)).
 { unfold starF,touch,Meeting. induction G as [|R L IH];[reflexivity|].
   assert (E:negb (disjointb [a;b] R)=memb a R || memb b R).
   { apply eq_true_iff_eq. rewrite negb_true_iff,disjointb_false_iff,orb_true_iff,!memb_true_iff.
     split.
     - intros (z&[<-|[<-|[]]]&W);auto.
     - intros [A|B];[exists a|exists b];simpl;auto. }
   cbn [filter]. rewrite E. destruct (memb a R),(memb b R) eqn:B;
     cbn [orb filter length];rewrite ?B;cbn [length];lia. }
 intro I. assert (J:In [a;b] (starF b (starF a G))).
 { apply filter_In;split;[apply filter_In;split;auto|];apply memb_true_iff;simpl;auto. }
 destruct (starF b (starF a G));[contradiction|cbn [length] in H;lia].
Qed.

Lemma short_touch G A : Regular 2 G -> In A G -> length (touch A G)<=3.
Proof.
 intros U I. pose proof (proj1 (member_size 2 G U A I)) as D.
 destruct A as [|a [|b [|c Q]]];try discriminate.
 pose proof (touching_ends _ _ _ I). pose proof (pair_graph_cap G a U).
 pose proof (pair_graph_cap G b U);lia.
Qed.

Lemma saturated_sizes G A : Regular 2 G -> length G=6 -> In A G ->
 num A G=3 /\ length (touch A G)=3.
Proof.
 intros U H I. pose proof (short_touch _ _ U I).
 destruct (apart_PB 1 G A U I) as (M&D&P&N).
 pose proof (iota_two_by_search _ M D P N).
 pose proof (dec_sum A G). unfold num in *. lia.
Qed.

Lemma saturated_cross G A B : Regular 2 G -> length G=6 -> In A G ->
 In B (miss A G) -> forall C,In C (touch A G) -> Disjoint B C.
Proof.
 intros U H I J C K. pose proof (saturated_sizes _ _ U H I) as [D _].
 assert (L:incl (miss A G) (touch B G)).
 { intros P V. apply in_Meeting. split;[apply in_DisjointFrom in V;tauto|].
   exact (apart_inter 1 G A U I B P J V). }
 apply in_DisjointFrom in J as [J _].
 pose proof (short_touch _ _ U J) as M. unfold num in D.
 pose proof (NoDup_length_incl (NoDup_filter _ (SetNoDup_NoDup (proj1 (proj2 U))))
      (ltac:(lia):length (touch B G)<=length (miss A G)) L) as W.
 destruct (disjointb B C) eqn:E;[apply disjointb_correct,E|].
 exfalso. apply in_Meeting in K as [K T]. apply T.
 assert (Q:In C (touch B G)) by (apply filter_In;rewrite E;auto).
 apply W,in_DisjointFrom in Q;tauto.
Qed.

Theorem saturated_components G A : Regular 2 G -> length G=6 -> In A G ->
 length (miss A G)=3 /\ length (touch A G)=3 /\
 Intersecting (miss A G) /\ Intersecting (touch A G) /\
 forall B C, In B (miss A G) -> In C (touch A G) -> Disjoint B C.
Proof.
 intros U H I. destruct (saturated_sizes _ _ U H I) as [D E].
 split;[exact D|]. split;auto. split;[apply (apart_inter 1 _ _ U I)|].
 split;[|intros B C J;apply (saturated_cross _ _ _ U H I J)].
 assert (K:exists B,In B (miss A G)).
 { unfold num in D. destruct (miss A G);[discriminate|eauto using in_eq]. }
 destruct K as [B J]. pose proof (saturated_cross _ _ _ U H I J) as P.
 apply in_DisjointFrom in J as [J _]. intros X Y V W.
 apply (apart_inter 1 G B U J);apply in_DisjointFrom;split;
   [apply in_Meeting in V;tauto|apply P,V|apply in_Meeting in W;tauto|apply P,W].
Qed.

Theorem saturated_points G x : Regular 2 G -> length G=6 -> In x (points G) ->
 length (starF x G)=2.
Proof.
 intros U H I. apply in_points in I as (A&M&J).
 pose proof (proj1 (member_size _ _ U _ M)) as D.
 destruct A as [|a [|b [|c Q]]];try discriminate.
 pose proof (touching_ends _ _ _ M). pose proof (proj2 (saturated_sizes _ _ U H M)).
 pose proof (pair_graph_cap G a U). pose proof (pair_graph_cap G b U).
 destruct J as [<-|[<-|[]]];lia.
Qed.

Theorem six_completions F x y : Regular 4 F ->
 let G:=Lx y (Lx x F) in length G=6 ->
 (forall z,In z (points G) -> length (starF z G)=2) /\
 (forall A,In A G -> length (miss A G)=3 /\ length (touch A G)=3 /\
 Intersecting (miss A G) /\ Intersecting (touch A G) /\
 forall B C, In B (miss A G) -> In C (touch A G) -> Disjoint B C).
Proof.
 intros U G D. assert (V:Regular 2 G).
 { exact (reg_link _ _ [y] (Lx_reg x F U) ltac:(repeat constructor;auto)). }
 split;intros;[apply saturated_points|apply saturated_components];auto.
Qed.
Check six_completions. Print Assumptions six_completions.

Lemma three_vertices G H : Regular 2 G -> length G=6 ->
 Regular 2 H -> length H=3 -> incl H G ->
 (forall x,In x (points H) -> forall R,In R G -> In x R -> In R H) ->
 length (points H)=3.
Proof.
 intros U D V E K P. pose proof (incidence_budget _ _ V) as W.
 assert (M:forall x,In x (points H) -> Energy.deg H x=2%Z).
 { intros x I. assert (J:In x (points G)).
   { apply in_points in I as (R&T&Q). apply in_points;exists R;auto. }
   pose proof (saturated_points _ _ U D J) as A.
   pose proof (pair_graph_cap H x V) as B.
   assert (C:incl (starF x G) (starF x H)).
   { intros R L. apply filter_In in L as [L X]. apply filter_In;split;auto.
     apply (P x I R L),memb_true_iff,X. }
   pose proof (NoDup_incl_length (NoDup_filter _ (SetNoDup_NoDup (proj1 (proj2 U)))) C).
   unfold Energy.deg,mass. unfold starF in *;lia. }
 rewrite (tally_const _ _ _ M) in W. unfold mass in W;lia.
Qed.

Theorem triangle_partition F x y : Regular 4 F ->
 let G:=Lx y (Lx x F) in length G=6 ->
 exists V, length V=3 /\ NoDup V /\ incl V (points G) /\
   forall A,In A G -> incl A V \/ Disjoint V A.
Proof.
 intros U G D. assert (T:Regular 2 G).
 { exact (reg_link _ _ [y] (Lx_reg x F U) ltac:(repeat constructor;auto)). }
 assert (I:exists A,In A G) by (destruct G;[discriminate|eauto using in_eq]).
 destruct I as [A I]. destruct (saturated_components _ _ T D I) as (M&_&_&_&X).
 assert (K:incl (miss A G) G) by (intros R H;apply in_DisjointFrom in H;tauto).
 assert (Z:forall R,In R G -> ~Disjoint A R -> Disjoint (points (miss A G)) R).
 { intros R L N z J O. apply in_points in J as (S&J&B).
   apply (X S R J) with (x:=z);[apply in_Meeting;auto|exact B|exact O]. }
 exists (points (miss A G)). split.
 - apply (three_vertices _ _ T D (reg_filter _ _ _ T) M K).
   intros z J R L O. apply in_DisjointFrom;split;auto.
   destruct (disjointb A R) eqn:E;[apply disjointb_correct,E|].
   exfalso. apply (Z R L) with (x:=z);[rewrite <-disjointb_correct;congruence|exact J|exact O].
 - split;[apply points_NoDup|]. split.
   + intros z H. apply in_points in H as (S&J&B). apply in_points;exists S;auto.
   + intros R L. destruct (disjointb A R) eqn:E.
     * left. intros z O. apply in_points;exists R;split;auto. apply filter_In;auto.
     * right. apply Z;auto. rewrite <-disjointb_correct;congruence.
Qed.
Check triangle_partition. Print Assumptions triangle_partition.
