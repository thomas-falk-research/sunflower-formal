(** A tight full frame forces a path that violates the all-eleven cut. *)
Require Export WagnerPeak.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma tight_hits F a b c d x y z t : at78 F -> tight78 F a b c d x y z t ->
 forall v, In v F -> eight_hits a b c d x y z t v=3.
Proof.
 intros U [[P _] [L _]]. apply exact_top;[exact (hits8_bound _ _ _ _ _ _ _ _ _ P)|].
 rewrite hits_sum78,L;pose proof (order78 _ U);unfold row in *;lia.
Qed.
Lemma corners_flip F x y : corners F x y=corners F y x.
Proof.
 unfold corners. apply filter_ext;intro;apply Bool.andb_comm.
Qed.
Lemma join_corner78 F u i j : at78 F -> In u F -> apart80 F i j ->
 joined80 (corners F i u) (corners F u j).
Proof.
 intros [U _] I D.
 assert (M:incl (corners F i u++corners F u j) (miss u F)).
 { intros r R;rewrite in_app_iff,!corner_in,!adj_one in R;apply in_DisjointFrom;tauto. }
 split.
 - apply (reg_sub 4 (miss u F));[apply reg_filter,U| |exact M].
   apply NoDup_app_disjoint;[apply NoDup_filter,simple,U|apply NoDup_filter,simple,U|].
   intros v V W. apply corner_in in V,W. destruct V as (V&L&_);destruct W as (_&_&R).
   specialize (D _ V);lia.
 - intros v w V W;apply (apart_inter 3 F u U I);auto.
Qed.

Lemma three_count F a x y : at78 F -> apart80 F a x -> apart80 F a y ->
 6+gain78 F a+gain78 F x+gain78 F y<=mass (corners F x y).
Proof.
 intros U P Q.
 assert (E:tally (fun v=>adj a v+adj x v+adj y v) F<=
    tally (fun v=>1+Pentagon.bit (disjointb x v && disjointb y v)) F).
 { apply sum_lte;intros v V;specialize (P _ V);specialize (Q _ V).
   unfold adj,Pentagon.bit in *. destruct (disjointb a v),(disjointb x v),(disjointb y v);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted in E.
 pose proof (order78 _ U);unfold gain78,corners,row in *;lia.
Qed.

Lemma wide_middle F a b c d x y z t : at78 F -> tight78 F a b c d x y z t ->
 10<=mass (corners F x d) /\ 22-gain78 F a-gain78 F y<=mass (corners F x d).
Proof.
 intros U W. pose proof (tight_hits _ _ _ _ _ _ _ _ _ U W) as R.
 destruct W as [[P yz] _]. open_frame8 P.
 assert (E:tally (fun _=>1) F<=
    tally (fun v=>adj a v+adj y v+Pentagon.bit (disjointb x v && disjointb d v)) F).
 { apply sum_lte;intros v V;specialize (R _ V);unfold eight_hits in R.
   pose proof (bz v V);pose proof (bt v V);pose proof (cz v V);pose proof (dt v V).
   pose proof (cd v V);pose proof (xt v V);pose proof (cx v V).
   pose proof (adj01 a v);pose proof (adj01 y v);pose proof (adj01 b v).
   pose proof (adj01 t v);pose proof (adj01 z v);pose proof (adj01 c v).
   assert (K:1<=adj a v+adj y v+adj x v /\ 1<=adj a v+adj y v+adj d v).
   { pose proof (adj01 x v);pose proof (adj01 d v);split;lia. }
   clear -K. unfold adj,Pentagon.bit in *.
   destruct (disjointb a v),(disjointb y v),(disjointb x v),(disjointb d v);simpl in *;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted in E.
 pose proof (gain78_range _ _ U A);pose proof (gain78_range _ _ U Y).
 pose proof (order78 _ U);unfold gain78,corners,row in *;lia.
Qed.

Lemma dominate78 F a b c d x y z t v : at78 F -> tight78 F a b c d x y z t ->
 In v (corners F x y) -> incl (miss v F) (miss a F).
Proof.
 intros U W V r I. apply in_DisjointFrom in I as [R D1].
 pose proof (tight_hits _ _ _ _ _ _ _ _ _ U W _ R) as G. unfold eight_hits in G.
 destruct W as [[P yz] _]. open_frame8 P.
 apply corner_in in V as (V&X1&Y1). apply adj_one in X1,Y1.
 pose proof (adj_edge _ _ _ _ (proj1 U) R X V X1).
 pose proof (adj_edge _ _ _ _ (proj1 U) R Y V Y1). apply adj_one in D1.
 pose proof (bz r R);pose proof (bt r R);pose proof (cz r R);pose proof (dt r R).
 pose proof (cd r R);pose proof (adj01 a r);pose proof (adj01 b r);pose proof (adj01 z r);
 pose proof (adj01 t r);pose proof (adj01 x r);pose proof (adj01 y r).
 apply in_DisjointFrom;split;auto. apply adj_one. destruct (Z.eq_dec (adj b r) 0);lia.
Qed.

Lemma deficit78 F a b c d x y z t v B : at78 F -> tight78 F a b c d x y z t ->
 In v (corners F x y) -> incl B (miss a F) -> NoDup B ->
 gain78 F v + mass (Meeting v B)<=gain78 F a.
Proof.
 intros U W V I N. pose proof (dominate78 _ _ _ _ _ _ _ _ _ _ U W V) as D.
 assert (E:NoDup (miss v F ++ Meeting v B)).
 { apply NoDup_app_disjoint;[apply NoDup_filter,simple,U|apply NoDup_filter,N|].
   intros r R T;apply in_DisjointFrom in R as [_ R];unfold Meeting in T;apply filter_In in T as [_ T].
   rewrite <-disjointb_correct in R;rewrite R in T;discriminate. }
 assert (J:incl (miss v F ++ Meeting v B) (miss a F)).
 { apply incl_app;auto;intros r R;apply filter_In in R;apply I;tauto. }
 pose proof (NoDup_incl_length E J) as L. rewrite app_length in L. unfold gain78,mass,row in *;lia.
Qed.

Lemma metering78 (p:row->bool) B F :
 tally (fun v=>if p v then mass (Meeting v B) else 0) F = lack (filter p F) B.
Proof.
 unfold lack;induction F as [|v F IH];[reflexivity|];cbn [filter tally];destruct (p v);cbn [tally];lia.
Qed.

Lemma missing78 F a b c d x y z t B : at78 F -> tight78 F a b c d x y z t ->
 incl B (miss a F) -> NoDup B -> lack (corners F x y) B<=4.
Proof.
 intros U W I N. pose proof W as [P0 [M Q]].
 pose proof (charge78 _ _ _ _ _ _ _ _ _ _ U (start78 _ U) P0 ltac:(lia)) as H.
 assert (D:tally (fun v=>gain78 F v+
      (if (disjointb x v && disjointb y v)%bool then mass (Meeting v B) else 0)) F<=
     tally (cost8 F a b c d x y z t) F).
 { apply sum_lte;intros v V.
   destruct (disjointb x v && disjointb y v)%bool eqn:E;[|specialize (H _ V);lia].
   assert (J:In v (corners F x y)) by (apply filter_In;auto).
   pose proof (deficit78 _ _ _ _ _ _ _ _ _ _ _ U W J I N) as L.
   apply corner_in in J as (_&X&Y).
   pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P0) _ V) as R.
   assert (A:gain78 F a<=bill8 F a b c d x y z t v).
   { pose proof (adj01 a v);pose proof (gain78_range _ _ U (proj1 (proj1 P0))).
     unfold bill8,credit8;nia. }
   unfold cost8.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P1 _ V).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P2 _ V).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P3 _ V).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P4 _ V).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P5 _ V).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P6 _ V).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7;pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P7 _ V).
   lia. }
 rewrite linear_add,metering78,cost_sum78 in D by auto.
 pose proof (gain78_total _ U) as T0. unfold corners,row in *. clear -D M Q T0 U P0.
 rename B into BB;rename D into D1. destruct P0 as [P _];open_frame8 P. apply (gain78_range _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold loss8 in D1;nia.
Qed.

Lemma no_peak78 F : at78 F -> ~peak78 F.
Proof.
 intros U (a&b&c&d&x&y&z&t&W&K&L).
 pose proof (turn78 _ _ _ _ _ _ _ _ _ W) as W1.
 pose proof (wide_middle _ _ _ _ _ _ _ _ _ U W) as G.
 pose proof W as [[P yz] [M _]]. open_frame8 P.
 pose proof (three_count _ _ _ _ U ax ay) as LP.
 pose proof (three_count _ _ _ _ U (ap_sym _ _ _ ay) (ap_sym _ _ _ dy)) as LB.
 pose proof (three_count _ _ _ _ U (ap_sym _ _ _ ax) (ap_sym _ _ _ cx)) as LQ.
 assert (PB:lack (corners F x y) (corners F d a)<=4).
 { apply (missing78 _ _ _ _ _ _ _ _ _ _ U W).
   - intros v V;apply corner_in in V;rewrite !adj_one in V;apply in_DisjointFrom;tauto.
   - apply NoDup_filter,simple,U. }
 assert (QA:lack (corners F a c) (corners F x d)<=4).
 { rewrite (corners_flip _ a c). apply (missing78 _ _ _ _ _ _ _ _ _ _ U W1).
   - intros v V;apply corner_in in V;rewrite !adj_one in V;apply in_DisjointFrom;tauto.
   - apply NoDup_filter,simple,U. }
 assert (PA:joined80 (corners F y x) (corners F x d)) by
   (apply (join_corner78 _ _ _ _ U X (ap_sym _ _ _ dy))).
 pose proof (join_corner78 _ _ _ _ U D (ap_sym _ _ _ ax)) as AB.
 pose proof (join_corner78 _ _ _ _ U A (ap_sym _ _ _ cd)) as BQ.
 apply (path11 _ _ _ _ PA AB BQ).
 - rewrite (corners_flip _ y x),(corners_flip _ d a).
   unfold room22. rewrite (corners_flip _ d a) in PB.
   pose proof (gain78_range _ _ U Y);pose proof (gain78_range _ _ U D);lia.
 - unfold room22. rewrite (lack_flip (corners F x d)).
   apply (gain78_range _ _ U) in A,B,C,D,X,Y,Z,T. unfold profit8 in M;lia.
Qed.
