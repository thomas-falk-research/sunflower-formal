(** With zero incidence loss, exchanging a position preserves every
    disjoint edge, so there is no need to bound exceptional rows. *)
Require Export ZeroFrame.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition inside9 b x y v := disjointb b v && disjointb x v && disjointb y v.
Definition cell9 F b x y := filter (inside9 b x y) F.
Lemma member9 F b x y v : In v (cell9 F b x y) <->
 In v F /\ adj b v=1 /\ adj x v=1 /\ adj y v=1.
Proof.
 unfold cell9,inside9. rewrite filter_In,!andb_true_iff,!disjointb_correct,!adj_one;tauto.
Qed.
Lemma size9 F k a b c d x y z t : high9 F k -> full8 F a b c d x y z t ->
 9<=mass (cell9 F b x y).
Proof.
 intros U W.
 assert (E:tally (fun v=>Pentagon.bit (inside9 b x y v)) F=
           tally (fun v=>adj a v+adj x v+adj y v-1) F).
 { apply sum_same;intros v V. pose proof (exact_frame9 _ _ _ _ _ _ _ _ _ _ U (proj1 W) _ V) as H.
   destruct W as [P yz];open_frame8 P.
   pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
     (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
     (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (yz v V) H) as I.
   assert (Q:Pentagon.bit (inside9 b x y v)=1 <-> adj b v=1 /\ adj x v=1 /\ adj y v=1).
   { unfold inside9,adj,Pentagon.bit;destruct (disjointb b v),(disjointb x v),(disjointb y v);cbn;lia. }
   pose proof (bit01 (inside9 b x y v)).
   pose proof (adj01 a v).
   pose proof (adj01 b v).
   pose proof (adj01 c v).
   pose proof (adj01 d v).
   pose proof (adj01 x v).
   pose proof (adj01 y v).
   pose proof (adj01 z v).
   pose proof (adj01 t v).
   unfold eight_hits in H;destruct I as [I|[I|[I|[I|[I|[I|[I|I]]]]]]];lia. }
 rewrite counted,sum_sub,!linear_add,!count_adj,linear_const in E.
 pose proof (budget9 _ _ U). destruct W as [P _]. open_frame8 P.
 apply (floor9 _ _ _ U) in A,X,Y. unfold cell9,row in *;lia.
Qed.
Lemma sep_all9 A B : (forall v w,In v A -> In w B -> Disjoint v w) -> sep77 A B.
Proof.
 intros H i I J. apply in_points in I as (v&V&P);apply in_points in J as (w&W&Q).
 exact (H _ _ V W i P Q).
Qed.
Lemma next_edges9 F k a b c d x y z t : high9 F k -> full8 F a b c d x y z t ->
 sep77 (cell9 F b x y) (cell9 F t c a) /\
 sep77 (cell9 F b x y) (cell9 F a t z) /\
 sep77 (cell9 F b x y) (cell9 F z a d).
Proof.
 intros U P. split;[|split];apply sep_all9;intros v w V W;
 apply member9 in V as (I&J&K&L);apply member9 in W as (M&N&O&Q);
 apply adj_one;rewrite (exchange_edge9 _ _ _ _ _ _ _ _ _ _ _ _ U P I J K L M);auto.
Qed.

Lemma block0_9 F k a b c d x y z t : high9 F k -> full8 F a b c d x y z t ->
 joined80 (cell9 F b x y) ((cell9 F d z x)++(cell9 F x d b)).
Proof.
 intros U W.
 assert (M:incl ((cell9 F b x y)++(cell9 F d z x)++(cell9 F x d b)) (miss x F)).
 { intros r R;rewrite !in_app_iff,!member9,!adj_one in R;apply in_DisjointFrom;tauto. }
 pose proof (proj1 U) as G.
 assert (ND:NoDup ((cell9 F b x y)++(cell9 F d z x)++(cell9 F x d b))).
 { repeat apply NoDup_app_disjoint;try (apply NoDup_filter,simple,G).
   all: intros v V R;pose proof (proj1 (member9 _ _ _ _ _) V) as I;
     pose proof (exact_frame9 _ _ _ _ _ _ _ _ _ _ U (proj1 W) _ (proj1 I)) as L;
     rewrite ?in_app_iff,!member9 in R;unfold eight_hits in L;
     pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v);pose proof (adj01 d v);
     pose proof (adj01 x v);pose proof (adj01 y v);pose proof (adj01 z v);pose proof (adj01 t v);lia. }
 destruct W as [P _];open_frame8 P. split.
 - apply (reg_sub 4 (miss x F));[apply reg_filter,G|exact ND|exact M].
 - intros v w V R;apply (apart_inter 3 F x G X);auto.
Qed.
Lemma block1_9 F k a b c d x y z t : high9 F k -> full8 F a b c d x y z t ->
 joined80 (cell9 F b x y) ((cell9 F y b c)++(cell9 F c y t)).
Proof.
 intros U W.
 assert (M:incl ((cell9 F b x y)++(cell9 F y b c)++(cell9 F c y t)) (miss y F)).
 { intros r R;rewrite !in_app_iff,!member9,!adj_one in R;apply in_DisjointFrom;tauto. }
 pose proof (proj1 U) as G.
 assert (ND:NoDup ((cell9 F b x y)++(cell9 F y b c)++(cell9 F c y t))).
 { repeat apply NoDup_app_disjoint;try (apply NoDup_filter,simple,G).
   all: intros v V R;pose proof (proj1 (member9 _ _ _ _ _) V) as I;
     pose proof (exact_frame9 _ _ _ _ _ _ _ _ _ _ U (proj1 W) _ (proj1 I)) as L;
     rewrite ?in_app_iff,!member9 in R;unfold eight_hits in L;
     pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v);pose proof (adj01 d v);
     pose proof (adj01 x v);pose proof (adj01 y v);pose proof (adj01 z v);pose proof (adj01 t v);lia. }
 destruct W as [P _];open_frame8 P. split.
 - apply (reg_sub 4 (miss y F));[apply reg_filter,G|exact ND|exact M].
 - intros v w V R;apply (apart_inter 3 F y G Y);auto.
Qed.

Lemma one_wing9 F k a b c d x y z t : high9 F k -> full8 F a b c d x y z t ->
 wing77 (cell9 F b x y) (cell9 F t c a) (cell9 F d z x) (cell9 F y b c) (cell9 F a t z) (cell9 F x d b) (cell9 F c y t) (cell9 F z a d).
Proof.
 intros U W. destruct (next_edges9 _ _ _ _ _ _ _ _ _ _ U W) as (I&J&K).
 split.
 - pose proof (size9 _ _ _ _ _ _ _ _ _ _ U W) as L.
   intro E;rewrite E in L;unfold mass in L;cbn in L;lia.
 - exact (conj I (conj J (conj K (conj (block0_9 _ _ _ _ _ _ _ _ _ _ U W)
    (block1_9 _ _ _ _ _ _ _ _ _ _ U W))))).
Qed.

Lemma all_wings9 F k a b c d x y z t : high9 F k -> full8 F a b c d x y z t ->
 bands77 (cell9 F b x y) (cell9 F t c a) (cell9 F d z x) (cell9 F y b c) (cell9 F a t z) (cell9 F x d b) (cell9 F c y t) (cell9 F z a d).
Proof.
 intros U P0.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 unfold bands77.
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P0)|].
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P1)|].
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P2)|].
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P3)|].
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P4)|].
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P5)|].
 split;[exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P6)|].
 exact (one_wing9 _ _ _ _ _ _ _ _ _ _ U P7).
Qed.

Theorem no_frame9 F k a b c d x y z t : high9 F k -> frame8 F a b c d x y z t -> False.
Proof.
 intros U P. pose proof (complete9 _ _ _ _ _ _ _ _ _ _ U P) as P0.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (all_wings9 _ _ _ _ _ _ _ _ _ _ U P0) as W.
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P0).
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P2).
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P3).
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P4).
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P5).
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P6).
 pose proof (size9 _ _ _ _ _ _ _ _ _ _ U P7).
 apply (no_nine_ring _ _ _ _ _ _ _ _ W);unfold mass,row in *;lia.
Qed.
