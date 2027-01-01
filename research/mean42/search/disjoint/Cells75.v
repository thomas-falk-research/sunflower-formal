(** Recover the actual classes of a complete Wagner blow-up. *)
Require Export Edges75.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition inside75 b x y v := disjointb b v && disjointb x v && disjointb y v.
Definition cell75 F b x y := filter (inside75 b x y) F.
Lemma member75 F b x y v : In v (cell75 F b x y) <->
 In v F /\ adj b v=1 /\ adj x v=1 /\ adj y v=1.
Proof.
 unfold cell75,inside75. rewrite filter_In,!andb_true_iff,!disjointb_correct,!adj_one;tauto.
Qed.
Lemma cell_position75 F a b c d x y z t v : at75 F -> full8 F a b c d x y z t ->
 In v (cell75 F b x y) -> position75 F b x y v.
Proof.
 intros U [P H] M. open_frame8 P.
 apply member75 in M as (I&J&K&L);apply adj_one in J,K,L.
 repeat apply conj;auto using link75,Disjoint_sym.
Qed.
Lemma size75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 mass (cell75 F b x y)=mass (miss a F)+mass (miss x F)+mass (miss y F)-75.
Proof.
 intros U W.
 assert (E:tally (fun v=>Pentagon.bit (inside75 b x y v)) F=
           tally (fun v=>adj a v+adj x v+adj y v-1) F).
 { apply sum_same;intros v V. pose proof (exact_hits75 _ _ _ _ _ _ _ _ _ U W _ V) as H.
   destruct W as [P yz];open_frame8 P.
   pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
     (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
     (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (yz v V) H) as I.
   assert (Q:Pentagon.bit (inside75 b x y v)=1 <-> adj b v=1 /\ adj x v=1 /\ adj y v=1).
   { unfold inside75,adj,Pentagon.bit;destruct (disjointb b v),(disjointb x v),(disjointb y v);cbn;lia. }
   pose proof (bit01 (inside75 b x y v)).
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
 pose proof (order75 _ U);unfold cell75,row in *;lia.
Qed.
Lemma sep_all75 A B : (forall v w,In v A -> In w B -> Disjoint v w) -> sep77 A B.
Proof.
 intros H i I J. apply in_points in I as (v&V&P);apply in_points in J as (w&W&Q).
 exact (H _ _ V W i P Q).
Qed.
Lemma next_edges75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 sep77 (cell75 F b x y) (cell75 F t c a) /\
 sep77 (cell75 F b x y) (cell75 F a t z) /\
 sep77 (cell75 F b x y) (cell75 F z a d).
Proof.
 intros U P0.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 assert (pos:position75 F b x y a) by (destruct P0 as [P _];open_frame8 P;repeat apply conj;auto).
 split;[|split];apply sep_all75;intros v w V W;
 pose proof (exchange75 _ _ _ _ _ _ _ _ _ _ P0 (cell_position75 _ _ _ _ _ _ _ _ _ _ U P0 V)) as Q0;
 pose proof (same_neighbors75 _ _ _ _ _ _ _ _ _ _ w U Q0 pos) as transfer.
 - apply (cell_position75 _ _ _ _ _ _ _ _ _ _ U P1) in W.
   destruct W as (I&J&K&L).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q0) as Q1.
   assert (N:position75 F t c v w) by (repeat apply conj;auto using ap_sym).
   pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U Q1 N). apply adj_one;tauto.
 - apply (cell_position75 _ _ _ _ _ _ _ _ _ _ U P4) in W.
   destruct W as (I&J&K&L).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q0) as Q1.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q1) as Q2.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q2) as Q3.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q3) as Q4.
   assert (N:position75 F v t z w) by (repeat apply conj;auto using ap_sym).
   pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U Q4 N). apply adj_one;tauto.
 - apply (cell_position75 _ _ _ _ _ _ _ _ _ _ U P7) in W.
   destruct W as (I&J&K&L).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q0) as Q1.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q1) as Q2.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q2) as Q3.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q3) as Q4.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q4) as Q5.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q5) as Q6.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ Q6) as Q7.
   assert (N:position75 F z v d w) by (repeat apply conj;auto using ap_sym).
   pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U Q7 N). apply adj_one;tauto.
Qed.

Lemma block0_75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 joined80 (cell75 F b x y) ((cell75 F d z x)++(cell75 F x d b)).
Proof.
 intros U W.
 assert (M:incl ((cell75 F b x y)++(cell75 F d z x)++(cell75 F x d b)) (miss x F)).
 { intros r R;rewrite !in_app_iff,!member75,!adj_one in R;apply in_DisjointFrom;tauto. }
 pose proof (proj1 U) as G.
 assert (ND:NoDup ((cell75 F b x y)++(cell75 F d z x)++(cell75 F x d b))).
 { repeat apply NoDup_app_disjoint;try (apply NoDup_filter,simple,G).
   all: intros v V R;pose proof (proj1 (member75 _ _ _ _ _) V) as I;
     pose proof (exact_hits75 _ _ _ _ _ _ _ _ _ U W _ (proj1 I)) as L;
     rewrite ?in_app_iff,!member75 in R;unfold eight_hits in L;
     pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v);pose proof (adj01 d v);
     pose proof (adj01 x v);pose proof (adj01 y v);pose proof (adj01 z v);pose proof (adj01 t v);lia. }
 destruct W as [P _];open_frame8 P. split.
 - apply (reg_sub 4 (miss x F));[apply reg_filter,G|exact ND|exact M].
 - intros v w V R;apply (apart_inter 3 F x G X);auto.
Qed.
Lemma block1_75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 joined80 (cell75 F b x y) ((cell75 F y b c)++(cell75 F c y t)).
Proof.
 intros U W.
 assert (M:incl ((cell75 F b x y)++(cell75 F y b c)++(cell75 F c y t)) (miss y F)).
 { intros r R;rewrite !in_app_iff,!member75,!adj_one in R;apply in_DisjointFrom;tauto. }
 pose proof (proj1 U) as G.
 assert (ND:NoDup ((cell75 F b x y)++(cell75 F y b c)++(cell75 F c y t))).
 { repeat apply NoDup_app_disjoint;try (apply NoDup_filter,simple,G).
   all: intros v V R;pose proof (proj1 (member75 _ _ _ _ _) V) as I;
     pose proof (exact_hits75 _ _ _ _ _ _ _ _ _ U W _ (proj1 I)) as L;
     rewrite ?in_app_iff,!member75 in R;unfold eight_hits in L;
     pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v);pose proof (adj01 d v);
     pose proof (adj01 x v);pose proof (adj01 y v);pose proof (adj01 z v);pose proof (adj01 t v);lia. }
 destruct W as [P _];open_frame8 P. split.
 - apply (reg_sub 4 (miss y F));[apply reg_filter,G|exact ND|exact M].
 - intros v w V R;apply (apart_inter 3 F y G Y);auto.
Qed.

Lemma one_wing75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 wing77 (cell75 F b x y) (cell75 F t c a) (cell75 F d z x) (cell75 F y b c) (cell75 F a t z) (cell75 F x d b) (cell75 F c y t) (cell75 F z a d).
Proof.
 intros U W. destruct (next_edges75 _ _ _ _ _ _ _ _ _ U W) as (I&J&K).
 split.
 - assert (A:In a (cell75 F b x y)).
   { apply member75;split;[apply W|apply (first_edges75 _ _ _ _ _ _ _ _ _ U W)]. }
   intro E;rewrite E in A;contradiction.
 - exact (conj I (conj J (conj K (conj (block0_75 _ _ _ _ _ _ _ _ _ U W)
    (block1_75 _ _ _ _ _ _ _ _ _ U W))))).
Qed.

Lemma all_wings75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 bands77 (cell75 F b x y) (cell75 F t c a) (cell75 F d z x) (cell75 F y b c) (cell75 F a t z) (cell75 F x d b) (cell75 F c y t) (cell75 F z a d).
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
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P0)|].
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P1)|].
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P2)|].
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P3)|].
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P4)|].
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P5)|].
 split;[exact (one_wing75 _ _ _ _ _ _ _ _ _ U P6)|].
 exact (one_wing75 _ _ _ _ _ _ _ _ _ U P7).
Qed.
