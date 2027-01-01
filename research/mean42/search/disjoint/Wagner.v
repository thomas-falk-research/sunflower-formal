(** Degree accounting for the order 78 case of the PathGraph reduction. *)
Require Export MixedPath.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition at78 F := Regular 4 F /\ length F=78%nat.
Lemma deg28 F v : at78 F -> In v F -> 28<=mass (miss v F).
Proof.
 intros ((U&D&N)&L) V. pose proof (meeting50 F v U D N V).
 pose proof (meeting_disjoint_partition v F). unfold mass,miss;lia.
Qed.
Lemma total78 F : at78 F -> 2340<=tally (fun v=>mass (miss v F)) F.
Proof.
 intros ((U&D&N)&L). pose proof (average48 _ U D N). pose proof (partition_sum F F).
 unfold mass in *;rewrite L in *;lia.
Qed.
Lemma order78 F : at78 F -> mass F=78.
Proof. intros [_ L];unfold mass;rewrite L;reflexivity. Qed.
Lemma link78 F a b : at78 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros [U _] A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma corner6 F a b : at78 F -> In a F -> In b F -> ~apart80 F a b ->
 6<=mass (corners F a b).
Proof.
 intros U A B N. destruct (ap_dec F a b) as [K|(v&V&P&Q)];[contradiction|].
 apply adj_one in P,Q. apply (link78 F _ _ U A V) in P. apply (link78 F _ _ U B V) in Q.
 assert (T: tally (fun x=>adj a x+adj b x+adj v x) F<=
    tally (fun x=>1+Pentagon.bit (disjointb a x && disjointb b x)) F).
 { apply sum_lte. intros x X. specialize (P x X);specialize (Q x X).
   unfold adj,Pentagon.bit in *. destruct (disjointb a x),(disjointb b x),(disjointb v x);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted,(order78 _ U) in T.
 pose proof (deg28 _ _ U A). pose proof (deg28 _ _ U B). pose proof (deg28 _ _ U V). unfold corners,row in *;lia.
Qed.
Lemma no3_78 F a b c : at78 F -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj,(order78 _ U) in T.
 pose proof (deg28 _ _ U A);pose proof (deg28 _ _ U B);pose proof (deg28 _ _ U C);lia.
Qed.


Definition gain78 F v := mass (miss v F)-28.
Definition profit8 F a b c d x y z t := gain78 F a+gain78 F b+gain78 F c+gain78 F d+
 gain78 F x+gain78 F y+gain78 F z+gain78 F t.
Definition budget8 F n := forall a b c d x y z t, full8 F a b c d x y z t -> profit8 F a b c d x y z t<=n.

Lemma gain78_range F v : at78 F -> In v F -> 0<=gain78 F v<=6.
Proof.
 intros U V. pose proof (deg28 _ _ U V);pose proof (disjoint_cap34 _ _ (proj1 U) V).
 unfold gain78,mass,num in *;lia.
Qed.
Lemma gain78_total F : at78 F -> 156<=tally (gain78 F) F.
Proof.
 intro U. pose proof (total78 _ U).
 unfold gain78. rewrite sum_sub,linear_const,(order78 _ U);lia.
Qed.
Lemma hits_sum78 F a b c d x y z t :
 tally (eight_hits a b c d x y z t) F=224+profit8 F a b c d x y z t.
Proof. unfold eight_hits,profit8,gain78;rewrite !linear_add,!count_adj;lia. Qed.
Lemma profit8_min F a b c d x y z t : at78 F -> frame8 F a b c d x y z t ->
 0<=profit8 F a b c d x y z t.
Proof.
 intros U P. open_frame8 P. apply (gain78_range _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold profit8;lia.
Qed.
Lemma start78 F : at78 F -> budget8 F 10.
Proof.
 intros U a b c d x y z t [P _].
 pose proof (sum_below _ _ _ (hits8_bound _ _ _ _ _ _ _ _ _ P)) as L.
 rewrite hits_sum78 in L;pose proof (order78 _ U);unfold row in *;lia.
Qed.

(** Both unlinked opposite corners pay into the same ten units of
    deficit. They each contain at least six rows. *)
Lemma complete78 F a b c d x y z t : at78 F -> frame8 F a b c d x y z t ->
 In y (corners F a d) -> In z (corners F b c) ->
 ~apart80 F a d -> ~apart80 F b c ->
 exists u v, full8 F a b c d x u v t.
Proof.
 intros U P Y1 Z1 ad bc. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P) as L.
 pose proof (profit8_min _ _ _ _ _ _ _ _ _ U P) as M.
 open_frame8 P.
 destruct (split_list (corners F a d) (fun u=>exists v, In v (corners F b c) /\ Disjoint u v)) as [R|R].
 - intros u _. destruct (split_list (corners F b c) (fun v=>Disjoint u v)) as [R|R].
   + intros v _. destruct (disjointb u v) eqn:E;[left|right];rewrite <-disjointb_correct;congruence.
   + auto.
   + right;intros (v&I&G);exact (R _ I G).
 - destruct R as (u&I&v&J&G). apply corner_in in I,J.
   destruct I as (I&au&du);destruct J as (J&bv&cv). apply adj_one in au,du,bv,cv.
   exists u,v. unfold full8,frame8;repeat apply conj;auto using link78.
 - exfalso. pose proof (corner6 _ _ _ U A D ad);pose proof (corner6 _ _ _ U B C bc).
   assert (E:tally (fun v=>eight_hits a b c d x y z t v+
         Pentagon.bit (disjointb a v && disjointb d v)+Pentagon.bit (disjointb b v && disjointb c v)) F<=mass F*3).
   { apply sum_below;intros v V. specialize (L v V).
     pose proof (ab _ V);pose proof (cd _ V);pose proof (ax _ V);pose proof (dt _ V).
     pose proof (bz _ V);pose proof (ay _ V);pose proof (bt _ V);pose proof (cx _ V).
     pose proof (adj01 z v);pose proof (adj01 y v). unfold eight_hits in *.
     destruct (disjointb a v && disjointb d v) eqn:G.
     + assert (I:In v (corners F a d)) by (apply filter_In;auto).
       assert (adj z v<>1) by (intro K;apply (R v I);exists z;split;auto;apply Disjoint_sym,adj_one;auto).
       apply corner_in in I as (_&K&Q).
       destruct (disjointb b v && disjointb c v) eqn:G'.
       * assert (J:In v (corners F b c)) by (apply filter_In;auto).
         apply corner_in in J as (_&J&_);lia.
       * cbn [Pentagon.bit];lia.
     + destruct (disjointb b v && disjointb c v) eqn:G';[|cbn [Pentagon.bit];lia].
       assert (J:In v (corners F b c)) by (apply filter_In;auto).
       assert (adj y v<>1) by (intro K;apply (R y Y1);exists v;split;auto;apply adj_one;auto).
       apply corner_in in J as (_&K&Q). cbn [Pentagon.bit];lia. }
   rewrite !linear_add,hits_sum78,!counted in E. pose proof (order78 _ U).
   unfold corners,row in *;lia.
Qed.

(** The arguments are in PathGraph order. The cyclic order is
    a,x,c,z,b,t,d,y. *)
Lemma rotate8 F a b c d x y z t : full8 F a b c d x y z t -> full8 F x t z y c a b d.
Proof.
 intros [P H]. open_frame8 P. unfold full8,frame8;repeat apply conj;auto using ap_sym.
Qed.
Lemma reflect8 F a b c d x y z t : full8 F a b c d x y z t -> full8 F a b d c y x t z.
Proof.
 intros [P H]. open_frame8 P. unfold full8,frame8;repeat apply conj;auto using ap_sym.
Qed.

Definition credit8 a b c d x y z t v := adj a v + adj x v + adj y v - 1 +
  (3 - eight_hits a b c d x y z t v).
Lemma credit_pos F a b c d x y z t : full8 F a b c d x y z t ->
 forall v,In v F -> 0<=credit8 a b c d x y z t v.
Proof.
 intros [P H] v V. open_frame8 P.
 pose proof (bz v V);pose proof (bt v V);pose proof (cz v V);pose proof (dt v V).
 pose proof (cd v V);pose proof (adj01 b v);pose proof (adj01 z v);pose proof (adj01 t v).
 unfold credit8,eight_hits. destruct (Z.eq_dec (adj b v) 0);lia.
Qed.

Definition bill8 F a b c d x y z t v := gain78 F a * credit8 a b c d x y z t v.
Lemma bill_pos F a b c d x y z t : at78 F -> full8 F a b c d x y z t ->
 forall v,In v F -> 0<=bill8 F a b c d x y z t v.
Proof.
 intros U W v V. unfold bill8. apply Z.mul_nonneg_nonneg.
 - apply (gain78_range _ _ U),W.
 - exact (credit_pos _ _ _ _ _ _ _ _ _ W v V).
Qed.
Lemma bill_sum F a b c d x y z t : at78 F ->
 tally (bill8 F a b c d x y z t) F =
 gain78 F a*(16-(profit8 F a b c d x y z t - gain78 F a - gain78 F x - gain78 F y)).
Proof.
 intro U. unfold bill8,credit8. rewrite linear_mul,linear_add,!sum_sub,!linear_add,!linear_const,!count_adj,hits_sum78.
 pose proof (order78 _ U) as E. unfold row in *;rewrite E;unfold gain78;ring.
Qed.

Lemma replace8 F a b c d x y z t v n :
 at78 F -> budget8 F n -> full8 F a b c d x y z t -> n<=profit8 F a b c d x y z t ->
 In v F -> adj b v=1 -> adj x v=1 -> adj y v=1 -> gain78 F v<=gain78 F a.
Proof.
 intros U W [P H] K V B1 X1 Y1. open_frame8 P.
 apply adj_one in B1,X1,Y1.
 assert (R:full8 F v b c d x y z t).
 { unfold full8,frame8;repeat apply conj;auto using link78,Disjoint_sym. }
 specialize (W _ _ _ _ _ _ _ _ R);unfold profit8 in *;lia.
Qed.
