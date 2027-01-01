(** A hypothetical counterexample of size 76 with no row meeting
    49 rows has minimum disjoint degree 28. *)
Require Export Average47 Five77.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition at76 F := Regular 4 F /\ length F=76%nat /\
 (forall v,In v F -> (length (Meeting v F)<=48)%nat).
Lemma floor76 F v : at76 F -> In v F -> 28<=mass (miss v F).
Proof.
 intros (_&L&M) V. specialize (M _ V).
 pose proof (meeting_disjoint_partition v F). unfold mass,miss;lia.
Qed.
Lemma directed76 F : at76 F -> 2204<=tally (fun v=>mass (miss v F)) F.
Proof.
 intros ((U&D&N)&L&_). pose proof (average47 _ U D N). pose proof (partition_sum F F).
 unfold mass in *;rewrite L in *;lia.
Qed.
Lemma order76 F : at76 F -> mass F=76.
Proof. intros [_ [L _]];unfold mass;rewrite L;reflexivity. Qed.
Lemma link76 F a b : at76 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros [U _] A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma corner8_76 F a b : at76 F -> In a F -> In b F -> ~apart80 F a b ->
 8<=mass (corners F a b).
Proof.
 intros U A B N. destruct (ap_dec F a b) as [K|(v&V&P&Q)];[contradiction|].
 apply adj_one in P,Q. apply (link76 F _ _ U A V) in P. apply (link76 F _ _ U B V) in Q.
 assert (T: tally (fun x=>adj a x+adj b x+adj v x) F<=
    tally (fun x=>1+Pentagon.bit (disjointb a x && disjointb b x)) F).
 { apply sum_lte. intros x X. specialize (P x X);specialize (Q x X).
   unfold adj,Pentagon.bit in *. destruct (disjointb a x),(disjointb b x),(disjointb v x);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted,(order76 _ U) in T.
 pose proof (floor76 _ _ U A). pose proof (floor76 _ _ U B). pose proof (floor76 _ _ U V). unfold corners,row in *;lia.
Qed.
Lemma no3_76 F a b c : at76 F -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj,(order76 _ U) in T.
 pose proof (floor76 _ _ U A);pose proof (floor76 _ _ U B);pose proof (floor76 _ _ U C);lia.
Qed.


Lemma gain_range76 F v : at76 F -> In v F -> 0<=gain78 F v<=6.
Proof.
 intros U V. pose proof (floor76 _ _ U V);pose proof (disjoint_cap34 _ _ (proj1 U) V).
 unfold gain78,mass,num in *;lia.
Qed.
Lemma gain_total76 F : at76 F -> 76<=tally (gain78 F) F.
Proof.
 intro U. pose proof (directed76 _ U).
 unfold gain78. rewrite sum_sub,linear_const,(order76 _ U);lia.
Qed.
Lemma profit8_min76 F a b c d x y z t : at76 F -> frame8 F a b c d x y z t ->
 0<=profit8 F a b c d x y z t.
Proof.
 intros U P. open_frame8 P. apply (gain_range76 _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold profit8;lia.
Qed.
Lemma start76 F : at76 F -> budget8 F 4.
Proof.
 intros U a b c d x y z t [P _].
 pose proof (sum_below _ _ _ (hits8_bound _ _ _ _ _ _ _ _ _ P)) as L.
 rewrite hits_sum78 in L;pose proof (order76 _ U);unfold row in *;lia.
Qed.

(** Both unlinked opposite corners pay into the same four units of
    deficit. They each contain at least eight rows. *)
Lemma complete76 F a b c d x y z t : at76 F -> frame8 F a b c d x y z t ->
 In y (corners F a d) -> In z (corners F b c) ->
 ~apart80 F a d -> ~apart80 F b c ->
 exists u v, full8 F a b c d x u v t.
Proof.
 intros U P Y1 Z1 ad bc. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P) as L.
 pose proof (profit8_min76 _ _ _ _ _ _ _ _ _ U P) as M.
 open_frame8 P.
 destruct (split_list (corners F a d) (fun u=>exists v, In v (corners F b c) /\ Disjoint u v)) as [R|R].
 - intros u _. destruct (split_list (corners F b c) (fun v=>Disjoint u v)) as [R|R].
   + intros v _. destruct (disjointb u v) eqn:E;[left|right];rewrite <-disjointb_correct;congruence.
   + auto.
   + right;intros (v&I&G);exact (R _ I G).
 - destruct R as (u&I&v&J&G). apply corner_in in I,J.
   destruct I as (I&au&du);destruct J as (J&bv&cv). apply adj_one in au,du,bv,cv.
   exists u,v. unfold full8,frame8;repeat apply conj;auto using link76.
 - exfalso. pose proof (corner8_76 _ _ _ U A D ad);pose proof (corner8_76 _ _ _ U B C bc).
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
   rewrite !linear_add,hits_sum78,!counted in E. pose proof (order76 _ U).
   unfold corners,row in *;lia.
Qed.

Lemma positive_bill76 F a b c d x y z t : at76 F -> full8 F a b c d x y z t ->
 forall v,In v F -> 0<=bill8 F a b c d x y z t v.
Proof.
 intros U W v V. unfold bill8. apply Z.mul_nonneg_nonneg.
 - apply (gain_range76 _ _ U),W.
 - exact (credit_pos _ _ _ _ _ _ _ _ _ W v V).
Qed.
Lemma bill_sum76 F a b c d x y z t : at76 F ->
 tally (bill8 F a b c d x y z t) F =
 gain78 F a*(12-(profit8 F a b c d x y z t - gain78 F a - gain78 F x - gain78 F y)).
Proof.
 intro U. unfold bill8,credit8. rewrite linear_mul,linear_add,!sum_sub,!linear_add,!linear_const,!count_adj,hits_sum78.
 pose proof (order76 _ U) as E. unfold row in *;rewrite E;unfold gain78;ring.
Qed.

Lemma replace76 F a b c d x y z t v n :
 at76 F -> budget8 F n -> full8 F a b c d x y z t -> n<=profit8 F a b c d x y z t ->
 In v F -> adj b v=1 -> adj x v=1 -> adj y v=1 -> gain78 F v<=gain78 F a.
Proof.
 intros U W [P H] K V B1 X1 Y1. open_frame8 P.
 apply adj_one in B1,X1,Y1.
 assert (R:full8 F v b c d x y z t).
 { unfold full8,frame8;repeat apply conj;auto using link76,Disjoint_sym. }
 specialize (W _ _ _ _ _ _ _ _ R);unfold profit8 in *;lia.
Qed.
