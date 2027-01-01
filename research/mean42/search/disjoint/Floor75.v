(** At order 75 the minimum disjoint degree is 28. *)
Require Export At75.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition at75 F := Regular 4 F /\ length F=75%nat /\
 (forall v,In v F -> (length (Meeting v F)<=47)%nat).
Lemma floor75 F v : at75 F -> In v F -> 28<=mass (miss v F).
Proof.
 intros (_&L&M) V. specialize (M _ V).
 pose proof (meeting_disjoint_partition v F). unfold mass,miss;lia.
Qed.
Lemma directed75 F : at75 F -> 2100<=tally (fun v=>mass (miss v F)) F.
Proof.
 intros ((U&D&N)&L&_). pose proof (average47 _ U D N). pose proof (partition_sum F F).
 unfold mass in *;rewrite L in *;lia.
Qed.
Lemma order75 F : at75 F -> mass F=75.
Proof. intros [_ [L _]];unfold mass;rewrite L;reflexivity. Qed.
Lemma link75 F a b : at75 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros [U _] A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma corner9_75 F a b : at75 F -> In a F -> In b F -> ~apart80 F a b ->
 9<=mass (corners F a b).
Proof.
 intros U A B N. destruct (ap_dec F a b) as [K|(v&V&P&Q)];[contradiction|].
 apply adj_one in P,Q. apply (link75 F _ _ U A V) in P. apply (link75 F _ _ U B V) in Q.
 assert (T: tally (fun x=>adj a x+adj b x+adj v x) F<=
    tally (fun x=>1+Pentagon.bit (disjointb a x && disjointb b x)) F).
 { apply sum_lte. intros x X. specialize (P x X);specialize (Q x X).
   unfold adj,Pentagon.bit in *. destruct (disjointb a x),(disjointb b x),(disjointb v x);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted,(order75 _ U) in T.
 pose proof (floor75 _ _ U A). pose proof (floor75 _ _ U B). pose proof (floor75 _ _ U V). unfold corners,row in *;lia.
Qed.
Lemma no3_75 F a b c : at75 F -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj,(order75 _ U) in T.
 pose proof (floor75 _ _ U A);pose proof (floor75 _ _ U B);pose proof (floor75 _ _ U C);lia.
Qed.


Lemma gain_range75 F v : at75 F -> In v F -> 0<=gain78 F v<=6.
Proof.
 intros U V. pose proof (floor75 _ _ U V);pose proof (disjoint_cap34 _ _ (proj1 U) V).
 unfold gain78,mass,num in *;lia.
Qed.
Lemma profit8_min75 F a b c d x y z t : at75 F -> frame8 F a b c d x y z t ->
 0<=profit8 F a b c d x y z t.
Proof.
 intros U P. open_frame8 P. apply (gain_range75 _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold profit8;lia.
Qed.
Lemma complete75 F a b c d x y z t : at75 F -> frame8 F a b c d x y z t ->
 In y (corners F a d) -> In z (corners F b c) ->
 ~apart80 F a d -> ~apart80 F b c ->
 exists u v, full8 F a b c d x u v t.
Proof.
 intros U P Y1 Z1 ad bc. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P) as L.
 pose proof (profit8_min75 _ _ _ _ _ _ _ _ _ U P) as M.
 open_frame8 P.
 destruct (split_list (corners F a d) (fun u=>exists v, In v (corners F b c) /\ Disjoint u v)) as [R|R].
 - intros u _. destruct (split_list (corners F b c) (fun v=>Disjoint u v)) as [R|R].
   + intros v _. destruct (disjointb u v) eqn:E;[left|right];rewrite <-disjointb_correct;congruence.
   + auto.
   + right;intros (v&I&G);exact (R _ I G).
 - destruct R as (u&I&v&J&G). apply corner_in in I,J.
   destruct I as (I&au&du);destruct J as (J&bv&cv). apply adj_one in au,du,bv,cv.
   exists u,v. unfold full8,frame8;repeat apply conj;auto using link75.
 - exfalso. pose proof (corner9_75 _ _ _ U A D ad);pose proof (corner9_75 _ _ _ U B C bc).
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
   rewrite !linear_add,hits_sum78,!counted in E. pose proof (order75 _ U).
   unfold corners,row in *;lia.
Qed.
