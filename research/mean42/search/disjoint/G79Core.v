(** Degree accounting for the order 79 case of the PathGraph reduction. *)
Require Export ElevenCut.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition at79 F := Regular 4 F /\ length F=79%nat.
Lemma deg29 F v : at79 F -> In v F -> 29<=mass (miss v F).
Proof.
 intros ((U&D&N)&L) V. pose proof (meeting50 F v U D N V).
 pose proof (meeting_disjoint_partition v F). unfold mass,miss;lia.
Qed.
Lemma total79 F : at79 F -> 2449<=tally (fun v=>mass (miss v F)) F.
Proof.
 intros ((U&D&N)&L). pose proof (average48 _ U D N). pose proof (partition_sum F F).
 unfold mass in *;rewrite L in *;lia.
Qed.
Lemma order79 F : at79 F -> mass F=79.
Proof. intros [_ L];unfold mass;rewrite L;reflexivity. Qed.
Lemma independent79 F X : at79 F -> incl X F -> NoDup X -> Intersecting X -> mass X<=34.
Proof.
 intros [U L] I N V. destruct (reg_sub _ _ _ U N I) as (A&B&C).
 pose proof (iota34 X A B V C). unfold mass;lia.
Qed.
Lemma link79 F a b : at79 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros [U _] A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma corner8 F a b : at79 F -> In a F -> In b F -> ~apart80 F a b ->
 8<=mass (corners F a b).
Proof.
 intros U A B N. destruct (ap_dec F a b) as [K|(v&V&P&Q)];[contradiction|].
 apply adj_one in P,Q. apply (link79 F _ _ U A V) in P. apply (link79 F _ _ U B V) in Q.
 assert (T: tally (fun x=>adj a x+adj b x+adj v x) F<=
    tally (fun x=>1+Pentagon.bit (disjointb a x && disjointb b x)) F).
 { apply sum_lte. intros x X. specialize (P x X);specialize (Q x X).
   unfold adj,Pentagon.bit in *. destruct (disjointb a x),(disjointb b x),(disjointb v x);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted,(order79 _ U) in T.
 pose proof (deg29 _ _ U A). pose proof (deg29 _ _ U B). pose proof (deg29 _ _ U V). unfold corners,row in *;lia.
Qed.
Lemma no3_79 F a b c : at79 F -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj,(order79 _ U) in T.
 pose proof (deg29 _ _ U A);pose proof (deg29 _ _ U B);pose proof (deg29 _ _ U C);lia.
Qed.


Definition gain79 F v := mass (miss v F)-29.
Definition gain8 F a b c d x y z t := gain79 F a+gain79 F b+gain79 F c+gain79 F d+
 gain79 F x+gain79 F y+gain79 F z+gain79 F t.
Definition full8 F a b c d x y z t := frame8 F a b c d x y z t /\ apart80 F y z.
Definition cap8 F n := forall a b c d x y z t, full8 F a b c d x y z t -> gain8 F a b c d x y z t<=n.

Lemma gain79_range F v : at79 F -> In v F -> 0<=gain79 F v<=5.
Proof.
 intros U V. pose proof (deg29 _ _ U V);pose proof (disjoint_cap34 _ _ (proj1 U) V).
 unfold gain79,mass,num in *;lia.
Qed.
Lemma gain79_total F : at79 F -> 158<=tally (gain79 F) F.
Proof.
 intro U. pose proof (total79 _ U).
 unfold gain79. rewrite sum_sub,linear_const,(order79 _ U);lia.
Qed.
Lemma hits8_bound F a b c d x y z t : frame8 F a b c d x y z t ->
 forall v,In v F -> eight_hits a b c d x y z t v<=3.
Proof.
 intros P v V. open_frame8 P. unfold eight_hits;apply mask8;try apply adj01;auto.
Qed.
Lemma hits8_sum F a b c d x y z t :
 tally (eight_hits a b c d x y z t) F=232+gain8 F a b c d x y z t.
Proof. unfold eight_hits,gain8,gain79;rewrite !linear_add,!count_adj;lia. Qed.
Lemma gain8_min F a b c d x y z t : at79 F -> frame8 F a b c d x y z t ->
 0<=gain8 F a b c d x y z t.
Proof.
 intros U P. open_frame8 P. apply (gain79_range _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold gain8;lia.
Qed.
Lemma start8 F : at79 F -> cap8 F 5.
Proof.
 intros U a b c d x y z t [P _].
 pose proof (sum_below _ _ _ (hits8_bound _ _ _ _ _ _ _ _ _ P)) as L.
 rewrite hits8_sum in L;pose proof (order79 _ U);unfold row in *;lia.
Qed.

(** Every incomplete frame extends after changing at most the y vertex.
    Otherwise a full corner with eight rows must pay into a deficit of five. *)
Lemma close8 F a b c d x y z t : at79 F -> frame8 F a b c d x y z t ->
 ~apart80 F a d -> exists u,full8 F a b c d x u z t.
Proof.
 intros U P N. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P) as L.
 pose proof (gain8_min _ _ _ _ _ _ _ _ _ U P) as M.
 open_frame8 P.
 destruct (split_list (corners F a d) (fun v=>adj z v=1)) as [R|R].
 - intros v _;destruct (Z.eq_dec (adj z v) 1);auto.
 - destruct R as (u&I&G). apply corner_in in I as (I&K&Q). apply adj_one in K,Q,G.
   exists u. unfold full8,frame8;repeat apply conj;auto using link79,Disjoint_sym.
 - exfalso. pose proof (corner8 _ _ _ U A D N).
   assert (E:tally (fun v=>eight_hits a b c d x y z t v+
         Pentagon.bit (disjointb a v && disjointb d v)) F<=mass F*3).
   { apply sum_below;intros v V. specialize (L v V).
     destruct (disjointb a v && disjointb d v) eqn:G;[|unfold Pentagon.bit;lia].
     assert (I:In v (corners F a d)) by (apply filter_In;auto).
     specialize (R _ I). apply corner_in in I as (_&K&Q).
     unfold eight_hits. pose proof (adj01 z v).
     pose proof (ab _ V);pose proof (cd _ V);pose proof (ax _ V);pose proof (ay _ V);pose proof (dt _ V).
     change (Pentagon.bit true) with 1;lia. }
   rewrite linear_add,hits8_sum,counted in E. pose proof (order79 _ U).
   unfold corners,row in *;lia.
Qed.
