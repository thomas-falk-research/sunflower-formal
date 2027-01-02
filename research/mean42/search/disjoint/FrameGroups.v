(** Frame or five groups. The completion argument of Floor75 only needs
    the deficit to be less than TWO corner bounds. This includes the
    pairs (72,26) and (69,25), even though exactH needs more. *)
Require Export NearFrame.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma completeH F k a b c d x y z t : basic_floorH F k ->
 3*mass F-8*k<2*(3*k-mass F) -> frame8 F a b c d x y z t ->
 In y (corners F a d) -> In z (corners F b c) ->
 ~apart80 F a d -> ~apart80 F b c ->
 exists u v, full8 F a b c d x u v t.
Proof.
 intros U G0 P Y1 Z1 ad bc. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P) as L.
 pose proof (near_loss _ _ _ _ _ _ _ _ _ _ U P) as M.
 rewrite sum_sub,linear_const,hits_sum78 in M. pose proof (proj1 U) as Reg.
 open_frame8 P.
 destruct (split_list (corners F a d) (fun u=>exists v, In v (corners F b c) /\ Disjoint u v)) as [R|R].
 - intros u _. destruct (split_list (corners F b c) (fun v=>Disjoint u v)) as [R|R].
   + intros v _. destruct (disjointb u v) eqn:E;[left|right];rewrite <-disjointb_correct;congruence.
   + auto.
   + right;intros (v&I&G);exact (R _ I G).
 - destruct R as (u&I&v&J&G). apply corner_in in I,J.
   destruct I as (I&au&du);destruct J as (J&bv&cv). apply adj_one in au,du,bv,cv.
   exists u,v. unfold full8,frame8;repeat apply conj;auto using link9.
 - exfalso. pose proof (near_corner _ _ _ _ U A D ad);pose proof (near_corner _ _ _ _ U B C bc).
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
   rewrite !linear_add,hits_sum78,!counted in E.
   unfold corners,row in *;lia.
Qed.

Definition noWagnerH F k := basic_floorH F k /\ 69<=mass F /\
 3*mass F-8*k<2*(3*k-mass F) /\ (forall a b c d x y z t,full8 F a b c d x y z t -> False).
Lemma budgetH F k : noWagnerH F k -> 69<=mass F /\ mass F<3*k.
Proof. intros ((_&L&_)&M&_);auto. Qed.
Lemma oppositeH F k a b c d : noWagnerH F k -> In a F -> In b F -> In c F -> In d F ->
 apart80 F a b -> apart80 F c d ->
 ~apart80 F a c -> ~apart80 F a d -> ~apart80 F b c -> ~apart80 F b d ->
 forall x t,In x (corners F a c) -> In t (corners F b d) -> ~Disjoint x t.
Proof.
 intros U A B C D ab cd ac ad bc bd x t H K X. pose proof (proj1 (proj1 U)) as Reg.
 destruct (ap_dec F a d) as [Y|(y&Y&ay&dy)];[contradiction|].
 destruct (ap_dec F b c) as [Z|(z&Z&bz&cz)];[contradiction|].
 apply corner_in in H,K. destruct H as (R&ax&cx);destruct K as (T&bt&dt).
 assert (Y1:In y (corners F a d)) by (apply corner_in;auto).
 assert (Z1:In z (corners F b c)) by (apply corner_in;auto).
 apply adj_one in ax,cx,ay,dy,bz,cz,bt,dt.
 assert (K:frame8 F a b c d x y z t) by (repeat apply conj;auto using link9).
 destruct U as (L&_&G&W).
 destruct (completeH _ _ _ _ _ _ _ _ _ _ L G K Y1 Z1 ad bc) as (u&v&P).
 exact (W _ _ _ _ _ _ _ _ P).
Qed.
Lemma no2K2_H F k a b c d : noWagnerH F k -> In a F -> In b F -> In c F -> In d F ->
 apart80 F a b -> apart80 F c d ->
 ~apart80 F a c -> ~apart80 F a d -> ~apart80 F b c -> ~apart80 F b d -> False.
Proof.
 intros U A B C D ab cd ac ad bc bd.
 set (S:=filter (inside4 a b c d) F).
 assert (R:forall v, In v S ->
 In v (corners F a c) \/ In v (corners F a d) \/ In v (corners F b c) \/ In v (corners F b d)).
 { unfold S,inside4,corners. intros v. rewrite !filter_In,!andb_true_iff,!orb_true_iff;tauto. }
 assert (H:Intersecting S).
 { intros x t X T. specialize (R x X) as I. specialize (R t T) as J.
   pose proof (oppositeH _ _ _ _ _ _ U A B C D ab cd ac ad bc bd) as W.
   pose proof (oppositeH _ _ _ _ _ _ U A B D C ab (ap_sym _ _ _ cd) ad ac bd bc) as W'.
   apply filter_In in X as [X _];apply filter_In in T as [T _].
   destruct I as [I|[I|[I|I]]],J as [J|[J|[J|J]]];
     try solve [auto using Disjoint_sym|intro O;eapply W;eauto using Disjoint_sym|intro O;eapply W';eauto using Disjoint_sym];
     intro O;pose proof (link9 _ _ _ (proj1 (proj1 U)) X T O) as K;
     apply corner_in in I,J;rewrite !adj_one in I,J;destruct I as (_&L&M),J as (_&N&P);
     apply Disjoint_sym in L,M,N,P;rewrite <-adj_one in L,M,N,P;
     pose proof (K _ A);pose proof (K _ B);pose proof (K _ C);pose proof (K _ D);lia. }
 apply (no_independent_corners F k a b c d (proj1 (proj1 U)) (fun v V=>near_floor _ _ _ (proj1 U) V)
    ltac:(pose proof (budgetH _ _ U);unfold row in *;lia) A B C D ab cd ac bd H).
Qed.
Lemma hconfH F k a b v : noWagnerH F k -> In a F -> In b F -> In v F -> Disjoint a b ->
 Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)<=1.
Proof.
 intros U A B V D. unfold Pentagon.bit;destruct (hb F a v) eqn:E,(hb F b v) eqn:G;try lia.
 rewrite hb_ok in E,G;exfalso;exact (near_triangle _ _ _ _ _ (proj1 U) A B V (link9 _ _ _ (proj1 (proj1 U)) A B D) G E).
Qed.
Lemma hedgeH F k a b v w : noWagnerH F k -> In a F -> In b F -> In v F -> In w F ->
 Disjoint a b -> apart80 F v w ->
 1<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F a w)+Pentagon.bit (hb F b w).
Proof.
 intros U A B V W D P. unfold Pentagon.bit.
 destruct (hb F a v) eqn:E;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F b v) eqn:G;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F a w) eqn:H;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F b w) eqn:I;[lia|]. exfalso.
 eapply (no2K2_H _ _ _ _ _ _ U A B V W (link9 _ _ _ (proj1 (proj1 U)) A B D) P);
   rewrite <-hb_ok;congruence.
Qed.
Lemma hpairH F k a b c d e v : noWagnerH F k -> circuit F a b c d e -> In v F ->
 Pentagon.bit (hb F a v)<=Pentagon.bit (hb F b v)+Pentagon.bit (hb F e v).
Proof.
 intros U P V;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (induced _ _ _ _ _ _ (proj1 (proj1 U)) P) as (_&ab&bc&cd&de&ea).
 destruct P as (_&ac&bd&ce&da&eb).
 unfold Pentagon.bit. destruct (hb F a v) eqn:L;[|repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia].
 apply hb_ok in L. pose proof (hedgeH _ _ _ _ _ _ U E B A V eb L) as H.
 assert (hb F e a=false).
 { apply Bool.not_true_iff_false;rewrite hb_ok;intro T;specialize (T c C).
   assert (adj e c=1) by (apply adj_one,Disjoint_sym;auto).
   assert (adj a c=1) by (apply adj_one;auto). lia. }
 assert (hb F b a=false).
 { apply Bool.not_true_iff_false;rewrite hb_ok;intro T;specialize (T d D).
   assert (adj b d=1) by (apply adj_one;auto).
   assert (adj a d=1) by (apply adj_one,Disjoint_sym;auto). lia. }
 rewrite H0,H1 in H. unfold Pentagon.bit in H;lia.
Qed.
Lemma htotalH F k a b c d e v : noWagnerH F k -> circuit F a b c d e -> In v F ->
 2<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F c v)+
    Pentagon.bit (hb F d v)+Pentagon.bit (hb F e v).
Proof.
 intros U P V. pose proof (next_circuit _ _ _ _ _ _ P) as P1.
 pose proof (next_circuit _ _ _ _ _ _ P1) as P2. pose proof (next_circuit _ _ _ _ _ _ P2) as P3.
 pose proof (next_circuit _ _ _ _ _ _ P3) as P4.
 pose proof (hpairH _ _ _ _ _ _ _ _ U P V);pose proof (hpairH _ _ _ _ _ _ _ _ U P1 V);
 pose proof (hpairH _ _ _ _ _ _ _ _ U P2 V);pose proof (hpairH _ _ _ _ _ _ _ _ U P3 V);
 pose proof (hpairH _ _ _ _ _ _ _ _ U P4 V).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E). pose proof (proj1 (proj1 U)) as Reg.
 destruct P as (_&ac&bd&ce&da&eb).
 assert (K:1<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F c v)+
    Pentagon.bit (hb F d v)+Pentagon.bit (hb F e v)).
 { pose proof (near_floor _ _ _ (proj1 U) V) as L. pose proof (budgetH _ _ U).
   destruct (miss v F) as [|w l] eqn:J;[unfold mass in L;simpl in L;lia|].
   assert (I:In w (DisjointFrom v F)) by (change (In w (miss v F));rewrite J;left;auto).
   apply in_DisjointFrom in I as [W M]. pose proof (link9 _ _ _ (proj1 (proj1 U)) V W M) as G.
   pose proof (hedgeH _ _ _ _ _ _ U A C V W ac G);pose proof (hedgeH _ _ _ _ _ _ U B D V W bd G);
   pose proof (hedgeH _ _ _ _ _ _ U C E V W ce G);pose proof (hedgeH _ _ _ _ _ _ U D A V W da G);
   pose proof (hedgeH _ _ _ _ _ _ U E B V W eb G).
   pose proof (hconfH _ _ _ _ _ U A C W ac);pose proof (hconfH _ _ _ _ _ U B D W bd);
   pose proof (hconfH _ _ _ _ _ U C E W ce);pose proof (hconfH _ _ _ _ _ U D A W da);
   pose proof (hconfH _ _ _ _ _ U E B W eb);lia. }
 pose proof (bit01 (hb F a v));pose proof (bit01 (hb F b v));pose proof (bit01 (hb F c v));
 pose proof (bit01 (hb F d v));pose proof (bit01 (hb F e v));lia.
Qed.
Lemma partitionH F k a b c d e : noWagnerH F k -> circuit F a b c d e ->
 Permutation F (group F c d++group F d e++group F e a++group F a b++group F b c).
Proof.
 intros U P. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 assert (W:forall v,In v F ->
   (if col80 F c d v then 1 else 0)+(if col80 F d e v then 1 else 0)+
   (if col80 F e a v then 1 else 0)+(if col80 F a b v then 1 else 0)+
   (if col80 F b c v then 1 else 0)=1).
 { intros v V. pose proof (htotalH _ _ _ _ _ _ _ _ U P V) as L.
   destruct P as (_&ac&bd&ce&da&eb).
   pose proof (hconfH _ _ _ _ _ U A C V ac);pose proof (hconfH _ _ _ _ _ U B D V bd);
   pose proof (hconfH _ _ _ _ _ U C E V ce);pose proof (hconfH _ _ _ _ _ U D A V da);
   pose proof (hconfH _ _ _ _ _ U E B V eb).
   unfold col80. unfold Pentagon.bit in *.
   destruct (hb F a v),(hb F b v),(hb F c v),(hb F d v),(hb F e v);simpl in *;lia. }
 apply (Permutation_count_occ (list_eq_dec Nat.eq_dec)). intro x.
 rewrite !count_occ_app. unfold group. generalize (incl_refl F).
 generalize F at 1 3 5 7 9 11 13. intro L.
 induction L as [|v L IH];intro I;[reflexivity|].
 specialize (IH (fun y Y=>I y (or_intror Y))). specialize (W v (I v (in_eq _ _))).
 cbn [filter count_occ]. destruct (col80 F c d v),(col80 F d e v),(col80 F e a v),
 (col80 F a b v),(col80 F b c v);try solve [exfalso;lia];
 cbn [count_occ];destruct (list_eq_dec Nat.eq_dec v x);lia.
Qed.
Lemma pairH F k a b c : noWagnerH F k -> In b F -> Intersecting (group F a b++group F b c).
Proof.
 intros U B.
 assert (J:forall x,In x (group F a b++group F b c) -> In x F /\ apart80 F b x).
 { intros x;rewrite in_app_iff,!group_in;tauto. }
 intros x y X Y D. destruct (J x X) as [I L];destruct (J y Y) as [K M].
 exact (near_triangle _ _ _ _ _ (proj1 U) B I K L (link9 _ _ _ (proj1 (proj1 U)) I K D) M).
Qed.
Lemma occupiedH F k a b c d e : noWagnerH F k -> circuit F a b c d e -> group F c d<>[].
Proof.
 intros U P;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E). pose proof (proj1 (proj1 U)) as Reg.
 destruct P as (_&ac&bd&ce&da&eb).
 assert (I:In a (group F c d)) by (rewrite group_in;auto using link9,Disjoint_sym).
 intro Q;rewrite Q in I;contradiction.
Qed.
Theorem groupsH F k : noWagnerH F k -> exists A B C D E,five_groups F A B C D E.
Proof.
 intros U. destruct (take_rows F 69 (proj1 (proj1 U)) ltac:(pose proof (budgetH _ _ U);unfold mass,row in *;lia)) as (Y&N&I).
 destruct (proj1 (eight69 _ Y N)) as (a&b&c&d&e&[L K]&_).
 assert (P:circuit F a b c d e) by (split;[exact (incl_tran L I)|exact K]).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (next_circuit _ _ _ _ _ _ P) as Q. pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S. pose proof (next_circuit _ _ _ _ _ _ S) as T.
 do 5 eexists. split;[apply (partitionH _ _ _ _ _ _ _ U P)|].
 repeat apply conj;try (apply (pairH _ _ _ _ _ U);auto);eapply occupiedH;eauto.
Qed.
