(** A frame has at most one missing incidence. Changing one position
    therefore preserves its entire neighborhood in the auxiliary graph. *)
Require Export Floor75 WRing.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma loss75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 tally (fun v=>3-eight_hits a b c d x y z t v) F<=1.
Proof.
 intros U P. rewrite sum_sub,linear_const,hits_sum78. pose proof (order75 _ U);unfold row in *.
 pose proof (profit8_min75 _ _ _ _ _ _ _ _ _ U (proj1 P));lia.
Qed.
Definition position75 F b x y v :=
 In v F /\ apart80 F v b /\ apart80 F v x /\ apart80 F v y.

Lemma exchange75 F a b c d x y z t v : full8 F a b c d x y z t ->
 position75 F b x y v -> full8 F v b c d x y z t.
Proof.
 intros [P Q] (V&I&J&K);open_frame8 P. repeat apply conj;assumption.
Qed.
Lemma same_neighbors75 F a b c d x y z t v r :
 at75 F -> full8 F a b c d x y z t -> position75 F b x y v ->
 In r F -> apart80 F v r -> apart80 F a r.
Proof.
 intros U W V R H.
 pose proof (exchange75 _ _ _ _ _ _ _ _ _ _ W V) as P.
 pose proof (loss75 _ _ _ _ _ _ _ _ _ U P) as L.
 destruct (ap_dec F a r) as [K|K];auto. exfalso.
 assert (N:~apart80 F a r) by (destruct K as (u&I&J&O);intro G;specialize (G u I);lia).
 pose proof (corner9_75 _ _ _ U (proj1 (proj1 W)) R N) as M.
 assert (E:tally (fun w=>Pentagon.bit (disjointb a w && disjointb r w)) F<=
    tally (fun w=>3-eight_hits v b c d x y z t w) F).
 { apply sum_lte. intros w I. specialize (H _ I).
   pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P) _ I).
   pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 W) _ I).
   unfold eight_hits,adj,Pentagon.bit in *.
   destruct (disjointb a w),(disjointb r w);cbn [andb];lia. }
 rewrite counted in E;unfold corners in M;unfold row in *;lia.
Qed.

Lemma credit_sum75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 tally (credit8 a b c d x y z t) F<=10.
Proof.
 intros U [P Q]. open_frame8 P.
 apply (floor75 _ _ U) in B,C,D,Z,T.
 unfold credit8. rewrite linear_add,!sum_sub,!linear_add,!linear_const,!count_adj,hits_sum78.
 pose proof (order75 _ U);unfold profit8,gain78,row in *;lia.
Qed.


Definition marked75 F r a := Pentagon.bit (hb F a r).
Definition rate75 F r a b c d x y z t v :=
 marked75 F r a * credit8 a b c d x y z t v.
Lemma rate_pos75 F r a b c d x y z t v : full8 F a b c d x y z t ->
 In v F -> 0<=rate75 F r a b c d x y z t v.
Proof.
 intros W V. apply Z.mul_nonneg_nonneg;[apply bit01|].
 exact (credit_pos _ _ _ _ _ _ _ _ _ W _ V).
Qed.
Lemma rate_sum75 F r a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 tally (rate75 F r a b c d x y z t) F<=10*marked75 F r a.
Proof.
 intros U W. unfold rate75. rewrite linear_mul,Z.mul_comm.
 apply Z.mul_le_mono_nonneg_r;[apply bit01|exact (credit_sum75 _ _ _ _ _ _ _ _ _ U W)].
Qed.
Lemma rate_hit75 F r a b c d x y z t v : at75 F -> full8 F a b c d x y z t ->
 In r F -> In v F -> adj r v=1 -> adj b v=1 -> adj x v=1 -> adj y v=1 ->
 1<=rate75 F r a b c d x y z t v.
Proof.
 intros U W R V H J K M.
 assert (S:position75 F b x y v).
 { destruct W as [P _];open_frame8 P. apply adj_one in J,K,M.
   repeat apply conj;auto using link75,Disjoint_sym. }
 assert (I:hb F a r=true).
 { apply hb_ok. apply (same_neighbors75 _ _ _ _ _ _ _ _ _ _ _ U W S R).
   apply ap_sym,link75;auto;apply adj_one;auto. }
 pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 W) _ V).
 pose proof (adj01 a v). unfold rate75,marked75,credit8,Pentagon.bit.
 rewrite I;lia.
Qed.

Lemma pay75 F a b c d x y z t r v : at75 F -> full8 F a b c d x y z t ->
 In r F -> In v F -> adj r v<=
 (3-eight_hits a b c d x y z t v)+
 rate75 F r a b c d x y z t v+
 rate75 F r x t z y c a b d v+
 rate75 F r c d b a z x t y v+
 rate75 F r z y t x b c d a v+
 rate75 F r b a d c t z y x v+
 rate75 F r t x y z d b a c v+
 rate75 F r d c a b y t x z v+
 rate75 F r y z x t a d c b v.
Proof.
 intros U P0 R V.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P0 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P1 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P2 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P3 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P4 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P5 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P6 V).
 pose proof (rate_pos75 _ r _ _ _ _ _ _ _ _ _ P7 V).
 pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P0) _ V) as L.
 pose proof (adj01 r v).
 destruct (Z.eq_dec (eight_hits a b c d x y z t v) 3) as [Q|Q];[|lia].
 destruct (Z.eq_dec (adj r v) 1) as [G|G];[|lia].
 pose proof P0 as [P yz];open_frame8 P.
 pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
   (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
   (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (yz v V) Q) as I.
 destruct I as [I|[I|[I|[I|[I|[I|[I|I]]]]]]];destruct I as (J&K&M).
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P0 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P4 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P2 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P6 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P1 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P7 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P3 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (rate_hit75 _ _ _ _ _ _ _ _ _ _ _ U P5 R V G ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
Qed.


Lemma sum_rate75 d l m0 m1 m2 m3 m4 m5 m6 m7 r0 r1 r2 r3 r4 r5 r6 r7 :
 28<=d -> l<=1 -> d<=l+r0+r1+r2+r3+r4+r5+r6+r7 ->
 r0<=10*m0 -> r1<=10*m1 -> r2<=10*m2 -> r3<=10*m3 ->
 r4<=10*m4 -> r5<=10*m5 -> r6<=10*m6 -> r7<=10*m7 ->
 3<=m0+m4+m2+m6+m1+m7+m3+m5.
Proof. lia. Qed.
Lemma total_charge75 (F:Family) r (l f0 f1 f2 f3 f4 f5 f6 f7:row->Z) :
 (forall v,In v F -> adj r v<=l v+f0 v+f1 v+f2 v+f3 v+f4 v+f5 v+f6 v+f7 v) ->
 mass (miss r F)<=tally l F+tally f0 F+tally f1 F+tally f2 F+tally f3 F+
   tally f4 F+tally f5 F+tally f6 F+tally f7 F.
Proof.
 intro V. pose proof (sum_lte _ _ _ V) as E.
 rewrite count_adj,!linear_add in E;exact E.
Qed.
Lemma spread75 F a b c d x y z t r : at75 F -> full8 F a b c d x y z t ->
 In r F -> 3<=marked75 F r a+marked75 F r b+marked75 F r c+marked75 F r d+
 marked75 F r x+marked75 F r y+marked75 F r z+marked75 F r t.
Proof.
 intros U P0 R.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (total_charge75 F r (fun v=>3-eight_hits a b c d x y z t v)
   (rate75 F r a b c d x y z t)
   (rate75 F r x t z y c a b d)
   (rate75 F r c d b a z x t y)
   (rate75 F r z y t x b c d a)
   (rate75 F r b a d c t z y x)
   (rate75 F r t x y z d b a c)
   (rate75 F r d c a b y t x z)
   (rate75 F r y z x t a d c b)
   (fun v=>pay75 _ _ _ _ _ _ _ _ _ _ v U P0 R)) as E.
 exact (sum_rate75 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (floor75 _ _ U R) (loss75 _ _ _ _ _ _ _ _ _ U P0) E
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P0)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P1)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P2)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P3)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P4)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P5)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P6)
   (rate_sum75 _ r _ _ _ _ _ _ _ _ U P7)).
Qed.
Lemma conflict75 F r a b : at75 F -> In r F -> In a F -> In b F -> apart80 F a b ->
 marked75 F r a+marked75 F r b<=1.
Proof.
 intros U R A B E. unfold marked75,Pentagon.bit.
 destruct (hb F a r) eqn:I,(hb F b r) eqn:J;try lia.
 apply hb_ok in I,J. exfalso;exact (no3_75 _ _ _ _ U A B R E J I).
Qed.

Lemma mark_one75 F r a : marked75 F r a=1 <-> apart80 F r a.
Proof.
 unfold marked75,Pentagon.bit. split.
 - destruct (hb F a r) eqn:I;[intro;apply ap_sym,hb_ok,I|discriminate].
 - intro J;apply ap_sym in J;apply hb_ok in J;rewrite J;auto.
Qed.
Definition covers75 F a b c d x y z t v :=
 position75 F b x y v \/ position75 F a t z v \/ position75 F d z x v \/
 position75 F c y t v \/ position75 F t c a v \/ position75 F z a d v \/
 position75 F y b c v \/ position75 F x d b v.
Lemma all_classes75 F a b c d x y z t v : at75 F -> full8 F a b c d x y z t ->
 In v F -> covers75 F a b c d x y z t v.
Proof.
 intros U W V. pose proof (spread75 _ _ _ _ _ _ _ _ _ _ U W V) as L.
 destruct W as [P yz];open_frame8 P.
 pose proof (bit01 (hb F a v)) as Ja.
 pose proof (bit01 (hb F b v)) as Jb.
 pose proof (bit01 (hb F c v)) as Jc.
 pose proof (bit01 (hb F d v)) as Jd.
 pose proof (bit01 (hb F x v)) as Jx.
 pose proof (bit01 (hb F y v)) as Jy.
 pose proof (bit01 (hb F z v)) as Jz.
 pose proof (bit01 (hb F t v)) as Jt.
 pose proof (conflict75 _ _ _ _ U V A B ab) as Hab.
 pose proof (conflict75 _ _ _ _ U V C D cd) as Hcd.
 pose proof (conflict75 _ _ _ _ U V A X ax) as Hax.
 pose proof (conflict75 _ _ _ _ U V A Y ay) as Hay.
 pose proof (conflict75 _ _ _ _ U V B Z bz) as Hbz.
 pose proof (conflict75 _ _ _ _ U V B T bt) as Hbt.
 pose proof (conflict75 _ _ _ _ U V C X cx) as Hcx.
 pose proof (conflict75 _ _ _ _ U V C Z cz) as Hcz.
 pose proof (conflict75 _ _ _ _ U V D Y dy) as Hdy.
 pose proof (conflict75 _ _ _ _ U V D T dt) as Hdt.
 pose proof (conflict75 _ _ _ _ U V X T xt) as Hxt.
 pose proof (conflict75 _ _ _ _ U V Y Z yz) as Hyz.
 unfold marked75 in *.
 pose proof (triples8 _ _ _ _ _ _ _ _ Ja Jb Jc Jd Jx Jy Jz Jt Hab Hcd Hax Hay Hbz Hbt Hcx Hcz Hdy Hdt Hxt Hyz ltac:(lia)) as T1.
 fold (marked75 F v a) (marked75 F v b) (marked75 F v c) (marked75 F v d) (marked75 F v x) (marked75 F v y) (marked75 F v z) (marked75 F v t) in T1.
 rewrite !mark_one75 in T1.
 unfold covers75,position75. destruct T1 as [T1|[T1|[T1|[T1|[T1|[T1|[T1|T1]]]]]]];destruct T1 as (J&K&N).
 - left;auto 6.
 - right;left;auto 6.
 - right;right;left;auto 6.
 - right;right;right;left;auto 6.
 - right;right;right;right;left;auto 6.
 - right;right;right;right;right;left;auto 6.
 - right;right;right;right;right;right;left;auto 6.
 - right;right;right;right;right;right;right;auto 6.
Qed.
