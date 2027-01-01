Require Export G79Core.
Import ListNotations. Local Open Scope Z_scope.

Definition pay79 F a b c d v:=(gain79 F a+gain79 F b)*room5 c d v.
Definition cost79 F a b c d x y z t v :=
 5*(3-eight_hits a b c d x y z t v)+pay79 F a b c d v+pay79 F c d a b v+
 pay79 F x t y z v+pay79 F y z x t v.
Lemma pay_pos F a b c d v : at79 F -> In v F -> In a F -> In b F ->
 apart80 F c d -> 0<=pay79 F a b c d v.
Proof.
 intros U V A B P;specialize (P _ V).
 apply (gain79_range _ _ U) in A,B;unfold pay79,room5;apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma pay_sum F a b c d : at79 F -> In a F -> In b F -> In c F -> In d F ->
 tally (pay79 F a b c d) F<=21*(gain79 F a+gain79 F b).
Proof.
 intros U A B C D. unfold pay79;rewrite linear_mul,room5_sum,(Z.mul_comm 21).
 pose proof (order79 _ U);apply (gain79_range _ _ U) in A,B.
 apply (deg29 _ _ U) in C,D. apply Z.mul_le_mono_nonneg_l;unfold row in *;lia.
Qed.
Lemma cost79_ok F n a b c d x y z t : at79 F -> cap8 F n ->
 full8 F a b c d x y z t -> n<=gain8 F a b c d x y z t ->
 forall v,In v F -> gain79 F v<=cost79 F a b c d x y z t v.
Proof.
 intros U W [P yz] K v V. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P v V) as L.
 open_frame8 P. unfold cost79.
 pose proof (pay_pos _ _ _ _ _ _ U V A B cd) as P1.
 pose proof (pay_pos _ _ _ _ _ _ U V C D ab) as P2.
 pose proof (pay_pos _ _ _ _ _ _ U V X T yz) as P3.
 pose proof (pay_pos _ _ _ _ _ _ U V Y Z xt) as P4.
 pose proof (gain79_range _ _ U V).
 destruct (Z.eq_dec (eight_hits a b c d x y z t v) 3) as [Q|Q];[|lia].
 pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
   (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
   (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (yz v V) Q) as R.
 assert (J:forall i,In i F -> adj i v=1 -> apart80 F i v).
 { intros i I M;apply link79;auto;apply adj_one;auto. }
 assert (prep: forall i j k l, In i F -> In j F -> room5 k l v=1 ->
     gain79 F v<=gain79 F i \/ gain79 F v<=gain79 F j -> gain79 F v<=pay79 F i j k l v).
 { intros i j k l I B1 O O1. unfold pay79;rewrite O,Z.mul_1_r.
   apply (gain79_range _ _ U) in I,B1;lia. }
 pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v);pose proof (adj01 d v).
 pose proof (adj01 x v);pose proof (adj01 y v);pose proof (adj01 z v);pose proof (adj01 t v).
 destruct R as [R|[R|[R|[R|[R|[R|[R|R]]]]]]];destruct R as (R&S&M).
 all: assert (G1:=R);assert (G2:=S);assert (G3:=M);apply J in G1,G2,G3;try assumption.
 all: pose proof (ap_sym _ _ _ G1);pose proof (ap_sym _ _ _ G2);pose proof (ap_sym _ _ _ G3).
 - specialize (W v b c d x y z t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ c d A B ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a v c d x y z t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ c d A B ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a b v d x y z t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ a b C D ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a b c v x y z t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ a b C D ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a b c d v y z t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ y z X T ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a b c d x v z t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ x t Y Z ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a b c d x y v t ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ x t Y Z ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
 - specialize (W a b c d x y z v ltac:(unfold full8,frame8;repeat apply conj;assumption)).
   pose proof (prep _ _ y z X T ltac:(unfold room5,eight_hits in *;lia) ltac:(unfold gain8 in *;lia));lia.
Qed.

Lemma cost79_total F n a b c d x y z t : at79 F -> cap8 F n ->
 full8 F a b c d x y z t -> n<=gain8 F a b c d x y z t ->
 tally (gain79 F) F<=105.
Proof.
 intros U W P K. pose proof (sum_lte _ _ _ (cost79_ok _ _ _ _ _ _ _ _ _ _ U W P K)) as Q.
 pose proof (start8 _ U _ _ _ _ _ _ _ _ P) as J. destruct P as [P _]. open_frame8 P.
 pose proof (pay_sum _ _ _ _ _ U A B C D);pose proof (pay_sum _ _ _ _ _ U C D A B).
 pose proof (pay_sum _ _ _ _ _ U X T Y Z);pose proof (pay_sum _ _ _ _ _ U Y Z X T).
 unfold cost79 in Q;rewrite !linear_add,linear_mul,sum_sub,linear_const,hits8_sum in Q.
 pose proof (order79 _ U). unfold gain8,row in *;lia.
Qed.
Theorem no_full8 F a b c d x y z t : at79 F -> full8 F a b c d x y z t -> False.
Proof.
 intros U P. pose proof (gain79_total _ U).
 assert (B:forall k:nat,cap8 F (5-Z.of_nat k)).
 { intro k. induction k as [|k IH];[apply start8;auto|].
   intros a1 b1 c1 d1 x1 y1 z1 t1 R. rewrite Nat2Z.inj_succ.
   destruct (Z_le_dec (5-Z.of_nat k) (gain8 F a1 b1 c1 d1 x1 y1 z1 t1)) as [K|K];[|lia].
   pose proof (cost79_total _ _ _ _ _ _ _ _ _ _ U IH R K);lia. }
 pose proof (B 6%nat _ _ _ _ _ _ _ _ P).
 pose proof (gain8_min _ _ _ _ _ _ _ _ _ U (proj1 P));lia.
Qed.
