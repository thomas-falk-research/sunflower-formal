Require Export Wagner.
Import ListNotations. Local Open Scope Z_scope.

Definition cost8 F a b c d x y z t v :=
 6*(3-eight_hits a b c d x y z t v)+
 bill8 F a b c d x y z t v+
 bill8 F x t z y c a b d v+
 bill8 F c d b a z x t y v+
 bill8 F z y t x b c d a v+
 bill8 F b a d c t z y x v+
 bill8 F t x y z d b a c v+
 bill8 F d c a b y t x z v+
 bill8 F y z x t a d c b v.
Lemma credit_hit F a b c d x y z t : at78 F -> full8 F a b c d x y z t ->
 forall v,In v F -> adj b v=1 -> adj x v=1 -> adj y v=1 ->
 gain78 F a<=bill8 F a b c d x y z t v.
Proof.
 intros U W v V B X Y. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 W) v V).
 pose proof (adj01 a v). pose proof (gain78_range _ _ U (proj1 (proj1 W))).
 unfold bill8,credit8;nia.
Qed.

Lemma charge78 F n a b c d x y z t : at78 F -> budget8 F n ->
 full8 F a b c d x y z t -> n<=profit8 F a b c d x y z t ->
 forall v,In v F -> gain78 F v<=cost8 F a b c d x y z t v.
Proof.
 intros U W P0 K v V.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P0) v V) as L.
 unfold cost8.
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P0 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P1 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P2 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P3 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P4 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P5 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P6 v V).
 pose proof (bill_pos _ _ _ _ _ _ _ _ _ U P7 v V).
 pose proof (gain78_range _ _ U V).
 destruct (Z.eq_dec (eight_hits a b c d x y z t v) 3) as [Q|Q];[|lia].
 assert (T:=proj1 P0). destruct T as (_&_&_&_&_&_&_&_&ab&cd&ax&ay&bz&bt&cx&cz&dy&dt&xt).
 pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
   (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
   (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (proj2 P0 v V) Q) as R.
 destruct R as [R|[R|[R|[R|[R|[R|[R|R]]]]]]];destruct R as (R&S&M).
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P0 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P0 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P4 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P4 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P2 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P2 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P6 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P6 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P1 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P1 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P7 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P7 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P3 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P3 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace8 _ _ _ _ _ _ _ _ _ _ _ U W P5 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (credit_hit _ _ _ _ _ _ _ _ _ U P5 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
Qed.

Definition loss8 a b c d x y z t :=
 let S:=a+b+c+d+x+y+z+t in
 a*(S-a-y-x)+
 x*(S-x-a-c)+
 c*(S-c-x-z)+
 z*(S-z-c-b)+
 b*(S-b-z-t)+
 t*(S-t-b-d)+
 d*(S-d-t-y)+
 y*(S-y-d-a).
Lemma cost_sum78 F a b c d x y z t : at78 F ->
 tally (cost8 F a b c d x y z t) F = 60+10*profit8 F a b c d x y z t -
 loss8 (gain78 F a) (gain78 F b) (gain78 F c) (gain78 F d)
       (gain78 F x) (gain78 F y) (gain78 F z) (gain78 F t).
Proof.
 intro U. unfold cost8;rewrite !linear_add.
 rewrite linear_mul,sum_sub,linear_const,hits_sum78.
 rewrite (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U),
   (bill_sum _ _ _ _ _ _ _ _ _ U).
 pose proof (order78 _ U) as E. unfold row in *;rewrite E;unfold profit8,loss8;ring.
Qed.

Lemma pays8 s u : 0<=s -> 0<=u -> 0<=s*u /\ (1<=u -> s<=s*u).
Proof. intros;split;intros;nia. Qed.
Lemma sharp8 a b c d x y z t :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=x -> 0<=y -> 0<=z -> 0<=t ->
 a+b+c+d+x+y+z+t<=10 ->
 156<=60+10*(a+b+c+d+x+y+z+t)-loss8 a b c d x y z t ->
 a+b+c+d+x+y+z+t=10 /\ loss8 a b c d x y z t<=4 /\
 (a+x+y=10 \/ x+c+a=10 \/ c+z+x=10 \/ z+b+c=10 \/
  b+t+z=10 \/ t+d+b=10 \/ d+y+t=10 \/ y+a+d=10).
Proof.
 intros A B C D X Y Z T P H. unfold loss8 in *.
 set (S:=a+b+c+d+x+y+z+t) in *.
 pose proof (pays8 a (S-a-y-x) A ltac:(unfold S;lia)) as [L0 W0].
 pose proof (pays8 x (S-x-a-c) X ltac:(unfold S;lia)) as [L1 W1].
 pose proof (pays8 c (S-c-x-z) C ltac:(unfold S;lia)) as [L2 W2].
 pose proof (pays8 z (S-z-c-b) Z ltac:(unfold S;lia)) as [L3 W3].
 pose proof (pays8 b (S-b-z-t) B ltac:(unfold S;lia)) as [L4 W4].
 pose proof (pays8 t (S-t-b-d) T ltac:(unfold S;lia)) as [L5 W5].
 pose proof (pays8 d (S-d-t-y) D ltac:(unfold S;lia)) as [L6 W6].
 pose proof (pays8 y (S-y-d-a) Y ltac:(unfold S;lia)) as [L7 W7].

 assert (V:S=10) by (clear W0 W1 W2 W3 W4 W5 W6 W7;lia).
 split;[auto|]. split;[lia|].
 unfold S in *;clear L0 L1 L2 L3 L4 L5 L6 L7.
 destruct (Z.eq_dec (a+x+y) 10) as [K|K0];[clear -K;tauto|]. specialize (W0 ltac:(clear W1 W2 W3 W4 W5 W6 W7;lia)).
 destruct (Z.eq_dec (x+c+a) 10) as [K|K1];[clear -K;tauto|]. specialize (W1 ltac:(clear W2 W3 W4 W5 W6 W7;lia)).
 destruct (Z.eq_dec (c+z+x) 10) as [K|K2];[clear -K;tauto|]. specialize (W2 ltac:(clear W3 W4 W5 W6 W7;lia)).
 destruct (Z.eq_dec (z+b+c) 10) as [K|K3];[clear -K;tauto|]. specialize (W3 ltac:(clear W4 W5 W6 W7;lia)).
 destruct (Z.eq_dec (b+t+z) 10) as [K|K4];[clear -K;tauto|]. specialize (W4 ltac:(clear W5 W6 W7;lia)).
 destruct (Z.eq_dec (t+d+b) 10) as [K|K5];[clear -K;tauto|]. specialize (W5 ltac:(clear W6 W7;lia)).
 destruct (Z.eq_dec (d+y+t) 10) as [K|K6];[clear -K;tauto|]. specialize (W6 ltac:(clear W7;lia)).
 destruct (Z.eq_dec (y+a+d) 10) as [K|K7];[clear -K;tauto|]. specialize (W7 ltac:(lia)).
 exfalso;clear -W0 W1 W2 W3 W4 W5 W6 W7 H V;lia.
Qed.

Definition tight78 F a b c d x y z t :=
 full8 F a b c d x y z t /\ profit8 F a b c d x y z t=10 /\
 loss8 (gain78 F a) (gain78 F b) (gain78 F c) (gain78 F d)
       (gain78 F x) (gain78 F y) (gain78 F z) (gain78 F t)<=4.
Lemma turn78 F a b c d x y z t : tight78 F a b c d x y z t -> tight78 F x t z y c a b d.
Proof.
 intros [W [L M]]. unfold tight78;split;[apply rotate8,W|].
 split;[unfold profit8 in *;lia|]. unfold loss8 in *. eapply Z.le_trans;[|exact M];apply Z.eq_le_incl;ring.
Qed.
Lemma mirror78 F a b c d x y z t : tight78 F a b c d x y z t -> tight78 F a b d c y x t z.
Proof.
 intros [W [L M]]. unfold tight78;split;[apply reflect8,W|].
 split;[unfold profit8 in *;lia|]. unfold loss8 in *. eapply Z.le_trans;[|exact M];apply Z.eq_le_incl;ring.
Qed.
