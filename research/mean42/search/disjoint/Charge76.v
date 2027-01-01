(** At order 76 with no 49-meeting row, only four units of surplus fit on a full frame. *)
Require Export Floor76.
Import ListNotations. Local Open Scope Z_scope.
Lemma hit_bill76 F a b c d x y z t : at76 F -> full8 F a b c d x y z t ->
 forall v,In v F -> adj b v=1 -> adj x v=1 -> adj y v=1 ->
 gain78 F a<=bill8 F a b c d x y z t v.
Proof.
 intros U W v V B X Y. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 W) v V).
 pose proof (adj01 a v). pose proof (gain_range76 _ _ U (proj1 (proj1 W))).
 unfold bill8,credit8;nia.
Qed.

Lemma charge76 F n a b c d x y z t : at76 F -> budget8 F n ->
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
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P0 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P1 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P2 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P3 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P4 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P5 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P6 v V).
 pose proof (positive_bill76 _ _ _ _ _ _ _ _ _ U P7 v V).
 pose proof (gain_range76 _ _ U V).
 destruct (Z.eq_dec (eight_hits a b c d x y z t v) 3) as [Q|Q];[|lia].
 assert (T:=proj1 P0). destruct T as (_&_&_&_&_&_&_&_&ab&cd&ax&ay&bz&bt&cx&cz&dy&dt&xt).
 pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
   (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
   (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (proj2 P0 v V) Q) as R.
 destruct R as [R|[R|[R|[R|[R|[R|[R|R]]]]]]];destruct R as (R&S&M).
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P0 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P0 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P4 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P4 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P2 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P2 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P6 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P6 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P1 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P1 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P7 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P7 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P3 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P3 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
 - pose proof (replace76 _ _ _ _ _ _ _ _ _ _ _ U W P5 ltac:(unfold profit8 in *;lia) V
      ltac:(assumption) ltac:(assumption) ltac:(assumption)).
   pose proof (hit_bill76 _ _ _ _ _ _ _ _ _ U P5 _ V ltac:(assumption) ltac:(assumption) ltac:(assumption));lia.
Qed.

Lemma cost_sum76 F a b c d x y z t : at76 F ->
 tally (cost8 F a b c d x y z t) F = 24+6*profit8 F a b c d x y z t -
 loss8 (gain78 F a) (gain78 F b) (gain78 F c) (gain78 F d)
       (gain78 F x) (gain78 F y) (gain78 F z) (gain78 F t).
Proof.
 intro U. unfold cost8;rewrite !linear_add.
 rewrite linear_mul,sum_sub,linear_const,hits_sum78.
 rewrite (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U),
   (bill_sum76 _ _ _ _ _ _ _ _ _ U).
 pose proof (order76 _ U) as E. unfold row in *;rewrite E;unfold profit8,loss8;ring.
Qed.

Lemma max_impossible76 F n a b c d x y z t : at76 F -> budget8 F n ->
 full8 F a b c d x y z t -> n<=profit8 F a b c d x y z t -> False.
Proof.
 intros U W V K.
 pose proof (sum_lte _ _ _ (charge76 _ _ _ _ _ _ _ _ _ _ U W V K)) as Q.
 rewrite cost_sum76 in Q by exact U. pose proof (gain_total76 _ U) as G.
 pose proof (start76 _ U _ _ _ _ _ _ _ _ V) as L.
 assert (P:=proj1 V). open_frame8 P. apply (gain_range76 _ _ U) in A,B,C,D,X,Y,Z,T.
 assert (J:0<=loss8 (gain78 F a) (gain78 F b) (gain78 F c) (gain78 F d)
       (gain78 F x) (gain78 F y) (gain78 F z) (gain78 F t)).
 { unfold loss8;repeat apply Z.add_nonneg_nonneg;apply Z.mul_nonneg_nonneg;lia. }
 lia.
Qed.
Theorem no_full76 F a b c d x y z t : at76 F -> full8 F a b c d x y z t -> False.
Proof.
 intros U V.
 assert (B:forall k:nat,budget8 F (4-Z.of_nat k)).
 { intro k;induction k as [|k IH];[apply start76;auto|].
   intros a1 b1 c1 d1 x1 y1 z1 t1 P;rewrite Nat2Z.inj_succ.
   destruct (Z_le_dec (4-Z.of_nat k) (profit8 F a1 b1 c1 d1 x1 y1 z1 t1)) as [K|K];[|lia].
   exfalso;exact (max_impossible76 _ _ _ _ _ _ _ _ _ _ U IH P K). }
 pose proof (B 5%nat _ _ _ _ _ _ _ _ V).
 pose proof (profit8_min76 _ _ _ _ _ _ _ _ _ U (proj1 V));lia.
Qed.
