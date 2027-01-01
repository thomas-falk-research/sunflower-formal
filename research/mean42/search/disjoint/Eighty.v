(** From the 48 mean, the 50 maximum and the intersecting cap to
    an unconditional bound. No trace tables beyond Coverage13. *)
Require Export Coverage13.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma disjoint_cap34 F r : Regular 4 F -> In r F -> (num r F<=34)%nat.
Proof.
 intros U I. assert (G:Regular 4 (miss r F)) by (apply reg_filter,U).
 exact (iota34 _ (proj1 G) (proj1 (proj2 G)) (apart_inter _ _ _ U I) (proj2 (proj2 G))).
Qed.

Theorem g4_82 : GAtMost 4 82.
Proof.
 intros F U D N. destruct F as [|r L];[simpl;lia|].
 destruct (root48 _ U D N ltac:(discriminate)) as (v&I&H).
 pose proof (disjoint_cap34 _ _ (conj U (conj D N)) I).
 pose proof (meeting_disjoint_partition v (r::L)). unfold num,miss in *;lia.
Qed.

Definition surplus81 F v:=mass (miss v F)-31.
Definition level5 F a b c d e :=
 surplus81 F a+surplus81 F b+surplus81 F c+surplus81 F d+surplus81 F e.
Definition ceiling5 F n:=forall a b c d e,circuit F a b c d e -> level5 F a b c d e<=n.
Definition hits5 a b c d e v:=adj a v+adj b v+adj c v+adj d v+adj e v.
Definition room5 b e v:=1-adj b v-adj e v.

Lemma surplus_range F v : Regular 4 F -> length F=81%nat -> In v F ->
 0<=surplus81 F v<=3.
Proof.
 intros H L I. pose proof (disjoint_cap34 F v H I). destruct H as (U&D&N).
 pose proof (meeting50 F v U D N I). pose proof (meeting_disjoint_partition v F).
 unfold surplus81,mass,num,miss in *;lia.
Qed.
Lemma surplus_total F : Regular 4 F -> length F=81%nat -> 162<=tally (surplus81 F) F.
Proof.
 intros (U&D&N) L. pose proof (average48 _ U D N). pose proof (partition_sum F F).
 unfold surplus81. rewrite sum_sub,linear_const. unfold mass in *;rewrite L in *;lia.
Qed.
Lemma hits5_bound F a b c d e v : Regular 4 F -> In v F -> circuit F a b c d e ->
 hits5 a b c d e v<=2 /\
 (hits5 a b c d e v<=1 \/ adj c v+adj d v=2 \/ adj d v+adj e v=2 \/
  adj e v+adj a v=2 \/ adj a v+adj b v=2 \/ adj b v+adj c v=2).
Proof.
 intros U V P. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 pose proof (adj_edge _ _ _ _ U V A C ac). pose proof (adj_edge _ _ _ _ U V B D bd).
 pose proof (adj_edge _ _ _ _ U V C E ce). pose proof (adj_edge _ _ _ _ U V D A da).
 pose proof (adj_edge _ _ _ _ U V E B eb).
 pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v);
 pose proof (adj01 d v);pose proof (adj01 e v). unfold hits5;lia.
Qed.
Lemma hits5_sum F a b c d e :
 tally (hits5 a b c d e) F=level5 F a b c d e+155.
Proof. unfold hits5,level5,surplus81;rewrite !linear_add,!count_adj;lia. Qed.
Lemma initial5 F : Regular 4 F -> length F=81%nat -> ceiling5 F 7.
Proof.
 intros U L a b c d e P.
 assert (T:tally (hits5 a b c d e) F<=mass F*2).
 { apply sum_below. intros v V. exact (proj1 (hits5_bound _ _ _ _ _ _ _ U V P)). }
 rewrite hits5_sum in T. unfold mass in T;lia.
Qed.

(* A row disjoint from c and d replaces a. At a maximum it can
   have no larger surplus. The room indicator then equals one. *)
Lemma replace5 F v n a b c d e : Regular 4 F -> ceiling5 F n -> In v F ->
 circuit F a b c d e -> n<=level5 F a b c d e ->
 adj c v+adj d v=2 -> surplus81 F v<=surplus81 F a*room5 b e v.
Proof.
 intros U W V P J K.
 pose proof (proj1 (hits5_bound _ _ _ _ _ _ _ U V P)) as T.
 pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 e v).
 pose proof (adj01 c v);pose proof (adj01 d v).
 assert (R:room5 b e v=1) by (unfold hits5 in T;unfold room5;lia).
 rewrite R,Z.mul_1_r.
 assert (C:adj c v=1) by lia. assert (D:adj d v=1) by lia. apply adj_one in C,D.
 assert (Q:circuit F v b c d e).
 { destruct P as (I&ac&bd&ce&da&eb). split;[|auto using Disjoint_sym].
   intros x [<-|X];[auto|apply I;right;exact X]. }
 specialize (W _ _ _ _ _ Q). unfold level5 in *;lia.
Qed.
Definition charge5 F a b c d e v :=
 19*(2-hits5 a b c d e v)+
 surplus81 F a*room5 b e v+surplus81 F b*room5 c a v+
 surplus81 F c*room5 d b v+surplus81 F d*room5 e c v+surplus81 F e*room5 a d v.

Lemma charge5_ok F n a b c d e : Regular 4 F -> length F=81%nat -> ceiling5 F n ->
 circuit F a b c d e -> n<=level5 F a b c d e ->
 forall v,In v F -> surplus81 F v<=charge5 F a b c d e v.
Proof.
 intros U L W P J v V.
 destruct (hits5_bound _ _ _ _ _ _ _ U V P) as [T K].
 pose proof (surplus_range _ _ U L V).
 assert (G:forall x y z,In x F -> In y F -> In z F -> Disjoint z y ->
   0<=surplus81 F x*room5 y z v).
 { intros x y z X Y Z D;apply Z.mul_nonneg_nonneg;[exact (proj1 (surplus_range _ _ U L X))|].
   pose proof (adj_edge _ _ _ _ U V Z Y D);unfold room5;lia. }
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (proj1 (conj P P)) as (_&ac&bd&ce&da&eb).
 pose proof (G _ _ _ A B E eb);pose proof (G _ _ _ B C A ac);pose proof (G _ _ _ C D B bd).
 pose proof (G _ _ _ D E C ce);pose proof (G _ _ _ E A D da).
 pose proof (next_circuit _ _ _ _ _ _ P) as P1. pose proof (next_circuit _ _ _ _ _ _ P1) as P2.
 pose proof (next_circuit _ _ _ _ _ _ P2) as P3. pose proof (next_circuit _ _ _ _ _ _ P3) as P4.
 unfold charge5.
 destruct K as [K|[K|[K|[K|[K|K]]]]];[lia|..];
 match type of K with
 | adj ?x _ + adj ?y _=2 =>
   match goal with
   | R:circuit F _ _ x y _ |- _ =>
     pose proof (replace5 _ _ _ _ _ _ _ _ U W V R ltac:(unfold level5 in *;lia) K);lia
   end
 end.
Qed.
Lemma room5_sum F b e : tally (room5 b e) F=mass F-mass (miss b F)-mass (miss e F).
Proof. unfold room5. rewrite !sum_sub,linear_const,!count_adj;ring. Qed.

Lemma payment5 F a b e : Regular 4 F -> length F=81%nat -> In a F -> In b F -> In e F ->
 tally (fun v=>surplus81 F a*room5 b e v) F<=19*surplus81 F a.
Proof.
 intros U L A B E. rewrite linear_mul,room5_sum.
 pose proof (surplus_range _ _ U L A). pose proof (surplus_range _ _ U L B).
 pose proof (surplus_range _ _ U L E). rewrite (Z.mul_comm 19). apply Z.mul_le_mono_nonneg_l;[lia|].
 unfold surplus81,mass,row in *. rewrite L. lia.
Qed.

Lemma maximum5_total F n a b c d e : Regular 4 F -> length F=81%nat -> ceiling5 F n ->
 circuit F a b c d e -> n<=level5 F a b c d e -> tally (surplus81 F) F<=133.
Proof.
 intros U L W P J. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (sum_lte _ _ _ (charge5_ok _ _ _ _ _ _ _ U L W P J)) as T.
 unfold charge5 in T. rewrite !linear_add,linear_mul,sum_sub,linear_const,hits5_sum in T.
 pose proof (payment5 _ _ _ _ U L A B E). pose proof (payment5 _ _ _ _ U L B C A).
 pose proof (payment5 _ _ _ _ U L C D B). pose proof (payment5 _ _ _ _ U L D E C).
 pose proof (payment5 _ _ _ _ U L E A D).
 assert (M:mass F=81) by (unfold mass;lia). unfold level5 in T;unfold row in *;lia.
Qed.

Lemma pentagon81 F : Regular 4 F -> length F=81%nat -> exists a b c d e,circuit F a b c d e.
Proof.
 intros U L. destruct (take_rows F 69 U ltac:(lia)) as (Y&N&I).
 destruct (proj1 (eight69 _ Y N)) as (a&b&c&d&e&P&_).
 exists a,b,c,d,e. destruct P as [H K]. split;[exact (incl_tran H I)|exact K].
Qed.

Theorem exclude81 F : Regular 4 F -> length F=81%nat -> False.
Proof.
 intros U L. pose proof (surplus_total _ U L).
 assert (B:forall k:nat,ceiling5 F (7-Z.of_nat k)).
 { intro k;induction k as [|k IH].
   - apply initial5;auto.
   - intros a b c d e P. rewrite Nat2Z.inj_succ.
     destruct (Z_le_dec (7-Z.of_nat k) (level5 F a b c d e)) as [J|J];[|lia].
     pose proof (maximum5_total _ _ _ _ _ _ _ U L IH P J);lia. }
 destruct (pentagon81 _ U L) as (a&b&c&d&e&P).
 pose proof (B 8%nat _ _ _ _ _ P) as T.
 destruct (circuit_members _ _ _ _ _ _ P) as (A&C&D&E&G).
 apply (surplus_range _ _ U L) in A,C,D,E,G. unfold level5 in T;unfold row in *;lia.
Qed.
Theorem g4_80 : GAtMost 4 80.
Proof.
 intros F U D N. destruct (le_dec (length F) 80);auto.
 destruct (take_rows F 81 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude81 _ Y L).
Qed.
