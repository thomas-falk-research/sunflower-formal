(** A disjoint-degree floor with no slack on a Wagner frame.
    Entry to the argument requires neither an average nor a local cap. *)
Require Export RingNine Capacity74.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition floor_range9 n k := (n=69 /\ k=26) \/ (70<=n<=72 /\ k=27).
Definition high9 F k := Regular 4 F /\ floor_range9 (mass F) k /\
 (forall v,In v F -> k<=mass (miss v F)).
Lemma budget9 F k : high9 F k ->
 69<=mass F /\ mass F<3*k /\ 3*mass F<=8*k /\ 3*k-mass F>=9.
Proof. intros (_&[[? ?]|[? ?]]&_);lia. Qed.
Lemma floor9 F k v : high9 F k -> In v F -> k<=mass (miss v F).
Proof. intros (_&_&H);apply H. Qed.
Lemma link9 F a b : Regular 4 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros U A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma no3_9 F k a b c : high9 F k -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj in T. pose proof (budget9 _ _ U).
 pose proof (floor9 _ _ _ U A);pose proof (floor9 _ _ _ U B);pose proof (floor9 _ _ _ U C);lia.
Qed.

Lemma exact_frame9 F k a b c d x y z t : high9 F k -> frame8 F a b c d x y z t ->
 forall v, In v F -> eight_hits a b c d x y z t v=3.
Proof.
 intros U P. pose proof (hits8_bound _ _ _ _ _ _ _ _ _ P) as L.
 apply exact_top;[exact L|]. pose proof (sum_below _ _ _ L) as M.
 unfold eight_hits in *; rewrite !linear_add,!count_adj in M |- *. open_frame8 P.
 apply (floor9 _ _ _ U) in A,B,C,D,X,Y,Z,T. pose proof (budget9 _ _ U);unfold row in *;lia.
Qed.

Lemma apart_step9 F k i j r : high9 F k ->
 In i F -> In j F -> In r F -> apart80 F i j -> apart80 F j r -> adj i r=0.
Proof.
 intros U I J R X Y. pose proof (adj01 i r).
 assert (adj i r<>1) by (rewrite adj_one;intro D;
   exact (no3_9 _ _ _ _ _ U I J R X Y (link9 _ _ _ (proj1 U) I R D))).
 lia.
Qed.

Lemma complete9 F k a b c d x y z t : high9 F k -> frame8 F a b c d x y z t ->
 full8 F a b c d x y z t.
Proof.
 intros U P;split;auto. pose proof (exact_frame9 _ _ _ _ _ _ _ _ _ _ U P) as L.
 open_frame8 P. specialize (L y Y);unfold eight_hits in L.
 pose proof (apart_step9 _ _ _ _ _ U B A Y (ap_sym _ _ _ ab) ay).
 pose proof (apart_step9 _ _ _ _ _ U C D Y cd dy).
 pose proof (apart_step9 _ _ _ _ _ U X A Y (ap_sym _ _ _ ax) ay).
 pose proof (apart_step9 _ _ _ _ _ U T D Y (ap_sym _ _ _ dt) dy).
 pose proof (apart_step9 _ _ _ _ _ U Y A Y (ap_sym _ _ _ ay) ay).
 pose proof (adj01 a y);pose proof (adj01 d y);pose proof (adj01 z y).
 apply ap_sym,(link9 _ _ _ (proj1 U) Z Y),adj_one;lia.
Qed.

Lemma exchange_edge9 F k a b c d x y z t v w :
 high9 F k -> full8 F a b c d x y z t -> In v F ->
 adj b v=1 -> adj x v=1 -> adj y v=1 -> In w F ->
 adj v w=adj a w.
Proof.
 intros U [P _] V vb vx vy W.
 pose proof (exact_frame9 _ _ _ _ _ _ _ _ _ _ U P w W) as M.
 open_frame8 P. apply adj_one in vb,vx,vy. pose proof (proj1 U) as R.
 assert (Q:frame8 F v b c d x y z t) by
  (repeat apply conj;auto using link9,Disjoint_sym).
 pose proof (exact_frame9 _ _ _ _ _ _ _ _ _ _ U Q w W). unfold eight_hits in *;lia.
Qed.
