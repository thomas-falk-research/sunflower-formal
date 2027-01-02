(** The frame deficit is smaller than every nonempty corner.
    Then a row's H-neighbors on a full frame form a maximal
    independent set of the Wagner graph. *)
Require Export ThresholdNine.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition basic_floorH F k := Regular 4 F /\ mass F<3*k /\
 (forall v,In v F -> k<=mass (miss v F)).
Definition dense_frame F k := basic_floorH F k /\ 3*mass F-8*k<3*k-mass F.
Lemma near_floor F k v : basic_floorH F k -> In v F -> k<=mass (miss v F).
Proof. intros (_&_&H) V;auto. Qed.
Lemma near_triangle F k a b c : basic_floorH F k -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros (_&N&H) A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj in T.
 pose proof (H _ A);pose proof (H _ B);pose proof (H _ C);lia.
Qed.

Lemma near_corner F k a b : basic_floorH F k -> In a F -> In b F -> ~apart80 F a b ->
 3*k-mass F<=mass (corners F a b).
Proof.
 intros U A B N. destruct (ap_dec F a b) as [K|(v&V&P&Q)];[contradiction|].
 apply adj_one in P,Q. apply (link9 F _ _ (proj1 U) A V) in P.
 apply (link9 F _ _ (proj1 U) B V) in Q.
 assert (T:tally (fun x=>adj a x+adj b x+adj v x) F<=
    tally (fun x=>1+Pentagon.bit (disjointb a x && disjointb b x)) F).
 { apply sum_lte. intros x X. specialize (P x X);specialize (Q x X).
   unfold adj,Pentagon.bit in *. destruct (disjointb a x),(disjointb b x),(disjointb v x);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted in T.
 destruct U as (_&_&H). pose proof (H _ A);pose proof (H _ B);pose proof (H _ V).
 unfold corners,row in *;lia.
Qed.

Lemma near_loss F k a b c d x y z t : basic_floorH F k -> frame8 F a b c d x y z t ->
 tally (fun v=>3-eight_hits a b c d x y z t v) F<=3*mass F-8*k.
Proof.
 intros (_&_&H) P. open_frame8 P. apply H in A,B,C,D,X,Y,Z,T.
 rewrite sum_sub,linear_const,hits_sum78. unfold profit8,gain78,row in *;lia.
Qed.

Definition placeH F b x y v := In v F /\ apart80 F v b /\ apart80 F v x /\ apart80 F v y.
Lemma swapH F a b c d x y z t v : full8 F a b c d x y z t ->
 placeH F b x y v -> full8 F v b c d x y z t.
Proof. intros [P Q] (V&I&J&K);open_frame8 P. repeat apply conj;assumption. Qed.
Lemma neighborH F k a b c d x y z t v r :
 dense_frame F k -> full8 F a b c d x y z t -> placeH F b x y v ->
 In r F -> apart80 F v r -> apart80 F a r.
Proof.
 intros U W V R H. pose proof (swapH _ _ _ _ _ _ _ _ _ _ W V) as P.
 pose proof (near_loss _ _ _ _ _ _ _ _ _ _ (proj1 U) (proj1 P)) as L.
 destruct (ap_dec F a r) as [K|K];auto. exfalso.
 assert (N:~apart80 F a r) by (destruct K as (u&I&J&O);intro G;specialize (G u I);lia).
 pose proof (near_corner _ _ _ _ (proj1 U) (proj1 (proj1 W)) R N) as M.
 assert (E:tally (fun w=>Pentagon.bit (disjointb a w && disjointb r w)) F<=
    tally (fun w=>3-eight_hits v b c d x y z t w) F).
 { apply sum_lte. intros w I. specialize (H _ I).
   pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P) _ I).
   pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 W) _ I).
   unfold eight_hits,adj,Pentagon.bit in *.
   destruct (disjointb a w),(disjointb r w);cbn [andb];lia. }
 rewrite counted in E. destruct U as (_&S);unfold corners,row in *;lia.
Qed.

Definition markH F r a := Pentagon.bit (hb F a r).
Lemma markH_one F r a : markH F r a=1 <-> apart80 F a r.
Proof. rewrite <-hb_ok;unfold markH,Pentagon.bit;destruct (hb F a r);intuition congruence. Qed.
Lemma clashH F k a b v : dense_frame F k -> In a F -> In b F -> In v F ->
 apart80 F a b -> markH F v a+markH F v b<=1.
Proof.
 intros U A B V H. unfold markH,Pentagon.bit.
 destruct (hb F a v) eqn:I,(hb F b v) eqn:J;try lia.
 apply hb_ok in I,J. exfalso;exact (near_triangle _ _ _ _ _ (proj1 U) A B V H J I).
Qed.

(** Every corner of a frame point and a row contains a row
    with three disjoint edges into the frame. *)
Lemma dominateH F k a b c d x y z t r :
 dense_frame F k -> full8 F a b c d x y z t -> In r F ->
 1<=markH F r a+markH F r b+markH F r x+markH F r y.
Proof.
 intros U W R.
 pose proof (bit01 (hb F a r)) as L;pose proof (bit01 (hb F b r)) as M.
 pose proof (bit01 (hb F x r)) as N;pose proof (bit01 (hb F y r)) as O.
 fold (markH F r a) in L;fold (markH F r b) in M;fold (markH F r x) in N;fold (markH F r y) in O.
 destruct (Z_le_dec 1 (markH F r a+markH F r b+markH F r x+markH F r y));auto.
 exfalso. assert (NA:~apart80 F a r) by (rewrite <-markH_one;lia).
 pose proof (near_corner _ _ _ _ (proj1 U) (proj1 (proj1 W)) R NA) as K.
 pose proof (near_loss _ _ _ _ _ _ _ _ _ _ (proj1 U) (proj1 W)) as H.
 assert (E:tally (fun v=>Pentagon.bit (disjointb a v && disjointb r v)) F<=
    tally (fun v=>3-eight_hits a b c d x y z t v) F).
 { apply sum_lte. intros v V.
   pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 W) _ V) as J.
   pose proof (bit01 (disjointb a v && disjointb r v)) as T1.
   destruct (Z.eq_dec (eight_hits a b c d x y z t v) 3) as [Q|Q];[|lia].
   destruct (disjointb a v && disjointb r v) eqn:D1;[|unfold Pentagon.bit;lia].
   apply andb_true_iff in D1 as [D1 D2]. apply disjointb_correct in D1,D2.
   assert (P:apart80 F v r) by (apply ap_sym,link9;auto;apply U).
   assert (A1:adj a v=1) by (apply adj_one,D1).
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ W) as W1.
   pose proof (reflect8 _ _ _ _ _ _ _ _ _ W) as W7.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ W7) as Wr.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ W1) as W2.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ W2) as W3.
   pose proof (rotate8 _ _ _ _ _ _ _ _ _ W3) as W4.
   destruct W as [G yz];open_frame8 G.
   pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
     (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
     (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (yz v V) Q) as I.
   assert (edge:forall u,In u F -> adj u v=1 -> apart80 F v u)
     by (intros u J1 J2;apply ap_sym,link9;[apply U|auto|auto|apply adj_one,J2]).
   specialize (ab _ V);specialize (ax _ V);specialize (ay _ V).
   destruct I as [I|[I|[I|[I|[I|[I|[I|I]]]]]]];destruct I as (I1&I2&I3);try lia.
   - assert (S:placeH F a t z v) by (repeat apply conj;auto).
     pose proof (neighborH _ _ _ _ _ _ _ _ _ _ _ _ U W4 S R P);rewrite <-markH_one in H0;lia.
   - assert (S:placeH F t c a v) by (repeat apply conj;auto).
     pose proof (neighborH _ _ _ _ _ _ _ _ _ _ _ _ U W1 S R P);rewrite <-markH_one in H0;lia.
   - assert (S:placeH F z d a v) by (repeat apply conj;auto).
     pose proof (neighborH _ _ _ _ _ _ _ _ _ _ _ _ U Wr S R P);rewrite <-markH_one in H0;lia. }
 rewrite counted in E. destruct U as (_&S);unfold corners,row in *;lia.
Qed.
