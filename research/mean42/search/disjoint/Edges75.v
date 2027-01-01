(** Both endpoints of a missing edge in the frame would be short. *)
Require Export Exchange75.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma two_debits75 {X} L (f:X->Z) a b : (forall x,In x L -> 0<=f x) ->
 In a L -> In b L -> a<>b -> f a+f b<=tally f L.
Proof.
 intros H A B N. apply in_split in A as (P&Q&->).
 assert (Z:In b (P++Q)).
 { apply in_app_iff in B;apply in_app_iff. destruct B as [B|[B|B]];auto;congruence. }
 apply in_split in Z as (S&T&I).
 assert (E:Permutation (P++a::Q) (a::b::S++T)).
 { apply Permutation_trans with (a::P++Q);[apply Permutation_sym,Permutation_middle|].
   rewrite I. apply perm_skip,Permutation_sym,Permutation_middle. }
 assert (R:tally (fun _=>0) (S++T)<=tally f (S++T)).
 { apply sum_lte. intros x J. apply H. apply (Permutation_in _ (Permutation_sym E)). right;right;auto. }
 rewrite linear_const in R. rewrite (tsum_perm f _ _ E). cbn [tally];lia.
Qed.

Lemma only_three75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 eight_hits a b c d x y z t a=adj b a+adj x a+adj y a.
Proof.
 intros U [P yz];open_frame8 P.
 assert (K:forall i j,In i F -> In j F -> apart80 F a i -> apart80 F i j -> adj j a=0).
 { intros i j I J G H. pose proof (adj01 j a).
   assert (adj j a<>1).
   { rewrite adj_one;intro E.
     exact (no3_75 _ _ _ _ U A I J G H (link75 _ _ _ U A J ltac:(apply Disjoint_sym,E))). }
   lia. }
 pose proof (K _ _ B A ab (ap_sym _ _ _ ab)).
 pose proof (K _ _ X C ax (ap_sym _ _ _ cx)).
 pose proof (K _ _ Y D ay (ap_sym _ _ _ dy)).
 pose proof (K _ _ B Z ab bz).
 pose proof (K _ _ B T ab bt).
 unfold eight_hits;lia.
Qed.
Lemma distinct75 F a b : at75 F -> In a F -> apart80 F a b -> a<>b.
Proof.
 intros U A N ->. apply (no3_75 _ _ _ _ U A A A N N N).
Qed.

Lemma first_edges75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 adj b a=1 /\ adj x a=1 /\ adj y a=1.
Proof.
 intros U P0.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (only_three75 _ _ _ _ _ _ _ _ _ U P0) as E.
 pose proof (only_three75 _ _ _ _ _ _ _ _ _ U P4) as H.
 pose proof (only_three75 _ _ _ _ _ _ _ _ _ U P1) as J.
 pose proof (only_three75 _ _ _ _ _ _ _ _ _ U P7) as K.
 pose proof (loss75 _ _ _ _ _ _ _ _ _ U P0) as L.
 assert (V:forall v,In v F -> 0<=3-eight_hits a b c d x y z t v).
 { intros v I;pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P0) _ I);lia. }
 destruct P0 as [P _];open_frame8 P.
 pose proof (two_debits75 _ _ _ _ V A B (distinct75 _ _ _ U A ab)).
 pose proof (two_debits75 _ _ _ _ V A X (distinct75 _ _ _ U A ax)).
 pose proof (two_debits75 _ _ _ _ V A Y (distinct75 _ _ _ U A ay)).
 rewrite (adjacent_sym a b) in H. rewrite (adjacent_sym a x) in J. rewrite (adjacent_sym a y) in K.
 pose proof (adj01 b a);pose proof (adj01 x a);pose proof (adj01 y a).
 pose proof (adj01 t b);pose proof (adj01 z b);pose proof (adj01 t x);pose proof (adj01 c x).
 pose proof (adj01 z y);pose proof (adj01 d y).
 unfold eight_hits,row in *;lia.
Qed.

Lemma at_position75 F a b c d x y z t v :
 at75 F -> full8 F a b c d x y z t -> position75 F b x y v ->
 adj b v=1 /\ adj x v=1 /\ adj y v=1.
Proof.
 intros U W J;exact (first_edges75 _ _ _ _ _ _ _ _ _ U (exchange75 _ _ _ _ _ _ _ _ _ _ W J)).
Qed.
Lemma exact_hits75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 forall v,In v F -> eight_hits a b c d x y z t v=3.
Proof.
 intros U P0 v V.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (hits8_bound _ _ _ _ _ _ _ _ _ (proj1 P0) v V) as H.
 pose proof (adj01 a v).
 pose proof (adj01 b v).
 pose proof (adj01 c v).
 pose proof (adj01 d v).
 pose proof (adj01 x v).
 pose proof (adj01 y v).
 pose proof (adj01 z v).
 pose proof (adj01 t v).
 destruct (all_classes75 _ _ _ _ _ _ _ _ _ _ U P0 V) as [J|[J|[J|[J|[J|[J|[J|J]]]]]]].
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P0 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P4 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P2 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P6 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P1 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P7 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P3 J);unfold eight_hits in *;lia.
 - pose proof (at_position75 _ _ _ _ _ _ _ _ _ _ U P5 J);unfold eight_hits in *;lia.
Qed.
