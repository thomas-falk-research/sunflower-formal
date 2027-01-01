Require Export PathWheel.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition lack (A B:Family) := tally (fun v=>mass (Meeting v B)) A.
Definition directed (A:Family) F := tally (fun v=>mass (miss v F)) A.
Lemma lack_pos A B : 0<=lack A B.
Proof. unfold lack,mass;induction A;cbn [tally];lia. Qed.
Lemma avoid_count A B :
 directed A B=tally (fun a=>tally (adj a) B) A.
Proof. unfold directed;apply sum_same;intros;rewrite count_adj;auto. Qed.
Lemma lack_count A B : lack A B+directed A B=mass A*mass B.
Proof. apply partition_sum. Qed.
Lemma lack_flip A B : lack A B=lack B A.
Proof.
 pose proof (lack_count A B);pose proof (lack_count B A).
 assert (K:directed A B=directed B A).
 { rewrite !avoid_count,tally_exchange. apply sum_same;intros;apply sum_same;intros;apply adjacent_sym. }
 nia.
Qed.
Lemma dir_split A B C : directed A (B++C)=directed A B+directed A C.
Proof.
 unfold directed;rewrite <-linear_add. apply sum_same;intros;unfold mass,miss,DisjointFrom.
 rewrite filter_app,app_length;lia.
Qed.
Lemma dir_none A B : (forall x y,In x A -> In y B -> ~Disjoint x y) -> directed A B=0.
Proof.
 intro K;rewrite avoid_count. transitivity (tally (fun _=>0) A);[|rewrite linear_const;ring].
 apply sum_same;intros x X. transitivity (tally (fun _=>0) B);[|rewrite linear_const;ring].
 apply sum_same;intros y Y. pose proof (adj01 x y).
 assert (adj x y<>1) by (rewrite adj_one;apply K;auto). lia.
Qed.
Lemma wheel_sum F A B C D E : five_groups F A B C D E ->
 directed A F=mass A*(mass C+mass D)-lack A C-lack D A.
Proof.
 intros (P&I&J&K&L&M&_).
 assert (R:directed A F=directed A (A++B++C++D++E)).
 { rewrite !avoid_count;apply sum_same;intros;apply tsum_perm,P. }
 rewrite R,!dir_split.
 assert (V:directed A A=0) by (apply dir_none;intros;apply I;apply in_app_iff;auto).
 assert (W:directed A B=0) by (apply dir_none;intros;apply I;apply in_app_iff;auto).
 assert (X:directed A E=0) by (apply dir_none;intros;apply M;apply in_app_iff;auto).
 pose proof (lack_count A C);pose proof (lack_count A D);rewrite (lack_flip D A);nia.
Qed.
Lemma segment80 F A B C D E : large80 F -> five_groups F A B C D E ->
 Regular 4 (A++B) /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 split;[eapply reg_sub;eauto;apply U|]. pose proof (stable34 _ _ U J N I).
 unfold mass,row in *;rewrite app_length in *;lia.
Qed.
Lemma gap80 F A B C D E : large80 F -> five_groups F A B C D E ->
 30<=mass C+mass D<=34.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 split;[|exact (proj2 (segment80 _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1)))].
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>30) A<=directed A F).
 { apply sum_lte;intros v V;apply deg30;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;nia.
Qed.

Lemma box2 x y : -2<=x<=2 -> -2<=y<=2 ->
 2*(x+y)<=4+x*y /\ -2*(x+y)<=4+x*y /\ (-1<=x<=1 -> -1<=y<=1 -> -1<=x*y).
Proof. intros;repeat split;intros;nia. Qed.
Lemma box5 a b c d e :
 -2<=a<=2 -> -2<=b<=2 -> -2<=c<=2 -> -2<=d<=2 -> -2<=e<=2 ->
 -12<=a*b+b*c+c*d+d*e+e*a.
Proof.
 intros A B C D E. pose proof (box2 _ _ A B);pose proof (box2 _ _ B C);
 pose proof (box2 _ _ C D);pose proof (box2 _ _ D E);pose proof (box2 _ _ E A);lia.
Qed.
Lemma diag80 a b c d e : a+b+c+d+e=80 ->
 30<=c+d<=34 -> 30<=d+e<=34 -> 30<=e+a<=34 -> 30<=a+b<=34 -> 30<=b+c<=34 ->
 12<=a<=20 /\ 12<=b<=20 /\ 12<=c<=20 /\ 12<=d<=20 /\ 12<=e<=20 /\
 a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c)<=2584.
Proof.
 intros. repeat split;try lia.
 pose proof (box5 (c+d-32) (d+e-32) (e+a-32) (a+b-32) (b+c-32)
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as T.
 replace e with (80-a-b-c-d) in T |- * by lia. nia.
Qed.
Lemma adjacent_good a b c d e :
 a<=40 -> b<=40 -> c<=40 -> d<=40 -> e<=40 -> 148<=a+b+c+d+e ->
 (23<=a /\ 23<=b) \/ (23<=b /\ 23<=c) \/ (23<=c /\ 23<=d) \/ (23<=d /\ 23<=e) \/ (23<=e /\ 23<=a).
Proof. lia. Qed.
Definition good80 A C := 12<=mass A /\ 12<=mass C /\ 23<=mass A+mass C-lack A C.
Theorem two_good F : large80 F ->
 exists A B C D E,five_groups F A B C D E /\ good80 A C /\ good80 B D.
Proof.
 intro U. destruct (groups80 _ U) as (A&B&C&D&E&W).
 pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 assert (L:mass A+mass B+mass C+mass D+mass E=80).
 { pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
   unfold mass,row in *;rewrite (proj2 U) in K;lia. }
 destruct (diag80 _ _ _ _ _ L (gap80 _ _ _ _ _ _ U W) (gap80 _ _ _ _ _ _ U X)
   (gap80 _ _ _ _ _ _ U Y) (gap80 _ _ _ _ _ _ U Z) (gap80 _ _ _ _ _ _ U T))
   as (A1&B1&C1&D1&E1&R).
 assert (H:2560<=directed A F+directed B F+directed C F+directed D F+directed E F).
 { pose proof (total80 _ U) as K. rewrite (tsum_perm _ _ _ (proj1 W)),!tsum_app in K;unfold directed;lia. }
 rewrite (wheel_sum _ _ _ _ _ _ W),(wheel_sum _ _ _ _ _ _ X),(wheel_sum _ _ _ _ _ _ Y),
  (wheel_sum _ _ _ _ _ _ Z),(wheel_sum _ _ _ _ _ _ T) in H.
 pose proof (lack_pos A C);pose proof (lack_pos B D);pose proof (lack_pos C E);
 pose proof (lack_pos D A);pose proof (lack_pos E B).
 destruct (adjacent_good (mass A+mass C-lack A C) (mass B+mass D-lack B D)
   (mass C+mass E-lack C E) (mass D+mass A-lack D A) (mass E+mass B-lack E B)
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
   as [K|[K|[K|[K|K]]]];
   [exists A,B,C,D,E|exists B,C,D,E,A|exists C,D,E,A,B|exists D,E,A,B,C|exists E,A,B,C,D];
   (split;[assumption|unfold good80,row in *;lia]).
Qed.
