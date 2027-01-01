(** Minimum disjoint degree at orders 69 through 72. *)
Require Export CostNine.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma segment9 F k A B C D E : high9 F k -> five_groups F A B C D E ->
 joined80 A B /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 pose proof (reg_sub _ _ _ (proj1 U) N J) as R. split;[split;auto|].
 destruct R as (L&H&K). pose proof (iota34 _ L H I K). unfold mass,row in *;rewrite app_length in *;lia.
Qed.

Lemma loss_limit9 F k A B C D E : high9 F k -> five_groups F A B C D E ->
 limited78 (mass C+mass D-k) C A /\ limited78 (mass C+mass D-k) D A.
Proof.
 intros U (P&I&J&K&L&M&_).
 assert (H:forall r,In r A -> mass (Meeting r C)+mass (Meeting r D)<=mass C+mass D-k).
 { intros r R. assert (V:In r F) by (apply (Permutation_in _ (Permutation_sym P)),in_app_iff;auto).
   assert (X:k<=directed [r] F).
   { change (k<=mass (miss r F)+0);pose proof (floor9 _ _ _ U V);lia. }
   assert (Y:directed [r] F=directed [r] (A++B++C++D++E)).
   { rewrite !avoid_count;apply sum_same;intros;apply tsum_perm,P. }
   rewrite Y,!dir_split in X.
   assert (S:directed [r] A=0) by (apply dir_none;intros x y [<-|[]] TT;apply I;apply in_app_iff;auto).
   assert (T:directed [r] B=0) by (apply dir_none;intros x y [<-|[]] TT;apply I;apply in_app_iff;auto).
   assert (G:directed [r] E=0) by (apply dir_none;intros x y [<-|[]] TT;apply M;apply in_app_iff;auto).
   pose proof (lack_count [r] C) as R1;pose proof (lack_count [r] D) as R2.
   change (mass (Meeting r C)+0+directed [r] C=1*mass C) in R1.
   change (mass (Meeting r D)+0+directed [r] D=1*mass D) in R2. lia. }
 split;intros r R;specialize (H _ R);unfold mass,row in *;lia.
Qed.

Lemma capacity9 F k A B C D E : high9 F k -> five_groups F A B C D E ->
 k<=mass C+mass D<=34 /\ lack A C+lack D A<=mass A*(mass C+mass D-k).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 pose proof (proj2 (segment9 _ _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1))).
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>k) A<=directed A F).
 { apply sum_lte;intros v V;apply floor9;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;split;nia.
Qed.

Lemma path_limit9 F k A B C D E : high9 F k -> five_groups F A B C D E ->
 meets9 k (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z.
 apply (choices9 k _ _ _ _ E (proj1 (segment9 _ _ _ _ _ _ _ U W))
  (proj1 (segment9 _ _ _ _ _ _ _ U X)) (proj1 (segment9 _ _ _ _ _ _ _ U Y))
  (proj1 (loss_limit9 _ _ _ _ _ _ _ U W)) (proj2 (loss_limit9 _ _ _ _ _ _ _ U Y))
  (proj2 (loss_limit9 _ _ _ _ _ _ _ U Z)) (proj1 (loss_limit9 _ _ _ _ _ _ _ U X))).
Qed.

Theorem no_groups9 F k A B C D E : high9 F k -> five_groups F A B C D E ->
 False.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 assert (V:floor_range9 (mass A+mass B+mass C+mass D+mass E) k).
 { pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
   pose proof (proj1 (proj2 U)) as G;unfold floor_range9,mass,row in *;lia. }
 destruct (capacity9 _ _ _ _ _ _ _ U W) as [X1 X2]. destruct (capacity9 _ _ _ _ _ _ _ U X) as [Y1 Y2].
 destruct (capacity9 _ _ _ _ _ _ _ U Y) as [Z1 Z2]. destruct (capacity9 _ _ _ _ _ _ _ U Z) as [T1 T2].
 destruct (capacity9 _ _ _ _ _ _ _ U T) as [U1 U2].
 exact (price_contradiction9 k _ _ _ _ _ _ _ _ _ _ V X1 Y1 Z1 T1 U1
   (path_limit9 _ _ _ _ _ _ _ U W) (path_limit9 _ _ _ _ _ _ _ U X) (path_limit9 _ _ _ _ _ _ _ U Y)
   (path_limit9 _ _ _ _ _ _ _ U Z) (path_limit9 _ _ _ _ _ _ _ U T)
   X2 Y2 Z2 T2 U2).
Qed.

Theorem forced9 F k : Regular 4 F -> floor_range9 (mass F) k ->
 exists R,In R F /\ mass (miss R F)<k /\ mass F < mass (Meeting R F)+k.
Proof.
 intros U L. destruct (split_list F (fun R=>mass (miss R F)<k)) as [P|P].
 - intros R _;destruct (Z_lt_dec (mass (miss R F)) k);auto.
 - destruct P as (R&I&J);exists R;split;auto. split;auto.
   pose proof (meeting_disjoint_partition R F);unfold mass,miss in *;lia.
 - exfalso. assert (W:high9 F k) by (split;auto;split;auto;intros R I;specialize (P R I);lia).
   destruct (groups9 _ _ W) as (A&B&C&D&E&H).
   exact (no_groups9 _ _ _ _ _ _ _ W H).
Qed.

Theorem sparse69_25 F : Regular 4 F -> length F=69%nat ->
 exists R,In R F /\ (length (miss R F)<=25)%nat /\ (44<=length (Meeting R F))%nat.
Proof.
 intros U N. destruct (forced9 _ 26 U ltac:(unfold floor_range9,mass;lia)) as (R&I&J&K).
 exists R;split;auto;unfold mass in *;lia.
Qed.

Theorem large_meeting72 F : Regular 4 F -> (70<=length F<=72)%nat ->
 exists R,In R F /\ (length (miss R F)<=26)%nat /\ (length F<=length (Meeting R F)+26)%nat.
Proof.
 intros U N. destruct (forced9 _ 27 U ltac:(unfold floor_range9,mass;lia)) as (R&I&J&K).
 exists R;split;auto;unfold mass in *;lia.
Qed.
