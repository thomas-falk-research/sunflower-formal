(** Transport the five size and degree constraints from actual rows. *)
Require Export CostPath.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma segment78 F A B C D E : at78 F -> five_groups F A B C D E ->
 joined80 A B /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 pose proof (reg_sub _ _ _ (proj1 U) N J) as R. split;[split;auto|].
 destruct R as (L&H&K). pose proof (iota34 _ L H I K). unfold mass,row in *;rewrite app_length in *;lia.
Qed.

Lemma losses78 F A B C D E : at78 F -> five_groups F A B C D E ->
 limited78 (mass C+mass D-28) C A /\ limited78 (mass C+mass D-28) D A.
Proof.
 intros U (P&I&J&K&L&M&_).
 assert (H:forall r,In r A -> mass (Meeting r C)+mass (Meeting r D)<=mass C+mass D-28).
 { intros r R. assert (V:In r F) by (apply (Permutation_in _ (Permutation_sym P)),in_app_iff;auto).
   assert (X:28<=directed [r] F).
   { change (28<=mass (miss r F)+0);pose proof (deg28 _ _ U V);lia. }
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

Lemma gap78 F A B C D E : at78 F -> five_groups F A B C D E ->
 28<=mass C+mass D<=34 /\ lack A C+lack D A<=mass A*(mass C+mass D-28).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 pose proof (proj2 (segment78 _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1))).
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>28) A<=directed A F).
 { apply sum_lte;intros v V;apply deg28;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;split;nia.
Qed.

Lemma obligation78 F A B C D E : at78 F -> five_groups F A B C D E ->
 meets_price78 (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z.
 apply (path_choices78 _ _ _ _ E (proj1 (segment78 _ _ _ _ _ _ U W))
  (proj1 (segment78 _ _ _ _ _ _ U X)) (proj1 (segment78 _ _ _ _ _ _ U Y))
  (proj1 (losses78 _ _ _ _ _ _ U W)) (proj2 (losses78 _ _ _ _ _ _ U Y))
  (proj2 (losses78 _ _ _ _ _ _ U Z)) (proj1 (losses78 _ _ _ _ _ _ U X))).
Qed.

Theorem sizes78 F A B C D E : at78 F -> five_groups F A B C D E ->
 cases78 (mass A) (mass B) (mass C) (mass D) (mass E)=true.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 assert (V:mass A+mass B+mass C+mass D+mass E=78).
 { pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
   unfold mass,row in *;rewrite (proj2 U) in K;lia. }
 assert (H:2340<=directed A F+directed B F+directed C F+directed D F+directed E F).
 { pose proof (total78 _ U) as K. rewrite (tsum_perm _ _ _ (proj1 W)),!tsum_app in K;unfold directed;lia. }
 rewrite (wheel_sum _ _ _ _ _ _ W),(wheel_sum _ _ _ _ _ _ X),(wheel_sum _ _ _ _ _ _ Y),
  (wheel_sum _ _ _ _ _ _ Z),(wheel_sum _ _ _ _ _ _ T) in H.
 destruct (gap78 _ _ _ _ _ _ U W) as [X1 X2]. destruct (gap78 _ _ _ _ _ _ U X) as [Y1 Y2].
 destruct (gap78 _ _ _ _ _ _ U Y) as [Z1 Z2]. destruct (gap78 _ _ _ _ _ _ U Z) as [T1 T2].
 destruct (gap78 _ _ _ _ _ _ U T) as [U1 U2].
 exact (to_table78 _ _ _ _ _ _ _ _ _ _ V X1 Y1 Z1 T1 U1
   (obligation78 _ _ _ _ _ _ U W) (obligation78 _ _ _ _ _ _ U X) (obligation78 _ _ _ _ _ _ U Y)
   (obligation78 _ _ _ _ _ _ U Z) (obligation78 _ _ _ _ _ _ U T)
   X2 Y2 Z2 T2 U2 ltac:(lia)).
Qed.
