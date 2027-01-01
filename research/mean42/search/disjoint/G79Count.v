(** Transfer the directed count to the two short paths in G79Table. *)
Require Export G79Choice G79Wheel G79Table.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma use79 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 option79 (mass P) (mass A) (mass B) (mass Q) (lack P B) (lack A Q) -> False.
Proof.
 intros H J K (MP&MA&MB&MQ&D&E).
 destruct (prune80 Q 14 _ (simple _ (left80 _ _ J)) MA ltac:(lia)) as (X&I&L&V).
 set (Y:=isolated Q X).
 assert (R:part80 Y Q) by (apply subfilter79,(left80 _ _ (rev80 _ _ K))).
 assert (S:11<=mass Y).
 { pose proof (clean_count Q X) as T. rewrite lack_flip in T;unfold Y;lia. }
 apply (four_extensions _ _ _ _ (keep80 _ _ _ _ H (self79 _ (left80 _ _ H)) I)
    (keep80 _ _ _ _ J I (self79 _ (left80 _ _ K)))
    (keep80 _ _ _ _ K (self79 _ (left80 _ _ K)) R));auto;try lia;[rewrite lack_flip;auto|].
 intros x W T. apply in_points in W as (q&Z&U);apply in_points in T as (a&A1&A2).
 apply iso_spec in Z as [_ Z]. apply (Z _ A1 x);auto.
Qed.

Lemma segment79 F A B C D E : at79 F -> five_groups F A B C D E ->
 joined80 A B /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 split;[split;[eapply reg_sub;eauto;apply U|auto]|]. pose proof (independent79 _ _ U J N I).
 unfold mass,row in *;rewrite app_length in *;lia.
Qed.
Lemma gap79 F A B C D E : at79 F -> five_groups F A B C D E ->
 29<=mass C+mass D<=34 /\ lack A C+lack D A<=mass A*(mass C+mass D-29).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 pose proof (proj2 (segment79 _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1))).
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>29) A<=directed A F).
 { apply sum_lte;intros v V;apply deg29;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;split;nia.
Qed.
Lemma wheel_length79 F A B C D E : at79 F -> five_groups F A B C D E ->
 mass A+mass B+mass C+mass D+mass E=79.
Proof.
 intros U W. pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
 unfold mass,row in *;rewrite (proj2 U) in K;lia.
Qed.
Definition diff79 A C :=lack A C-(mass A+mass C-21).
Lemma adjacent79 F A B C D E : at79 F -> five_groups F A B C D E ->
 0<=diff79 A C \/ 0<=diff79 B D.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 pose proof (wheel_length79 _ _ _ _ _ _ U W).
 pose proof (proj2 (segment79 _ _ _ _ _ _ U W));pose proof (proj2 (segment79 _ _ _ _ _ _ U X)).
 pose proof (proj2 (segment79 _ _ _ _ _ _ U Y));pose proof (proj2 (segment79 _ _ _ _ _ _ U Z)).
 pose proof (proj2 (segment79 _ _ _ _ _ _ U T)).
 pose proof (path11 _ _ _ _ (proj1 (segment79 _ _ _ _ _ _ U W))
   (proj1 (segment79 _ _ _ _ _ _ U X)) (proj1 (segment79 _ _ _ _ _ _ U Y))).
 unfold diff79,room22 in *;lia.
Qed.

Lemma selected79 F A B C D E : at79 F -> five_groups F A B C D E ->
 0<=diff79 A C -> 0<=diff79 C E -> 0<=diff79 D A -> False.
Proof.
 intros U W R S V. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 assert (H:2449<=directed A F+directed B F+directed C F+directed D F+directed E F).
 { pose proof (total79 _ U) as K. rewrite (tsum_perm _ _ _ (proj1 W)),!tsum_app in K;unfold directed;lia. }
 rewrite (wheel_sum _ _ _ _ _ _ W),(wheel_sum _ _ _ _ _ _ X),(wheel_sum _ _ _ _ _ _ Y),
  (wheel_sum _ _ _ _ _ _ Z),(wheel_sum _ _ _ _ _ _ T) in H.
 destruct (gap79 _ _ _ _ _ _ U W) as [X1 X2]. destruct (gap79 _ _ _ _ _ _ U X) as [Y1 Y2].
 destruct (gap79 _ _ _ _ _ _ U Y) as [Z1 Z2]. destruct (gap79 _ _ _ _ _ _ U Z) as [T1 T2].
 destruct (gap79 _ _ _ _ _ _ U T) as [U1 U2].
 pose proof (proj1 (segment79 _ _ _ _ _ _ U W)) as AB.
 pose proof (proj1 (segment79 _ _ _ _ _ _ U X)) as BC.
 unfold diff79 in *.
 destruct (option_count79 _ _ _ _ _ (lack A C) (lack B D) (lack C E) (lack D A) (lack E B)
   (wheel_length79 _ _ _ _ _ _ U W) X1 Y1 Z1 T1 U1 ltac:(lia) ltac:(lia) ltac:(lia)
   (lack_pos _ _) (lack_pos _ _) X2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [O|O].
 - apply (use79 _ _ _ _ AB BC (proj1 (segment79 _ _ _ _ _ _ U Y)));exact O.
 - apply (use79 _ _ _ _ (rev80 _ _ BC) (rev80 _ _ AB)
     (rev80 _ _ (proj1 (segment79 _ _ _ _ _ _ U T)))).
   rewrite (lack_flip C A),(lack_flip B E);exact O.
Qed.
Theorem no_wheel79 F A B C D E : at79 F -> five_groups F A B C D E -> False.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 destruct (cover79 _ _ _ _ _ (adjacent79 _ _ _ _ _ _ U W) (adjacent79 _ _ _ _ _ _ U X)
    (adjacent79 _ _ _ _ _ _ U Y) (adjacent79 _ _ _ _ _ _ U Z) (adjacent79 _ _ _ _ _ _ U T))
    as [Q|[Q|[Q|[Q|Q]]]];destruct Q as (I&J&K);
    [apply (selected79 _ _ _ _ _ _ U W)|apply (selected79 _ _ _ _ _ _ U X)|
     apply (selected79 _ _ _ _ _ _ U Y)|apply (selected79 _ _ _ _ _ _ U Z)|
     apply (selected79 _ _ _ _ _ _ U T)];assumption.
Qed.
