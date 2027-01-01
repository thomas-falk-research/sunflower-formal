(** The five-group relaxation at 77, conditional on the partition.
    Adapted from CostTable, CostPath and Count78 with the new price. *)
Require Export Reverse77.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition price77 p b l h :=
 let cap:=ceiling77 p b l in
 if b<=?cap h then p-10+tail77 (Z.to_nat h) cap b else 999.

Lemma price_floor77 P A B l h : joined80 P A -> joined80 A B ->
 11<=mass B -> limited78 l B P -> limited78 h P B -> ~offer78 A B ->
 price77 (mass P) (mass B) l h<=lack P B.
Proof.
 intros J K M G H O. destruct (price_paid77 _ _ _ _ _ J K M G H O) as [V T].
 unfold price77;rewrite (proj2 (Z.leb_le _ _) V);exact T.
Qed.

Definition ways77 a b c d e :=
 if (11<=?a) && (11<=?b) && (11<=?c) && (11<=?d)
 then [(price77 a c (c+d-27) (e+a-27),0);(0,price77 d b (a+b-27) (d+e-27))]
 else [(0,0)].
Definition possible77 a b c d e r s t u v :=
 (2233+2*(r+s+t+u+v)<=?a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c)) &&
 (r+u<=?a*(c+d-27)) && (s+v<=?b*(d+e-27)) && (t+r<=?c*(e+a-27)) &&
 (u+s<=?d*(a+b-27)) && (v+t<=?e*(b+c-27)).
Definition viable77 a b c d e :=
 existsb (fun i=>existsb (fun j=>existsb (fun k=>existsb (fun m=>existsb (fun n=>
 possible77 a b c d e (Z.max (fst i) (snd n)) (Z.max (fst j) (snd i))
   (Z.max (fst k) (snd j)) (Z.max (fst m) (snd k)) (Z.max (fst n) (snd m)))
 (ways77 e a b c d)) (ways77 d e a b c)) (ways77 c d e a b)) (ways77 b c d e a)) (ways77 a b c d e).

Definition meets_price77 a b c d e x y :=
 exists i,In i (ways77 a b c d e) /\ fst i<=x /\ snd i<=y.

Theorem path_choices77 A B C D (E:Family) :
 joined80 A B -> joined80 B C -> joined80 C D ->
 limited78 (mass C+mass D-27) C A -> limited78 (mass E+mass A-27) A C ->
 limited78 (mass A+mass B-27) B D -> limited78 (mass D+mass E-27) D B ->
 meets_price77 (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros H J K I L V T. unfold meets_price77,ways77.
 pose proof (lack_pos A C);pose proof (lack_pos B D).
 destruct ((11<=?mass A) && (11<=?mass B) && (11<=?mass C) && (11<=?mass D))%bool eqn:R.
 2:{ exists (0,0);cbn;auto. }
 rewrite !andb_true_iff,!Z.leb_le in R.
 destruct (Z_le_dec (price77 (mass A) (mass C) (mass C+mass D-27) (mass E+mass A-27))
   (lack A C)) as [X|X].
 - eexists;split;[left;reflexivity|cbn [fst snd];auto].
 - eexists;split;[right;left;reflexivity|cbn [fst snd];split;auto].
   rewrite lack_flip. apply (price_floor77 _ _ _ _ _ (rev80 _ _ K) (rev80 _ _ J)
     ltac:(lia) V T). intro O. apply X.
   apply (price_floor77 _ _ _ _ _ H J ltac:(lia) I L).
   intro W;exact (clash78 _ _ J W O).
Qed.

Lemma to_table77 a b c d e r s t u v :
 a+b+c+d+e=77 ->
 27<=c+d<=34 -> 27<=d+e<=34 -> 27<=e+a<=34 -> 27<=a+b<=34 -> 27<=b+c<=34 ->
 meets_price77 a b c d e r s -> meets_price77 b c d e a s t ->
 meets_price77 c d e a b t u -> meets_price77 d e a b c u v -> meets_price77 e a b c d v r ->
 r+u<=a*(c+d-27) -> s+v<=b*(d+e-27) -> t+r<=c*(e+a-27) ->
 u+s<=d*(a+b-27) -> v+t<=e*(b+c-27) ->
 2233+2*(r+s+t+u+v)<=a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c) ->
 viable77 a b c d e=true.
Proof.
 intros W A B C D E (i&I&R1&S2) (j&J&S1&T2) (k&K&T1&U2) (m&M&U1&V2) (n&N&V1&R2) H1 H2 H3 H4 H5 F.
 unfold viable77.
 apply existsb_exists;exists i;split;auto. apply existsb_exists;exists j;split;auto.
 apply existsb_exists;exists k;split;auto. apply existsb_exists;exists m;split;auto.
 apply existsb_exists;exists n;split;auto.
 assert (R:Z.max (fst i) (snd n)<=r) by (apply Z.max_lub;auto).
 assert (S:Z.max (fst j) (snd i)<=s) by (apply Z.max_lub;auto).
 assert (T:Z.max (fst k) (snd j)<=t) by (apply Z.max_lub;auto).
 assert (U:Z.max (fst m) (snd k)<=u) by (apply Z.max_lub;auto).
 assert (V:Z.max (fst n) (snd m)<=v) by (apply Z.max_lub;auto).
 unfold possible77;rewrite !andb_true_iff,!Z.leb_le;lia.
Qed.

Definition at77 F := Regular 4 F /\ length F=77%nat.
Lemma deg27 F v : at77 F -> In v F -> 27<=mass (miss v F).
Proof.
 intros ((U&D&N)&L) V. pose proof (meeting50 F v U D N V).
 pose proof (meeting_disjoint_partition v F). unfold mass,miss;lia.
Qed.
Lemma total77 F : at77 F -> 2233<=tally (fun v=>mass (miss v F)) F.
Proof.
 intros ((U&D&N)&L). pose proof (average48 _ U D N). pose proof (partition_sum F F).
 unfold mass in *;rewrite L in *;lia.
Qed.

Lemma segment77 F A B C D E : at77 F -> five_groups F A B C D E ->
 joined80 A B /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 pose proof (reg_sub _ _ _ (proj1 U) N J) as R. split;[split;auto|].
 destruct R as (L&H&K). pose proof (iota34 _ L H I K). unfold mass,row in *;rewrite app_length in *;lia.
Qed.

Lemma losses77 F A B C D E : at77 F -> five_groups F A B C D E ->
 limited78 (mass C+mass D-27) C A /\ limited78 (mass C+mass D-27) D A.
Proof.
 intros U (P&I&J&K&L&M&_).
 assert (H:forall r,In r A -> mass (Meeting r C)+mass (Meeting r D)<=mass C+mass D-27).
 { intros r R. assert (V:In r F) by (apply (Permutation_in _ (Permutation_sym P)),in_app_iff;auto).
   assert (X:27<=directed [r] F).
   { change (27<=mass (miss r F)+0);pose proof (deg27 _ _ U V);lia. }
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

Lemma gap77 F A B C D E : at77 F -> five_groups F A B C D E ->
 27<=mass C+mass D<=34 /\ lack A C+lack D A<=mass A*(mass C+mass D-27).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 pose proof (proj2 (segment77 _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1))).
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>27) A<=directed A F).
 { apply sum_lte;intros v V;apply deg27;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;split;nia.
Qed.

Lemma obligation77 F A B C D E : at77 F -> five_groups F A B C D E ->
 meets_price77 (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z.
 apply (path_choices77 _ _ _ _ E (proj1 (segment77 _ _ _ _ _ _ U W))
  (proj1 (segment77 _ _ _ _ _ _ U X)) (proj1 (segment77 _ _ _ _ _ _ U Y))
  (proj1 (losses77 _ _ _ _ _ _ U W)) (proj2 (losses77 _ _ _ _ _ _ U Y))
  (proj2 (losses77 _ _ _ _ _ _ U Z)) (proj1 (losses77 _ _ _ _ _ _ U X))).
Qed.

Theorem sizes77 F A B C D E : at77 F -> five_groups F A B C D E ->
 mass A+mass B+mass C+mass D+mass E=77 /\
 27<=mass C+mass D<=34 /\ 27<=mass D+mass E<=34 /\ 27<=mass E+mass A<=34 /\
 27<=mass A+mass B<=34 /\ 27<=mass B+mass C<=34 /\
 viable77 (mass A) (mass B) (mass C) (mass D) (mass E)=true.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 assert (V:mass A+mass B+mass C+mass D+mass E=77).
 { pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
   unfold mass,row in *;rewrite (proj2 U) in K;lia. }
 assert (H:2233<=directed A F+directed B F+directed C F+directed D F+directed E F).
 { pose proof (total77 _ U) as K. rewrite (tsum_perm _ _ _ (proj1 W)),!tsum_app in K;unfold directed;lia. }
 rewrite (wheel_sum _ _ _ _ _ _ W),(wheel_sum _ _ _ _ _ _ X),(wheel_sum _ _ _ _ _ _ Y),
  (wheel_sum _ _ _ _ _ _ Z),(wheel_sum _ _ _ _ _ _ T) in H.
 destruct (gap77 _ _ _ _ _ _ U W) as [X1 X2]. destruct (gap77 _ _ _ _ _ _ U X) as [Y1 Y2].
 destruct (gap77 _ _ _ _ _ _ U Y) as [Z1 Z2]. destruct (gap77 _ _ _ _ _ _ U Z) as [T1 T2].
 destruct (gap77 _ _ _ _ _ _ U T) as [U1 U2].
 split;[exact V|]. split;[exact X1|]. split;[exact Y1|]. split;[exact Z1|].
 split;[exact T1|]. split;[exact U1|].
 exact (to_table77 _ _ _ _ _ _ _ _ _ _ V X1 Y1 Z1 T1 U1
   (obligation77 _ _ _ _ _ _ U W) (obligation77 _ _ _ _ _ _ U X) (obligation77 _ _ _ _ _ _ U Y)
   (obligation77 _ _ _ _ _ _ U Z) (obligation77 _ _ _ _ _ _ U T)
   X2 Y2 Z2 T2 U2 ltac:(lia)).
Qed.
