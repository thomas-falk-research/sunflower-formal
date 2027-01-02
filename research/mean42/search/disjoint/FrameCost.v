(** CostNine with the order range factored out, followed by its test
    at 73 rows and minimum disjoint degree 27. *)
Require Export FrameGroups.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma price_witnessH k a b c d e r s t u v :
 k<=c+d<=34 -> k<=d+e<=34 -> k<=e+a<=34 -> k<=a+b<=34 -> k<=b+c<=34 ->
 meets9 k a b c d e r s -> meets9 k b c d e a s t ->
 meets9 k c d e a b t u -> meets9 k d e a b c u v -> meets9 k e a b c d v r ->
 r+u<=a*(c+d-k) -> s+v<=b*(d+e-k) -> t+r<=c*(e+a-k) ->
 u+s<=d*(a+b-k) -> v+t<=e*(b+c-k) ->
 passes9 k a b c d e=true.
Proof.
 intros A B C D E (i&I&R1&S2) (j&J&S1&T2) (r0&K&T1&U2) (m&M&U1&V2) (n&N&V1&R2) H1 H2 H3 H4 H5.
 unfold passes9.
 apply existsb_exists;exists i;split;auto. apply existsb_exists;exists j;split;auto.
 apply existsb_exists;exists r0;split;auto. apply existsb_exists;exists m;split;auto.
 apply existsb_exists;exists n;split;auto.
 assert (R:Z.max (fst i) (snd n)<=r) by (apply Z.max_lub;auto).
 assert (S:Z.max (fst j) (snd i)<=s) by (apply Z.max_lub;auto).
 assert (T:Z.max (fst r0) (snd j)<=t) by (apply Z.max_lub;auto).
 assert (U:Z.max (fst m) (snd r0)<=u) by (apply Z.max_lub;auto).
 assert (V:Z.max (fst n) (snd m)<=v) by (apply Z.max_lub;auto).
 unfold afford9;rewrite !andb_true_iff,!Z.leb_le;lia.
Qed.
Lemma segmentH F k A B C D E : basic_floorH F k -> five_groups F A B C D E ->
 joined80 A B /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 pose proof (reg_sub _ _ _ (proj1 U) N J) as R. split;[split;auto|].
 destruct R as (L&H&K). pose proof (iota34 _ L H I K). unfold mass,row in *;rewrite app_length in *;lia.
Qed.

Lemma loss_limitH F k A B C D E : basic_floorH F k -> five_groups F A B C D E ->
 limited78 (mass C+mass D-k) C A /\ limited78 (mass C+mass D-k) D A.
Proof.
 intros U (P&I&J&K&L&M&_).
 assert (H:forall r,In r A -> mass (Meeting r C)+mass (Meeting r D)<=mass C+mass D-k).
 { intros r R. assert (V:In r F) by (apply (Permutation_in _ (Permutation_sym P)),in_app_iff;auto).
   assert (X:k<=directed [r] F).
   { change (k<=mass (miss r F)+0);pose proof (near_floor _ _ _ U V);lia. }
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

Lemma capacityH F k A B C D E : basic_floorH F k -> five_groups F A B C D E ->
 k<=mass C+mass D<=34 /\ lack A C+lack D A<=mass A*(mass C+mass D-k).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 pose proof (proj2 (segmentH _ _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1))).
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>k) A<=directed A F).
 { apply sum_lte;intros v V;apply near_floor;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;split;nia.
Qed.

Lemma path_limitH F k A B C D E : basic_floorH F k -> five_groups F A B C D E ->
 meets9 k (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z.
 apply (choices9 k _ _ _ _ E (proj1 (segmentH _ _ _ _ _ _ _ U W))
  (proj1 (segmentH _ _ _ _ _ _ _ U X)) (proj1 (segmentH _ _ _ _ _ _ _ U Y))
  (proj1 (loss_limitH _ _ _ _ _ _ _ U W)) (proj2 (loss_limitH _ _ _ _ _ _ _ U Y))
  (proj2 (loss_limitH _ _ _ _ _ _ _ U Z)) (proj1 (loss_limitH _ _ _ _ _ _ _ U X))).
Qed.


Theorem passesH F k A B C D E : basic_floorH F k -> five_groups F A B C D E ->
 let a:=mass A in let b:=mass B in let c:=mass C in let d:=mass D in let e:=mass E in
 a+b+c+d+e=mass F /\ k<=c+d<=34 /\ k<=d+e<=34 /\ k<=e+a<=34 /\
 k<=a+b<=34 /\ k<=b+c<=34 /\ passes9 k a b c d e=true.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 split.
 { pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
   unfold mass,row in *;lia. }
 destruct (capacityH _ _ _ _ _ _ _ U W) as [X1 X2]. destruct (capacityH _ _ _ _ _ _ _ U X) as [Y1 Y2].
 destruct (capacityH _ _ _ _ _ _ _ U Y) as [Z1 Z2]. destruct (capacityH _ _ _ _ _ _ _ U Z) as [T1 T2].
 destruct (capacityH _ _ _ _ _ _ _ U T) as [U1 U2].
 do 5 (split;[assumption|]).
 exact (price_witnessH k _ _ _ _ _ _ _ _ _ _ X1 Y1 Z1 T1 U1
   (path_limitH _ _ _ _ _ _ _ U W) (path_limitH _ _ _ _ _ _ _ U X) (path_limitH _ _ _ _ _ _ _ U Y)
   (path_limitH _ _ _ _ _ _ _ U Z) (path_limitH _ _ _ _ _ _ _ U T)
   X2 Y2 Z2 T2 U2).
Qed.


Definition testH x y z t u :=
 if (x+y+z+t+u=?146) && (27<=?x) && (27<=?y) && (27<=?z) && (27<=?t) && (27<=?u)
 then negb (passes9 27 (73-u-y) (73-x-z) (73-y-t) (73-z-u) (73-t-x)) else true.

Lemma emptyH :
 forallb (fun x=>forallb (fun y=>forallb (fun z=>forallb (fun t=>
 forallb (testH x y z t) span9) span9) span9) span9) span9=true.
Proof. vm_compute;reflexivity. Qed.

Theorem no_groupsH F A B C D E : basic_floorH F 27 -> mass F=73 ->
 five_groups F A B C D E -> False.
Proof.
 intros U L W. destruct (passesH _ _ _ _ _ _ _ U W) as (N&X&Y&Z&T&R&P).
 pose proof emptyH as K.
 set (a:=mass A) in *;set (b:=mass B) in *;set (c:=mass C) in *;
 set (d:=mass D) in *;set (e:=mass E) in *.
 apply forallb_forall with (x:=c+d) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=d+e) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=e+a) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=a+b) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=b+c) in K;[|apply in_span9;lia].

 unfold testH in K.
 assert (S:(c+d+(d+e)+(e+a)+(a+b)+(b+c)=?146) && (27<=?c+d) && (27<=?d+e) &&
   (27<=?e+a) && (27<=?a+b) && (27<=?b+c)=true)
  by (rewrite !andb_true_iff,Z.eqb_eq,!Z.leb_le;lia).
 rewrite S in K.
 replace (73-(b+c)-(d+e)) with a in K by lia.
 replace (73-(c+d)-(e+a)) with b in K by lia.
 replace (73-(d+e)-(a+b)) with c in K by lia.
 replace (73-(e+a)-(b+c)) with d in K by lia.
 replace (73-(a+b)-(c+d)) with e in K by lia.
 rewrite P in K;discriminate.
Qed.
