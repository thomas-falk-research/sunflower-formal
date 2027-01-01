(** The original path prices from CostPath.v suffice at degree
    floor 28 and total directed degree at least 2204. *)
Require Export Groups76.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition afford76 a b c d e r s t u v :=
 (2204+2*(r+s+t+u+v)<=?a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c)) &&
 (r+u<=?a*(c+d-28)) && (s+v<=?b*(d+e-28)) && (t+r<=?c*(e+a-28)) &&
 (u+s<=?d*(a+b-28)) && (v+t<=?e*(b+c-28)).
Definition passes76 a b c d e :=
 existsb (fun i=>existsb (fun j=>existsb (fun k=>existsb (fun m=>existsb (fun n=>
 afford76 a b c d e (Z.max (fst i) (snd n)) (Z.max (fst j) (snd i))
   (Z.max (fst k) (snd j)) (Z.max (fst m) (snd k)) (Z.max (fst n) (snd m)))
 (ways78 e a b c d)) (ways78 d e a b c)) (ways78 c d e a b)) (ways78 b c d e a)) (ways78 a b c d e).
Definition test76 x y z t u :=
 if x+y+z+t+u=?152 then
 let a:=76-u-y in let b:=76-x-z in let c:=76-y-t in let d:=76-z-u in let e:=76-t-x in
 if passes76 a b c d e then false else true
 else true.
Lemma empty76 :
 forallb (fun x=>forallb (fun y=>forallb (fun z=>forallb (fun t=>
 forallb (test76 x y z t) span78) span78) span78) span78) span78=true.
Proof. vm_compute. reflexivity. Qed.
Lemma fail76 a b c d e : a+b+c+d+e=76 ->
 28<=c+d<=34 -> 28<=d+e<=34 -> 28<=e+a<=34 -> 28<=a+b<=34 -> 28<=b+c<=34 ->
 passes76 a b c d e=true -> False.
Proof.
 intros U X Y Z T R P. pose proof empty76 as K.
 apply forallb_forall with (x:=c+d) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=d+e) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=e+a) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=a+b) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=b+c) in K;[|apply span78_in;lia].
 unfold test76 in K. assert (S:(c+d+(d+e)+(e+a)+(a+b)+(b+c)=?152)=true) by (apply Z.eqb_eq;lia). rewrite S in K.
 replace (76-(b+c)-(d+e)) with a in K by lia.
 replace (76-(c+d)-(e+a)) with b in K by lia.
 replace (76-(d+e)-(a+b)) with c in K by lia.
 replace (76-(e+a)-(b+c)) with d in K by lia.
 replace (76-(a+b)-(c+d)) with e in K by lia.
 rewrite P in K;discriminate.
Qed.
Lemma price_contradiction76 a b c d e r s t u v :
 a+b+c+d+e=76 ->
 28<=c+d<=34 -> 28<=d+e<=34 -> 28<=e+a<=34 -> 28<=a+b<=34 -> 28<=b+c<=34 ->
 meets_price78 a b c d e r s -> meets_price78 b c d e a s t ->
 meets_price78 c d e a b t u -> meets_price78 d e a b c u v -> meets_price78 e a b c d v r ->
 r+u<=a*(c+d-28) -> s+v<=b*(d+e-28) -> t+r<=c*(e+a-28) ->
 u+s<=d*(a+b-28) -> v+t<=e*(b+c-28) ->
 2204+2*(r+s+t+u+v)<=a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c) ->
 False.
Proof.
 intros W A B C D E (i&I&R1&S2) (j&J&S1&T2) (k&K&T1&U2) (m&M&U1&V2) (n&N&V1&R2) H1 H2 H3 H4 H5 F.
 apply (fail76 _ _ _ _ _ W A B C D E). unfold passes76.
 apply existsb_exists;exists i;split;auto. apply existsb_exists;exists j;split;auto.
 apply existsb_exists;exists k;split;auto. apply existsb_exists;exists m;split;auto.
 apply existsb_exists;exists n;split;auto.
 assert (R:Z.max (fst i) (snd n)<=r) by (apply Z.max_lub;auto).
 assert (S:Z.max (fst j) (snd i)<=s) by (apply Z.max_lub;auto).
 assert (T:Z.max (fst k) (snd j)<=t) by (apply Z.max_lub;auto).
 assert (U:Z.max (fst m) (snd k)<=u) by (apply Z.max_lub;auto).
 assert (V:Z.max (fst n) (snd m)<=v) by (apply Z.max_lub;auto).
 unfold afford76;rewrite !andb_true_iff,!Z.leb_le;lia.
Qed.

Lemma segment76 F A B C D E : at76 F -> five_groups F A B C D E ->
 joined80 A B /\ mass A+mass B<=34.
Proof.
 intros U (P&I&_). assert (V:Permutation F ((A++B)++C++D++E)) by (rewrite <-app_assoc;auto).
 assert (N:NoDup (A++B)) by (eapply NoDup_app_remove_r;apply (Permutation_NoDup V),simple,U).
 assert (J:incl (A++B) F) by (intros x X;apply (Permutation_in _ (Permutation_sym V));apply in_app_iff;auto).
 pose proof (reg_sub _ _ _ (proj1 U) N J) as R. split;[split;auto|].
 destruct R as (L&H&K). pose proof (iota34 _ L H I K). unfold mass,row in *;rewrite app_length in *;lia.
Qed.

Lemma loss_limit76 F A B C D E : at76 F -> five_groups F A B C D E ->
 limited78 (mass C+mass D-28) C A /\ limited78 (mass C+mass D-28) D A.
Proof.
 intros U (P&I&J&K&L&M&_).
 assert (H:forall r,In r A -> mass (Meeting r C)+mass (Meeting r D)<=mass C+mass D-28).
 { intros r R. assert (V:In r F) by (apply (Permutation_in _ (Permutation_sym P)),in_app_iff;auto).
   assert (X:28<=directed [r] F).
   { change (28<=mass (miss r F)+0);pose proof (floor76 _ _ U V);lia. }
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

Lemma capacity76 F A B C D E : at76 F -> five_groups F A B C D E ->
 28<=mass C+mass D<=34 /\ lack A C+lack D A<=mass A*(mass C+mass D-28).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as W1.
 pose proof (proj2 (segment76 _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ W1))).
 pose proof (wheel_sum _ _ _ _ _ _ W) as T.
 destruct W as (P&I&J&K&L&M&N&_).
 assert (Z:tally (fun _=>28) A<=directed A F).
 { apply sum_lte;intros v V;apply floor76;auto;apply (Permutation_in _ (Permutation_sym P));apply in_app_iff;auto. }
 pose proof (lack_pos A C);pose proof (lack_pos D A).
 assert (0<mass A) by (unfold mass;destruct A;[contradiction|cbn [length];lia]).
 rewrite linear_const in Z. unfold row in *;split;nia.
Qed.

Lemma path_limit76 F A B C D E : at76 F -> five_groups F A B C D E ->
 meets_price78 (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z.
 apply (path_choices78 _ _ _ _ E (proj1 (segment76 _ _ _ _ _ _ U W))
  (proj1 (segment76 _ _ _ _ _ _ U X)) (proj1 (segment76 _ _ _ _ _ _ U Y))
  (proj1 (loss_limit76 _ _ _ _ _ _ U W)) (proj2 (loss_limit76 _ _ _ _ _ _ U Y))
  (proj2 (loss_limit76 _ _ _ _ _ _ U Z)) (proj1 (loss_limit76 _ _ _ _ _ _ U X))).
Qed.

Theorem no_groups76 F A B C D E : at76 F -> five_groups F A B C D E ->
 False.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 assert (V:mass A+mass B+mass C+mass D+mass E=76).
 { pose proof (Permutation_length (proj1 W)) as K. rewrite !app_length in K.
   unfold mass,row in *;rewrite (proj1 (proj2 U)) in K;lia. }
 assert (H:2204<=directed A F+directed B F+directed C F+directed D F+directed E F).
 { pose proof (directed76 _ U) as K. rewrite (tsum_perm _ _ _ (proj1 W)),!tsum_app in K;unfold directed;lia. }
 rewrite (wheel_sum _ _ _ _ _ _ W),(wheel_sum _ _ _ _ _ _ X),(wheel_sum _ _ _ _ _ _ Y),
  (wheel_sum _ _ _ _ _ _ Z),(wheel_sum _ _ _ _ _ _ T) in H.
 destruct (capacity76 _ _ _ _ _ _ U W) as [X1 X2]. destruct (capacity76 _ _ _ _ _ _ U X) as [Y1 Y2].
 destruct (capacity76 _ _ _ _ _ _ U Y) as [Z1 Z2]. destruct (capacity76 _ _ _ _ _ _ U Z) as [T1 T2].
 destruct (capacity76 _ _ _ _ _ _ U T) as [U1 U2].
 exact (price_contradiction76 _ _ _ _ _ _ _ _ _ _ V X1 Y1 Z1 T1 U1
   (path_limit76 _ _ _ _ _ _ U W) (path_limit76 _ _ _ _ _ _ U X) (path_limit76 _ _ _ _ _ _ U Y)
   (path_limit76 _ _ _ _ _ _ U Z) (path_limit76 _ _ _ _ _ _ U T)
   X2 Y2 Z2 T2 U2 ltac:(lia)).
Qed.
