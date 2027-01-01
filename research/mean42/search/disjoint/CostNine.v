(** Adjust the path prices to the actual minimum degree. A zero
    allowance at either end of a diagonal forces full separation. *)
Require Export GroupsNine.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma zero_sep9 k P B : limited78 k P B -> k=0 -> sep77 P B.
Proof.
 intros H -> x I J.
 apply in_points in I as (p&R&X);apply in_points in J as (b&S&Y).
 specialize (H b S).
 assert (V:In p (Meeting b P)) by (apply in_Meeting;split;auto;intro D;exact (D x Y X)).
 unfold mass in H;destruct (Meeting b P);[contradiction|cbn [length] in H;lia].
Qed.
Definition clean9 k a b c d e :=
 (9<=?a) && (12<=?b) && (12<=?c) && (9<=?d) &&
 ((c+d=?k) || (e+a=?k)) && ((a+b=?k) || (d+e=?k)).
Definition ways9 k a b c d e :=
 if clean9 k a b c d e then [] else
 if (11<=?a) && (11<=?b) && (11<=?c) && (11<=?d)
 then [(price78 a c (c+d-k) (e+a-k),0);(0,price78 d b (a+b-k) (d+e-k))]
 else [(0,0)].

Definition meets9 k a b c d e x y :=
 exists i,In i (ways9 k a b c d e) /\ fst i<=x /\ snd i<=y.

Theorem choices9 k A B C D (E:Family) :
 joined80 A B -> joined80 B C -> joined80 C D ->
 limited78 (mass C+mass D-k) C A -> limited78 (mass E+mass A-k) A C ->
 limited78 (mass A+mass B-k) B D -> limited78 (mass D+mass E-k) D B ->
 meets9 k (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros H J K I L V T. unfold meets9,ways9.
 destruct (clean9 k (mass A) (mass B) (mass C) (mass D) (mass E)) eqn:Y.
 { exfalso;unfold clean9 in Y.
   rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le,!Z.eqb_eq in Y.
   apply (no_path_nine _ _ _ _ H J K);try (unfold mass,row in *;lia).
   - destruct Y as (Y&_);destruct Y as (_&[Y|Y]).
     + apply sep_rev77;apply (zero_sep9 _ _ _ I);lia.
     + apply (zero_sep9 _ _ _ L);lia.
   - destruct Y as (_&[Y|Y]).
     + apply sep_rev77;apply (zero_sep9 _ _ _ V);lia.
     + apply (zero_sep9 _ _ _ T);lia. }
 pose proof (lack_pos A C);pose proof (lack_pos B D).
 destruct ((11<=?mass A) && (11<=?mass B) && (11<=?mass C) && (11<=?mass D))%bool eqn:R.
 2:{ exists (0,0);cbn;auto. }
 rewrite !andb_true_iff,!Z.leb_le in R.
 destruct (Z_le_dec (price78 (mass A) (mass C) (mass C+mass D-k) (mass E+mass A-k))
   (lack A C)) as [X|X].
 - eexists;split;[left;reflexivity|cbn [fst snd];auto].
 - eexists;split;[right;left;reflexivity|cbn [fst snd];split;auto].
   rewrite lack_flip. apply (price_paid78 _ _ _ _ _ (rev80 _ _ K) (rev80 _ _ J)
     ltac:(lia) ltac:(lia) V T). intro O. apply X.
   apply (price_paid78 _ _ _ _ _ H J ltac:(lia) ltac:(lia) I L).
   intro W;exact (clash78 _ _ J W O).
Qed.

Definition afford9 k a b c d e r s t u v :=
 (r+u<=?a*(c+d-k)) && (s+v<=?b*(d+e-k)) && (t+r<=?c*(e+a-k)) &&
 (u+s<=?d*(a+b-k)) && (v+t<=?e*(b+c-k)).
Definition passes9 k a b c d e :=
 existsb (fun i=>existsb (fun j=>existsb (fun r0=>existsb (fun m=>existsb (fun n=>
 afford9 k a b c d e (Z.max (fst i) (snd n)) (Z.max (fst j) (snd i))
   (Z.max (fst r0) (snd j)) (Z.max (fst m) (snd r0)) (Z.max (fst n) (snd m)))
 (ways9 k e a b c d)) (ways9 k d e a b c)) (ways9 k c d e a b)) (ways9 k b c d e a)) (ways9 k a b c d e).
Definition span9 := [26;27;28;29;30;31;32;33;34].
Lemma in_span9 x : 26<=x<=34 -> In x span9.
Proof. simpl;lia. Qed.
Definition test9 x y z t u :=
 let n:=(x+y+z+t+u)/2 in
 let k:=if n=?69 then 26 else 27 in
 if (x+y+z+t+u=?2*n) && (69<=?n) && (n<=?72) &&
    (k<=?x) && (k<=?y) && (k<=?z) && (k<=?t) && (k<=?u) then
 let a:=n-u-y in let b:=n-x-z in let c:=n-y-t in let d:=n-z-u in let e:=n-t-x in
 if passes9 k a b c d e then false else true
 else true.
Lemma empty9 :
 forallb (fun x=>forallb (fun y=>forallb (fun z=>forallb (fun t=>
 forallb (test9 x y z t) span9) span9) span9) span9) span9=true.
Proof. vm_compute. reflexivity. Qed.
Lemma fail9 k a b c d e : floor_range9 (a+b+c+d+e) k ->
 k<=c+d<=34 -> k<=d+e<=34 -> k<=e+a<=34 -> k<=a+b<=34 -> k<=b+c<=34 ->
 passes9 k a b c d e=true -> False.
Proof.
 intros U X Y Z T R P. unfold floor_range9 in U. pose proof empty9 as K.
 apply forallb_forall with (x:=c+d) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=d+e) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=e+a) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=a+b) in K;[|apply in_span9;lia].
 apply forallb_forall with (x:=b+c) in K;[|apply in_span9;lia].
 unfold test9 in K.
 set (n:=a+b+c+d+e) in *.
 replace ((c+d+(d+e)+(e+a)+(a+b)+(b+c))/2) with n in K by (replace (c+d+(d+e)+(e+a)+(a+b)+(b+c)) with (n*2) by (unfold n;ring);rewrite Z.div_mul;lia).
 replace (if n=?69 then 26 else 27) with k in K by (destruct (Z.eqb_spec n 69);unfold n in *;lia).
 assert (S:(c+d+(d+e)+(e+a)+(a+b)+(b+c)=?2*n) && (69<=?n) && (n<=?72) &&
  (k<=?c+d) && (k<=?d+e) && (k<=?e+a) && (k<=?a+b) && (k<=?b+c)=true)
  by (rewrite !andb_true_iff,Z.eqb_eq,!Z.leb_le;unfold n in *;lia).
 rewrite S in K;unfold n in K.
 replace (a+b+c+d+e-(b+c)-(d+e)) with a in K by lia.
 replace (a+b+c+d+e-(c+d)-(e+a)) with b in K by lia.
 replace (a+b+c+d+e-(d+e)-(a+b)) with c in K by lia.
 replace (a+b+c+d+e-(e+a)-(b+c)) with d in K by lia.
 replace (a+b+c+d+e-(a+b)-(c+d)) with e in K by lia.
 rewrite P in K;discriminate.
Qed.
Lemma price_contradiction9 k a b c d e r s t u v :
 floor_range9 (a+b+c+d+e) k ->
 k<=c+d<=34 -> k<=d+e<=34 -> k<=e+a<=34 -> k<=a+b<=34 -> k<=b+c<=34 ->
 meets9 k a b c d e r s -> meets9 k b c d e a s t ->
 meets9 k c d e a b t u -> meets9 k d e a b c u v -> meets9 k e a b c d v r ->
 r+u<=a*(c+d-k) -> s+v<=b*(d+e-k) -> t+r<=c*(e+a-k) ->
 u+s<=d*(a+b-k) -> v+t<=e*(b+c-k) ->
 False.
Proof.
 intros W A B C D E (i&I&R1&S2) (j&J&S1&T2) (r0&K&T1&U2) (m&M&U1&V2) (n&N&V1&R2) H1 H2 H3 H4 H5.
 apply (fail9 k _ _ _ _ _ W A B C D E). unfold passes9.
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
