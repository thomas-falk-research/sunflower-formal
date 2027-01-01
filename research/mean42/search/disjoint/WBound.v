(** Link degree surpluses and the integer table to arbitrary lists of four-sets. *)
Require Export WRing.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma domain77_in x r : 0<=x<=7 -> x<=r -> In x (domain77 r).
Proof.
 intros U H;apply filter_In;split;[|apply Z.leb_le;auto].
 cbn. lia.
Qed.
Lemma numeric_aux77 r i j k l m n p q :
 r=15 -> range77 r=true ->
 0<=i<=7 -> 0<=j<=7 -> 0<=k<=7 -> 0<=l<=7 -> 0<=m<=7 -> 0<=n<=7 -> 0<=p<=7 -> 0<=q<=7 ->
 i+j+k+l+m+n+p+q=15 -> decide77 i j k l m n p q=true.
Proof.
 intros Hr T. unfold range77 in T. intros.
 apply forallb_forall with (x:=i) in T;[|apply domain77_in;lia].
 apply forallb_forall with (x:=j) in T;[|apply domain77_in;lia].
 apply forallb_forall with (x:=k) in T;[|apply domain77_in;lia].
 apply forallb_forall with (x:=l) in T;[|apply domain77_in;lia].
 apply forallb_forall with (x:=m) in T;[|apply domain77_in;lia].
 apply forallb_forall with (x:=n) in T;[|apply domain77_in;lia].
 apply forallb_forall with (x:=p) in T;[|apply domain77_in;lia].
 unfold final77 in T. replace (15-i-j-k-l-m-n-p) with q in T by lia.
 rewrite (proj2 (Z.leb_le q 7) ltac:(lia)) in T;exact T.
Qed.

Lemma numeric_weights77 a b c d e f g h i j k l m n p q :
 a+b+c+d+e+f+g+h=77 ->
 i=b+e+h-27 -> 0<=i<=7 ->
 j=c+f+a-27 -> 0<=j<=7 ->
 k=d+g+b-27 -> 0<=k<=7 ->
 l=e+h+c-27 -> 0<=l<=7 ->
 m=f+a+d-27 -> 0<=m<=7 ->
 n=g+b+e-27 -> 0<=n<=7 ->
 p=h+c+f-27 -> 0<=p<=7 ->
 q=a+d+g-27 -> 0<=q<=7 ->
 154<=a*i+b*j+c*k+d*l+e*m+f*n+g*p+h*q -> any77 a b c d e f g h=true.
Proof.
 intros L I0 H0 I1 H1 I2 H2 I3 H3 I4 H4 I5 H5 I6 H6 I7 H7 S.
 pose proof (numeric_aux77 15 _ _ _ _ _ _ _ _ eq_refl table77 H0 H1 H2 H3 H4 H5 H6 H7 ltac:(lia)) as T.
 unfold decide77 in T.
 replace (4+q+i+j) with a in T by lia.
 replace (4+i+j+k) with b in T by lia.
 replace (4+j+k+l) with c in T by lia.
 replace (4+k+l+m) with d in T by lia.
 replace (4+l+m+n) with e in T by lia.
 replace (4+m+n+p) with f in T by lia.
 replace (4+n+p+q) with g in T by lia.
 replace (4+p+q+i) with h in T by lia.
 rewrite (proj2 (Z.leb_le _ _) S) in T;exact T.
Qed.

Lemma forbid77 A B C D E F G H : bands77 A B C D E F G H ->
 any77 (mass A) (mass B) (mass C) (mass D) (mass E) (mass F) (mass G) (mass H)=true -> False.
Proof.
 intros R0 T. unfold any77 in T;rewrite !orb_true_iff in T.
 pose proof (turn77 _ _ _ _ _ _ _ _ R0) as R1.
 pose proof (turn77 _ _ _ _ _ _ _ _ R1) as R2.
 pose proof (turn77 _ _ _ _ _ _ _ _ R2) as R3.
 pose proof (turn77 _ _ _ _ _ _ _ _ R3) as R4.
 pose proof (turn77 _ _ _ _ _ _ _ _ R4) as R5.
 pose proof (turn77 _ _ _ _ _ _ _ _ R5) as R6.
 pose proof (turn77 _ _ _ _ _ _ _ _ R6) as R7.
 destruct T as [[[[[[[T|T]|T]|T]|T]|T]|T]|T];
 [exact (pattern_impossible77 _ _ _ _ _ _ _ _ R0 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R1 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R2 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R3 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R4 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R5 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R6 T)|
  exact (pattern_impossible77 _ _ _ _ _ _ _ _ R7 T)].
Qed.

Lemma all_adj77 A X r : In r A -> sep77 A X -> @tally (list nat) (adj r) X=mass X.
Proof.
 intros R D. transitivity (tally (fun _=>1) X);[|rewrite linear_const;ring].
 apply sum_same. intros x V;apply adj_one. intros t I J;apply (D t);apply in_points;
 [exists r|exists x];auto.
Qed.
Lemma none_adj77 A Y X r : In r A -> joined80 A Y ->
 (forall x, In x X -> In x (A++Y)) -> @tally (list nat) (adj r) X=0.
Proof.
 intros R [_ I] K. transitivity (tally (fun _=>0) X);[|rewrite linear_const;ring].
 apply sum_same;intros x V. pose proof (adj01 r x).
 assert (adj r x<>1) by (rewrite adj_one;apply I;[apply in_app_iff;auto|auto]). lia.
Qed.

Lemma degree_ring77 L A B C D E F G H r : Regular 4 L -> ring77 L A B C D E F G H ->
 In r A -> mass (miss r L)=mass B+mass E+mass H.
Proof.
 intros U W R. destruct (wings77 _ _ _ _ _ _ _ _ _ U W) as (_&ab&ae&ah&acf&adg).
 rewrite <-count_adj,(tsum_perm _ _ _ (proj1 W)),!tsum_app.
 rewrite (all_adj77 _ _ _ R ab),(all_adj77 _ _ _ R ae),(all_adj77 _ _ _ R ah).
 rewrite (none_adj77 _ _ A _ R acf);[|intros;rewrite !in_app_iff;auto].
 rewrite (none_adj77 _ _ C _ R acf);[|intros;rewrite !in_app_iff;auto].
 rewrite (none_adj77 _ _ D _ R adg);[|intros;rewrite !in_app_iff;auto].
 rewrite (none_adj77 _ _ F _ R acf);[|intros;rewrite !in_app_iff;auto].
 rewrite (none_adj77 _ _ G _ R adg);[|intros;rewrite !in_app_iff;auto].
 ring.
Qed.

Definition extra77 L r := mass (miss r L)-27.
Lemma data77 L A B C D E F G H : Regular 4 L -> length L=77%nat ->
 ring77 L A B C D E F G H ->
 let i:=mass B+mass E+mass H-27 in
 0<=i<=7 /\ @tally (list nat) (extra77 L) A=mass A*i.
Proof.
 intros U M W i. split.
 - destruct (wings77 _ _ _ _ _ _ _ _ _ U W) as [N _].
   assert (X:exists r,In r A) by (destruct A;[contradiction|eexists;left;reflexivity]).
   destruct X as (r&R).
   assert (I:In r L) by (apply (Permutation_in _ (Permutation_sym (proj1 W))),in_app_iff;auto).
   unfold i;rewrite <-(degree_ring77 _ _ _ _ _ _ _ _ _ _ U W R).
   pose proof (disjoint_cap34 _ _ U I);destruct U as (U&Dt&K).
   pose proof (meeting50 _ _ U Dt K I). pose proof (meeting_disjoint_partition r L).
   unfold mass,num,miss in *;lia.
 - rewrite Z.mul_comm. apply tally_const. intros r R. unfold extra77.
   rewrite (degree_ring77 _ _ _ _ _ _ _ _ _ _ U W R);reflexivity.
Qed.

Theorem exclude_wagner77 L A B C D E F G H :
 Regular 4 L -> length L=77%nat -> ring77 L A B C D E F G H -> False.
Proof.
 intros U M W0.
 assert (T:154<=tally (extra77 L) L).
 { destruct U as (U&Dt&N). pose proof (average48 _ U Dt N). pose proof (partition_sum L L).
   unfold extra77;rewrite sum_sub,linear_const. unfold mass in *;rewrite M in *;lia. }
 pose proof (Permutation_length (proj1 W0)) as Z0. rewrite !app_length in Z0.
 rewrite (tsum_perm _ _ _ (proj1 W0)),!tsum_app in T.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W0) as W1.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W1) as W2.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W2) as W3.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W3) as W4.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W4) as W5.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W5) as W6.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ W6) as W7.
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W0) as [H0 X0].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W1) as [H1 X1].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W2) as [H2 X2].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W3) as [H3 X3].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W4) as [H4 X4].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W5) as [H5 X5].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W6) as [H6 X6].
 destruct (data77 _ _ _ _ _ _ _ _ _ U M W7) as [H7 X7].
 rewrite X0,X1,X2,X3,X4,X5,X6,X7 in T.
 rewrite !Z.add_assoc in T.
 apply (forbid77 _ _ _ _ _ _ _ _ (get_bands77 _ _ _ _ _ _ _ _ _ U W0)).
 refine (numeric_weights77 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   eq_refl H0 eq_refl H1 eq_refl H2 eq_refl H3 eq_refl H4 eq_refl H5 eq_refl H6 eq_refl H7 T).
 unfold mass,row in *;lia.
Qed.
