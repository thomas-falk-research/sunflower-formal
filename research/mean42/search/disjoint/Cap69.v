(** A common two-group exclusion for both high meeting scores. *)
Require Export Pair69.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Theorem paired69 F R a b c d : Regular 4 F -> In R F -> 69<=length F ->
 48<=length (Meeting R F) -> Frame R a b c d -> 9<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 need48 (s F R a) (s F R b)+length (Meeting R F)<=48+s F R c+s F R d+pair F R c d ->
 False.
Proof.
 intros U I L M H X Y Z O.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 assert (Da:large F R a) by (unfold large;auto).
 assert (Db:large F R b) by (unfold large;split;[exact U|];split;[auto|];split;[auto|lia]).
 destruct (named_large49 _ _ _ Da) as (g&h&G&Xa).
 destruct (named_large49 _ _ _ Db) as (u&v&W&Xb).
 set (i:=10<=?s F R a) in *. set (j:=10<=?s F R b) in *.
 assert (D:i=true -> j=true) by (unfold i,j;rewrite !Nat.leb_le;lia).
 assert (S:matching49 (overlap49 h u)).
 { apply overlap_matching49.
   - intros x y J. apply (f_equal g) in J;rewrite !(proj1 (proj2 G)) in J;exact J.
   - intros x y J. apply (f_equal v) in J;rewrite !(proj1 W) in J;exact J. }
 destruct (ready_all69 i j D _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2&C3).
 pose proof (assembled49 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G W P1 Q1 E C1) as J.

 assert (N:34+overhead49 i j <= length (rest49 F a b)).
 { pose proof (rest_partition49 _ _ _ _ _ H F).
   pose proof (meeting_disjoint_partition R F).
   unfold miss in *. rewrite Xa,Xb in O.
   assert (Q:need48 (nine_ten49 i) (nine_ten49 j)=13+overhead49 i j) by (destruct i,j;reflexivity).
   rewrite Q in O;lia. }
 exact (reject69 _ _ _ _ _ _ _ _ _ _ _ _ U I L H X ltac:(lia) N J Xa Xb C2 C3).
Qed.

Theorem exclude49_at69 F R : Regular 4 F -> In R F -> 69<=length F ->
 length (Meeting R F)=49 -> False.
Proof.
 intros U I L M.
 destruct (two_sizes49 F R U I ltac:(lia)) as (a&b&c&d&H&X&Y&Z&V&O).
 apply (paired69 _ _ _ _ _ _ U I L ltac:(lia) H X Y Z).
 unfold pair_need49,need48 in *;repeat destruct (_=?_);lia.
Qed.

Theorem exclude48_at69 F R : Regular 4 F -> In R F -> 69<=length F ->
 length (Meeting R F)=48 -> False.
Proof.
 intros U I L M.
 destruct (two_sizes48 _ _ U I M) as (a&b&c&d&H&[VV|(X&Y&Z&V&O)]).
 { destruct (move_root49 _ _ _ _ _ _ U I H) as (R1&Y&T&P&Q).
   unfold root49 in VV;rewrite P in VV.
   exact (run_root48 _ _ _ _ _ _ T (eq_trans Q M) VV). }
 apply (paired69 _ _ _ _ _ _ U I L ltac:(lia) H X Y Z);lia.
Qed.

Theorem cap47_at69 F : Regular 4 F -> 69<=length F ->
 forall R,In R F -> length (Meeting R F)<=47.
Proof.
 intros U L R I. pose proof (exclude49_at69 _ _ U I L).
 pose proof (exclude48_at69 _ _ U I L). destruct U as (A&B&C).
 pose proof (meeting49 _ _ A B C I);lia.
Qed.
