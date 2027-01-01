(** Eliminate a root with 48 meetings at order at least 75. *)
Require Export Search48 Link48.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Theorem exclude48_at75 F R : Regular 4 F -> In R F -> 75<=length F ->
 length (Meeting R F)=48 -> False.
Proof.
 intros U I L M.
 destruct (two_sizes48 _ _ U I M) as (a&b&c&d&H&[VV|(X&Y&Z&V&O)]).
 { destruct (move_root49 _ _ _ _ _ _ U I H) as (R1&Y&T&P&Q).
   unfold root49 in VV;rewrite P in VV.
   exact (run_root48 _ _ _ _ _ _ T (eq_trans Q M) VV). }
 assert (K:26<=length (miss R F)) by
   (pose proof (meeting_disjoint_partition R F);unfold miss;lia).
 assert (N:40<=length (rest49 F a b)).
 { pose proof (meeting_disjoint_partition R F).
   pose proof (rest_partition49 _ _ _ _ _ H F).
   assert (T:13<=need48 (s F R a) (s F R b)).
   { unfold need48;repeat destruct (_=?_);lia. }
   unfold miss in *;lia. }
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
 destruct (ready_all48 i j D _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2&C3).
 pose proof (assembled49 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G W P1 Q1 E C1) as J.

 exact (reject48 _ _ _ _ _ _ _ _ _ _ _ _ U I H X V O K N J Xa Xb C2 C3).
Qed.

Theorem cap47_at75 F : Regular 4 F -> 75<=length F ->
 forall R,In R F -> length (Meeting R F)<=47.
Proof.
 intros U L R I. pose proof (exclude48_at75 F R U I L).
 pose proof (cap_at75 _ U L _ I);lia.
Qed.
