(** Three petals, rank four, arbitrary support. *)
Require Export Representation49.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Lemma named_large49 F R a : large F R a ->
 exists g h, Tolls.names (singletons F R a) (pick49 (10<=?s F R a)) g h /\
 s F R a=nine_ten49 (10<=?s F R a).
Proof.
 intro A;destruct (typed _ _ _ A) as (K&g&h&I&N&D).
 assert (V:9<=length K) by (rewrite D;apply A).
 destruct (pick_named49 _ I V) as (V1&V2). exists g,h.
 rewrite <-D. split;[rewrite <-V1;auto|auto].
Qed.
Theorem no_large_root49 F R : Regular 4 F -> In R F -> 75<=length F ->
 length (Meeting R F)=49 -> False.
Proof.
 intros U I L M.
 destruct (rest_load49 _ _ U I M L) as (a&b&c&d&H&X&Y&Z&V&O&K&N).
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 assert (Da:large F R a) by (unfold large;auto).
 assert (Db:large F R b) by (unfold large;split;[exact U|];split;[auto|];split;[auto|lia]).
 destruct (named_large49 _ _ _ Da) as (g&h&G&Xa).
 destruct (named_large49 _ _ _ Db) as (u&v&W&Xb).
 set (i:=10<=?s F R a) in *. set (j:=10<=?s F R b) in *.
 assert (D:i=true -> j=true) by (unfold i,j;rewrite !Nat.leb_le;lia).
 assert (T:target49 i j Short49=pair_need49 (s F R a) (s F R b)).
 { rewrite Xa,Xb;destruct i,j;try reflexivity;discriminate (D eq_refl). }
 assert (S:matching49 (overlap49 h u)).
 { apply overlap_matching49.
   - intros x y J. apply (f_equal g) in J;rewrite !(proj1 (proj2 G)) in J;exact J.
   - intros x y J. apply (f_equal v) in J;rewrite !(proj1 W) in J;exact J. }
 destruct (ready_all49 i j D _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2).
 pose proof (assembled49 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G W P1 Q1 E C1) as J.
 pose proof (execute49 _ _ _ _ _ _ _ _ _ _ U A B AB J T C2) as R1.
 destruct J as ((J1&J2&J3&J4)&_&_&J5).
 exact (obstruction49 _ _ _ _ _ _ _ U I H X V O K N J5 J4 R1).
Qed.

Theorem cap_at75 F : Regular 4 F -> 75<=length F ->
 forall R,In R F -> length (Meeting R F)<=48.
Proof.
 intros U L R I. pose proof (no_large_root49 _ _ U I L).
 destruct U as (A&B&C);pose proof (meeting49 F R A B C I);lia.
Qed.
Theorem exclude76 F : Regular 4 F -> length F=76 -> False.
Proof.
 intros U L. destruct (forced_root76 _ U L) as (R&I&M).
 exact (no_large_root49 _ _ U I ltac:(lia) M).
Qed.
Theorem g4_75 : GAtMost 4 75.
Proof.
 intros F U D N. destruct (le_dec (length F) 75);auto.
 destruct (take_rows F 76 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude76 _ Y L).
Qed.
Theorem upper_bound_4_3_76 : UpperBound 4 3 76.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_75. Qed.
