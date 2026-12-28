(** Tetrahedral faces whose three vertices have degree at most five.
    No lower bound on the number of disjoint neighbours is needed. *)
Require Export Tetra.
Import ListNotations. Local Open Scope nat_scope.

Lemma other_face L Q f A : Regular 3 L -> tetra L Q f -> In A L ->
 ~In A (map f Q) -> exists i, In i Q /\ Disjoint A (f i).
Proof.
 intros U T I N. destruct (existsb (fun i=>disjointb A (f i)) Q) eqn:E.
 - apply existsb_exists in E as (i&J&K). exists i;split;auto;apply disjointb_correct,K.
 - exfalso. apply N,(meets_all_faces _ _ _ _ U T I).
   intros i J D. apply Bool.not_true_iff_false in E. apply E,existsb_exists.
   exists i;split;auto. apply disjointb_correct,Disjoint_sym,D.
Qed.

Lemma tetra_contact L Q f P g : Regular 3 L -> 8<length L ->
 tetra L Q f -> tetra L P g -> exists x, In x Q /\ In x P.
Proof.
 intros U M T V.
 assert (E:exists A,In A L /\ ~In A (map f Q++map g P)).
 { destruct (existsb (fun A=>if in_dec (list_eq_dec Nat.eq_dec) A
         (map f Q++map g P) then false else true) L) eqn:K.
   - apply existsb_exists in K as (A&I&K). exists A. split;auto.
     destruct (in_dec (list_eq_dec Nat.eq_dec) A (map f Q++map g P));congruence.
   - assert (J:incl L (map f Q++map g P)).
     { intros A I. destruct (in_dec (list_eq_dec Nat.eq_dec) A (map f Q++map g P));auto.
       exfalso. apply Bool.not_true_iff_false in K. apply K,existsb_exists.
       exists A;split;auto. destruct (in_dec (list_eq_dec Nat.eq_dec) A (map f Q++map g P));congruence. }
     pose proof (NoDup_incl_length (SetNoDup_NoDup (proj1 (proj2 U))) J).
     rewrite app_length,!map_length,(proj1 (proj2 T)),(proj1 (proj2 V)) in H. lia. }
 destruct E as (A&I&D). rewrite in_app_iff in D.
 destruct (other_face _ _ _ _ U T I ltac:(tauto)) as (i&X&H).
 destruct (other_face _ _ _ _ U V I ltac:(tauto)) as (j&Y&K).
 destruct (proj2 (proj2 T) i X) as [J R]. destruct (proj2 (proj2 V) j Y) as [B S].
 assert (W:~Disjoint (f i) (g j)).
 { apply (apart_inter 2 _ _ U I);apply in_DisjointFrom;auto. }
 rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in W.
 destruct W as (x&G&C). exists x. apply R in G. apply S in C. tauto.
Qed.

Lemma face_inside L Q f A : tetra L Q f -> In A (map f Q) -> incl A Q.
Proof.
 intros T I. apply in_map_iff in I as (i&<-&J). intros y Y.
 apply (proj2 (proj2 (proj2 T) i J)) in Y;tauto.
Qed.

Lemma face_avoids L Q f A : Regular 3 L -> bounded_face L A -> tetra L Q f ->
 ~In A (map f Q) -> Disjoint A Q.
Proof. intros U B T N x X Y. apply N,(joined_bounded _ _ _ _ _ U B T X Y). Qed.

Lemma no_common_face L Q f P g A : Regular 3 L -> tetra L Q f -> tetra L P g ->
 In A (map f Q) -> Disjoint A P -> forall C,In C (map f Q) -> ~In C (map g P).
Proof.
 intros U T V I D C J K. apply in_map_iff in I as (i&<-&X).
 apply in_map_iff in J as (j&<-&Y).
 assert (Z:incl (f j) [i]).
 { intros z W. destruct (Nat.eq_dec i z);[left;auto|].
   exfalso. apply (D z);[apply (proj2 (proj2 T) i X)|apply (face_inside _ _ _ _ V K),W].
   apply (proj2 (proj2 (proj2 T) j Y)) in W. intuition congruence. }
 destruct (member_size _ _ U _ (proj1 (proj2 (proj2 T) j Y))) as [E N].
 pose proof (NoDup_incl_length N Z). cbn in H;lia.
Qed.

Lemma bounded_choice L Q f P g A x C : Regular 3 L -> tetra L Q f -> tetra L P g ->
 In A (map f Q) -> Disjoint A P -> In x Q -> In x P -> bounded_face L C ->
 In C (map f Q) -> C=f x.
Proof.
 intros U T V I D X Y B J.
 pose proof (face_avoids _ _ _ _ U B V (no_common_face _ _ _ _ _ _ U T V I D _ J)) as E.
 apply in_map_iff in J as (i&<-&Z).
 destruct (Nat.eq_dec x i);[congruence|]. exfalso. apply (E x);auto.
 apply (proj2 (proj2 T) i Z);auto.
Qed.

Theorem four_bounded_faces L S : Regular 3 L -> 8<length L -> NoDup S ->
 (forall A,In A S -> bounded_face L A) -> length S<=4.
Proof.
 intros U M N G. destruct S as [|A S];[cbn;lia|].
 destruct (G A (in_eq _ _)) as (I&_&Q&f&T&J).
 destruct (existsb (fun B=>if in_dec (list_eq_dec Nat.eq_dec) B (map f Q)
                            then false else true) (A::S)) eqn:E.
 - apply existsb_exists in E as (B&O&E). destruct (in_dec (list_eq_dec Nat.eq_dec) B (map f Q)) as [|W];[discriminate|].
   destruct (G B O) as (K&_&P&g&V&H).
   pose proof (face_avoids _ _ _ _ U (G B O) T W) as D.
   assert (D1:Disjoint A P).
   { apply (face_avoids _ _ _ _ U (G A (in_eq _ _)) V).
     intro N1. exact (no_common_face _ _ _ _ _ _ U V T H D A N1 J). }
   destruct (tetra_contact _ _ _ _ _ U M T V) as (x&X&Y).
   assert (Z:incl (A::S) [f x;g x]).
   { intros C L1. destruct (in_dec (list_eq_dec Nat.eq_dec) C (map f Q)) as [R|R].
     - left. symmetry. exact (bounded_choice _ _ _ _ _ _ _ _ U T V J D1 X Y (G C L1) R).
     - right;left. symmetry. apply (bounded_choice _ _ _ _ _ _ _ _ U V T H D Y X (G C L1)).
       apply (meets_all_faces _ _ _ _ U V (proj1 (G C L1))).
       intros i Z. apply (apart_inter 2 _ _ U I);apply in_DisjointFrom.
       + destruct (proj2 (proj2 V) i Z) as [L2 C1]. split;auto.
         intros y A1 B1. apply (D1 y A1). apply C1 in B1;tauto.
       + split;[apply (G C L1)|]. intros y A1 B1.
         exact (face_avoids _ _ _ _ U (G C L1) T R y B1 (face_inside _ _ _ _ T J y A1)). }
   pose proof (NoDup_incl_length N Z). cbn [length] in *;lia.
 - assert (Z:incl (A::S) (map f Q)).
   { intros C L1. destruct (in_dec (list_eq_dec Nat.eq_dec) C (map f Q));auto.
     exfalso. apply Bool.not_true_iff_false in E. apply E,existsb_exists.
     exists C;split;auto. destruct (in_dec (list_eq_dec Nat.eq_dec) C (map f Q));congruence. }
   pose proof (NoDup_incl_length N Z). rewrite map_length,(proj1 (proj2 T)) in H. lia.
Qed.
Print Assumptions four_bounded_faces.
