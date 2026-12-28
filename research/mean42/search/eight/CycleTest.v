(** A supplemental test for the next frontier. A completed branch is
    discarded only if it spans 16 distinct masks and no two disjoint
    masks meet a third one. *)
Require Export SearchSound.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
Definition cycle : list N := [7;21;35;25;41]%N.
Definition adjacent a b := negb (N.eqb (N.land a b) 0).
(** On every completed branch mask 7 is present. Compare each
    intersection with equality of the two root-adjacency bits. *)
Definition transitive_bits (K:list N) :=
 forallb (fun b=>forallb (fun c=>
  Bool.eqb (adjacent b c) (Bool.eqb (adjacent 7 b) (adjacent 7 c))) K) K.
Definition complete_cycle : finish := fun K _=>
 (16<=?length (nodup N.eq_dec K)) && transitive_bits K.
Definition cycle_test r i j :=
 run_slot (3,[1;2]) r
 (run_slot (3,[1]) i
 (run_slot (3,[2]) j
 (run_slot (3,[]) (11-(r+i+j)) complete_cycle))) cycle 6.
Definition survey (f:nat->nat->nat->bool) :=
 forallb (fun r=>forallb (fun i=>forallb (fun j=>
   if 3<=?r+i+j then f r i j else true)
   (seq 0 4)) (seq 0 4)) (seq 0 2).
Lemma cycles_closed : survey cycle_test=true.
Proof. exact (eq_refl true <: survey cycle_test=true). Qed.

Definition limited P r := run_slot P r stop cycle 6.
Lemma cycle_limits :
 limited (3,[1;2]) 2 && limited (3,[1]) 4 && limited (3,[2]) 4=true.
Proof. exact (eq_refl true <: limited (3,[1;2]) 2 &&
 limited (3,[1]) 4 && limited (3,[2]) 4=true). Qed.
