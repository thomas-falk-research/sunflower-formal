(** With a second split neighbour we can force the common point
    in two singleton cells. This excludes even degree 15. *)
Require Export Extend.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.

Definition second_test (r s i j u v:nat) :=
 run_slot (3,[0;2]) r
 (run_slot (3,[0;1]) s
 (run_slot (4,[0;3]) i
 (run_slot (4,[1;3]) j
 (run_slot (3,[2]) u
 (run_slot (3,[]) v stop))))) [7;22]%N 5.

Definition second_sweep r s :=
 forallb (fun i=>forallb (fun j=>forallb (fun u=>
 let k:=2+r+s+i+j+u in
 if 8<=?k then second_test r s i j u (15-k) else true)
 (seq 0 4)) (seq 0 4)) [2;3].

Lemma no_failed_15 :
  second_sweep 0 0 && second_sweep 1 0 && second_sweep 0 1 && second_sweep 1 1 = true.
Proof. exact (eq_refl true <: second_sweep 0 0 && second_sweep 1 0 &&
  second_sweep 0 1 && second_sweep 1 1 = true). Qed.
