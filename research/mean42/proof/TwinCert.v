(** Two singleton cells of size three with both opposite replacements
    and no replacement at the remaining position. *)
Require Export Extend.
From Coq Require Import NArith. Local Open Scope nat_scope.
Import ListNotations.
Definition twins (u:nat) :=
 run_slot (3,[0;2]) 1
 (run_slot (3,[0]) 3
 (run_slot (3,[1]) 3
 (run_slot (3,[2]) u
 (run_slot (3,[]) (7-u) stop)))) [7;14]%N 4.
Lemma no_twins_16 : forallb twins (seq 0 4)=true.
Proof. exact (eq_refl true <: forallb twins (seq 0 4)=true). Qed.
