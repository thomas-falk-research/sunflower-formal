(** Actual families, a boundary row and a finite dual certificate. *)
Require Export OverlapBound.
Require Import Concrete Controls.
Import ListNotations. Local Open Scope Z_scope.

(** Join two 8-triple blocks at a point of multiplicity one in each.
    Then add the common center 0 to every triple. *)
Definition crossed_masks :=
 [15;23;27;45;53;57;99;163;1793;2817;3329;5633;6657;7169;12545;4481]%N.
Definition crossed := fam crossed_masks.
Lemma crossed_valid : Regular 4 crossed.
Proof. exact (population_regular _ (eq_refl true <: population crossed_masks=true)). Qed.
Example same_degree_different_split :
 Energy.deg crossed 0=16 /\ Energy.deg f16 0=16 /\
 mx crossed 0=8%nat /\ mx f16 0=8%nat /\
 splitb crossed 0=false /\ splitb f16 0=true /\ value crossed 0=3254 /\
 splitb f15 0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example split_is_extra :
 ~ (forall F x,Regular 4 F -> Energy.deg F x=16 -> splitb F x=true).
Proof.
 intro H. specialize (H crossed 0%nat crossed_valid (proj1 same_degree_different_split)).
 vm_compute in H;discriminate.
Qed.
Example positive_invoice :
 invoice f15 0>=240 /\ invoice f16 0>=480.
Proof.
 split;apply Z.le_ge.
 - replace 240 with (240*(Energy.deg f15 0-14)) by (vm_compute;reflexivity).
   apply invoice_active;[exact safe15|vm_compute;tauto|vm_compute;reflexivity].
 - replace 480 with (240*(Energy.deg f16 0-14)) by (vm_compute;reflexivity).
   apply invoice_active;[exact safe16|vm_compute;tauto|vm_compute;reflexivity].
Qed.
Definition boundary_lab := lab 0 0 0 1.
Definition boundary_counts := cnt 1 1 2 1 2 2.
Example sharp_row :
 triangle_ok boundary_lab boundary_counts=true /\ floor_ok boundary_lab boundary_counts=true /\
 kd boundary_lab boundary_counts=7%nat /\
 three_price boundary_lab boundary_counts=174 /\
 (three_price boundary_lab boundary_counts<=?173)=false /\
 (three_price boundary_lab boundary_counts+raise3 boundary_lab boundary_counts<=?149)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(** Dual support, signature numbers in the lexicographic Python order.
    This arithmetic implication concerns only the uniform-penalty relaxation. *)
Theorem dual_obstruction (w:nat->Z) b :
 4*w 28%nat<=0 -> 2*w 55%nat+2*w 72%nat<=0 -> 2*w 73%nat+2*w 78%nat<=0 ->
 2*w 80%nat+w 85%nat<=b -> 3*w 83%nat<=b ->
 6*w 55%nat>= -240 -> 6*w 73%nat+w 28%nat>=0 ->
 3*w 78%nat+2*w 72%nat+w 83%nat+2*w 80%nat>=240 -> 10*w 85%nat>=720 ->
 174<=b.
Proof. lia. Qed.
Example two_budget : 389*(16+16)-3360*2=5728 /\
 240*(4*69-14*18)=5760 /\ 5728<5760.
Proof. vm_compute;repeat split;reflexivity. Qed.
Print Assumptions crossed_valid.
Print Assumptions same_degree_different_split.
Print Assumptions split_is_extra.
Print Assumptions positive_invoice.
Print Assumptions sharp_row.
Print Assumptions dual_obstruction.
Print Assumptions two_budget.
