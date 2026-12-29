(** Each of the five classes is attained in a regular star. The same
    extension checker accepts all five positive root tasks. *)
Require Export FivePatterns.
Require Import Concrete Controls.
Import ListNotations. Local Open Scope nat_scope.

Definition masks33 := [15;29;101;105;165;169;197;201;785;1793;6401;6657;10497;10753;12545;12801]%N.
Lemma realizes33 : Regular 4 (fam masks33) /\
 In [0;1;2;3] (fam masks33) /\
 Energy.deg (fam masks33) 0=16%Z /\ splitb (fam masks33) 0=false /\
 read3 (fam masks33) [0;1;2;3] 0 1 2 3=ask 1 0 0 0 3 3 /\
 inspect_root (ask 1 0 0 0 3 3)=false.
Proof.
 split;[exact (population_regular _ (eq_refl true <: population masks33=true))|].
 split;[left;reflexivity|]. vm_compute;repeat split;reflexivity.
Qed.

Definition masks35 := [15;29;99;113;389;393;645;649;773;777;3105;3137;5153;5185;6177;6209]%N.
Lemma realizes35 : Regular 4 (fam masks35) /\
 In [0;1;2;3] (fam masks35) /\
 Energy.deg (fam masks35) 0=16%Z /\ splitb (fam masks35) 0=false /\
 read3 (fam masks35) [0;1;2;3] 0 1 2 3=ask 1 0 0 1 3 3 /\
 inspect_root (ask 1 0 0 1 3 3)=false.
Proof.
 split;[exact (population_regular _ (eq_refl true <: population masks35=true))|].
 split;[left;reflexivity|]. vm_compute;repeat split;reflexivity.
Qed.

Definition masks65 := [15;23;27;29;99;101;163;165;195;197;777;785;1289;1297;1545;1553]%N.
Lemma realizes65 : Regular 4 (fam masks65) /\
 In [0;1;2;3] (fam masks65) /\
 Energy.deg (fam masks65) 0=16%Z /\ splitb (fam masks65) 0=false /\
 read3 (fam masks65) [0;1;2;3] 0 1 2 3=ask 1 1 1 3 3 3 /\
 inspect_root (ask 1 1 1 3 3 3)=false.
Proof.
 split;[exact (population_regular _ (eq_refl true <: population masks65=true))|].
 split;[left;reflexivity|]. vm_compute;repeat split;reflexivity.
Qed.

Definition masks70 := [15;27;29;39;51;53;105;169;833;897;3329;3585;5377;5633;6401;6657]%N.
Lemma realizes70 : Regular 4 (fam masks70) /\
 In [0;1;2;3] (fam masks70) /\
 Energy.deg (fam masks70) 0=16%Z /\ splitb (fam masks70) 0=false /\
 read3 (fam masks70) [0;1;2;3] 0 1 2 3=ask 1 1 2 1 1 2 /\
 inspect_root (ask 1 1 2 1 1 2)=false.
Proof.
 split;[exact (population_regular _ (eq_refl true <: population masks70=true))|].
 split;[left;reflexivity|]. vm_compute;repeat split;reflexivity.
Qed.

Definition masks71 := [15;27;29;39;51;53;105;169;201;225;833;897;1345;1409;1601;1665]%N.
Lemma realizes71 : Regular 4 (fam masks71) /\
 In [0;1;2;3] (fam masks71) /\
 Energy.deg (fam masks71) 0=16%Z /\ splitb (fam masks71) 0=false /\
 read3 (fam masks71) [0;1;2;3] 0 1 2 3=ask 1 1 2 1 1 3 /\
 inspect_root (ask 1 1 2 1 1 3)=false.
Proof.
 split;[exact (population_regular _ (eq_refl true <: population masks71=true))|].
 split;[left;reflexivity|]. vm_compute;repeat split;reflexivity.
Qed.
Print Assumptions realizes33.
