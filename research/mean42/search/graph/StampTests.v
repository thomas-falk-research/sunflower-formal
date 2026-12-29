(** Paired controls on concrete entries of the same certificate. *)
Require Import StampBound MarkedGraph.
Import ListNotations. Local Open Scope Z_scope.
Definition block8 := fam [7;11;21;26;28;38;41;49]%N.
Definition color8 (x:nat) := if (Nat.eqb x 0 || Nat.eqb x 5)%bool then (false,true) else (true,false).
Definition bill8 := tally (fun A=>read_quote block8 A color8) block8.
Example block_positive : bill8=target_block 8.
Proof. vm_compute;reflexivity. Qed.
Example block_negative : (target_block 8<=?bill8-1)=false.
Proof. vm_compute;reflexivity. Qed.
Fail Definition lower_price : (target_block 8<=?bill8-1)=true := ltac:(vm_compute;reflexivity).

Definition test_fee high K names :=
 let D:=fam K in tally (fun A=>slot high D A (fun j=>memb j names)) D.
Definition paid15 := test_fee false (nth 5 reps15 []) [0;1;3;9]%nat.
Definition paid16 := test_fee true (hd [] reps16) [6;12]%nat.
Example fees_positive : (paid15,paid16)=(1266,168).
Proof. vm_compute;reflexivity. Qed.
Example fees_negative : (paid15+1<=?1266,paid16+1<=?168)=(false,false).
Proof. vm_compute;reflexivity. Qed.
Fail Definition raise15 : (paid15+1<=?1266)=true := ltac:(vm_compute;reflexivity).
Fail Definition raise16 : (paid16+1<=?168)=true := ltac:(vm_compute;reflexivity).

(** All four row points split. Only the fourth has a replacement.
    Give the same mask two different marks at the first two corners. *)
Definition blank (_:N) := false.
Definition marked (z:N) := N.eqb z 1.
Definition test_row W := bill4 W (lab 0 0 0 1) (cnt 0 0 2 2 1 1)
 true true true true false false false false.
Definition first_price W :=
 offer W false false false 0 true true true 0 0 1 0 0 2.
Example shared_positive : (test_row blank,test_row marked)=(-2335,-1370).
Proof. vm_compute;reflexivity. Qed.
Definition inconsistent := test_row marked-first_price marked+first_price blank.
Example shared_negative : inconsistent=3.
Proof. vm_compute;reflexivity. Qed.
Fail Definition forget_names : (inconsistent<=?0)=true := ltac:(vm_compute;reflexivity).
