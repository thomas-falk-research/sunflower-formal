(** Paired positive and negative evaluations of the actual predicates.
    Each bad case must compute to false, and a proof of true must fail. *)
Require Import Eleven ElevenBound Remaining.
Import ListNotations. Local Open Scope nat_scope.
Definition first16 := hd [] leaves16.
Definition broken16 := (0,repeat 0 13)::tl maps16.
Definition charged16 :=
 let D:=fam (hd [] reps16) in
 tally (fun A=>slot true D A (fun _=>false)) D.
Definition gap_test (n:Z) := forallb (fun p=>(marked_score (fst p) <? n)%Z) remaining10.

Example tasks_positive : coverage16 all16=true.
Proof. vm_compute. reflexivity. Qed.
Example tasks_negative : coverage16 (tl all16)=false.
Proof. vm_compute. reflexivity. Qed.
Fail Definition missing_task : coverage16 (tl all16)=true := ltac:(vm_compute;reflexivity).

Example leaf_positive : ending16 leaves16 first16 0=true.
Proof. vm_compute. reflexivity. Qed.
Example leaf_negative : ending16 (tl leaves16) first16 0=false.
Proof. vm_compute. reflexivity. Qed.
Fail Definition missing_leaf : ending16 (tl leaves16) first16 0=true := ltac:(vm_compute;reflexivity).

Example maps_positive : verify_maps 16 reps16 leaves16 maps16=true.
Proof. vm_compute. reflexivity. Qed.
Example maps_negative : verify_maps 16 reps16 leaves16 broken16=false.
Proof. vm_compute. reflexivity. Qed.
Fail Definition bad_map : verify_maps 16 reps16 leaves16 broken16=true := ltac:(vm_compute;reflexivity).

Example fee_positive : charged16=528%Z.
Proof. vm_compute. reflexivity. Qed.
Example fee_negative : (charged16 <=? 527)%Z=false.
Proof. vm_compute. reflexivity. Qed.
Fail Definition low_cap : (charged16 <=? 527)%Z=true := ltac:(vm_compute;reflexivity).

Example score_positive : gap_test 43992=true.
Proof. vm_compute. reflexivity. Qed.
Example score_negative : gap_test 43989=false.
Proof. vm_compute. reflexivity. Qed.
Fail Definition wrong_cut : gap_test 43989=true := ltac:(vm_compute;reflexivity).
