(** Charge the whole exceptional link with one simultaneous binary
    marking. Verify invariance under each actual triple ordering. *)
Require Export ElevenOrder RepData.
Import ListNotations. Local Open Scope Z_scope.

Definition slot_at (high:bool) D b c d :=
 let Y:=[b;c;d] in
 let x:=rowmask (ink D Y [c;d]) in let y:=rowmask (ink D Y [b;d]) in let z:=rowmask (ink D Y [b;c]) in
 let i:=ct D Y [b] in let j:=ct D Y [c] in let k:=ct D Y [d] in
 fun f:nat->bool => (if high then cost16 else cost15) (f b) (f c) (f d) x y z i j k.
Definition slot high D A :=
 match A with [b;c;d]=>slot_at high D b c d | _=>fun _:nat->bool=>12400 end.
Definition slot_limit (high:bool) := if high then 528 else 2697.
Definition audit_slots high K :=
 let D:=fam K in
 let V:=map (slot high D) D in
 forallb (fun f=>tally (fun h=>h f) V<=?slot_limit high) (paints (points D)) &&
 forallb (fun A=>let w:=slot high D A in
   forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then
     let u:=slot_at high D b c d in forallb (fun f=>w f=?u f) (paints A)
   else true) A) A) A) D.
Lemma audited15 : forallb (audit_slots false) reps15=true.
Proof. exact (eq_refl true <: forallb (audit_slots false) reps15=true). Qed.
Lemma audited16 : forallb (audit_slots true) reps16=true.
Proof. exact (eq_refl true <: forallb (audit_slots true) reps16=true). Qed.
