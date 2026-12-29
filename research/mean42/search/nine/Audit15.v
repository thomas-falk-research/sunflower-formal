(** Sum the exceptional incidence charges on each possible fifteen-star.
    Also check row order independence on every recorded triple. *)
Require Export Fees15 Leaves15.
Import ListNotations. Local Open Scope Z_scope.
Definition read15 D b c d :=
 let Y:=[b;c;d] in
 fee15 (rowmask (ink D Y [c;d])) (rowmask (ink D Y [b;d])) (rowmask (ink D Y [b;c]))
       (ct D Y [b]) (ct D Y [c]) (ct D Y [d]).
Definition root15 D A :=
 match A with [b;c;d]=>read15 D b c d | _=>12400 end.
Definition audit15 (K:list N) :=
 let D:=fam K in
 (length K=?15)%nat && (length (nodup N.eq_dec K)=?15)%nat &&
 (tally (root15 D) D<=?848) &&
 forallb (fun A=>let w:=root15 D A in
   forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then w=?read15 D b c d else true) A) A) A) D.
Lemma approved15 : forallb audit15 leaves15=true.
Proof. exact (eq_refl true <: forallb audit15 leaves15=true). Qed.
