(** Distinguish the split neighbours of a degree-15 incidence.
    At degree 16 use the unmarked incidence pattern. *)
Require Export ElevenRates SlotPrices.
Import ListNotations. Local Open Scope Z_scope.
Definition quote_at D b c d :=
 let Y:=[b;c;d] in
 let u:=ink D Y [c;d] in let v:=ink D Y [b;d] in let w:=ink D Y [b;c] in
 let i:=ct D Y [b] in let j:=ct D Y [c] in let k:=ct D Y [d] in
 fun t:paint3 =>
 let f:=fun y=>fst (t y) in
 let hi:=ElevenRates.plainRate (snd (t b)) (snd (t c)) (snd (t d)) (f b) (f c) (f d) (rowmask u) (rowmask v) (rowmask w) i j k in
 let lo:=ElevenRates.novelRate (snd (t b)) (snd (t c)) (snd (t d)) (f b) (f c) (f d) (rowmask u) (rowmask v) (rowmask w) i j k in
 if possible (selected_cells D Y f b ++ selected_cells D Y f c ++ selected_cells D Y f d)
    Y u v w then Z.min hi lo else hi.
Definition read_quote D A :=
 match A with [b;c;d]=>quote_at D b c d | _=>fun _:paint3=> -12400 end.
Definition target_block n := 2400*(Z.of_nat n-7)-378.
Definition audit_quotes K :=
 let D:=fam K in
 let V:=map (read_quote D) D in
 forallb (fun f=>target_block (length K)<=?tally (fun h=>h f) V) (palettes (points D)) &&
 forallb (fun A=>let w:=read_quote D A in
   forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then
     let u:=quote_at D b c d in forallb (fun f=>w f=?u f) (palettes A)
   else true) A) A) A) D.

Local Open Scope nat_scope.
Definition offer e f g w a b c x y z i j k :=
 if fresh_label w x y z then ElevenRates.novelRate e f g a b c x y z i j k
 else ElevenRates.plainRate e f g a b c x y z i j k.
Definition estimate (low:bool) n a b c w x y z i j r :=
 let t:=ceiling n a b c w x y z i j r in
 if low then
   if 7<=?t then Z.min 360 (cost15 a b c x y z i j r)
   else if 6<=?t then 360%Z else 480%Z
 else if 8<=?t then cost16 a b c x y z i j r else 12400%Z.
Definition bill4 z p (a b c d e f g h:bool) :=
 ((if a then offer f g h (za z) b c d (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p) else -estimate e (ka z p) b c d (za z) (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p))+
  ((if b then offer e g h (zb z) a c d (za z) (zc z) (zd z) (i p) (l p) (u p) else -estimate f (kb z p) a c d (zb z) (za z) (zc z) (zd z) (i p) (l p) (u p))+
  ((if c then offer e f h (zc z) a b d (za z) (zb z) (zd z) (j p) (l p) (v p) else -estimate g (kc z p) a b d (zc z) (za z) (zb z) (zd z) (j p) (l p) (v p))+
   (if d then offer e f g (zd z) a b c (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p) else -estimate h (kd z p) a b c (zd z) (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p)))))%Z.

(** m split points, n-m exceptional of degree 16 and 4-n other exceptions. *)
Definition exterior_cut z p m n :=
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 if edges_ok z p a b c d && slots_ok z p a b c d then
  (bill4 z p a b c d (negb (0<?n)%nat) (negb (1<?n)%nat) (negb (2<?n)%nat) (negb (3<?n)%nat)<=?bonus z p a b c d)%Z
 else true.
Definition exterior_masks z p :=
 exterior_cut z p 1 1 && exterior_cut z p 1 2 && exterior_cut z p 1 3 && exterior_cut z p 1 4 &&
 exterior_cut z p 2 2 && exterior_cut z p 2 3 && exterior_cut z p 2 4 &&
 exterior_cut z p 3 3 && exterior_cut z p 3 4 && exterior_cut z p 4 4.
Definition table_ok zs ps := forallb (fun z=>forallb (exterior_masks z) ps) zs.
