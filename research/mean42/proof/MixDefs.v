(** The same three-way marking is used at every occurrence of a
    neighbour in an intersecting block. A price can see the split
    bits and the disjunction of the three low-exception bits. *)
Require Export Seven MixRates.
Import ListNotations.
Local Open Scope Z_scope.

Definition paint3 := nat -> bool*bool.
Fixpoint palettes (L:list nat) : list paint3 :=
 match L with
 | []=>[fun _=>(true,false)]
 | x::xs=>flat_map (fun f=>map (fun t y=>if Nat.eqb x y then t else f y)
             [(true,false);(false,false);(false,true)]) (palettes xs)
 end.
Definition quote_at D b c d :=
 let Y:=[b;c;d] in
 let u:=ink D Y [c;d] in let v:=ink D Y [b;d] in let w:=ink D Y [b;c] in
 let i:=ct D Y [b] in let j:=ct D Y [c] in let k:=ct D Y [d] in
 fun t:paint3 =>
 let f:=fun y=>fst (t y) in
 let low:=snd (t b)||snd (t c)||snd (t d) in
 let hi:=ordinaryRate low (f b) (f c) (f d) (rowmask u) (rowmask v) (rowmask w) i j k in
 let lo:=novelRate low (f b) (f c) (f d) (rowmask u) (rowmask v) (rowmask w) i j k in
 if possible (selected_cells D Y f b ++ selected_cells D Y f c ++ selected_cells D Y f d)
    Y u v w then Z.min hi lo else hi.
Definition read_quote D A :=
 match A with [b;c;d]=>quote_at D b c d | _=>fun _:paint3=> -12400 end.
Definition target_block n := 1240*(Z.of_nat n-7)+
 (if (n<=?6)%nat then 420 else if (10<=?n)%nat then -420 else 0).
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
Definition offer low w a b c x y z i j k :=
 if fresh_label w x y z then novelRate low a b c x y z i j k
 else ordinaryRate low a b c x y z i j k.
Definition debit k : Z :=
 if 8<=?k then 110%Z else if 7<=?k then 200%Z else if 6<=?k then 303%Z else 422%Z.
Definition twins x y z i j := ne0 x && ne0 y && negb (ne0 z) && (i=?3) && (j=?3).
Definition ceiling n a b c w x y z i j r :=
 let top:=if twins x y z i j then 7 else 8 in
 if consistent a b c w x y z i j r then Nat.min n top
 else Nat.min (Nat.pred n) (if a && b then 6 else 7).

(** Low rows have one designated low exception in the last slot.
    In a plain row all exceptional points are saturated. *)
Definition estimate (low last:bool) n a b c w x y z i j r :=
 let t:=ceiling n a b c w x y z i j r in
 if low then debit (if last then Nat.min t 7 else t)
 else if 8<=?t then 110%Z else 12400%Z.
Definition bonus z p (a b c d low:bool) :=
 if (d && low) || (a && b && c && negb d && ne0 (zd z) && (4 <? Profiles.k p+u p+v p))
 then 12400%Z else 0%Z.
Definition bill4 low z p (a b c d:bool) :=
 ((if a then offer low (za z) b c d (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p) else -estimate low false (ka z p) b c d (za z) (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p))+
  ((if b then offer low (zb z) a c d (za z) (zc z) (zd z) (i p) (l p) (u p) else -estimate low false (kb z p) a c d (zb z) (za z) (zc z) (zd z) (i p) (l p) (u p))+
  ((if c then offer low (zc z) a b d (za z) (zb z) (zd z) (j p) (l p) (v p) else -estimate low false (kc z p) a b d (zc z) (za z) (zb z) (zd z) (j p) (l p) (v p))+
   (if d then offer low (zd z) a b c (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p) else -estimate low true (kd z p) a b c (zd z) (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p)))))%Z.
Definition exterior_cut z p a b c d :=
 if edges_ok z p a b c d && slots_ok z p a b c d then
  (bill4 false z p a b c d<=?bonus z p a b c d false)%Z &&
  (bill4 true z p a b c d<=?bonus z p a b c d true)%Z else true.
Definition exterior_masks z p :=
 exterior_cut z p true true true true &&
 exterior_cut z p true true true false &&
 exterior_cut z p true true false false &&
 exterior_cut z p true false false false.
Definition table_ok zs ps := forallb (fun z=>forallb (exterior_masks z) ps) zs.
