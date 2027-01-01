(** Finite certificate checks only. No identification of an arbitrary
    family with a pair of these labelled systems is assumed here. *)
From Coq Require Import List Arith Bool NArith Lia.
Import ListNotations. Local Open Scope nat_scope.

Definition line49 := list nat.
Definition shape_pair49 := list line49.
Definition six49 := [0;1;2;3;4;5].
Definition nine49 : shape_pair49 :=
 [[0;1;2];[0;1;3];[0;2;4];[1;2;5];[1;3;4];[2;3;4];[0;3;5];[2;3;5];[0;4;5]].
Definition design_pair49 b := if b:bool then nine49++[[1;4;5]] else nine49.
Definition side49 (p:line49) x := nth x p 6.
Definition fresh49 (t:line49) x :=
 if side49 t x=?6 then 6+x else side49 t x.
Definition bit_pair49 x := N.shiftl 1 (N.of_nat x).
Definition mask49 (w:line49) := fold_right N.lor 0%N (map bit_pair49 w).
Definition within49 u w := N.eqb (N.land u w) u.
Definition number49 w := length (filter (fun i=>N.testbit w (N.of_nat i)) (seq 0 12)).
Definition images49 (p:nat->nat) g := map (fun t=>mask49 (map p t)) g.
Definition perm_ok49 b (p:line49) :=
 (length p=?6) && forallb (fun x=>existsb (Nat.eqb x) p) six49 &&
 let d:=design_pair49 b in
 forallb (fun x=>existsb (N.eqb x) (map mask49 d)) (images49 (side49 p) d).
Definition rate_pair49 t := match number49 t with
 | 1=>20|2=>6|3=>2|4=>1|_=>100 end.
Definition pay_pair49 (g h:list N) t :=
 rate_pair49 t - length (filter (within49 t) g) - length (filter (within49 t) h).
Fixpoint small_sets49 n (L:line49) : list N :=
 match L,n with
 | [],_ | _,0 => [0%N]
 | x::T,S m => small_sets49 n T ++ map (N.lor (bit_pair49 x)) (small_sets49 m T)
 end.
Fixpoint some49 {A} (p:A->bool) (L:list A) :=
 match L with [] => false | x::T=> if p x then true else some49 p T end.
Definition clashes49 g h w :=
 some49 (fun a=>let u:=N.land w a in
  some49 (fun b=>if N.eqb u (N.land w b) then N.eqb u (N.land a b) else false) h) g.
Inductive task49 := All49 | Short49 | Rare49.
Definition applies49 k w := match k with
 | All49=>true | Short49=> number49 w<=?3 | Rare49=>negb (N.eqb w 0) end.
Definition enough49 k C w :=
 (match k with Rare49 => number49 w =? 3 | _ => true end) && some49 (fun t=>within49 t w) C.
Definition plan49_type := (line49*task49*list N)%type.
Definition check_plan49 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 let g:=map mask49 (design_pair49 i) in
 let h:=images49 (fresh49 t) (design_pair49 j) in
 let L:=six49++filter (fun x=>6<=?x) (map (fresh49 t) six49) in
 let limit:=match k with
 | All49=>40|Short49=>if i then 14 else if j then 15 else 18|Rare49=>3 end in
 forallb (fun r=> negb (N.eqb r 0) && within49 r (mask49 L) && (number49 r<=?4)) C &&
 (fold_right Nat.add 0 (map (pay_pair49 g h) C) <? limit) &&
 forallb (fun w=>if applies49 k w then
   if enough49 k C w then true else clashes49 g h w
  else true) (small_sets49 4 L).

(** Partial identifications of the six positions of the second
    system with positions of the first. A 6 means a new point. *)
Fixpoint partial49 n (available:list nat) : list line49 :=
 match n with
 | O=>[[]]
 | S m=>flat_map (fun x=>map (cons x) (partial49 m (remove Nat.eq_dec x available))) (6::available)
 end.
Definition action49 p q t := map (fun x=>side49 p (side49 t x)) q.
Definition spread49 P Q (z:plan49_type) :=
 flat_map (fun p=>map (fun q=>action49 p q (fst (fst z))) Q) P.
Definition branch49 (x:nat) (V:list line49) :=
 map (@tl nat) (filter (fun t=>hd 7 t=?x) V).
Fixpoint covered49 n (W V:list line49) :=
 match W,n with
 | [],_ => true
 | _,0 => match V with [] => false | _=>true end
 | _,S m=>forallb (fun x=>covered49 m (branch49 x W) (branch49 x V)) (6::six49)
 end.
Definition orbit_check49 i j P Q Z :=
 forallb (perm_ok49 i) P && forallb (perm_ok49 j) Q &&
 covered49 6 (partial49 6 six49) (flat_map (spread49 P Q) Z).
