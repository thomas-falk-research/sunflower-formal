(** Finite certificate checks only. No identification of an arbitrary
    family with a pair of these labelled systems is assumed here. *)
From Coq Require Import List Arith Bool NArith Lia.
Import ListNotations. Local Open Scope nat_scope.

Definition line73 := list nat.
Definition shape_pair73 := list line73.
Definition six73 := [0;1;2;3;4;5].
Definition seven73 := [0;1;2;3;4;5;6].
Definition width73 (i:nat) := if (i=?59)||(i=?67) then 7 else 6.
Definition base73 i := seq 0 (width73 i).
Require Import Sunflower.CensusGen TripleCensus.
Definition pick73 i := nth i catalogue [].
Definition design_pair73 i := fam (pick73 i).
Definition side73 (p:line73) x := nth x p 7.
Definition fresh73 (t:line73) x :=
 if side73 t x=?7 then 7+x else side73 t x.
Definition bit_pair73 x := N.shiftl 1 (N.of_nat x).
Definition mask73 (w:line73) := fold_right N.lor 0%N (map bit_pair73 w).
Definition within73 u w := N.eqb (N.land u w) u.
Definition number73 w := length (filter (fun i=>N.testbit w (N.of_nat i)) (seq 0 13)).
Definition images73 (p:nat->nat) g := map (fun t=>mask73 (map p t)) g.
Definition perm_ok73 b (p:line73) :=
 (length p=?width73 b) && forallb (fun x=>existsb (Nat.eqb x) p) (base73 b) &&
 let d:=design_pair73 b in
 forallb (fun x=>existsb (N.eqb x) (map mask73 d)) (images73 (side73 p) d).
Definition rate_pair73 t := match number73 t with
 | 1=>20|2=>6|3=>2|4=>1|_=>100 end.
Definition pay_pair73 (g h:list N) t :=
 rate_pair73 t - length (filter (within73 t) g) - length (filter (within73 t) h).
Fixpoint small_sets73 n (L:line73) : list N :=
 match L,n with
 | [],_ | _,0 => [0%N]
 | x::T,S m => small_sets73 n T ++ map (N.lor (bit_pair73 x)) (small_sets73 m T)
 end.
Fixpoint some73 {A} (p:A->bool) (L:list A) :=
 match L with [] => false | x::T=> if p x then true else some73 p T end.
Definition clashes73 g h w :=
 some73 (fun a=>let u:=N.land w a in
  some73 (fun b=>if N.eqb u (N.land w b) then N.eqb u (N.land a b) else false) h) g.
Inductive task73 := All73 | Short73 | Rare73 | Tiny73.
Definition applies73 k w := match k with
 | All73=>true | Short73=> number73 w<=?3 | Rare73=>negb (N.eqb w 0) | Tiny73=>number73 w<=?2 end.
Definition enough73 (k:task73) C w :=
 true && some73 (fun t=>within73 t w) C.
Definition plan73_type := (line73*task73*list N)%type.
Definition points_pair73 i t := base73 i++filter (fun x=>7<=?x) (map (fresh73 t) six73).
Definition lhs73 i := map mask73 (design_pair73 i).
Definition rhs73 j t := images73 (fresh73 t) (design_pair73 j).
Definition slim73 i j := length (pick73 i)+length (pick73 j)=?17.
Definition target73 i j k :=
 match k with
 | All73=>if slim73 i j then 42 else 41
 | Short73=>if slim73 i j then 15 else 14
 | Rare73=>4
 | Tiny73=>if slim73 i j then 1 else 0 end.
Definition check_plan73 i j (z:plan73_type) :=
 let '(t,k,C):=z in
 let g:=map mask73 (design_pair73 i) in
 let h:=images73 (fresh73 t) (design_pair73 j) in
 let L:=points_pair73 i t in
 let limit:=target73 i j k in
 forallb (fun r=> negb (N.eqb r 0) && within73 r (mask73 L) && (number73 r<=?4)) C &&
 (fold_right Nat.add 0 (map (pay_pair73 g h) C) <? limit) &&
 forallb (fun w=>if applies73 k w then
   if enough73 k C w then true else clashes73 g h w
  else true) (small_sets73 4 L).

(** Partial identifications of the six positions of the second
    system with positions of the first. A 7 means a new point. *)
Fixpoint partial73 n (available:list nat) : list line73 :=
 match n with
 | O=>[[]]
 | S m=>flat_map (fun x=>map (cons x) (partial73 m (remove Nat.eq_dec x available))) (7::available)
 end.
Definition action73 p q t := map (fun x=>side73 p (side73 t x)) q.
Definition spread73 P Q (z:plan73_type) :=
 flat_map (fun p=>map (fun q=>action73 p q (fst (fst z))) Q) P.
Definition branch73 (x:nat) (V:list line73) :=
 map (@tl nat) (filter (fun t=>hd 8 t=?x) V).
Fixpoint covered73 n (W V:list line73) :=
 match W,n with
 | [],_ => true
 | _,0 => match V with [] => false | _=>true end
 | _,S m=>forallb (fun x=>covered73 m (branch73 x W) (branch73 x V)) (7::seven73)
 end.
Definition orbit_check73 i j P Q Z :=
 forallb (perm_ok73 i) P && forallb (perm_ok73 j) Q &&
 covered73 6 (partial73 6 (base73 i)) (flat_map (spread73 P Q) Z).
