(** Two distinct full tickets cannot both be used if they form a
    sunflower with a row from either attached singleton group. *)
Require Export MatchedTickets.
Import ListNotations. Local Open Scope nat_scope.

Definition triple_cut46 g h t r :=
 negb (N.eqb t r) && some73 (fun z=>
  N.eqb (N.land t r) (N.land t z) && N.eqb (N.land t r) (N.land r z)) (g++h).
Definition block46 g h t r :=
 if (number73 t=?4)&&(number73 r=?4)
 then N.eqb (N.land t r) 0 || triple_cut46 g h t r
 else false.
Fixpoint clash_price46 g h C :=
 match C with
 | t::r::D =>
   let x:=pay_pair73 g h t in let y:=pay_pair73 g h r in
   (if block46 g h t r then max x y else x+y)+clash_price46 g h D
 | _ => amount72 g h C end.

Definition price_test46 g h k C :=
 match k with
 | All73 => clash_price46 g h C <? 41
 | Short73 => amount72 g h C <? 15
 | Tiny73 => amount72 g h C <? 1
 | Rare73 => 34+amount72 g h C <? 41
 end.
Definition checked79 i (z:plan73_type) :=
 let '(t,k,C):=z in
 let g:=lhs73 i in let h:=rhs73 70 t in let L:=points_pair73 i t in
 masks_ok73 L C && price_test46 g h k C && witness_test73 g h k C L.
