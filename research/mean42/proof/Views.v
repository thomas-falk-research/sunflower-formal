(** Finite lemmas for the actual canonical triple census. *)
From Coq Require Import Arith List Lia NArith Bool.
From Sunflower Require Import Sunflower CensusGen CensusSearch Link23.
Require Import TripleCensus Cut.
Import ListNotations.
Definition ne0 (x:N) := negb (N.eqb x 0).
Definition meet x y := ne0 (N.land x y).
Definition contained x y := N.eqb (N.land x y) x.
Definition weightN x := length (bits x).
Definition atoms V := map (fun i => N.shiftl 1 (N.of_nat i)) (bits V).
Definition tails V :=
 let l:=atoms V in l ++ flat_map (fun x => map (N.lor x) (filter (N.ltb x) l)) l.
Definition allowed K :=
 filter (fun t => negb (existsb (fun a => existsb (bad a t) K) K))
   (tails (fold_right N.lor 0%N K)).
Definition amount K t :=
  ((if Nat.eqb (weightN t) 1 then 6 else 2) - length (filter (contained t) K)) *
  length (filter (meet t) K).
Definition local K :=
  if length K <? 7 then true else
  let l:=allowed K in
  if Nat.eqb (length K) 7 then fold_right Nat.add 0 (map (amount K) l) <=? 20
  else if Nat.eqb (length K) 8 then
    existsb (fun x => negb (existsb (meet x) l)) K
  else Nat.eqb (length l) 0.
Definition ind (p:bool) := if p then 1 else 0.
Definition pattern (x y z:N) :=
 ind (ne0 x)+2*ind (ne0 y)+4*ind (ne0 z)+8*ind (N.eqb x y)+
 16*ind (N.eqb x z)+32*ind (N.eqb y z).
Definition atTrace K Y t := filter (fun a => N.eqb (N.land a Y) t) K.
Definition extra K Y x :=
 match atTrace K Y (N.lxor Y x) with []=>0%N | a::_=>N.ldiff a Y end.
Definition exts K Y x := map (fun a=>N.ldiff a Y) (atTrace K Y x).
Definition center L := match L with [a;b]=>N.land a b | _=>0%N end.
Definition fits L (t x y z:N) :=
 (Nat.eqb (weightN x) 1) && (N.eqb t 0 || N.eqb t x) &&
 existsb (N.eqb (N.lor x y)) L && existsb (N.eqb (N.lor x z)) L.
Definition signature K Y x y z :=
 let A:=exts K Y x in let B:=exts K Y y in let C:=exts K Y z in
 let u:=extra K Y x in let v:=extra K Y y in let w:=extra K Y z in
 let i:=center A in let j:=center B in let k:=center C in
 let test:= if (9 <=? length K) && (length A =? 2) && (length B =? 2) && (length C =? 2)
   then fits A u i j k && fits B v j i k && fits C w k i j &&
        negb (N.eqb i j || N.eqb i k || N.eqb j k)
   else true in
 (pattern u v w, 16 * length A + 4 * length B + length C,
  test && (length A <=? 3) && (length B <=? 3) && (length C <=? 3)).
Definition views K :=
 flat_map (fun Y => match atoms Y with
  | [x;y;z] => let f:=signature K Y in
     [f x y z; f x z y; f y x z; f y z x; f z x y; f z y x]
  | _=>[(0,0,false)]
 end) K.
Definition sigs := flat_map views catalogue.
Definition table n := fold_right N.lor 0%N
 (map (fun p => N.shiftl 1 (N.of_nat (snd (fst p))))
    (filter (fun p=>Nat.eqb (fst (fst p)) n) sigs)).
Definition checked K := local K && forallb (@snd (nat*nat) bool) (views K).
Lemma checked_catalogue : forallb checked catalogue = true.
Proof. exact (eq_refl true <: forallb checked catalogue = true). Qed.
Theorem triple_views F : PB 3 F ->
 exists K, Covered F (fam K) /\ length K = length F /\ In K catalogue /\ checked K = true.
Proof.
 intros H. destruct (census_complete _ H) as (K&I&C&L).
 pose proof checked_catalogue as T. rewrite forallb_forall in T.
 exists K. repeat split;auto.
Qed.
Print Assumptions triple_views.
