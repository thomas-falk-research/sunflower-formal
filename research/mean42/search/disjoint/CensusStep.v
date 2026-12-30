(** Orderly generation for the short-link test. A pruning instruction
    only has effect when a checked permutation improves the sorted key. *)
From Coq Require Export NArith.
Require Export Core.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation "x &&& y" := (if x then y else false) (at level 40, left associativity).
Fixpoint fastall {T:Type} (p:T->bool) (xs:list T) := match xs with []=>true|x::xs=>if p x then fastall p xs else false end.

Definition room (n:nat) (u:N) :=
 fastall (fun i=>N.testbit u (N.of_nat i)) (seq n (nl [bits u]-n)).
Definition pool n :=
 filter (room n) (map rowmask (ksubsets 3 (seq 0 (n+3)))).
Definition pools := map pool (seq 0 18).
Definition choices n := match nth_error pools n with
 | Some t=>t | None=>pool n end.
Definition away x y := N.eqb (N.land x y) 0.
Definition degree K x := length (filter (away x) K).
Definition tight K := filter (fun x=>6<=?degree K x) K.
Fixpoint avoids (K:list N) (y:N) : bool :=
 match K with
 | [] => true
 | x::tail =>
   let a:=N.land x y in
   fastall (fun z=>negb (N.eqb a (N.land x z) &&& N.eqb a (N.land y z))) tail &&&
   avoids tail y
 end.
Definition next_rows (K:list N) :=
 let t:=tight K in
 let lo:=last K 0%N in
 map (fun y=>K++[y]) (filter (fun y=>
   (lo <? y)%N &&& fastall (fun z=> negb (away z y)) t &&&
   avoids K y &&& (degree K y<=?6)) (choices (nl (fam K)))).
Fixpoint decode n (u:N) : list nat :=
 match n with
 | 0=>[]
 | S k=> N.to_nat (N.land u 31) :: decode k (N.shiftr u 5)
 end.
Definition retain K u :=
 if N.eqb u 0 then true else
 let p:=decode (nl (fam K)) u in negb (is_permb p &&& lexb (rkey (fam K) p) K).
Fixpoint screen (L:list (list N)) (c:list N) :=
 match L,c with
 | [],_=>[]
 | _,[]=>L
 | K::t,u::r=>if retain K u then K::screen t r else screen t r
 end.
Definition advance L codes := screen (flat_map next_rows L) codes.
Definition walk13 := fold_left advance.
