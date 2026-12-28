(** A rooted search on arbitrary points. A cell fixes the trace of
    a triple on an initial segment of a dictionary of actual points. *)
Require Export Core.
From Coq Require Import NArith.
Import ListNotations.
Local Open Scope nat_scope.

Definition trace_slot := (nat * list nat)%type.
Definition offers (P:trace_slot) n :=
 let '(b,T) := P in let k := 3-length T in
 flat_map (fun j=>map (fun old=>(rowmask (T++old++seq n j),n+j))
  (ksubsets (k-j) (seq b (n-b)))) (seq 0 (S k)).

(** For two old triples encoded by a,b, a third y completes a
    sunflower iff y intersects their union in their intersection.
    Only distinct triples are tested. *)
Definition conflict (y a b:N) :=
 if N.eqb (N.land y (N.lor a b)) (N.land a b)
 then negb (N.eqb a b || N.eqb y a || N.eqb y b)
 else false.
Fixpoint blocked (y:N) (K:list N) :=
 match K with
 | []=>false
 | a::tail=>existsb (conflict y a) tail || blocked y tail
 end.

Definition finish := list N -> nat -> bool.
Fixpoint expand_slot (P:trace_slot) (r:nat) (next:finish) (lo:N) (K:list N) (n:nat) :=
 match r with
 | 0=>next K n
 | S m=>forallb (fun q=>let '(y,t):=q in
    if N.ltb lo y then
      if blocked y K then true else expand_slot P m next y (y::K) t
    else true) (offers P n)
 end.
Definition run_slot P r next : finish := expand_slot P r next 0%N.
Definition stop : finish := fun _ _=>false.

Definition root_test (r s i j u v:nat) :=
 run_slot (3,[0;2]) r
 (run_slot (3,[0;1]) s
 (run_slot (4,[0;3]) i
 (run_slot (3,[1]) j
 (run_slot (3,[2]) u
 (run_slot (3,[]) v stop))))) [7;22]%N 5.

Definition sweep r s :=
 forallb (fun i=>forallb (fun j=>forallb (fun u=>
 let k:=2+r+s+i+j+u in
 if 9<=?k then root_test r s i j u (16-k) else true)
 (seq 0 4)) (seq 0 4)) [2;3].
