(** Rename the four points with the marked ones first, then rename the
    exterior labels in order of first occurrence, 0 denoting absence.
    The six fields of p are counts ab ac ad bc bd cd. *)
From Coq Require Import List Arith NArith Bool Lia ZArith.
Require Import Views WeightedRoot.
From Sunflower Require Import Sunflower Stability4.
Import ListNotations.
Local Open Scope nat_scope.
Record Labels := lab {za:N; zb:N; zc:N; zd:N}.
Definition names n := map N.of_nat (seq 0 (2+N.to_nat n)).
Definition labels :=
 flat_map (fun a => flat_map (fun b => flat_map (fun c =>
   map (lab a b c) (names (N.max a (N.max b c)))) (names (N.max a b))) (names a)) (names 0).
Definition choices := [0;1;2;3].
Record Counts := cnt {i:nat;j:nat;k:nat;l:nat;u:nat;v:nat}.
Definition tuples :=
 flat_map (fun i => flat_map (fun j => flat_map (fun k =>
 flat_map (fun l => flat_map (fun u => map (cnt i j k l u) choices)
 choices) choices) choices) choices) choices.
Definition codes := map table (seq 0 64).
Definition lookup (T:list N) x y z :=
 nth (pattern x y z) T 0%N.
Definition matches (t:N) x y z :=
 N.testbit t (N.of_nat (16*x + 4*y + z)).
Definition limit (z x y:N) :=
 if ne0 z then 2 - ind (N.eqb z x) - ind (N.eqb z y) else 3.
Definition cap (ma mb:bool) a b c d :=
 let s:=if ma then b else 0%N in let t:=if mb then a else 0%N in
 Nat.min (if ne0 s && ne0 t && negb (N.eqb s t) then 1 else 3)
    (Nat.min (limit s c d) (limit t c d)).
Definition allowed_counts T z m :=
 let a:=za z in let b:=zb z in let c:=zc z in let d:=zd z in
 let A:=0 <? m in let B:=1 <? m in let C:=2 <? m in let D:=3 <? m in
 let I:=cap A B a b c d in let J:=cap A C a c b d in
 let K:=cap A D a d b c in let L:=cap B C b c a d in
 let U:=cap B D b d a c in let V:=cap C D c d a b in
 let W:=lookup T b c d in let X:=lookup T a c d in
 let Y:=lookup T a b d in let Z:=lookup T a b c in
 fun p =>
 if i p <=? I then if j p <=? J then if k p <=? K then
 if l p <=? L then if u p <=? U then if v p <=? V then
 (negb A || matches W (i p) (j p) (k p)) &&
 (negb B || matches X (i p) (l p) (u p)) &&
 (negb C || matches Y (j p) (l p) (v p)) &&
 (negb D || matches Z (k p) (u p) (v p))
 else false else false else false else false else false else false.
Definition special z m p :=
 (m =? 2) && ne0 (zc z) && ne0 (zd z) && negb (N.eqb (zc z) (zd z)) &&
 (ne0 (za z) || ne0 (zb z)) &&
 (N.eqb (za z) (zb z) || negb (ne0 (za z) && ne0 (zb z))) &&
 negb (N.eqb (za z) (zc z) || N.eqb (za z) (zd z) ||
       N.eqb (zb z) (zc z) || N.eqb (zb z) (zd z)) &&
 (i p =? 2) && (j p =? 2) && (k p =? 2) && (l p =? 2) && (u p =? 2).
Definition bound (M E:bool) r :=
 if M then Nat.max 8 r else if E then 3 else if r <=? 9 then 7 else 6.
Definition occupied a := ind (ne0 a).
Definition tr z := occupied (za z)+occupied (zb z)+occupied (zc z)+occupied (zd z).
Definition pairs p := i p+j p+k p+l p+u p+v p.
Definition ka z p := 1+i p+j p+k p+tr z-occupied (za z).
Definition kb z p := 1+i p+l p+u p+tr z-occupied (zb z).
Definition kc z p := 1+j p+l p+v p+tr z-occupied (zc z).
Definition kd z p := 1+k p+u p+v p+tr z-occupied (zd z).
Definition score z m p :=
  let e:=special z m p in
  pairs p + tr z +
  bound (0 <? m) e (ka z p) + bound (1 <? m) e (kb z p) +
  bound (2 <? m) e (kc z p) + bound (3 <? m) e (kd z p).
Definition tests T P z m :=
 let ok:=allowed_counts T z m in
 forallb (fun p => if ok p then score z m p <=? 47 else true) P.
Definition passes T P := forallb (fun z=>forallb (tests T P z) (seq 0 5)) labels.
Lemma coverage_size : length labels = 52 /\ length tuples = 4096.
Proof. split;[exact (eq_refl 52 <: length labels = 52)|exact (eq_refl 4096 <: length tuples = 4096)]. Qed.
Lemma finite_result : passes codes tuples = true.
Proof. exact (eq_refl true <: passes codes tuples = true). Qed.
Definition compatible z m p :=
 In z labels /\ m<=4 /\ In p tuples /\ allowed_counts codes z m p = true.
Lemma from_test T P : passes T P = true ->
 forall z m p, In z labels -> m <= 4 -> In p P -> allowed_counts T z m p = true ->
 score z m p <= 47.
Proof.
 unfold passes. rewrite forallb_forall. intros H z m p Hz Hm Hp Ha.
 specialize (H _ Hz). rewrite forallb_forall in H.
 specialize (H m ltac:(apply in_seq;lia)). unfold tests in H. cbv zeta in H.
 rewrite forallb_forall in H. specialize (H _ Hp). rewrite Ha in H. apply Nat.leb_le; exact H.
Qed.
Theorem score_bound z m p : compatible z m p -> score z m p <= 47.
Proof.
 intros (A&B&C&D). exact (from_test codes tuples finite_result z m p A B C D).
Qed.
Print Assumptions score_bound.
