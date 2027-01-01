(** Independently compare both the decoded catalogue and all input
    profiles with sufficient room before singleton losses. *)
Require Import TopPair48.
Import ListNotations. Local Open Scope nat_scope.
Set Printing Width 250.
Set Printing Depth 100000.
Eval vm_compute in map fam catalogue.
Definition print48 z m p :=
 let a:=quota (0<?m) (ka z p) in let b:=quota (1<?m) (kb z p) in
 let c:=quota (2<?m) (kc z p) in let d:=quota (3<?m) (kd z p) in
 [N.to_nat (za z);N.to_nat (zb z);N.to_nat (zc z);N.to_nat (zd z);m;
  i p;j p;Profiles.k p;Profiles.l p;Profiles.u p;v p;a;b;c;d;
  1+Profiles.pairs p+Profiles.tr z+a+b+c+d].
Eval vm_compute in
 flat_map (fun z=>flat_map (fun m=>
  let valid:=allowed_counts codes z m in
  map (print48 z m) (filter (fun p=>if valid p then
   if 47<?upper_row z m p then 48<=?nth 15 (print48 z m p) 0 else false
   else false) tuples)) (seq 0 5)) labels.
Eval vm_compute in map (fun q=>
 let p:=snd q in fst q++[i p;j p;Profiles.k p;Profiles.l p;Profiles.u p;v p]) shapes48.
