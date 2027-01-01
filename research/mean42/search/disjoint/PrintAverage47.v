(** Diagnostic projection for comparison with a separate enumeration. *)
Require Import Average47.
Import ListNotations. Local Open Scope nat_scope.
Set Printing Width 200.
Eval vm_compute in
 flat_map (fun z=>flat_map (fun m=>
   map (fun p=>[N.to_nat (za z);N.to_nat (zb z);N.to_nat (zc z);N.to_nat (zd z);m;
                 i p;j p;Profiles.k p;Profiles.l p;Profiles.u p;v p])
    (filter (fun p=>allowed_counts codes z m p && (score z m p=?47)) tuples))
    (seq 0 5)) labels.
