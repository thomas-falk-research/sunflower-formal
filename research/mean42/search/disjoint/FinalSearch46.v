(** The last seven shapes share a common strategy after permuting
    the root. Four use only the three pair cells through point zero.
    Three use the full plan. *)
Require Export Bare46.
Import ListNotations. Local Open Scope nat_scope.

Definition ends46 := [
 ([6;5;6;6],cnt 3 3 3 3 3 3);
 ([6;6;6;6],cnt 3 3 3 2 3 3);
 ([6;6;6;6],cnt 3 3 3 3 3 3);
 ([6;6;6;10],cnt 2 3 2 2 2 2);
 ([6;6;6;10],cnt 2 3 2 3 2 2);
 ([6;6;6;10],cnt 3 3 3 3 0 3);
 ([6;6;6;10],cnt 3 3 2 3 2 2)].
Definition small_end46 p :=
 (Profiles.i p=?3)&&(Profiles.j p=?3)&&(Profiles.k p=?3).
Definition final_plan46 p H :=
 if small_end46 p then [([0;3],3);([0;2],3);([0;1],3)] else plan49 p H.
Definition final_test46 S p :=
 if small_end46 p then valid49 (final_plan46 p []) && walk49 S (final_plan46 p []) 4 [root4]
 else forallb (fun H=>if 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=?46
     then valid49 (plan49 p H) && walk49 S (plan49 p H) 4 [root4]
     else true) (subs_le 4 root4).
Lemma check_ends46 : forallb (fun q=>final_test46 (fst q) (snd q)) ends46=true.
Proof. vm_compute;reflexivity. Qed.
