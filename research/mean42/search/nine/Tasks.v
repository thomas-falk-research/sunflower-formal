(** Nonzero labels are positions, starting at one, in the dictionary
    following the three named points. Zero means the replacement is absent. *)
Require Export Term.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
Record task := ask {ra:nat; rb:nat; rc:nat; pa:nat; pb:nat; pc:nat}.
Definition occ v := if v=?0 then 0 else 1.
Definition seen_size q := 1+pa q+pb q+pc q+occ (ra q)+occ (rb q)+occ (rc q).
Definition width q := 3+Nat.max (ra q) (Nat.max (rb q) (rc q)).
Definition seed i j v := if v=?0 then [] else [rowmask [i;j;2+v]].
Definition start q := 7%N::seed 1 2 (ra q)++seed 0 2 (rb q)++seed 0 1 (rc q).
Definition inspect_root q :=
 quick (3,[0]) (pa q)
 (quick (3,[1]) (pb q)
 (quick (3,[2]) (pc q)
 (quick (3,[]) (16-seen_size q) complete_cycle)))
 (start q) (width q).
