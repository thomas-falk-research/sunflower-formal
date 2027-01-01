(** Test equality in the weighted local score. The four positions are
    read backwards so that the first is unmarked whenever possible. *)
Require Export Meeting49.
Import ListNotations. Local Open Scope nat_scope.

Definition rev47 p := cnt (v p) (Profiles.u p) (Profiles.k p) (Profiles.l p) (j p) (i p).
Definition flag47 b := if b:bool then 8 else 0.
Definition limits47 z m p :=
 [if 3<?m then 8 else bound false (special z m p) (kd z p);
  flag47 (2<?m);flag47 (1<?m);flag47 (0<?m)].
Fixpoint walk47 S (plan:list (list nat*nat)) n F :=
 match plan with
 | [] => if 8<=?nth 0 S 0 then false else end49 S n F
 | (t,m)::ts => step49 S n F t m (walk47 S ts)
 end.
Definition complete47 S h p :=
 forallb (fun H=>if length H=?h then valid49 (plan49 p H) &&
   walk47 S (plan49 p H) 4 [root4] else true) (subs_le 4 root4).
Definition edge_test47 z m p :=
 if allowed_counts codes z m p then
   if score z m p=?47 then complete47 (limits47 z m p) (tr z) (rev47 p)
   else true
 else true.
Lemma cert47 : forallb (fun z=>forallb (fun m=>forallb (edge_test47 z m) tuples)
  (seq 0 5)) labels=true.
Proof. vm_compute;reflexivity. Qed.
