Require Export ColourRates.
Import ListNotations. Local Open Scope nat_scope.
Definition due (k:nat) : Z := (if (8<=?k)%nat then 250 else if (7<=?k)%nat then 333 else
 if (6<=?k)%nat then 430 else 540)%Z.
Definition edges_ok z p (a b c d:bool) :=
 (if a && b then edge_ok (za z) (zb z) (i p) else true) &&
 (if a && c then edge_ok (za z) (zc z) (j p) else true) &&
 (if a && d then edge_ok (za z) (zd z) (Profiles.k p) else true) &&
 (if b && c then edge_ok (zb z) (zc z) (l p) else true) &&
 (if b && d then edge_ok (zb z) (zd z) (u p) else true) &&
 (if c && d then edge_ok (zc z) (zd z) (v p) else true).
Definition slot_ok (a:bool) k := if a then 3<=?k else 5<=?k.
Definition slots_ok z p a b c d :=
 slot_ok a (ka z p) && slot_ok b (kb z p) && slot_ok c (kc z p) && slot_ok d (kd z p).
Definition four_cost z p (a b c d:bool) :=
 ((if a then rate b c d (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p) else -due (ka z p))+
  ((if b then rate a c d (za z) (zc z) (zd z) (i p) (l p) (u p) else -due (kb z p))+
  ((if c then rate a b d (za z) (zb z) (zd z) (j p) (l p) (v p) else -due (kc z p))+
   (if d then rate a b c (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p) else -due (kd z p)))))%Z.
Definition allowed_colours z p a b c d :=
 if edges_ok z p a b c d && slots_ok z p a b c d then
  (four_cost z p a b c d<=?0)%Z else true.
Definition masks_ok z p :=
 allowed_colours z p true true true true &&
 allowed_colours z p true true true false &&
 allowed_colours z p true true false false &&
 allowed_colours z p true false false false.
Definition colours_complete zs ps := forallb (fun z=>forallb (masks_ok z) ps) zs.
Lemma coloured_inner zs ps : colours_complete zs ps=true ->
 forall z p,In z zs -> In p ps -> masks_ok z p=true.
Proof.
 unfold colours_complete. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.
Lemma full_colours : colours_complete labels tuples=true.
Proof. exact (eq_refl true <: colours_complete labels tuples=true). Qed.
Lemma nonneg_due k : (0<=due k)%Z.
Proof. unfold due. destruct (8<=?k),(7<=?k),(6<=?k);lia. Qed.
Lemma colour_table z p m : In z labels -> In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (four_cost z p a b c d<=0)%Z.
Proof.
 intros I J. cbv zeta. intros E G.
 pose proof (coloured_inner _ _ full_colours _ _ I J) as Q.
 unfold masks_ok in Q. rewrite !andb_true_iff in Q.
 destruct m as [|m].
 - change ((-due (ka z p)+(-due (kb z p)+(-due (kc z p)+ -due (kd z p))))<=0)%Z.
   pose proof (nonneg_due (ka z p)). pose proof (nonneg_due (kb z p)).
   pose proof (nonneg_due (kc z p)). pose proof (nonneg_due (kd z p)). lia.
 - assert (T:allowed_colours z p (0<?S m) (1<?S m) (2<?S m) (3<?S m)=true).
   { destruct m as [|[|[|m]]];cbn [Nat.ltb Nat.leb];tauto. }
   unfold allowed_colours in T. rewrite E,G in T. apply Z.leb_le,T.
Qed.
Print Assumptions colour_table.
