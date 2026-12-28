(** An independent price for a replacement outside the other three labels. *)
Require Export ExteriorRates.
Import ListNotations. Local Open Scope nat_scope.
Definition fresh_label w x y z :=
 ne0 w && negb (N.eqb w x) && negb (N.eqb w y) && negb (N.eqb w z).
Definition offer w a b c x y z i j k :=
 if fresh_label w x y z then novelRate a b c x y z i j k
 else ordinaryRate a b c x y z i j k.
Definition debit k : Z := ((if (8<=?k)%nat then 60 else if (7<=?k)%nat then 72 else
 if (6<=?k)%nat then 117 else 159)-0)%Z.
Definition special z p :=
 ne0 (za z) && N.eqb (za z) (zb z) && N.eqb (za z) (zc z) &&
 (Profiles.k p <=? 2) && (u p <=? 2) && (v p <=? 2) && (5<=?Profiles.k p+u p+v p).
Definition bonus z p (a b c d:bool) :=
 if a && b && c && negb d && special z p then 60%Z else 0%Z.
Definition bill4 z p (a b c d:bool) :=
 ((if a then offer (za z) b c d (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p) else -debit (ka z p))+
  ((if b then offer (zb z) a c d (za z) (zc z) (zd z) (i p) (l p) (u p) else -debit (kb z p))+
  ((if c then offer (zc z) a b d (za z) (zb z) (zd z) (j p) (l p) (v p) else -debit (kc z p))+
   (if d then offer (zd z) a b c (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p) else -debit (kd z p)))))%Z.
Definition exterior_cut z p a b c d :=
 if edges_ok z p a b c d && slots_ok z p a b c d then
  (bill4 z p a b c d<=?bonus z p a b c d)%Z else true.
Definition exterior_masks z p :=
 exterior_cut z p true true true true &&
 exterior_cut z p true true true false &&
 exterior_cut z p true true false false &&
 exterior_cut z p true false false false.
Definition table_ok zs ps := forallb (fun z=>forallb (exterior_masks z) ps) zs.
Lemma access_table zs ps : table_ok zs ps=true ->
 forall z p,In z zs -> In p ps -> exterior_masks z p=true.
Proof.
 unfold table_ok. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.
Lemma cert_rows : table_ok labels tuples=true.
Proof. exact (eq_refl true <: table_ok labels tuples=true). Qed.
Lemma nonneg_debit k : (0<=debit k)%Z.
Proof. unfold debit. destruct (8<=?k),(7<=?k),(6<=?k);lia. Qed.
Lemma exterior_table z p m : In z labels -> In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (bill4 z p a b c d<=bonus z p a b c d)%Z.
Proof.
 intros I J. cbv zeta. intros E G.
 pose proof (access_table _ _ cert_rows _ _ I J) as Q.
 unfold exterior_masks in Q. rewrite !andb_true_iff in Q.
 destruct m as [|m].
 - change ((-debit (ka z p)+(-debit (kb z p)+(-debit (kc z p)+ -debit (kd z p))))<=0)%Z.
   pose proof (nonneg_debit (ka z p)). pose proof (nonneg_debit (kb z p)).
   pose proof (nonneg_debit (kc z p)). pose proof (nonneg_debit (kd z p)). lia.
 - assert (T:exterior_cut z p (0<?S m) (1<?S m) (2<?S m) (3<?S m)=true).
   { destruct m as [|[|[|m]]];cbn [Nat.ltb Nat.leb];tauto. }
   unfold exterior_cut in T. rewrite E,G in T. apply Z.leb_le,T.
Qed.
Lemma exterior_raw z p m : In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (bill4 z p a b c d<=bonus z p a b c d)%Z.
Proof.
 intro J. cbv zeta. destruct (canon z) as (g&N&I).
 pose proof (exterior_table _ _ m I J) as T. cbv zeta in T.
 unfold edges_ok,edge_ok,distinct_forces,slots_ok,bill4,offer,fresh_label,bonus,special,
   ordinaryRate,novelRate,pattern,ka,kb,kc,kd in T.
 rewrite (paint_tr _ N) in T. unfold occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne g N),!(paint_eq g N) in T. exact T.
Qed.
Print Assumptions exterior_raw.
