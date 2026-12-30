(** A conditional 47 ceiling at a row with at most one cell of size nine. *)
Require Export EightSeeds.
Import ListNotations. Local Open Scope nat_scope.
Definition reduced b k:=Nat.min 8 (quota b k).
Definition total47 z m p:=
 1+Profiles.pairs p+Profiles.tr z+
 reduced (0<?m) (ka z p)+reduced (1<?m) (kb z p)+
 reduced (2<?m) (kc z p)+reduced (3<?m) (kd z p)+(if 0<?m then 1 else 0).
Definition passes47 T P :=
 forallb (fun z=>forallb (fun m=>let valid:=allowed_counts T z m in
 forallb (fun p=>if valid p then total47 z m p<=?47 else true) P)
 (seq 0 5)) Profiles.labels.
Lemma table47 : passes47 Profiles.codes Profiles.tuples=true.
Proof. exact (eq_refl true <: passes47 Profiles.codes Profiles.tuples=true). Qed.
Local Opaque Profiles.codes Profiles.tuples Profiles.labels.
Lemma total47_bound z m p : compatible z m p -> total47 z m p<=47.
Proof.
 intros (J&M&W&A). pose proof table47 as T;unfold passes47 in T.
 rewrite forallb_forall in T;specialize (T _ J).
 rewrite forallb_forall in T;specialize (T m ltac:(apply in_seq;lia)).
 cbv zeta in T. rewrite forallb_forall in T;specialize (T _ W).
 rewrite A in T. apply Nat.leb_le,T.
Qed.
Definition limited F B := exists x, In x B /\ forall y,In y B ->
 s F B y<=(if Nat.eq_dec y x then 9 else 8).
Lemma inc47 F B x y : Regular 4 F -> In B F -> In y B ->
 s F B y<=(if Nat.eq_dec y x then 9 else 8) ->
 s F B y<=reduced (marked F B y) (k F B y)+
  (if Nat.eq_dec y x then (if marked F B y then 1 else 0) else 0).
Proof.
 intros U I J L. pose proof (quota_bound _ _ _ U I J).
 unfold reduced,quota in *. destruct (Nat.eq_dec y x),(marked F B y),(10<=?k F B y);lia.
Qed.
