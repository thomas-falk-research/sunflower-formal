Require Export Transfer48.
Import ListNotations. Local Open Scope nat_scope.
Definition unit9 (active:bool) (u:nat) := if active && (9<=?u) then 1 else 0.
Definition expensive z m p :=
 unit9 (0<?m) (ka z p)+unit9 (1<?m) (kb z p)+
 unit9 (2<?m) (kc z p)+unit9 (3<?m) (kd z p).
Definition high_test T P z m :=
 let valid:=allowed_counts T z m in
 forallb (fun p=>if valid p then expensive z m p<=?2 else true) P.
Definition high_accept T P := forallb (fun z=>forallb (high_test T P z) (seq 3 2)) labels.
Lemma verified_pairing : high_accept codes tuples=true.
Proof. exact (eq_refl true <: high_accept codes tuples=true). Qed.
Lemma high_rule z m p : compatible z m p -> expensive z m p<=2.
Proof.
 intros (J&M&P&A). destruct (le_lt_dec 3 m) as [H|H].
 - pose proof verified_pairing as V. unfold high_accept in V. rewrite forallb_forall in V.
   specialize (V _ J). rewrite forallb_forall in V. specialize (V m ltac:(apply in_seq;lia)).
   unfold high_test in V. cbv zeta in V. rewrite forallb_forall in V.
   specialize (V p P). rewrite A in V. apply Nat.leb_le,V.
 - unfold expensive,unit9. rewrite (proj2 (Nat.ltb_ge 2 m) ltac:(lia)),(proj2 (Nat.ltb_ge 3 m) ltac:(lia)).
   cbn [andb]. destruct (_ && _),(_ && _);lia.
Qed.
Print Assumptions high_rule.
