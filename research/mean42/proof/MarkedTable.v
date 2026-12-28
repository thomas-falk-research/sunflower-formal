Require Export Increments.
Import ListNotations. Local Open Scope nat_scope.
Definition raise3 z p :=
 (fix3 (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p)+
  fix3 (za z) (zc z) (zd z) (i p) (l p) (u p)+
  fix3 (za z) (zb z) (zd z) (j p) (l p) (v p))%Z.
Definition marked_check z p :=
 if (7<=?kd z p) && triangle_ok z p && floor_ok z p then
   (three_price z p + raise3 z p <=?149)%Z
 else true.
Definition complete_checks zs ps := forallb (fun z=>forallb (marked_check z) ps) zs.
Lemma marked_inner zs ps : complete_checks zs ps=true ->
 forall z p,In z zs -> In p ps -> marked_check z p=true.
Proof.
 unfold complete_checks. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.
Lemma checks_ok : complete_checks labels tuples=true.
Proof. exact (eq_refl true <: complete_checks labels tuples=true). Qed.
Lemma adjust_three z p : In z labels -> In p tuples -> triangle_ok z p=true ->
 floor_ok z p=true -> 7<=kd z p ->
 (three_price z p+raise3 z p<=149)%Z.
Proof.
 intros I J H E G.
 pose proof (marked_inner _ _ checks_ok _ _ I J) as Q.
 unfold marked_check in Q. apply Nat.leb_le in G.
 rewrite H,E,G in Q. apply Z.leb_le,Q.
Qed.
Print Assumptions adjust_three.
