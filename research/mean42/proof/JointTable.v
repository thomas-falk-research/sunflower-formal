Require Export Rates.
Import ListNotations. Local Open Scope nat_scope.
Definition distinct_forces x y :=
 ne0 y && ne0 x && negb (N.eqb y x).
Definition edge_ok x y p := if distinct_forces x y then p <=? 1 else true.
Definition triangle_ok z p :=
 edge_ok (za z) (zb z) (i p) && edge_ok (za z) (zc z) (j p) &&
 edge_ok (zb z) (zc z) (l p).
Definition fourth_ok z p :=
 edge_ok (za z) (zd z) (Profiles.k p) && edge_ok (zb z) (zd z) (u p) &&
 edge_ok (zc z) (zd z) (v p).
Definition floor_ok z p :=
 (3<=?ka z p) && (3<=?kb z p) && (3<=?kc z p) && (3<=?kd z p).
Definition three_price z p :=
 (fee3 (zb z) (zc z) (zd z) (i p) (j p) (Profiles.k p)+
  fee3 (za z) (zc z) (zd z) (i p) (l p) (u p)+
  fee3 (za z) (zb z) (zd z) (j p) (l p) (v p))%Z.
Definition last_price z p := fee3 (za z) (zb z) (zc z) (Profiles.k p) (u p) (v p).
Definition check_joint z p :=
 if triangle_ok z p && floor_ok z p then
  let a:=three_price z p in (a<=?174)%Z &&
  (negb (fourth_ok z p) || (a+last_price z p<=?0)%Z)
 else true.
Definition all_joint Zs Ps := forallb (fun z=>forallb (check_joint z) Ps) Zs.
(** Specialize before instantiating the lists, avoiding a second reduction. *)
Lemma inner zs ps : all_joint zs ps=true ->
 forall z p,In z zs -> In p ps -> check_joint z p=true.
Proof.
 unfold all_joint. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.
Lemma joint_table : all_joint labels tuples=true.
Proof. exact (eq_refl true <: all_joint labels tuples=true). Qed.
Lemma table_row z p : In z labels -> In p tuples -> triangle_ok z p=true ->
 floor_ok z p=true ->
 (three_price z p<=174 /\ (fourth_ok z p=true -> three_price z p+last_price z p<=0))%Z.
Proof.
 intros I J H E. pose proof (inner _ _ joint_table _ _ I J) as Q. unfold check_joint in Q. rewrite H,E in Q. cbn [andb] in Q.
 apply andb_true_iff in Q as [A B]. split;[apply Z.leb_le,A|].
 intro G. rewrite G in B. apply Z.leb_le,B.
Qed.
Print Assumptions table_row.
