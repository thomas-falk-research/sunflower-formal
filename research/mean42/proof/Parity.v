Require Export Transfer48.
From Sunflower Require Import IotaRate.
Import ListNotations.
Local Open Scope Z_scope.
Definition ordered F:=tally (fun S=>mass (miss S F)) F.
Lemma symmetry_dis A B : disjointb A B=disjointb B A.
Proof.
 destruct (disjointb A B) eqn:E;destruct (disjointb B A) eqn:D;auto;exfalso.
 - apply Bool.not_true_iff_false in D. apply D,disjointb_correct,Disjoint_sym,disjointb_correct,E.
 - apply Bool.not_true_iff_false in E. apply E,disjointb_correct,Disjoint_sym,disjointb_correct,D.
Qed.
Lemma add_column R F L :
 tally (fun S=>mass (miss S (R::F))) L=tally (fun S=>mass (miss S F)) L+mass (miss R L).
Proof.
 induction L as [|X L IH];[reflexivity|].
 cbn [tally]. rewrite IH. unfold mass,miss,DisjointFrom. cbn [filter].
 rewrite (symmetry_dis X R). destruct (disjointb R X);cbn [length];lia.
Qed.
Lemma twice F : Regular 4 F -> exists p,ordered F=2*p.
Proof.
 induction F as [|X F IH];intro U;[exists 0;reflexivity|].
 pose proof (SetNoDup_NoDup (proj1 (proj2 U))) as N.
 destruct (IH (reg_sub _ _ F U (ltac:(inversion N;auto)) (incl_tl _ (incl_refl _)))) as (p&W).
 exists (mass (miss X F)+p). unfold ordered in *. cbn [tally]. rewrite add_column,W.
 assert (D:disjointb X X=false).
 { apply Bool.not_true_iff_false;rewrite disjointb_correct. destruct (positive_row _ _ _ U (in_eq _ _)) as (x&I).
   intro H;apply (H x I I). }
 assert (E:miss X (X::F)=miss X F) by (unfold miss,DisjointFrom;cbn [filter];rewrite D;auto).
 rewrite E. ring.
Qed.
Lemma partition_sum F L :
 tally (fun S=>mass (Meeting S F)) L+tally (fun S=>mass (miss S F)) L = mass L*mass F.
Proof.
 induction L as [|X L IH];[reflexivity|].
 cbn [tally]. unfold mass in *. cbn [length]. rewrite Nat2Z.inj_succ.
 pose proof (meeting_disjoint_partition X F). unfold miss. unfold miss in IH. nia.
Qed.
Lemma charge_ceiling F L R : win F R -> incl L F ->
 tally (fun S=>mass (miss S F)) L <= mass L*mass (miss R F).
Proof.
 intros W. induction L as [|X L IH];intro J;[unfold mass;cbn;lia|].
 specialize (IH (fun a I=>J a (or_intror I))). cbn [tally].
 pose proof (proj2 W X (J _ (in_eq _ _))). unfold mass,num in *. cbn [length]. rewrite Nat2Z.inj_succ. nia.
Qed.
Local Open Scope nat_scope.
Definition total_meetings (F:Family) :=
  tally (fun R => mass (Meeting R F)) F.

Lemma max_disjoint_27 : IotaAtMost 4 27 -> forall F R,
    Regular 4 F -> win F R -> num R F <= 27.
Proof.
  intros I F R U W.
  destruct (apart_PB 3 F R U (proj1 W)) as (V&D&J&N).
  exact (I _ V D J N).
Qed.

(* The size 75 obstruction forces at least 28 mutually intersecting
   disjoint neighbours. This statement is independent of IotaAtMost. *)
Theorem force28_at75 F R :
    Regular 4 F -> win F R -> length F = 75 -> 28 <= num R F.
Proof.
  intros U W L.
  destruct (twice F U) as (p&E). unfold ordered in E.
  pose proof (charge_ceiling F F R W (incl_refl _)) as C.
  pose proof (partition_sum F F) as A.
  destruct U as (U&D&N). pose proof (average48 F U D N) as B.
  unfold mass,num in *. rewrite L in C,A,B. lia.
Qed.

Theorem conditional74 : IotaAtMost 4 27 -> GAtMost 4 74.
Proof.
  intros I F U D N.
  pose proof (with_iota I F U D N) as Y.
  destruct (le_lt_dec (length F) 74) as [H|H];[exact H|].
  assert (V: Regular 4 F) by (split;auto).
  destruct (choose_win F ltac:(intro M;rewrite M in H;cbn in H;lia)) as (R&W).
  pose proof (max_disjoint_27 I F R V W).
  pose proof (force28_at75 F R V W ltac:(lia)). lia.
Qed.

(* A second use of the same calculation. At size 69 it suffices to
   bound the mean by 42, provided the disjoint degrees are at most 27.
   In fact the lower threshold for the total is 2899. *)
Theorem threshold69 F R : Regular 4 F -> win F R ->
    length F = 69 -> num R F <= 27 -> (2899 <= total_meetings F)%Z.
Proof.
  intros U W L D.
  destruct (twice F U) as (p&E). unfold ordered in E.
  pose proof (charge_ceiling F F R W (incl_refl _)) as C.
  pose proof (partition_sum F F) as A.
  unfold total_meetings, mass, num in *. rewrite L in C,A. lia.
Qed.

Definition mean42_at69 := forall F, Regular 4 F -> length F = 69 ->
    (total_meetings F <= 42 * mass F)%Z.

Theorem conditional68_via_mean :
    IotaAtMost 4 27 -> mean42_at69 -> GAtMost 4 68.
Proof.
  intros I B. intros H U D N. destruct (le_lt_dec (length H) 68);auto.
  set (F:=firstn 69 H).
  assert (V:Regular 4 F).
  { apply (reg_sub 4 H);[split;auto| |].
    - apply (NoDup_app_remove_r _ (skipn 69 H)). unfold F.
      rewrite firstn_skipn. apply SetNoDup_NoDup,D.
    - intros T J. rewrite <- (firstn_skipn 69 H). apply in_app_iff;auto. }
  assert (L:length F=69) by (apply firstn_length_le;lia).
  destruct (choose_win F ltac:(intro M;rewrite M in L;discriminate)) as (R&W).
  pose proof (threshold69 F R V W L (max_disjoint_27 I F R V W)).
  specialize (B F V L). unfold mass in B. rewrite L in B;lia.
Qed.

Check force28_at75. Print Assumptions force28_at75.
Check conditional74. Print Assumptions conditional74.
Check threshold69. Print Assumptions threshold69.
Print mean42_at69.
Check conditional68_via_mean. Print Assumptions conditional68_via_mean.

(* Boundary controls on the counting relaxation alone. The equalities
   below assert no existence of a sunflower-free family. *)
Example even_endpoint : (74*74 = 74*48 + 2*962 /\ 2*962 <= 74*27)%Z.
Proof. split;reflexivity || lia. Qed.
Example next_total : (69*69 = 2899 + 2*931 /\ 2*931 <= 69*27)%Z.
Proof. split;reflexivity || lia. Qed.
Print Assumptions even_endpoint. Print Assumptions next_total.
