From Coq Require Import Arith List Lia NArith ZArith Bool.
From Sunflower Require Import Sets Sunflower CensusGen CensusSearch ProductLowerBound Reflect LinkCombine.
Require Import WeightedRoot Cut.
Import ListNotations.
Definition safe K := negb (existsb (fun x=>existsb (fun y=> existsb (bad x y) K) K) K).
Lemma masked_core x y core : SetEq (inter (bits x) (bits y)) core ->
 N.land x y = rowmask core.
Proof.
 intro H. rewrite <- (mask_bits (N.land x y)). apply SetEq_mask.
 eapply SetEq_trans;[apply SetEq_sym,inter_bits|exact H].
Qed.
Lemma no_three K : safe K = true -> ~ContainsKSunflower 3 (fam K).
Proof.
 intros H Hc.
 destruct (contains_sunflower_literal 3 (fam K) Hc)
   as [S [core [Hi [Hnd [HL [Hs HC]]]]]].
 destruct S as [|A [|B [|C [|D S']]]]; simpl in HL; try discriminate.
 assert (IA : In A [A;B;C]) by (left;reflexivity).
 assert (IB : In B [A;B;C]) by (right;left;reflexivity).
 assert (IC : In C [A;B;C]) by (right;right;left;reflexivity).
 pose proof (Hi _ IA) as I. pose proof (Hi _ IB) as J. pose proof (Hi _ IC) as L.
 unfold fam in I,J,L.
 apply in_map_iff in I as (x&<-&I). apply in_map_iff in J as (y&<-&J).
 apply in_map_iff in L as (z&<-&L).
 inversion Hnd as [|? ? HA HBC];subst. inversion HBC as [|? ? HB HX];subst.
 assert (AB: bits x<>bits y) by (intro E;apply HA;left;auto).
 assert (AC: bits x<>bits z) by (intro E;apply HA;right;left;auto).
 assert (BC: bits y<>bits z) by (intro E;apply HB;left;auto).
 pose proof (masked_core _ _ _ (HC _ _ IA IB AB)) as U.
 pose proof (masked_core _ _ _ (HC _ _ IA IC AC)) as V.
 pose proof (masked_core _ _ _ (HC _ _ IB IC BC)) as W.
 unfold safe in H. rewrite negb_true_iff in H.
 apply Bool.not_true_iff_false in H. apply H.
 apply existsb_exists. exists x. split;auto. apply existsb_exists.
 exists y. split;auto. apply existsb_exists. exists z. split;auto.
 unfold bad. rewrite !andb_true_iff, !negb_true_iff, !N.eqb_neq, !N.eqb_eq. intuition congruence.
Qed.
Definition population K := let F:=fam K in
 uniformb 4 F && distinctb F && safe K.
Definition total K := let F:=fam K in tally (fun r=>mass (Meeting r F)) F.
Definition checked_mean K := population K && Z.leb (total K) (48 * mass (fam K)).
Definition good_mean K := Uniform 4 (fam K) /\ Distinct (fam K) /\
 ~ContainsKSunflower 3 (fam K) /\ (total K <= 48 * mass (fam K))%Z.
Lemma valid_mean K : checked_mean K=true -> good_mean K.
Proof.
 unfold checked_mean,population. cbv zeta. rewrite !andb_true_iff,Z.leb_le.
 intros [[[U D] S] H]. split; [apply uniformb_correct,U|].
 split;[apply distinctb_correct,D|]. split; [apply no_three,S|assumption].
Qed.
Theorem valid_all L : forallb checked_mean L = true -> forall K, In K L -> good_mean K.
Proof. rewrite forallb_forall. intros H K I. apply valid_mean,H,I. Qed.
Print Assumptions valid_all.
