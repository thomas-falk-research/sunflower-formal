Require Export Spokes.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma translate G K g h P Q : Tolls.names G K g h -> SetEq (rmap g P) Q ->
 (forall u,completes (fam K) P u -> completes G Q (g u)) /\
 (doubled (fam K) P -> doubled G Q).
Proof.
 intros (T&V&_&B) E.
 assert (A:forall u,completes (fam K) P u -> completes G Q (g u)).
 { intros u (N&S&I&J);split.
   - intro L;apply (proj2 E) in L. rewrite (image g h _ _ T) in L;auto.
   - destruct (B _ (in_map (rmap g) _ _ I)) as (D&W&Y). exists D;split;auto.
     eapply SetEq_trans;[|exact Y]. eapply SetEq_trans;[|apply (SetEq_map g _ _ J)].
     apply equiv;intro z;cbn [map In];rewrite equiv in E;rewrite <-E;tauto. }
 split;auto. intros (u&v&U&W&N);exists (g u),(g v);split;auto;split;auto.
 intro J;apply N,(relabel_inj g h T),J.
Qed.
Lemma all_pairs F R x P : large F R x -> NoDup P -> length P=2 -> incl P (supp F R x) ->
 (exists u,completes (singletons F R x) P u) /\
 (s F R x=10 -> doubled (singletons F R x) P).
Proof.
 intros L N D B. destruct (typed _ _ _ L) as (K&g&h&I&E&W).
 pose proof (proj1 (is_support _ _ _ _ E)) as T.
 set (X:=points (fam K)). set (Q:=pull g P X).
 pose proof (pull_size g h X P (proj1 E) (points_NoDup _) N (incl_tran B T)) as J.
 fold Q in J.
 assert (Z:SetEq (rmap g Q) P).
 { apply equiv;intro z;rewrite in_rmap_iff. split.
   - intros (u&U&->);apply ipull in U;tauto.
   - intro H;destruct (proj1 (in_rmap_iff _ _ _) (T _ (B _ H))) as (u&U&->).
     exists u;split;[apply ipull;auto|auto]. }
 destruct (translate _ _ _ _ _ _ E Z) as [U V].
 destruct (proj1 (label_entry K I ltac:(rewrite W;apply L)) Q) as [(u&M) G].
 - unfold Q,pull;fold X;apply filter_in_subs_le. unfold Q,pull in J;lia.
 - lia.
 - split;[exists (g u);auto|intro;apply V,G;lia].
Qed.
Lemma spread_three F R x H t : large F R x -> NoDup H -> 3<=length H ->
 incl H (supp F R x) -> In t (supp F R x) ->
 exists P,NoDup P /\ length P=2 /\ incl P H /\
 (doubled (singletons F R x) P \/
  (length H=3 /\ (In t H \/ completes (singletons F R x) P t))).
Proof.
 intros L N D B A. destruct (typed _ _ _ L) as (K&g&h&I&E&W).
 pose proof (proj1 (is_support _ _ _ _ E)) as T.
 set (X:=points (fam K)). set (Q:=pull g H X).
 pose proof (pull_size g h X H (proj1 E) (points_NoDup _) N (incl_tran B T)) as J.
 fold Q in J. specialize (T _ A);apply in_rmap_iff in T as (u&U&->).
 assert (M:length H<=6) by (rewrite <-(six_points _ _ _ L);apply NoDup_incl_length;auto).
 destruct (proj2 (label_entry K I ltac:(rewrite W;apply L)) Q ltac:(unfold Q,pull;fold X;apply filter_in_subs_le;unfold Q,pull in J;lia) ltac:(lia) u U) as (P&P1&P2&P3&P4).
 - exists (rmap g P);split;[apply (rmap_NoDup _ _ (proj1 E)),P3|].
   split;[unfold rmap;rewrite map_length;auto|]. split.
   + intros z V;apply in_rmap_iff in V as (v&V&->);apply P2 in V;apply ipull in V;tauto.
   + destruct (translate _ _ _ _ P _ E (SetEq_refl _)) as [Y Z].
     destruct P4 as [P4|[P4 [P5|P5]]];[auto|apply ipull in P5;intuition congruence|].
     right;split;[lia|right;apply Y,P5].
Qed.
