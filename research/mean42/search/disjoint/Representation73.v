Require Export SharedNames73.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma nodup_masks73 g : distinct_masks73 g=true -> NoDup g.
Proof.
 intro V;unfold distinct_masks73 in V;apply Nat.eqb_eq in V.
 apply (Permutation_NoDup (l:=nodup N.eq_dec g));[|apply NoDup_nodup].
 apply NoDup_Permutation_bis;[apply NoDup_nodup|lia|].
 intros t T;apply nodup_In in T;auto.
Qed.
Lemma in_design73 b r : valid_index73 b -> In r (design_pair73 b) -> incl r (base73 b).
Proof.
 intros H I x J;apply (proj1 (pick_support73 b H)),in_points;exists r;auto.
Qed.
Lemma distinct_lhs73 i : valid_index73 i -> NoDup (lhs73 i).
Proof.
 assert (H:forallb (fun b=>distinct_masks73 (lhs73 b)) (seq 59 13)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in H;intro V;apply nodup_masks73,H,V.
Qed.
Definition linked73 F R a b i j t f :=
 let L:=points_pair73 i t in
 coords73 R f L /\ represents73 F R a f L (lhs73 i) /\
 represents73 F R b f L (rhs73 j t) /\ incl (supp F R a) (rmap f L).

Lemma rep_from73 F R a L f b g h (src idx:nat->nat) : valid_index73 b ->
 Tolls.names (singletons F R a) (pick73 b) g h ->
 forallb (fun r=>existsb (seteqf (map idx r)) (fam (pick73 b))) (design_pair73 b)=true ->
 (forall x,x<width73 b -> In (src x) L) ->
 (forall x,x<width73 b -> f (src x)=g (idx x)) ->
 NoDup (images73 src (design_pair73 b)) ->
 represents73 F R a f L (images73 src (design_pair73 b)).
Proof.
 intros Z (_&_&_&D) H I J N. split;[exact N|].
 intros t T;apply in_map_iff in T as (r&<-&K).
 pose proof (in_design73 _ _ Z K) as X.
 rewrite forallb_forall in H;specialize (H _ K);apply existsb_exists in H as (s&S&E).
 apply seteqf_correct in E.
 destruct (D _ (in_map (rmap g) _ _ S)) as (u&U&V).
 split.
 - intros x Y. rewrite bit_in73 in Y;apply in_map_iff in Y as (y&<-&A).
   apply I,in_base73,X,A.
 - exists u;split;auto. eapply SetEq_trans;[|exact V].
   split;intros x Y;apply in_rmap_iff in Y as (y&Y&->).
   + rewrite bit_in73 in Y;apply in_map_iff in Y as (z&<-&W).
     rewrite J by (apply in_base73,X,W). apply in_map,(proj1 E),in_map,W.
   + apply (proj2 E) in Y;apply in_map_iff in Y as (z&<-&W).
     rewrite <-J by (apply in_base73,X,W). apply in_map;rewrite bit_in73;apply in_map,W.
Qed.

Lemma named_external73 F R a i g h : valid_index73 i ->
 Tolls.names (singletons F R a) (pick73 i) g h ->
 (forall x,x<width73 i -> ~In (g x) R) /\ incl (supp F R a) (rmap g (base73 i)).
Proof.
 intros Z N;pose proof (is_support _ _ _ _ N) as D.
 split.
 - intros x X Y.
   assert (A:In (g x) (supp F R a)).
   { apply (proj2 D),in_map,(proj2 (pick_support73 i Z)),in_base73,X. }
   apply in_points in A as (r&I&J);exact (proj1 (restore F R a r
     ltac:(exists r;split;auto using SetEq_refl)) _ Y J).
 - intros y Y. apply (proj1 D) in Y. apply in_rmap_iff in Y as (x&X&->).
   apply in_map,(proj1 (pick_support73 i Z)),X.
Qed.
Lemma clean_detail73 i j t k C : clean_plan73 i j (t,k,C)=true ->
 NoDup (points_pair73 i t) /\ incl (points_pair73 i t) (seq 0 13) /\ NoDup (rhs73 j t).
Proof.
 intro V. unfold clean_plan73 in V;cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as (((D&B)&N)&_).
 split;[apply nodupb_NoDup,D|]. split;[|apply nodup_masks73,N].
 intros x X;rewrite forallb_forall in B;specialize (B x X).
 apply Nat.ltb_lt in B;apply in_seq;lia.
Qed.

Theorem assembled73 F R a b i j g h u v p q t k C :
 valid_index73 i -> valid_index73 j -> width73 j=6 ->
 Tolls.names (singletons F R a) (pick73 i) g h ->
 Tolls.names (singletons F R b) (pick73 j) u v ->
 reversible73 i p=true -> reversible73 j q=true ->
 action73 p q t=overlap73 i h u -> clean_plan73 i j (t,k,C)=true ->
 linked73 F R a b i j t (joint73 p q g u).
Proof.
 intros VI VJ WJ A B P Q Y T.
 destruct (named_external73 _ _ _ _ _ _ VI A) as (X&M).
 destruct (named_external73 _ _ _ _ _ _ VJ B) as (W&_).
 destruct (clean_detail73 _ _ _ _ _ T) as (D&I&N).
 pose proof (joint_second73 _ _ _ _ _ _ _ _ _ _ WJ P Q T Y (proj1 A) (proj1 (proj2 A))) as E.
 pose proof (simultaneous73 _ _ _ _ _ _ _ _ _ _ _ WJ P Q T Y
   (proj1 A) (proj1 (proj2 A)) (proj1 B)) as J.
 assert (Z:Disjoint R (rmap (joint73 p q g u) (points_pair73 i t))).
 { intros z Z1 Z2;apply in_rmap_iff in Z2 as (x&O&->).
   destruct (union_labels73 _ _ _ _ _ WJ T _ O) as [K|(y&K&->&H)].
   - rewrite (joint_first73 i j _ _ _ _ WJ) in Z1 by auto. apply (X _ (proj1 (inv_info73 _ _ _ P K)) Z1).
   - assert (V:fresh73 t y=7+y) by (unfold fresh73;rewrite H;auto).
     rewrite <-V,E in Z1 by auto. apply (W _ (proj1 (proj2 (inv_info73 _ _ y Q ltac:(lia)))) Z1). }
 split;[unfold coords73;auto|]. split.
 - assert (V:lhs73 i=images73 (fun x=>x) (design_pair73 i)).
   { unfold images73,lhs73;apply map_ext;intro r;rewrite map_id;reflexivity. }
   rewrite V. apply (rep_from73 _ _ _ _ _ _ _ _ _ (side73 p) VI A).
   + unfold reversible73 in P;rewrite !andb_true_iff in P;tauto.
   + intros x X1;apply in_app_iff;left;apply in_base73,X1.
   + apply (joint_first73 i j _ _ _ _ WJ).
   + rewrite <-V. apply distinct_lhs73,VI.
 - split.
   + apply (rep_from73 _ _ _ _ _ _ _ _ _ (prev73 q) VJ B).
     * unfold reversible73 in Q;apply andb_true_iff in Q;tauto.
     * intros x K;apply (proj2 (clean_side73 _ _ _ _ _ x T ltac:(lia))).
     * rewrite WJ;exact E.
     * exact N.
   + intros x K;apply M,in_rmap_iff in K as (y&V&->).
     apply in_base73 in V. destruct (inv_info73 _ _ _ P V) as (_&S&H&_).
     apply in_rmap_iff;exists (prev73 p y);split.
     * apply in_app_iff;left;apply in_base73;auto.
     * rewrite (joint_first73 i j _ _ _ _ WJ),H by auto;auto.
Qed.
