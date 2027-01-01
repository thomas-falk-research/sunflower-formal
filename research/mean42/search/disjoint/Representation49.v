Require Export SharedNames49.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma nodup_masks49 g : distinct_masks49 g=true -> NoDup g.
Proof.
 intro V;unfold distinct_masks49 in V;apply Nat.eqb_eq in V.
 apply (Permutation_NoDup (l:=nodup N.eq_dec g));[|apply NoDup_nodup].
 apply NoDup_Permutation_bis;[apply NoDup_nodup|lia|].
 intros t T;apply nodup_In in T;auto.
Qed.
Lemma in_design49 b r : In r (design_pair49 b) -> incl r six49.
Proof.
 assert (H:forallb (fun t=>containsb t six49) (design_pair49 b)=true)
   by (destruct b;vm_compute;reflexivity).
 rewrite forallb_forall in H;intro I;apply containsb_true_iff,H,I.
Qed.

Lemma rep_from49 F R a L f b g h (src idx:nat->nat) :
 Tolls.names (singletons F R a) (pick49 b) g h ->
 forallb (fun r=>existsb (seteqf (map idx r)) (fam (pick49 b))) (design_pair49 b)=true ->
 (forall x,x<6 -> In (src x) L) ->
 (forall x,x<6 -> f (src x)=g (idx x)) ->
 NoDup (images49 src (design_pair49 b)) ->
 represents49 F R a f L (images49 src (design_pair49 b)).
Proof.
 intros (_&_&_&D) H I J N. split;[exact N|].
 intros t T;apply in_map_iff in T as (r&<-&K).
 pose proof (in_design49 _ _ K) as X.
 rewrite forallb_forall in H;specialize (H _ K);apply existsb_exists in H as (s&S&E).
 apply seteqf_correct in E.
 destruct (D _ (in_map (rmap g) _ _ S)) as (u&U&V).
 split.
 - intros x Y. rewrite bit_in49 in Y;apply in_map_iff in Y as (y&<-&A).
   apply I,in_six49,X,A.
 - exists u;split;auto. eapply SetEq_trans;[|exact V].
   split;intros x Y;apply in_rmap_iff in Y as (y&Y&->).
   + rewrite bit_in49 in Y;apply in_map_iff in Y as (z&<-&W).
     rewrite J by (apply in_six49,X,W). apply in_map,(proj1 E),in_map,W.
   + apply (proj2 E) in Y;apply in_map_iff in Y as (z&<-&W).
     rewrite <-J by (apply in_six49,X,W). apply in_map;rewrite bit_in49;apply in_map,W.
Qed.

Lemma named_external49 F R a i g h :
 Tolls.names (singletons F R a) (pick49 i) g h ->
 (forall x,x<6 -> ~In (g x) R) /\ incl (supp F R a) (rmap g six49).
Proof.
 intro N;pose proof (is_support _ _ _ _ N) as D.
 split.
 - intros x X Y.
   assert (A:In (g x) (supp F R a)).
   { apply (proj2 D),in_map,(proj2 (pick_support49 i)),in_six49,X. }
   apply in_points in A as (r&I&J);exact (proj1 (restore F R a r
     ltac:(exists r;split;auto using SetEq_refl)) _ Y J).
 - intros y Y. apply (proj1 D) in Y. apply in_rmap_iff in Y as (x&X&->).
   apply in_map,(proj1 (pick_support49 i)),X.
Qed.
Lemma clean_detail49 j t k C : clean_plan49 j (t,k,C)=true ->
 NoDup (points_pair49 t) /\ incl (points_pair49 t) (seq 0 12) /\ NoDup (rhs49 j t).
Proof.
 intro V. unfold clean_plan49 in V;cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as (((D&B)&N)&_).
 split;[apply nodupb_NoDup,D|]. split;[|apply nodup_masks49,N].
 intros x X;rewrite forallb_forall in B;specialize (B x X).
 apply Nat.ltb_lt in B;apply in_seq;lia.
Qed.

Theorem assembled49 F R a b i j g h u v p q t k C :
 Tolls.names (singletons F R a) (pick49 i) g h ->
 Tolls.names (singletons F R b) (pick49 j) u v ->
 reversible49 i p=true -> reversible49 j q=true ->
 action49 p q t=overlap49 h u -> clean_plan49 j (t,k,C)=true ->
 linked49 F R a b i j t (joint49 p q g u).
Proof.
 intros A B P Q Y T.
 destruct (named_external49 _ _ _ _ _ _ A) as (X&M).
 destruct (named_external49 _ _ _ _ _ _ B) as (W&_).
 destruct (clean_detail49 _ _ _ _ T) as (D&I&N).
 pose proof (joint_second49 _ _ _ _ _ _ _ _ _ _ P Q T Y (proj1 A) (proj1 (proj2 A))) as E.
 pose proof (simultaneous49 _ _ _ _ _ _ _ _ _ _ _ P Q T Y
   (proj1 A) (proj1 (proj2 A)) (proj1 B)) as J.
 assert (Z:Disjoint R (rmap (joint49 p q g u) (points_pair49 t))).
 { intros z Z1 Z2;apply in_rmap_iff in Z2 as (x&O&->).
   destruct (union_labels49 _ _ _ _ T _ O) as [K|(y&K&->&H)].
   - rewrite joint_first49 in Z1 by auto. apply (X _ (proj1 (inv_info49 _ _ _ P K)) Z1).
   - assert (V:fresh49 t y=6+y) by (unfold fresh49;rewrite H;auto).
     rewrite <-V,E in Z1 by auto. apply (W _ (proj1 (proj2 (inv_info49 _ _ _ Q K))) Z1). }
 split;[unfold coords49;auto|]. split.
 - assert (V:lhs49 i=images49 (fun x=>x) (design_pair49 i)).
   { unfold images49,lhs49;apply map_ext;intro r;rewrite map_id;reflexivity. }
   rewrite V. apply (rep_from49 _ _ _ _ _ _ _ _ _ (side49 p) A).
   + unfold reversible49 in P;rewrite !andb_true_iff in P;tauto.
   + intros x X1;apply in_app_iff;left;apply in_six49,X1.
   + apply joint_first49.
   + rewrite <-V. apply nodup_masks49;destruct i;vm_compute;reflexivity.
 - split.
   + apply (rep_from49 _ _ _ _ _ _ _ _ _ (prev49 q) B).
     * unfold reversible49 in Q;apply andb_true_iff in Q;tauto.
     * intros x K;apply (proj2 (clean_side49 _ _ _ _ _ T K)).
     * exact E.
     * exact N.
   + intros x K;apply M,in_rmap_iff in K as (y&V&->).
     apply in_six49 in V. destruct (inv_info49 _ _ _ P V) as (_&S&H&_).
     apply in_rmap_iff;exists (prev49 p y);split.
     * apply in_app_iff;left;apply in_six49;auto.
     * rewrite joint_first49,H by auto;auto.
Qed.
