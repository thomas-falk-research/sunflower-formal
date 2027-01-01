Require Export LiftOrbit49.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition overlap49 (h g:nat->nat) := map (fun x=>Nat.min 6 (h (g x))) six49.

Lemma overlap_matching49 h g : (forall x y:nat,h x=h y -> x=y) ->
 (forall x y:nat,g x=g y -> x=y) -> matching49 (overlap49 h g).
Proof.
 intros H G;unfold matching49,overlap49;split;[rewrite map_length;reflexivity|].
 split;[intros x X;apply in_map_iff in X as (y&<-&_);lia|].
 assert (N:NoDup six49) by (change (NoDup (seq 0 6));apply seq_NoDup).
 induction N;[constructor|]. cbn [map filter].
 destruct (Nat.min 6 (h (g x))<?6) eqn:E;auto.
 constructor;auto. intro I;apply filter_In in I as (I&_).
 apply in_map_iff in I as (y&K&J). apply Nat.ltb_lt in E.
 assert (x=y) by (apply G,H;lia). subst;auto.
Qed.
Lemma inv_info49 i p x : reversible49 i p=true -> x<6 ->
 side49 p x<6 /\ prev49 p x<6 /\
 side49 p (prev49 p x)=x /\ prev49 p (side49 p x)=x.
Proof.
 unfold reversible49;rewrite !andb_true_iff;intros ((D&K)&_) X.
 rewrite forallb_forall in K;specialize (K _ (proj2 (in_six49 _) X)).
 rewrite !andb_true_iff,!Nat.ltb_lt,!Nat.eqb_eq in K;tauto.
Qed.
Lemma inv_len49 i p : reversible49 i p=true -> length p=6.
Proof.
 unfold reversible49;rewrite !andb_true_iff,Nat.eqb_eq;tauto.
Qed.
Lemma overlap_at49 h g x : x<6 ->
 side49 (overlap49 h g) x=Nat.min 6 (h (g x)).
Proof.
 unfold side49,overlap49;simpl. destruct x as [|[|[|[|[|[|x]]]]]];intro V;try lia;auto.
Qed.
Lemma clean_side49 j t k C y : clean_plan49 j (t,k,C)=true -> y<6 ->
 side49 t y<=6 /\ In (fresh49 t y) (points_pair49 t).
Proof.
 unfold clean_plan49;cbv zeta;intros V W. apply andb_true_iff in V as (_&V).
 rewrite forallb_forall in V;specialize (V _ (proj2 (in_six49 _) W)).
 rewrite andb_true_iff,Nat.leb_le,memb_true_iff in V;exact V.
Qed.
Lemma act_at49 p q t x : x<length q ->
 side49 (action49 p q t) x=side49 p (side49 t (side49 q x)).
Proof.
 intro X. unfold action49,side49. rewrite (nth_indep _ _ (side49 p (side49 t 6))) by (rewrite map_length;lia).
 exact (map_nth (fun i=>side49 p (side49 t i)) q 6 x).
Qed.

Section Shared.
Variables (i j:bool) (p q t:line49) (k:PairOrbit49.task49) (C:list N)
 (g h u v:nat->nat).
Hypotheses (P:reversible49 i p=true) (Q:reversible49 j q=true)
 (T:clean_plan49 j (t,k,C)=true) (Y:action49 p q t=overlap49 h u)
 (G:forall x,h (g x)=x) (H:forall x,g (h x)=x) (U:forall x,v (u x)=x).

Lemma shared_index49 x y : x<6 -> y<6 ->
 (g (side49 p x)=u (prev49 q y) <-> side49 t y=x).
Proof.
 intros X W.
 destruct (inv_info49 _ _ _ P X) as (M&_&_&A).
 destruct (inv_info49 _ _ _ Q W) as (_&N&B&_).
 pose proof (act_at49 p q t (prev49 q y) ltac:(rewrite (inv_len49 _ _ Q);auto)) as D.
 rewrite Y,(overlap_at49 _ _ _ N),B in D.
 pose proof (proj1 (clean_side49 _ _ _ _ _ T W)) as K.
 split.
 - intro O;rewrite <-O,G,Nat.min_r in D by lia.
   destruct (lt_dec (side49 t y) 6) as [R|R].
   + rewrite D in A. exact (eq_trans (eq_sym (proj2 (proj2 (proj2 (inv_info49 _ _ _ P R))))) A).
   + assert (S:side49 p (side49 t y)=6).
     { unfold side49 at 1;apply nth_overflow;rewrite (inv_len49 _ _ P);lia. }
     lia.
 - intro E. rewrite E in D.
   assert (R:side49 p x=h (u (prev49 q y))) by lia.
   rewrite R,H;auto.
Qed.

Definition joint49 x := if x<?6 then g (side49 p x) else u (prev49 q (x-6)).
Lemma joint_first49 x : x<6 -> joint49 x=g (side49 p x).
Proof. intro X;unfold joint49;rewrite (proj2 (Nat.ltb_lt _ _) X);auto. Qed.
Lemma joint_second49 y : y<6 -> joint49 (fresh49 t y)=u (prev49 q y).
Proof.
 intro W;pose proof (proj1 (clean_side49 _ _ _ _ _ T W)) as V.
 unfold fresh49;destruct (side49 t y=?6) eqn:D.
 - unfold joint49. rewrite (proj2 (Nat.ltb_ge (6+y) 6) ltac:(lia)). replace (6+y-6) with y by lia;auto.
 - apply Nat.eqb_neq in D. rewrite joint_first49 by lia.
   apply (shared_index49 (side49 t y) y ltac:(lia) W);auto.
Qed.
Lemma union_labels49 z : In z (points_pair49 t) ->
 z<6 \/ (exists y, y<6 /\ z=6+y /\ side49 t y=6).
Proof.
 unfold points_pair49;rewrite in_app_iff,in_six49.
 intros [X|X];[auto|right]. apply filter_In in X as (E&B);apply Nat.leb_le in B.
 apply in_map_iff in E as (y&<-&W);apply in_six49 in W.
 pose proof (proj1 (clean_side49 _ _ _ _ _ T W)).
 unfold fresh49 in *. destruct (side49 t y=?6) eqn:M;[apply Nat.eqb_eq in M;exists y;auto|].
 apply Nat.eqb_neq in M;lia.
Qed.
Lemma separate49 x y : x<6 -> y<6 -> side49 t y=6 -> joint49 x<>joint49 (6+y).
Proof.
 intros X W E. assert (K:fresh49 t y=6+y) by (unfold fresh49;rewrite E;auto).
 rewrite <-K,(joint_first49 _ X),(joint_second49 _ W),(shared_index49 _ _ X W);lia.
Qed.
Lemma simultaneous49 : inject49 joint49 (points_pair49 t).
Proof.
 intros x y X W. destruct (union_labels49 _ X) as [M|(a&A&->&D)],
 (union_labels49 _ W) as [N|(b&B&->&E)].
 - rewrite (joint_first49 _ M),(joint_first49 _ N).
   intro K;apply (f_equal h) in K;rewrite !G in K.
   apply (f_equal (prev49 p)) in K.
   rewrite (proj2 (proj2 (proj2 (inv_info49 _ _ _ P M)))),
           (proj2 (proj2 (proj2 (inv_info49 _ _ _ P N)))) in K;auto.
 - intro K;exfalso;apply (separate49 _ _ M B E K).
 - intro K;exfalso;apply (separate49 _ _ N A D);auto.
 - assert (K:fresh49 t a=6+a) by (unfold fresh49;rewrite D;auto).
   assert (O:fresh49 t b=6+b) by (unfold fresh49;rewrite E;auto).
   rewrite <-K,<-O,(joint_second49 _ A),(joint_second49 _ B).
   intro R;apply (f_equal v) in R;rewrite !U in R.
   apply (f_equal (side49 q)) in R.
   rewrite (proj1 (proj2 (proj2 (inv_info49 _ _ _ Q A)))),
           (proj1 (proj2 (proj2 (inv_info49 _ _ _ Q B)))) in R;subst;auto.
Qed.
End Shared.
