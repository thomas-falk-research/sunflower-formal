Require Export LiftOrbit73.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition mark73 i n := if n<?width73 i then n else 7.
Definition overlap73 i (h g:nat->nat) := map (fun x=>mark73 i (h (g x))) six73.

Lemma mark_ok73 i n : (mark73 i n=n /\ n<width73 i) \/ (mark73 i n=7 /\ width73 i<=n).
Proof. unfold mark73;destruct (Nat.ltb_spec n (width73 i));auto. Qed.
Lemma overlap_matching73 i h g : (forall x y:nat,h x=h y -> x=y) ->
 (forall x y:nat,g x=g y -> x=y) -> matching73 i (overlap73 i h g).
Proof.
 intros H G;unfold matching73,overlap73;split;[rewrite map_length;reflexivity|].
 split.
 - intros x X;apply in_map_iff in X as (y&<-&_);pose proof (mark_ok73 i (h (g y)));lia.
 - assert (N:NoDup six73) by (change (NoDup (seq 0 6));apply seq_NoDup).
   induction N;[constructor|]. cbn [map filter].
   destruct (mark73 i (h (g x))<?7) eqn:E;auto.
   constructor;auto. intro I;apply filter_In in I as (I&_).
   apply in_map_iff in I as (y&K&J). apply Nat.ltb_lt in E.
   pose proof (mark_ok73 i (h (g y)));pose proof (mark_ok73 i (h (g x))).
   assert (x=y) by (apply G,H;lia). subst;auto.
Qed.
Lemma inv_info73 i p x : reversible73 i p=true -> x<width73 i ->
 side73 p x<width73 i /\ prev73 p x<width73 i /\
 side73 p (prev73 p x)=x /\ prev73 p (side73 p x)=x.
Proof.
 unfold reversible73;rewrite !andb_true_iff;intros ((D&K)&_) X.
 rewrite forallb_forall in K;specialize (K _ (proj2 (in_base73 _ _) X)).
 rewrite !andb_true_iff,!Nat.ltb_lt,!Nat.eqb_eq in K;tauto.
Qed.
Lemma inv_len73 i p : reversible73 i p=true -> length p=width73 i.
Proof.
 unfold reversible73;rewrite !andb_true_iff,Nat.eqb_eq;tauto.
Qed.
Lemma overlap_at73 i h g x : x<6 ->
 side73 (overlap73 i h g) x=mark73 i (h (g x)).
Proof.
 unfold side73,overlap73;simpl. destruct x as [|[|[|[|[|[|x]]]]]];intro V;try lia;auto.
Qed.
Lemma clean_side73 i j t k C y : clean_plan73 i j (t,k,C)=true -> y<6 ->
 (side73 t y<width73 i \/ side73 t y=7) /\ In (fresh73 t y) (points_pair73 i t).
Proof.
 unfold clean_plan73;cbv zeta;intros V W. apply andb_true_iff in V as (_&V).
 rewrite forallb_forall in V;specialize (V _ (proj2 (in_six73 _) W)).
 rewrite andb_true_iff,orb_true_iff,Nat.ltb_lt,Nat.eqb_eq,memb_true_iff in V;exact V.
Qed.
Lemma act_at73 p q t x : x<length q ->
 side73 (action73 p q t) x=side73 p (side73 t (side73 q x)).
Proof.
 intro X. unfold action73,side73. rewrite (nth_indep _ _ (side73 p (side73 t 7))) by (rewrite map_length;lia).
 exact (map_nth (fun i=>side73 p (side73 t i)) q 7 x).
Qed.

Section Shared.
Variables (i j:nat) (p q t:line73) (k:PairOrbit73.task73) (C:list N)
 (g h u v:nat->nat).
Hypotheses (WJ:width73 j=6) (P:reversible73 i p=true) (Q:reversible73 j q=true)
 (T:clean_plan73 i j (t,k,C)=true) (Y:action73 p q t=overlap73 i h u)
 (G:forall x,h (g x)=x) (H:forall x,g (h x)=x) (U:forall x,v (u x)=x).

Lemma shared_index73 x y : x<width73 i -> y<6 ->
 (g (side73 p x)=u (prev73 q y) <-> side73 t y=x).
Proof.
 intros X W.
 destruct (inv_info73 _ _ _ P X) as (M&_&_&A).
 destruct (inv_info73 _ _ y Q ltac:(lia)) as (_&N&B&_).
 pose proof (act_at73 p q t (prev73 q y) ltac:(rewrite (inv_len73 _ _ Q);auto)) as D.
 rewrite WJ in N.
 rewrite Y,(overlap_at73 _ _ _ _ N),B in D.
 pose proof (width_bound73 i) as WI.
 pose proof (proj1 (clean_side73 _ _ _ _ _ _ T W)) as K.
 split.
 - intro O;rewrite <-O,G in D. pose proof (mark_ok73 i (side73 p x));assert (B1:side73 p x=side73 p (side73 t y)) by lia.
   destruct (lt_dec (side73 t y) (width73 i)) as [R|R].
   + rewrite B1 in A. exact (eq_trans (eq_sym (proj2 (proj2 (proj2 (inv_info73 _ _ _ P R))))) A).
   + assert (S:side73 p (side73 t y)=7).
     { unfold side73 at 1;apply nth_overflow;rewrite (inv_len73 _ _ P);lia. }
     lia.
 - intro E. rewrite E in D.
   pose proof (mark_ok73 i (h (u (prev73 q y)))).
   assert (R:side73 p x=h (u (prev73 q y))) by lia.
   rewrite R,H;auto.
Qed.

Definition joint73 x := if x<?7 then g (side73 p x) else u (prev73 q (x-7)).
Lemma joint_first73 x : x<width73 i -> joint73 x=g (side73 p x).
Proof. intro X;pose proof (width_bound73 i);unfold joint73;rewrite (proj2 (Nat.ltb_lt x 7) ltac:(lia));auto. Qed.
Lemma joint_second73 y : y<6 -> joint73 (fresh73 t y)=u (prev73 q y).
Proof.
 intro W;pose proof (proj1 (clean_side73 _ _ _ _ _ _ T W)) as V.
 unfold fresh73;destruct (side73 t y=?7) eqn:D.
 - unfold joint73. rewrite (proj2 (Nat.ltb_ge (7+y) 7) ltac:(lia)). replace (7+y-7) with y by lia;auto.
 - apply Nat.eqb_neq in D. rewrite joint_first73 by lia.
   apply (shared_index73 (side73 t y) y ltac:(lia) W);auto.
Qed.
Lemma union_labels73 z : In z (points_pair73 i t) ->
 z<width73 i \/ (exists y, y<6 /\ z=7+y /\ side73 t y=7).
Proof.
 unfold points_pair73;rewrite in_app_iff,in_base73.
 intros [X|X];[auto|right]. apply filter_In in X as (E&B);apply Nat.leb_le in B.
 apply in_map_iff in E as (y&<-&W);apply in_six73 in W.
 pose proof (proj1 (clean_side73 _ _ _ _ _ _ T W)).
 unfold fresh73 in *. destruct (side73 t y=?7) eqn:M;[apply Nat.eqb_eq in M;exists y;auto|].
 apply Nat.eqb_neq in M;pose proof (width_bound73 i);lia.
Qed.
Lemma separate73 x y : x<width73 i -> y<6 -> side73 t y=7 -> joint73 x<>joint73 (7+y).
Proof.
 intros X W E. assert (K:fresh73 t y=7+y) by (unfold fresh73;rewrite E;auto).
 rewrite <-K,(joint_first73 _ X),(joint_second73 _ W),(shared_index73 _ _ X W);pose proof (width_bound73 i);lia.
Qed.
Lemma simultaneous73 : inject73 joint73 (points_pair73 i t).
Proof.
 intros x y X W. destruct (union_labels73 _ X) as [M|(a&A&->&D)],
 (union_labels73 _ W) as [N|(b&B&->&E)].
 - rewrite (joint_first73 _ M),(joint_first73 _ N).
   intro K;apply (f_equal h) in K;rewrite !G in K.
   apply (f_equal (prev73 p)) in K.
   rewrite (proj2 (proj2 (proj2 (inv_info73 _ _ _ P M)))),
           (proj2 (proj2 (proj2 (inv_info73 _ _ _ P N)))) in K;auto.
 - intro K;exfalso;apply (separate73 _ _ M B E K).
 - intro K;exfalso;apply (separate73 _ _ N A D);auto.
 - assert (K:fresh73 t a=7+a) by (unfold fresh73;rewrite D;auto).
   assert (O:fresh73 t b=7+b) by (unfold fresh73;rewrite E;auto).
   rewrite <-K,<-O,(joint_second73 _ A),(joint_second73 _ B).
   intro R;apply (f_equal v) in R;rewrite !U in R.
   apply (f_equal (side73 q)) in R.
   rewrite (proj1 (proj2 (proj2 (inv_info73 _ _ _ Q ltac:(rewrite WJ;exact A))))),
           (proj1 (proj2 (proj2 (inv_info73 _ _ _ Q ltac:(rewrite WJ;exact B))))) in R;subst;auto.
Qed.
End Shared.
