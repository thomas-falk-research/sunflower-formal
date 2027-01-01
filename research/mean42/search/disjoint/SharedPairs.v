(** Extend the projection step to arbitrary group sizes. This leaves
    the archived PathProjection object and its original clients unchanged. *)
Require Export TailCross.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma split_ge11 P A B S : joined80 P A -> joined80 A B ->
 11<=length P -> 11<=length B -> Disjoint (points P) (points B) ->
 (forall t,In t S <-> In t (points A) /\ In t (points B)) -> side_two A S.
Proof.
 intros J K L M D V r I.
 pose proof (touch_twice _ _ _ (rev80 _ _ J) I ltac:(lia)).
 pose proof (touch_twice _ _ _ K I ltac:(lia)).
 destruct (member_size _ _ (proj1 K) r (in_or_app _ _ _ (or_introl I))) as [T N].
 assert (W:NoDup (inter r (points P)++inter r (points B))).
 { apply cat_nodup;auto using inter_NoDup. intros x X Y.
   apply in_inter_iff in X,Y;apply (D x);tauto. }
 pose proof (NoDup_incl_length W (incl_app (inter_Subset_l r (points P)) (inter_Subset_l r (points B)))) as Q.
 assert (X:Permutation (inter r S) (inter r (points B))).
 { apply NoDup_Permutation;auto using inter_NoDup. intro t;rewrite !in_inter_iff,V.
   pose proof (member_Subset_points A r I t);tauto. }
 rewrite (Permutation_length X);rewrite app_length in Q;lia.
Qed.

Lemma skips_ge21 L x : Regular 4 L -> 21<=length L -> exists r,In r L /\ ~In x r.
Proof.
 intros U W. destruct (split_list L (fun r=>~In x r)) as [H|H].
 - intros r _;destruct (in_dec Nat.eq_dec x r);tauto.
 - exact H.
 - assert (I:incl L (starF x L)).
   { intros r R;apply filter_In;split;auto;apply memb_true_iff.
     destruct (in_dec Nat.eq_dec x r);auto;exfalso;apply (H _ R);auto. }
   assert (G:In x (points L)).
   { destruct L as [|r M];[simpl in W;lia|]. apply in_points;exists r;split;[left;auto|].
     pose proof (I r (in_eq _ _)) as E. apply filter_In in E;apply memb_true_iff;tauto. }
   pose proof (all_degrees L U x G) as K. pose proof (NoDup_incl_length (simple _ U) I).
   unfold deg,mass in K;lia.
Qed.
Lemma no_star_ge21 L S : NoDup S -> Regular 4 L -> 21<=length L -> side_two L S ->
 incl S (points L) -> Intersecting (PathProjection.projected L S) -> length S<=4.
Proof.
 intros N U W I V J.
 assert (H:forall r,In r (PathProjection.projected L S) -> length r=2 /\ NoDup r).
 { intros r R;apply cover_rows in R as (a&A&->);split;auto.
   apply inter_NoDup;apply (member_size _ _ U _ A). }
 assert (Y:forall x,exists t,In t (PathProjection.projected L S) /\ ~In x t).
 { intro x;destruct (skips_ge21 _ x U W) as (v&P&Q). exists (inter v S).
   split;[apply cover_rows;exists v;auto|intro R;apply in_inter_iff in R;tauto]. }
 destruct (Y 0) as (a&A&_). destruct (H _ A) as [M _].
 destruct a as [|x [|y [|u l]]];try discriminate.
 destruct (Y x) as (b&B&X). destruct (Y y) as (c&C&Z).
 destruct (meet_witness _ _ (J _ _ B C)) as (z&D&E).
 assert (P:forall r t,In r (PathProjection.projected L S) -> In t r -> t=x \/ t=y \/ t=z).
 { intros r t R K. destruct (meet_witness _ _ (J _ _ A R)) as (i&[<-|[<-|[]]]&G).
   - destruct (meet_witness _ _ (J _ _ B R)) as (j&Q&T).
     assert (L1:In y b) by (destruct (meet_witness _ _ (J _ _ A B)) as (p&[<-|[<-|[]]]&O);tauto).
     destruct (pair_either _ _ _ (proj1 (H _ R)) G T ltac:(congruence) t K) as [F|F];[auto|subst t].
     right;apply (pair_either _ _ _ (proj1 (H _ B)) L1 D ltac:(congruence) j Q).
   - destruct (meet_witness _ _ (J _ _ C R)) as (j&Q&T).
     assert (L1:In x c) by (destruct (meet_witness _ _ (J _ _ A C)) as (p&[<-|[<-|[]]]&O);tauto).
     destruct (pair_either _ _ _ (proj1 (H _ R)) G T ltac:(congruence) t K) as [F|F];[auto|subst t].
     destruct (pair_either _ _ _ (proj1 (H _ C)) L1 E ltac:(congruence) j Q);auto. }
 assert (G:incl S [x;y;z]).
 { intros t T;destruct (proj1 (in_points _ _) (V _ T)) as (r&R&K).
   assert (P1:In (inter r S) (PathProjection.projected L S)) by (apply cover_rows;exists r;auto).
   specialize (P _ _ P1 (proj2 (in_inter_iff _ _ _) (conj K T)));simpl;intuition congruence. }
 pose proof (NoDup_incl_length N G);simpl in *;lia.
Qed.

Theorem shared_support_cap A B S : joined80 A B -> side_two A S -> side_two B S ->
 NoDup S -> (forall t,In t S <-> In t (points A) /\ In t (points B)) ->
 length A+length B<=20.
Proof.
 intros J X Y N V. destruct (le_dec (length A+length B) 20);auto.
 pose proof (cross_meets _ _ _ J V) as R.
 assert (T:side_two (A++B) S) by (intros r I;apply in_app_iff in I as [I|I];auto).
 assert (L:length S<=4).
 { destruct (pair_or_stable (PathProjection.projected A S)) as [M|(a&b&I&G&W)].
   2:{ exact (tiny_union _ _ _ N X Y (fun x H=>proj2 (proj1 (V x) H)) R a b I G W). }
   destruct (pair_or_stable (PathProjection.projected B S)) as [M'|(a&b&I&G&W)].
   2:{ exact (tiny_union _ _ _ N Y X (fun x H=>proj1 (proj1 (V x) H))
            (fun y x Y1 X1 L=>R x y X1 Y1 (@Disjoint_sym y x L)) a b I G W). }
   apply (no_star_ge21 _ _ N (proj1 J) ltac:(rewrite app_length;lia) T).
   + intros x I. destruct (proj1 (in_points _ _) (proj1 (proj1 (V _) I))) as (v&Z&L).
     apply in_points;exists v;split;auto;apply in_app_iff;auto.
   + unfold PathProjection.projected;rewrite map_app. intros a b I G;apply in_app_iff in I,G.
     destruct I,G;unfold PathProjection.projected in *;auto;intro L;apply (R b a);auto using Disjoint_sym. }
 destruct (pad80 _ N L) as (a&b&c&d&W&I).
 assert (H:NoDup [a;c;b;d] /\ NoDup [a;d;b;c]).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   simpl in *;split;repeat constructor;simpl;intuition congruence. }
 destruct J as [U K].
 pose proof (complementary_six _ _ _ _ _ _ U K T W).
 pose proof (complementary_six _ _ _ _ _ _ U K T (proj1 H)).
 pose proof (complementary_six _ _ _ _ _ _ U K T (proj2 H)).
 pose proof (bucket_cover _ _ _ _ _ _ U T W I) as Q. rewrite app_length in Q. lia.
Qed.

Theorem no_path_ge11 P A B Q :
 joined80 P A -> joined80 A B -> joined80 B Q ->
 11<=length P -> 11<=length A -> 11<=length B -> 11<=length Q ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) -> False.
Proof.
 intros H J K LP LA LB LQ D E.
 set (S:=inter (points A) (points B)).
 assert (V:forall t,In t S <-> In t (points A) /\ In t (points B)) by (intro;apply in_inter_iff).
 pose proof (split_ge11 _ _ _ _ H J LP LB D V) as X.
 pose proof (split_ge11 _ _ _ S (rev80 _ _ K) (rev80 _ _ J) LQ LA E
              ltac:(intro t;rewrite V;tauto)) as Y.
 pose proof (shared_support_cap _ _ _ J X Y ltac:(apply inter_NoDup,points_NoDup) V);lia.
Qed.

(** The external reviewer's 23-row case. *)
Corollary no_path_11_11_12_11 P A B Q :
 joined80 P A -> joined80 A B -> joined80 B Q ->
 length P=11 -> length A=11 -> length B=12 -> length Q=11 ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) -> False.
Proof.
 intros H J K LP LA LB LQ D E. eapply (no_path_ge11 _ _ _ _ H J K);auto;lia.
Qed.
