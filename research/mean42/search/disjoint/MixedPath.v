(** Mixed cut and corner lemma supplied by the external review of cc78dc1e,
    replayed with the final corrections in the review transcript. *)
Require Export SparsePath.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

(* 1. Generalized mixed-(kP, kQ) SparsePath *)
Definition cheap_k (k : Z) (P B : Family) :=
  filter (fun b => Z.leb (mass (Meeting b P)) k) B.

Lemma cheap_k_point k B P x : In x (points (cheap_k k P B)) ->
  exists b, In x b /\ mass (Meeting b P) <= k.
Proof.
  intro I. apply in_points in I as (b&H&X). apply filter_In in H as [_ H].
  exists b; split; auto; apply Z.leb_le, H.
Qed.

Lemma sparse_upper_k k P A B r :
  0 <= k -> joined80 P A -> 11 + 3 * k <= mass P -> In r A ->
  (length (inter r (points (cheap_k k P B))) <= 2)%nat.
Proof.
  intros Hk J L R.
  pose proof (member_size _ _ (left80 _ _ (rev80 _ _ J)) _ R) as [M N].
  set (S := points (cheap_k k P B)).
  destruct (inter r S) as [|x [|y [|z l]]] eqn:W; try (simpl; lia).
  assert (T : NoDup [x; y; z]).
  { pose proof (inter_NoDup S N) as U. rewrite W in U.
    apply (NoDup_app_remove_r _ l); exact U. }
  assert (I : incl [x; y; z] (inter r S)) by (rewrite W; intros t; cbn [In]; tauto).
  assert (C : incl [x; y; z] S) by (intros t V; apply I, in_inter_iff in V; tauto).
  destruct (cheap_k_point k B P x (C _ ltac:(left; auto))) as (b&X&H).
  destruct (cheap_k_point k B P y (C _ ltac:(right; left; auto))) as (c&Y&K).
  destruct (cheap_k_point k B P z (C _ ltac:(right; right; left; auto))) as (d&Z&O).
  set (U := isolated P [b; c; d]).
  assert (D : 11 <= mass U).
  { pose proof (clean_count P [b; c; d]) as E. rewrite lack_flip in E.
    change (mass P <= mass U + (mass (Meeting b P) + (mass (Meeting c P) + (mass (Meeting d P) + 0)))) in E; lia. }
  pose proof (self79 _ (left80 _ _ (rev80 _ _ J))) as A1.
  assert (F : part80 U P) by (apply subfilter79, (left80 _ _ J)).
  pose proof (touch_twice _ _ r (keep80 _ _ _ _ (rev80 _ _ J) A1 F) R ltac:(unfold mass in D; lia)) as V.
  assert (ND : NoDup ([x; y; z] ++ inter r (points U))).
  { apply cat_nodup; auto using inter_NoDup. intros t G E.
    apply in_inter_iff in E as [_ E]; apply in_points in E as (p&P1&P2).
    apply iso_spec in P1 as [_ P1]. destruct G as [<-|[<-|[<-|[]]]].
    - apply (P1 b ltac:(left; auto) x); auto.
    - apply (P1 c ltac:(right; left; auto) y); auto.
    - apply (P1 d ltac:(right; right; left; auto) z); auto. }
  pose proof (NoDup_incl_length ND (incl_app (incl_tran I (inter_Subset_l r S))
        (inter_Subset_l r (points U)))) as G. rewrite app_length in G; cbn [length] in G; lia.
Qed.

Lemma sparse_side_k k P A B C S :
  0 <= k -> joined80 P A -> 11 + 3 * k <= mass P ->
  incl C A -> joined80 C (cheap_k k P B) -> 11 <= mass (cheap_k k P B) ->
  (forall t, In t S <-> In t (points C) /\ In t (points (cheap_k k P B))) -> side_two C S.
Proof.
  intros Hk H L I J M E r R. pose proof (sparse_upper_k k _ _ B _ Hk H L (I _ R)) as X.
  pose proof (touch_twice _ _ _ J R ltac:(unfold mass, row in *; lia)).
  assert (V : Permutation (inter r S) (inter r (points (cheap_k k P B)))).
  { destruct (member_size _ _ (left80 _ _ J) _ R) as [_ N].
    apply NoDup_Permutation; auto using inter_NoDup. intro t; rewrite !in_inter_iff, E.
    pose proof (member_Subset_points C r R t); tauto. }
  rewrite (Permutation_length V); lia.
Qed.

Theorem sparse_path_k kP kQ P A B Q :
  0 <= kP -> 0 <= kQ ->
  joined80 P A -> joined80 A B -> joined80 B Q ->
  11 + 3 * kP <= mass P -> 11 + 3 * kQ <= mass Q ->
  11 <= mass (cheap_k kQ Q A) -> 11 <= mass (cheap_k kP P B) -> False.
Proof.
  intros HkP HkQ H J K M N X Y.
  assert (U : part80 (cheap_k kQ Q A) A) by (apply subfilter79, (left80 _ _ J)).
  assert (V : part80 (cheap_k kP P B) B) by (apply subfilter79, (left80 _ _ K)).
  pose proof (keep80 _ _ _ _ J U V) as L.
  set (S := inter (points (cheap_k kQ Q A)) (points (cheap_k kP P B))).
  assert (E : forall t, In t S <-> In t (points (cheap_k kQ Q A)) /\ In t (points (cheap_k kP P B)))
    by (intro; apply in_inter_iff).
  pose proof (sparse_side_k kP _ _ _ _ _ HkP H M (proj2 U) L Y E) as R.
  pose proof (sparse_side_k kQ _ _ _ _ S HkQ (rev80 _ _ K) N (proj2 V) (rev80 _ _ L) X
    ltac:(intro t; rewrite E; tauto)) as T.
  pose proof (shared_support_cap _ _ _ L R T ltac:(apply inter_NoDup, points_NoDup) E).
  unfold mass, row in *; lia.
Qed.

Lemma k_meetings k P B : 0 <= k -> (k + 1) * (mass B - mass (cheap_k k P B)) <= lack B P.
Proof.
  intro Hk. unfold cheap_k, lack. induction B as [|b B IH]; unfold mass in *; cbn [filter length tally] in *; [lia|].
  destruct (Z.leb_spec (Z.of_nat (length (Meeting b P))) k); cbn [length]; nia.
Qed.

Theorem sparse_cut_k kP kQ P A B Q :
  0 <= kP -> 0 <= kQ ->
  joined80 P A -> joined80 A B -> joined80 B Q ->
  11 + 3 * kP <= mass P -> 11 + 3 * kQ <= mass Q ->
  (kP + 1) * (mass B - 10) <= lack P B \/ (kQ + 1) * (mass A - 10) <= lack A Q.
Proof.
  intros HkP HkQ H J K M N.
  pose proof (k_meetings kP P B HkP); pose proof (k_meetings kQ Q A HkQ).
  rewrite (lack_flip B P) in *.
  destruct (Z_le_gt_dec 11 (mass (cheap_k kQ Q A))) as [HQ|HQ].
  - destruct (Z_le_gt_dec 11 (mass (cheap_k kP P B))) as [HP|HP].
    + exfalso; exact (sparse_path_k kP kQ _ _ _ _ HkP HkQ H J K M N HQ HP).
    + left; nia.
  - right; nia.
Qed.

(* 2. Six-vertex corner non-independence for any n < 3 * delta (no iota bound needed!) *)
Theorem no_independent_corners F delta a b c d :
  Regular 4 F ->
  (forall v, In v F -> delta <= mass (miss v F)) ->
  mass F < 3 * delta ->
  In a F -> In b F -> In c F -> In d F ->
  apart80 F a b -> apart80 F c d ->
  ~apart80 F a c -> ~apart80 F b d ->
  ~Intersecting (filter (inside4 a b c d) F).
Proof.
  intros U Hdeg Hn A B C D ab cd nac nbd Hind.
  destruct (ap_dec F a c) as [H|(u&Hu&Hau&Hcu)]; [contradiction|].
  destruct (ap_dec F b d) as [H|(v&Hv&Hbv&Hdv)]; [contradiction|].
  assert (HuS : In u (filter (inside4 a b c d) F)).
  { apply filter_In; split; [exact Hu|]. unfold inside4.
    apply adj_one in Hau, Hcu. rewrite <- disjointb_correct in Hau, Hcu.
    rewrite Hau, Hcu; reflexivity. }
  assert (HvS : In v (filter (inside4 a b c d) F)).
  { apply filter_In; split; [exact Hv|]. unfold inside4.
    apply adj_one in Hbv, Hdv. rewrite <- disjointb_correct in Hbv, Hdv.
    rewrite Hbv, Hdv, !Bool.orb_true_r; reflexivity. }
  assert (Hsum : tally (fun x => adj a x + adj b x + adj c x + adj d x + adj u x + adj v x) F <= mass F * 2).
  { apply sum_below; intros x Hx.
    pose proof (ab x Hx) as Hab. pose proof (cd x Hx) as Hcd.
    pose proof (adj01 a x); pose proof (adj01 b x); pose proof (adj01 c x);
    pose proof (adj01 d x); pose proof (adj01 u x); pose proof (adj01 v x).
    pose proof (adj_edge _ _ _ _ U Hx A Hu (proj1 (adj_one a u) Hau)).
    pose proof (adj_edge _ _ _ _ U Hx C Hu (proj1 (adj_one c u) Hcu)).
    pose proof (adj_edge _ _ _ _ U Hx B Hv (proj1 (adj_one b v) Hbv)).
    pose proof (adj_edge _ _ _ _ U Hx D Hv (proj1 (adj_one d v) Hdv)).
    destruct (Z.eq_dec (adj a x + adj b x) 1) as [E1|E1];
    destruct (Z.eq_dec (adj c x + adj d x) 1) as [E2|E2]; try lia.
    assert (HxS : In x (filter (inside4 a b c d) F)).
    { apply filter_In; split; [exact Hx|]. unfold inside4, adj, Pentagon.bit in *.
      destruct (disjointb a x), (disjointb b x), (disjointb c x), (disjointb d x); simpl in *; try reflexivity; lia. }
    assert (Hux : adj u x = 0).
    { pose proof (Hind u x HuS HxS). unfold adj, Pentagon.bit in *.
      destruct (disjointb u x) eqn:E; auto. apply disjointb_correct in E; contradiction. }
    assert (Hvx : adj v x = 0).
    { pose proof (Hind v x HvS HxS). unfold adj, Pentagon.bit in *.
      destruct (disjointb v x) eqn:E; auto. apply disjointb_correct in E; contradiction. }
    lia. }
  rewrite !linear_add, !count_adj in Hsum.
  pose proof (Hdeg a A); pose proof (Hdeg b B); pose proof (Hdeg c C);
  pose proof (Hdeg d D); pose proof (Hdeg u Hu); pose proof (Hdeg v Hv).
  lia.
Qed.
