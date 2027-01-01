(** The six-point names in PairOrbit49 are local coordinates.
    A trace records only membership in the union of the two supports. *)
Require Export OrbitSound49 Trace76.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma mask_same49 t : mask49 t=rowmask t.
Proof. induction t;[reflexivity|unfold mask49 in *;cbn [map fold_right rowmask];rewrite IHt;reflexivity]. Qed.
Lemma bit_in49 t i : In i (bits (mask49 t)) <-> In i t.
Proof. rewrite mask_same49,in_bits,rowmask_bit,Nat2N.id,inb_iff;tauto. Qed.
Lemma mask_subset49 a b : within49 a b=true <-> Subset (bits a) (bits b).
Proof.
 unfold within49;rewrite N.eqb_eq. split.
 - intros H x J;rewrite in_bits in *;rewrite <-H,N.land_spec in J;apply andb_true_iff in J;tauto.
 - intro H;apply N.bits_inj;intro i;rewrite N.land_spec.
   destruct (N.testbit a i) eqn:E;auto. rewrite <- (N2Nat.id i) in *.
   rewrite (proj1 (in_bits b _) (H _ (proj2 (in_bits a _) E)));auto.
Qed.
Lemma bit_count49 t : incl (bits t) (seq 0 12) -> number49 t=length (bits t).
Proof.
 intro H;apply same_len;[apply NoDup_filter,seq_NoDup|apply bits_NoDup|].
 intro x;rewrite filter_In,<-in_bits. split;[tauto|auto].
Qed.
Lemma all_small49 (p:nat->bool) L k : length (filter p L)<=k ->
 In (mask49 (filter p L)) (small_sets49 k L).
Proof.
 revert k;induction L as [|x L IH];intros [|k] B;try (left;reflexivity).
 - destruct (filter p (x::L));[left;auto|cbn in B;lia].
 - cbn [small_sets49];apply in_app_iff. cbn [filter] in *.
   destruct (p x);[right;apply (in_map (N.lor (bit_pair49 x)) _ (mask49 (filter p L))),IH;cbn in B;lia|left;apply IH,B].
Qed.

Definition inject49 (f:nat->nat) L :=
 forall x y,In x L -> In y L -> f x=f y -> x=y.
Definition project49 f L W := mask49 (pull f W L).
Lemma projected49 f L W x : In x (bits (project49 f L W)) <-> In x L /\ In (f x) W.
Proof. unfold project49;rewrite bit_in49,ipull;tauto. Qed.
Lemma local_nd49 f L : inject49 f L ->
 forall t, incl t L -> NoDup t -> NoDup (rmap f t).
Proof.
 intros J t X N;induction N;[constructor|]. cbn [rmap map];constructor.
 - intro A. apply in_map_iff in A as (y&E&I).
   assert (y=x) by (apply J;auto;apply X;[right|left];auto). subst;contradiction.
 - apply IHN;intros y I;apply X;right;auto.
Qed.
Lemma projected_size49 f L W : inject49 f L -> NoDup L -> incl L (seq 0 12) ->
 number49 (project49 f L W)=length (inter (rmap f L) W).
Proof.
 intros J N I. rewrite bit_count49 by (intros x X;apply projected49 in X;apply I;tauto).
 assert (K:incl (bits (project49 f L W)) L) by (intros x X;apply projected49 in X;tauto).
 rewrite <- (map_length f). apply same_len.
 - apply (local_nd49 _ _ J _ K),bits_NoDup.
 - apply NoDup_filter. apply (local_nd49 _ _ J _ (incl_refl _)),N.
 - intro x;rewrite in_map_iff,in_inter_iff,in_rmap_iff;split.
   + intros (y&<-&X). apply projected49 in X;split;[exists y;tauto|tauto].
   + intros ((y&X&->)&H);exists y;split;[auto|apply projected49;auto].
Qed.

Lemma small_project49 f L W : inject49 f L -> NoDup L -> NoDup W -> length W=4 ->
 In (project49 f L W) (small_sets49 4 L).
Proof.
 intros J N M S;apply all_small49.
 rewrite <- (map_length f),<- S. apply NoDup_incl_length.
 - apply (local_nd49 _ _ J);[intros x X;apply ipull in X;tauto|apply NoDup_filter;auto].
 - intros x X;apply in_map_iff in X as (y&<-&H);apply ipull in H;tauto.
Qed.

Lemma full_project49 f L (W:row) (R:row) :
 inject49 f L -> NoDup L -> incl L (seq 0 12) ->
 Disjoint R (rmap f L) -> ~Disjoint R W -> length W=4 ->
 number49 (project49 f L W)<=3.
Proof.
 intros J N I A B S. rewrite projected_size49;auto.
 destruct (le_dec (length (inter (rmap f L) W)) 3);auto;exfalso.
 assert (E:SetEq (inter (rmap f L) W) W).
 { apply Subset_eq_length_SetEq;[apply NoDup_filter,(local_nd49 _ _ J _ (incl_refl _)),N|
    intros x X;apply in_inter_iff in X;tauto|lia]. }
 apply B. intros x X Y. apply (proj2 E),in_inter_iff in Y. apply (A x X);tauto.
Qed.
Lemma meets_project49 f L W : ~Disjoint (rmap f L) W ->
 negb (N.eqb (project49 f L W) 0)=true.
Proof.
 intros H;apply negb_true_iff,N.eqb_neq;intro E;apply H.
 intros x X Y;apply in_rmap_iff in X as (i&I&->).
 assert (K:In i (bits (project49 f L W))) by (apply projected49;auto).
 rewrite E in K;contradiction.
Qed.
Lemma inter_project49 f L t W : inject49 f L -> incl (bits t) L ->
 SetEq (inter (rmap f (bits t)) W) (rmap f (bits (N.land t (project49 f L W)))).
Proof.
 intros J I;apply equiv;intro x;rewrite in_inter_iff,!in_rmap_iff. split.
 - intros ((y&Y&->)&B). exists y;split;auto.
   rewrite in_bits,N.land_spec,andb_true_iff,<- !in_bits,projected49;auto.
 - intros (y&Y&->). rewrite in_bits,N.land_spec,andb_true_iff,<- !in_bits,projected49 in Y.
   split;[exists y|];tauto.
Qed.
Lemma image_proj49 f L t : inject49 f L -> incl (bits t) L ->
 project49 f L (rmap f (bits t))=t.
Proof.
 intros J I. unfold project49;rewrite mask_same49.
 rewrite <- (mask_bits t) at 2. apply mask_ext.
 intro x;rewrite ipull,in_rmap_iff. split.
 - intros (K&y&Y&E);assert (x=y) by (apply J;auto). subst;auto.
 - intros Y;split;auto;exists x;auto.
Qed.
Lemma some_in49 {A} p (G:list A) : some49 p G=true <-> exists t,In t G /\ p t=true.
Proof.
 induction G as [|t G IH].
 - split;[discriminate|intros (x&[]&_)].
 - cbn [some49]. destruct (p t) eqn:E.
   + split;[intro;exists t;split;[left|];auto|auto].
   + rewrite IH;split.
     * intros (y&Y&H);exists y;split;[right|];auto.
     * intros (y&[<-|Y]&H);[congruence|exists y;auto].
Qed.
