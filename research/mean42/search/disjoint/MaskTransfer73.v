(** The point names in PairOrbit73 are local coordinates.
    A trace records only membership in the union of the two supports. *)
Require Export OrbitSound73 Trace76.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma mask_same73 t : mask73 t=rowmask t.
Proof. induction t;[reflexivity|unfold mask73 in *;cbn [map fold_right rowmask];rewrite IHt;reflexivity]. Qed.
Lemma bit_in73 t i : In i (bits (mask73 t)) <-> In i t.
Proof. rewrite mask_same73,in_bits,rowmask_bit,Nat2N.id,inb_iff;tauto. Qed.
Lemma mask_subset73 a b : within73 a b=true <-> Subset (bits a) (bits b).
Proof.
 unfold within73;rewrite N.eqb_eq. split.
 - intros H x J;rewrite in_bits in *;rewrite <-H,N.land_spec in J;apply andb_true_iff in J;tauto.
 - intro H;apply N.bits_inj;intro i;rewrite N.land_spec.
   destruct (N.testbit a i) eqn:E;auto. rewrite <- (N2Nat.id i) in *.
   rewrite (proj1 (in_bits b _) (H _ (proj2 (in_bits a _) E)));auto.
Qed.
Lemma bit_count73 t : incl (bits t) (seq 0 13) -> number73 t=length (bits t).
Proof.
 intro H;apply same_len;[apply NoDup_filter,seq_NoDup|apply bits_NoDup|].
 intro x;rewrite filter_In,<-in_bits. split;[tauto|auto].
Qed.
Lemma all_small73 (p:nat->bool) L k : length (filter p L)<=k ->
 In (mask73 (filter p L)) (small_sets73 k L).
Proof.
 revert k;induction L as [|x L IH];intros [|k] B;try (left;reflexivity).
 - destruct (filter p (x::L));[left;auto|cbn in B;lia].
 - cbn [small_sets73];apply in_app_iff. cbn [filter] in *.
   destruct (p x);[right;apply (in_map (N.lor (bit_pair73 x)) _ (mask73 (filter p L))),IH;cbn in B;lia|left;apply IH,B].
Qed.

Definition inject73 (f:nat->nat) L :=
 forall x y,In x L -> In y L -> f x=f y -> x=y.
Definition project73 f L W := mask73 (pull f W L).
Lemma projected73 f L W x : In x (bits (project73 f L W)) <-> In x L /\ In (f x) W.
Proof. unfold project73;rewrite bit_in73,ipull;tauto. Qed.
Lemma local_nd73 f L : inject73 f L ->
 forall t, incl t L -> NoDup t -> NoDup (rmap f t).
Proof.
 intros J t X N;induction N;[constructor|]. cbn [rmap map];constructor.
 - intro A. apply in_map_iff in A as (y&E&I).
   assert (y=x) by (apply J;auto;apply X;[right|left];auto). subst;contradiction.
 - apply IHN;intros y I;apply X;right;auto.
Qed.
Lemma projected_size73 f L W : inject73 f L -> NoDup L -> incl L (seq 0 13) ->
 number73 (project73 f L W)=length (inter (rmap f L) W).
Proof.
 intros J N I. rewrite bit_count73 by (intros x X;apply projected73 in X;apply I;tauto).
 assert (K:incl (bits (project73 f L W)) L) by (intros x X;apply projected73 in X;tauto).
 rewrite <- (map_length f). apply same_len.
 - apply (local_nd73 _ _ J _ K),bits_NoDup.
 - apply NoDup_filter. apply (local_nd73 _ _ J _ (incl_refl _)),N.
 - intro x;rewrite in_map_iff,in_inter_iff,in_rmap_iff;split.
   + intros (y&<-&X). apply projected73 in X;split;[exists y;tauto|tauto].
   + intros ((y&X&->)&H);exists y;split;[auto|apply projected73;auto].
Qed.

Lemma small_project73 f L W : inject73 f L -> NoDup L -> NoDup W -> length W=4 ->
 In (project73 f L W) (small_sets73 4 L).
Proof.
 intros J N M S;apply all_small73.
 rewrite <- (map_length f),<- S. apply NoDup_incl_length.
 - apply (local_nd73 _ _ J);[intros x X;apply ipull in X;tauto|apply NoDup_filter;auto].
 - intros x X;apply in_map_iff in X as (y&<-&H);apply ipull in H;tauto.
Qed.

Lemma full_project73 f L (W:row) (R:row) :
 inject73 f L -> NoDup L -> incl L (seq 0 13) ->
 Disjoint R (rmap f L) -> ~Disjoint R W -> length W=4 ->
 number73 (project73 f L W)<=3.
Proof.
 intros J N I A B S. rewrite projected_size73;auto.
 destruct (le_dec (length (inter (rmap f L) W)) 3);auto;exfalso.
 assert (E:SetEq (inter (rmap f L) W) W).
 { apply Subset_eq_length_SetEq;[apply NoDup_filter,(local_nd73 _ _ J _ (incl_refl _)),N|
    intros x X;apply in_inter_iff in X;tauto|lia]. }
 apply B. intros x X Y. apply (proj2 E),in_inter_iff in Y. apply (A x X);tauto.
Qed.
Lemma meets_project73 f L W : ~Disjoint (rmap f L) W ->
 negb (N.eqb (project73 f L W) 0)=true.
Proof.
 intros H;apply negb_true_iff,N.eqb_neq;intro E;apply H.
 intros x X Y;apply in_rmap_iff in X as (i&I&->).
 assert (K:In i (bits (project73 f L W))) by (apply projected73;auto).
 rewrite E in K;contradiction.
Qed.
Lemma inter_project73 f L t W : inject73 f L -> incl (bits t) L ->
 SetEq (inter (rmap f (bits t)) W) (rmap f (bits (N.land t (project73 f L W)))).
Proof.
 intros J I;apply equiv;intro x;rewrite in_inter_iff,!in_rmap_iff. split.
 - intros ((y&Y&->)&B). exists y;split;auto.
   rewrite in_bits,N.land_spec,andb_true_iff,<- !in_bits,projected73;auto.
 - intros (y&Y&->). rewrite in_bits,N.land_spec,andb_true_iff,<- !in_bits,projected73 in Y.
   split;[exists y|];tauto.
Qed.
Lemma image_proj73 f L t : inject73 f L -> incl (bits t) L ->
 project73 f L (rmap f (bits t))=t.
Proof.
 intros J I. unfold project73;rewrite mask_same73.
 rewrite <- (mask_bits t) at 2. apply mask_ext.
 intro x;rewrite ipull,in_rmap_iff. split.
 - intros (K&y&Y&E);assert (x=y) by (apply J;auto). subst;auto.
 - intros Y;split;auto;exists x;auto.
Qed.
Lemma some_in73 {A} p (G:list A) : some73 p G=true <-> exists t,In t G /\ p t=true.
Proof.
 induction G as [|t G IH].
 - split;[discriminate|intros (x&[]&_)].
 - cbn [some73]. destruct (p t) eqn:E.
   + split;[intro;exists t;split;[left|];auto|auto].
   + rewrite IH;split.
     * intros (y&Y&H);exists y;split;[right|];auto.
     * intros (y&[<-|Y]&H);[congruence|exists y;auto].
Qed.
