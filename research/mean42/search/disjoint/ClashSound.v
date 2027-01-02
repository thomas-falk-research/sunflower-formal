(** Transport an incompatible pair through the shared coordinates. *)
Require Export ClashPrice.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Section Collision.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h:list N).
Hypotheses (U:Regular 4 F) (I:In R F) (A:In a R) (B:In b R) (AB:a<>b)
 (J:coords73 R f L) (G:represents73 F R a f L g) (H:represents73 F R b f L h).

Lemma realized79 t : number73 t=4 -> live72 F a b f L t ->
 exists W, In W F /\ Disjoint R W /\ project73 f L W=t /\ incl (bits t) L /\
 SetEq W (rmap f (bits t)).
Proof.
 intros K (W&V&Y).
 destruct (full72 _ _ _ _ _ _ U AB J _ _ K V Y) as (P&S&E).
 apply in_DisjointFrom in P as (P&D).
 assert (V1:Subset (rmap f (bits t)) W).
 { apply mask_subset73 in Y.
   intros x X;apply in_rmap_iff in X as (y&X&->);apply Y,projected73 in X;tauto. }
 exists W;split;auto;split;auto. split;[|split;auto;split;auto].
 transitivity (project73 f L (rmap f (bits t)));[|apply (image_proj73 _ _ _ (proj1 J) E)].
 unfold project73. f_equal. apply filter_ext_in. intros x X.
 apply boolProp;rewrite !memb_true_iff;split;auto.
Qed.

Lemma triple79 t r : number73 t=4 -> number73 r=4 ->
 live72 F a b f L t -> live72 F a b f L r -> triple_cut46 g h t r=true -> False.
Proof.
 intros K M T Q D. unfold triple_cut46 in D.
 rewrite andb_true_iff,negb_true_iff,N.eqb_neq,some_in73 in D.
 destruct D as (N&z&Z&V). rewrite andb_true_iff,!N.eqb_eq in V;destruct V as [P S].
 destruct (realized79 _ K T) as (W&W0&DW&X&ET&EW).
 destruct (realized79 _ M Q) as (Y&Y0&DY&O&ER&EY).
 assert (Z0:exists i,In i R /\ incl (bits z) L /\ present (singletons F R i) (rmap f (bits z))).
 { apply in_app_iff in Z as [Z|Z].
   - exists a;split;auto;apply G,Z.
   - exists b;split;auto;apply H,Z. }
 destruct Z0 as (i&IR&E&Z0). destruct (restore _ _ _ _ Z0) as (D0&U1&M1&Z1).
 apply (Link23.three_sunflower _ (proj2 (proj2 U)) U1 W Y
        (rmap f (bits (N.land t r))) M1 W0 Y0).
 - intros [L1 _]. apply (DW _ IR),L1,Z1;auto.
 - intros [L1 _]. apply (DY _ IR),L1,Z1;auto.
 - intros [L1 L2]. apply N. rewrite <-X,<-O. unfold project73;f_equal.
   apply filter_ext_in;intros x X1;apply boolProp;rewrite !memb_true_iff;split;auto.
 - rewrite P,N.land_comm,<-X. eapply SetEq_trans;[|apply (inter_project73 _ _ _ _ (proj1 J) E)].
   apply equiv;intro x;rewrite !in_inter_iff,Z1;split;[|tauto].
   intros [[->|L1] L2];[exfalso;exact (DW _ IR L2)|auto].
 - rewrite S,N.land_comm,<-O. eapply SetEq_trans;[|apply (inter_project73 _ _ _ _ (proj1 J) E)].
   apply equiv;intro x;rewrite !in_inter_iff,Z1;split;[|tauto].
   intros [[->|L1] L2];[exfalso;exact (DY _ IR L2)|auto].
 - rewrite <-O. eapply SetEq_trans;[|apply (inter_project73 _ _ _ _ (proj1 J) ET)].
   apply equiv;intro x;rewrite !in_inter_iff,(proj1 (equiv _ _) EW);tauto.
Qed.

Lemma no_both79 t r : block46 g h t r=true -> live72 F a b f L t -> live72 F a b f L r -> False.
Proof.
 unfold block46. destruct ((_=?_)&&(_=?_)) eqn:E;try discriminate.
 rewrite andb_true_iff,!Nat.eqb_eq in E. destruct E as [K M].
 rewrite orb_true_iff. intros [Z|Z] X Y.
 - pose proof (meet72 _ _ _ _ _ _ U I AB J _ _ K X Y) as V.
   unfold retain72 in V;rewrite M,Z in V;discriminate.
 - exact (triple79 _ _ K M X Y Z).
Qed.
Lemma pack79 C : exists P, incl P C /\ amount72 g h P<=clash_price46 g h C /\
 (forall t,In t C -> live72 F a b f L t -> In t P).
Proof.
 revert C. fix IH 1. intros [|t [|r D]].
 - exists [];repeat split;auto using incl_refl.
 - exists [t];repeat split;auto using incl_refl.
 - destruct (IH D) as (P&O&K&W).
   assert (Y:forall x,live72 F a b f L x \/ ~live72 F a b f L x).
   { intro x. unfold live72. destruct (split_list (rest49 F a b) (fun W=>within73 x (project73 f L W)=true)) as [Z|Z].
     - intros w _;destruct (within73 _ _);auto;right;discriminate.
     - auto.
     - right;intros (w&V&X);exact (Z _ V X). }
   unfold incl in O.
   cbn [clash_price46]. destruct (block46 g h t r) eqn:D1.
   + destruct (Y t) as [X|X].
     * assert (Z:~live72 F a b f L r) by (exact (no_both79 t r D1 X)).
       exists (t::P);split;[intros u [<-|V];cbn [In];auto|]. split.
       -- unfold amount72 in *;cbn [map fold_right];lia.
       -- intros u [<-|[<-|V]] P0;cbn [In];auto;contradiction.
     * exists (r::P);split;[intros u [<-|V];cbn [In];auto|]. split.
       -- unfold amount72 in *;cbn [map fold_right];lia.
       -- intros u [<-|[<-|V]] P0;cbn [In];auto;contradiction.
   + exists (t::r::P);split;[intros u [<-|[<-|V]];cbn [In];auto|]. split.
     * unfold amount72 in *;cbn [map fold_right];lia.
     * intros u [<-|[<-|V]] P0;cbn [In];auto.
Qed.
End Collision.

Section ClashBound.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h C:list N).
Hypotheses (U:Regular 4 F) (I:In R F) (A:In a R) (B:In b R) (AB:a<>b)
 (J:coords73 R f L) (G:represents73 F R a f L g) (H:represents73 F R b f L h)
 (M:masks_ok73 L C=true) (T:witness_test73 g h All73 C L=true).

Theorem clash_bound79 n : clash_price46 g h C<n -> length (rest49 F a b)<n.
Proof.
 intro S. destruct (pack79 _ _ a b _ _ g h U I A B AB J G H C) as (P&V&Y1&X).
 pose proof (Nat.le_lt_trans _ _ _ Y1 S) as Y.
 assert (Z:masks_ok73 L P=true).
 { unfold masks_ok73 in *. rewrite forallb_forall in *;auto. }
 assert (D:NoDup (rest49 F a b)) by (apply NoDup_filter,simple,U).
 eapply Nat.le_lt_trans;[|exact Y].
 apply (paid_bound49 _ _ _ _ _ U A B AB D (incl_refl _)). exists (mapped73 f P).
 split;[apply (price_map73 _ _ _ _ _ _ _ _ _ A B J G H Z)|].
 split.
 - intros r V1;apply in_map_iff in V1 as (t&<-&O).
   unfold masks_ok73 in Z;rewrite forallb_forall in Z.
   destruct (good_ticket73 _ _ _ _ J (Z _ O)) as (N&K&_);auto.
 - intros W O. pose proof (concrete73 _ _ _ _ _ _ _ _ _ _ U A B AB J G H T W O eq_refl) as Q.
   unfold enough73 in Q;apply andb_true_iff in Q as (_&Q).
   apply some_in73 in Q as (t&D1&Z1).
   assert (V1:In t P) by (apply X;auto;exists W;auto).
   apply mask_subset73 in Z1. exists (rmap f (bits t));split;[apply in_map_iff;exists t;auto|].
   intros x X1. apply in_rmap_iff in X1 as (y&O1&->). apply Z1,projected73 in O1;tauto.
Qed.
End ClashBound.
