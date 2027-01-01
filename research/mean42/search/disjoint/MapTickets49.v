(** Interpret a plan in coordinates shared by two actual singleton cells. *)
Require Export MaskTransfer49.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition represents49 F R a f L g :=
 NoDup g /\ forall t, In t g -> incl (bits t) L /\
 present (singletons F R a) (rmap f (bits t)).
Definition coords49 R f L := inject49 f L /\ NoDup L /\ incl L (seq 0 12) /\
 Disjoint R (rmap f L).
Lemma project_out49 R f L W : Disjoint R (rmap f L) ->
 project49 f L (setminus W R)=project49 f L W.
Proof.
 intro D. unfold project49. f_equal. apply filter_ext_in. intros x X.
 apply boolProp. rewrite !memb_true_iff,in_setminus_iff.
 split;[tauto|intro U;split;auto;intro H;apply (D _ H),in_map,X].
Qed.
Lemma no_collision49 F R a b f L g h W :
 Regular 4 F -> In a R -> In b R -> a<>b -> coords49 R f L ->
 represents49 F R a f L g -> represents49 F R b f L h ->
 In W (rest49 F a b) -> clashes49 g h (project49 f L W)=false.
Proof.
 intros U A B N (J&_&_&D) (_&G) (_&H) V.
 apply in_rest49 in V as (V&X&Y).
 apply Bool.not_true_iff_false. unfold clashes49. rewrite some_in49.
 intros (x&I&M);apply some_in49 in M as (y&K&M).
 destruct (N.eqb _ _) eqn:P;try discriminate.
 apply N.eqb_eq in P,M. destruct (G _ I) as (IX&Z);destruct (H _ K) as (IY&T).
 eapply (collision F R a b _ _ W (setminus W R)
   (rmap f (bits (N.land (project49 f L W) x))) U A B N Z T V X Y).
 - intros q E E1;apply in_setminus_iff in E1;tauto.
 - intros q E;rewrite in_setminus_iff;tauto.
 - pose proof (inter_project49 f L x (rmap f (bits y)) J IX) as D1.
   rewrite (image_proj49 _ _ _ J IY),<-M in D1;exact D1.
 - pose proof (inter_project49 f L x (setminus W R) J IX) as D1.
   rewrite (project_out49 _ _ _ _ D),N.land_comm in D1;exact D1.
 - pose proof (inter_project49 f L y (setminus W R) J IY) as D1.
   rewrite (project_out49 _ _ _ _ D),N.land_comm,<-P in D1;exact D1.
Qed.

Lemma used49 F R a f L g r : In a R -> coords49 R f L ->
 represents49 F R a f L g ->
 length (filter (within49 r) g)<=length (filter (containsb (rmap f (bits r))) (cell F R [a])).
Proof.
 intros A (J&_&_&D) (N&G).
 rewrite <- (map_length (project49 f L) (filter (containsb _) _)).
 apply NoDup_incl_length;[apply NoDup_filter,N|].
 intros t T;apply filter_In in T as (I&K). apply mask_subset49 in K.
 destruct (G t I) as (H&M). destruct (restore _ _ _ _ M) as (P&X&V&E).
 apply in_map_iff. exists X. split.
 - rewrite <- (image_proj49 _ _ t J H).
   unfold project49. f_equal. apply filter_ext_in. intros y Y.
   apply boolProp;rewrite !memb_true_iff,E.
   assert (f y<>a) by (intros O;apply (D a A);rewrite <-O;apply in_map;auto).
   tauto.
 - apply filter_In;split.
   + apply filter_In;split;auto. apply face_spec,equiv;intro x.
     rewrite in_inter_iff,E;cbn. split.
     * intros (Z&[->|Z1]);[auto|exfalso;apply (P x Z Z1)].
     * intros [<-|[]];auto.
   + apply containsb_true_iff. intros y Y. apply in_rmap_iff in Y as (z&Z&->).
     apply E;right;apply in_map,K,Z.
Qed.

Definition masks_ok49 L C :=
 forallb (fun r=>negb (N.eqb r 0) && within49 r (mask49 L) && (number49 r<=?4)) C.
Definition mapped49 f C := map (fun t=>rmap f (bits t)) C.
Lemma good_ticket49 R f L t : coords49 R f L ->
 negb (N.eqb t 0) && within49 t (mask49 L) && (number49 t<=?4)=true ->
 NoDup (rmap f (bits t)) /\ 1<=length (rmap f (bits t))<=4 /\
 rate23 (rmap f (bits t))=rate_pair49 t.
Proof.
 intros (J&N&I&_) V. rewrite !andb_true_iff,Nat.leb_le,negb_true_iff,N.eqb_neq,mask_subset49 in V.
 destruct V as ((P&Q)&K).
 assert (X:incl (bits t) L) by (intros x Y;apply bit_in49,Q,Y).
 assert (G:bits t<>[]) by (intro H;apply P;rewrite <- (mask_bits t),H;reflexivity).
 split;[apply (local_nd49 _ _ J _ X),bits_NoDup|].
 unfold rate23,rate_pair49,rmap;rewrite !map_length,<- (bit_count49 _ (incl_tran X I)).
 assert (M:1<=number49 t).
 { rewrite bit_count49 by exact (incl_tran X I). destruct (bits t);[contradiction|simpl;lia]. }
 split;[lia|]. destruct (number49 t) as [|[|[|[|[|n]]]]];try lia;auto.
Qed.
Lemma price_map49 F R a b f L g h C :
 In a R -> In b R -> coords49 R f L -> represents49 F R a f L g ->
 represents49 F R b f L h -> masks_ok49 L C=true ->
 cost_pair49 F R a b (mapped49 f C) <= fold_right Nat.add 0 (map (pay_pair49 g h) C).
Proof.
 intros A B J G H. unfold masks_ok49;induction C as [|t C IH];[auto|].
 cbn [forallb];rewrite andb_true_iff;intros (V&W);specialize (IH W).
 destruct (good_ticket49 _ _ _ _ J V) as (_&_&E).
 pose proof (used49 _ _ _ _ _ _ t A J G). pose proof (used49 _ _ _ _ _ _ t B J H).
 unfold cost_pair49,mapped49 in *;cbn [map fold_right];apply Nat.add_le_mono;[unfold due49,pay_pair49;lia|exact IH].
Qed.

Definition witness_test49 g h k C L :=
 forallb (fun w=>if applies49 k w then
   if enough49 k C w then true else clashes49 g h w
  else true) (small_sets49 4 L).
Section Transfer.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h:list N)
  (k:PairOrbit49.task49) (C:list N).
Hypotheses (U:Regular 4 F) (A:In a R) (B:In b R) (AB:a<>b)
 (J:coords49 R f L) (G:represents49 F R a f L g) (H:represents49 F R b f L h)
 (T:witness_test49 g h k C L=true).
Lemma concrete49 W : In W (rest49 F a b) -> applies49 k (project49 f L W)=true ->
 enough49 k C (project49 f L W)=true.
Proof.
 intros I E. pose proof (no_collision49 _ _ _ _ _ _ _ _ _ U A B AB J G H I) as X.
 apply in_rest49 in I as (I&_). destruct (member_size _ _ U W I) as (K&N).
 pose proof T as Y. unfold witness_test49 in Y;rewrite forallb_forall in Y.
 specialize (Y _ (small_project49 _ _ _ (proj1 J) (proj1 (proj2 J)) N K)).
 rewrite E,X in Y;destruct (enough49 _ _ _);auto.
Qed.
Lemma apply_paid49 P n : masks_ok49 L C=true ->
 fold_right Nat.add 0 (map (pay_pair49 g h) C)<=n ->
 incl P (rest49 F a b) ->
 (forall W,In W P -> applies49 k (project49 f L W)=true) -> paid_pair49 F R a b P n.
Proof.
 intros E M I K. exists (mapped49 f C). split.
 - eapply Nat.le_trans;[apply (price_map49 _ _ _ _ _ _ _ _ _ A B J G H E)|auto].
 - split.
   + intros r V;apply in_map_iff in V as (t&<-&D).
     unfold masks_ok49 in E;rewrite forallb_forall in E.
     destruct (good_ticket49 _ _ _ _ J (E _ D)) as (N&Z&_);auto.
   + intros W V;pose proof (concrete49 W (I _ V) (K _ V)) as Y.
     unfold enough49 in Y. apply andb_true_iff in Y as (_&Y).
     apply some_in49 in Y as (t&D&Z). apply mask_subset49 in Z.
     exists (rmap f (bits t));split;[apply in_map_iff;exists t;auto|].
     intros x X. apply in_rmap_iff in X as (y&O&->). apply Z,projected49 in O;tauto.
Qed.
End Transfer.
