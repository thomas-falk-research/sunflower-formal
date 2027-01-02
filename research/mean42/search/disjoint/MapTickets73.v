(** Interpret a plan in coordinates shared by two actual singleton cells. *)
Require Export MaskTransfer73.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition represents73 F R a f L g :=
 NoDup g /\ forall t, In t g -> incl (bits t) L /\
 present (singletons F R a) (rmap f (bits t)).
Definition coords73 R f L := inject73 f L /\ NoDup L /\ incl L (seq 0 13) /\
 Disjoint R (rmap f L).
Lemma project_out73 R f L W : Disjoint R (rmap f L) ->
 project73 f L (setminus W R)=project73 f L W.
Proof.
 intro D. unfold project73. f_equal. apply filter_ext_in. intros x X.
 apply boolProp. rewrite !memb_true_iff,in_setminus_iff.
 split;[tauto|intro U;split;auto;intro H;apply (D _ H),in_map,X].
Qed.
Lemma no_collision73 F R a b f L g h W :
 Regular 4 F -> In a R -> In b R -> a<>b -> coords73 R f L ->
 represents73 F R a f L g -> represents73 F R b f L h ->
 In W (rest49 F a b) -> clashes73 g h (project73 f L W)=false.
Proof.
 intros U A B N (J&_&_&D) (_&G) (_&H) V.
 apply in_rest49 in V as (V&X&Y).
 apply Bool.not_true_iff_false. unfold clashes73. rewrite some_in73.
 intros (x&I&M);apply some_in73 in M as (y&K&M).
 destruct (N.eqb _ _) eqn:P;try discriminate.
 apply N.eqb_eq in P,M. destruct (G _ I) as (IX&Z);destruct (H _ K) as (IY&T).
 eapply (collision F R a b _ _ W (setminus W R)
   (rmap f (bits (N.land (project73 f L W) x))) U A B N Z T V X Y).
 - intros q E E1;apply in_setminus_iff in E1;tauto.
 - intros q E;rewrite in_setminus_iff;tauto.
 - pose proof (inter_project73 f L x (rmap f (bits y)) J IX) as D1.
   rewrite (image_proj73 _ _ _ J IY),<-M in D1;exact D1.
 - pose proof (inter_project73 f L x (setminus W R) J IX) as D1.
   rewrite (project_out73 _ _ _ _ D),N.land_comm in D1;exact D1.
 - pose proof (inter_project73 f L y (setminus W R) J IY) as D1.
   rewrite (project_out73 _ _ _ _ D),N.land_comm,<-P in D1;exact D1.
Qed.

Lemma used73 F R a f L g r : In a R -> coords73 R f L ->
 represents73 F R a f L g ->
 length (filter (within73 r) g)<=length (filter (containsb (rmap f (bits r))) (cell F R [a])).
Proof.
 intros A (J&_&_&D) (N&G).
 rewrite <- (map_length (project73 f L) (filter (containsb _) _)).
 apply NoDup_incl_length;[apply NoDup_filter,N|].
 intros t T;apply filter_In in T as (I&K). apply mask_subset73 in K.
 destruct (G t I) as (H&M). destruct (restore _ _ _ _ M) as (P&X&V&E).
 apply in_map_iff. exists X. split.
 - rewrite <- (image_proj73 _ _ t J H).
   unfold project73. f_equal. apply filter_ext_in. intros y Y.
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

Definition masks_ok73 L C :=
 forallb (fun r=>negb (N.eqb r 0) && within73 r (mask73 L) && (number73 r<=?4)) C.
Definition mapped73 f C := map (fun t=>rmap f (bits t)) C.
Lemma good_ticket73 R f L t : coords73 R f L ->
 negb (N.eqb t 0) && within73 t (mask73 L) && (number73 t<=?4)=true ->
 NoDup (rmap f (bits t)) /\ 1<=length (rmap f (bits t))<=4 /\
 rate23 (rmap f (bits t))=rate_pair73 t.
Proof.
 intros (J&N&I&_) V. rewrite !andb_true_iff,Nat.leb_le,negb_true_iff,N.eqb_neq,mask_subset73 in V.
 destruct V as ((P&Q)&K).
 assert (X:incl (bits t) L) by (intros x Y;apply bit_in73,Q,Y).
 assert (G:bits t<>[]) by (intro H;apply P;rewrite <- (mask_bits t),H;reflexivity).
 split;[apply (local_nd73 _ _ J _ X),bits_NoDup|].
 unfold rate23,rate_pair73,rmap;rewrite !map_length,<- (bit_count73 _ (incl_tran X I)).
 assert (M:1<=number73 t).
 { rewrite bit_count73 by exact (incl_tran X I). destruct (bits t);[contradiction|simpl;lia]. }
 split;[lia|]. destruct (number73 t) as [|[|[|[|[|n]]]]];try lia;auto.
Qed.
Lemma price_map73 F R a b f L g h C :
 In a R -> In b R -> coords73 R f L -> represents73 F R a f L g ->
 represents73 F R b f L h -> masks_ok73 L C=true ->
 cost_pair49 F R a b (mapped73 f C) <= fold_right Nat.add 0 (map (pay_pair73 g h) C).
Proof.
 intros A B J G H. unfold masks_ok73;induction C as [|t C IH];[auto|].
 cbn [forallb];rewrite andb_true_iff;intros (V&W);specialize (IH W).
 destruct (good_ticket73 _ _ _ _ J V) as (_&_&E).
 pose proof (used73 _ _ _ _ _ _ t A J G). pose proof (used73 _ _ _ _ _ _ t B J H).
 unfold cost_pair49,mapped73 in *;cbn [map fold_right];apply Nat.add_le_mono;[unfold due49,pay_pair73;lia|exact IH].
Qed.

Definition witness_test73 g h k C L :=
 forallb (fun w=>if applies73 k w then
   if enough73 k C w then true else clashes73 g h w
  else true) (small_sets73 4 L).
Section Transfer.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h:list N)
  (k:PairOrbit73.task73) (C:list N).
Hypotheses (U:Regular 4 F) (A:In a R) (B:In b R) (AB:a<>b)
 (J:coords73 R f L) (G:represents73 F R a f L g) (H:represents73 F R b f L h)
 (T:witness_test73 g h k C L=true).
Lemma concrete73 W : In W (rest49 F a b) -> applies73 k (project73 f L W)=true ->
 enough73 k C (project73 f L W)=true.
Proof.
 intros I E. pose proof (no_collision73 _ _ _ _ _ _ _ _ _ U A B AB J G H I) as X.
 apply in_rest49 in I as (I&_). destruct (member_size _ _ U W I) as (K&N).
 pose proof T as Y. unfold witness_test73 in Y;rewrite forallb_forall in Y.
 specialize (Y _ (small_project73 _ _ _ (proj1 J) (proj1 (proj2 J)) N K)).
 rewrite E,X in Y;destruct (enough73 _ _ _);auto.
Qed.
Lemma apply_paid73 P n : masks_ok73 L C=true ->
 fold_right Nat.add 0 (map (pay_pair73 g h) C)<=n ->
 incl P (rest49 F a b) ->
 (forall W,In W P -> applies73 k (project73 f L W)=true) -> paid_pair49 F R a b P n.
Proof.
 intros E M I K. exists (mapped73 f C). split.
 - eapply Nat.le_trans;[apply (price_map73 _ _ _ _ _ _ _ _ _ A B J G H E)|auto].
 - split.
   + intros r V;apply in_map_iff in V as (t&<-&D).
     unfold masks_ok73 in E;rewrite forallb_forall in E.
     destruct (good_ticket73 _ _ _ _ J (E _ D)) as (N&Z&_);auto.
   + intros W V;pose proof (concrete73 W (I _ V) (K _ V)) as Y.
     unfold enough73 in Y. apply andb_true_iff in Y as (_&Y).
     apply some_in73 in Y as (t&D&Z). apply mask_subset73 in Z.
     exists (rmap f (bits t));split;[apply in_map_iff;exists t;auto|].
     intros x X. apply in_rmap_iff in X as (y&O&->). apply Z,projected73 in O;tauto.
Qed.
End Transfer.
