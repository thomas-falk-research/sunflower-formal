(** A four-point ticket used by a row occupies that entire row. Such
    rows miss the root, so any two used four-point tickets intersect.
    Keep all shorter tickets. If any full ticket is used we can also
    discard every full ticket disjoint from that particular one. *)
Require Export SeventyThree.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition retain72 t r := negb (number73 r=?4) || negb (N.eqb (N.land t r) 0).
Definition amount72 g h C := fold_right Nat.add 0 (map (pay_pair73 g h) C).
Definition star72 g h C n :=
 (amount72 g h (filter (retain72 0%N) C) <? n) &&
 forallb (fun t=>if number73 t=?4 then amount72 g h (filter (retain72 t) C) <? n
    else true) C.

Section Intersect.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h C:list N).
Hypotheses (U:Regular 4 F) (I:In R F) (A:In a R) (B:In b R) (AB:a<>b)
 (J:coords73 R f L) (G:represents73 F R a f L g) (H:represents73 F R b f L h)
 (M:masks_ok73 L C=true) (T:witness_test73 g h All73 C L=true).

Definition live72 t := exists W,In W (rest49 F a b) /\ within73 t (project73 f L W)=true.

Lemma full72 t W : number73 t=4 -> In W (rest49 F a b) ->
 within73 t (project73 f L W)=true ->
 In W (miss R F) /\ Subset W (rmap f (bits t)) /\ incl (bits t) L.
Proof.
 intros K V Y. apply in_rest49 in V as (V&_);apply mask_subset73 in Y.
 destruct J as (D&N&Z&Q).
 assert (E:incl (bits t) L) by (intros x X;apply Y,projected73 in X;tauto).
 assert (P:Subset (rmap f (bits t)) W).
 { intros x X;apply in_rmap_iff in X as (y&X&->);apply Y,projected73 in X;tauto. }
 assert (S:SetEq (rmap f (bits t)) W).
 { apply Subset_eq_length_SetEq;[|exact P|].
   - apply (local_nd73 _ _ D _ E),bits_NoDup.
   - unfold rmap;rewrite map_length,<- (bit_count73 _ (incl_tran E Z)),K.
     pose proof (proj1 (member_size _ _ U _ V));lia. }
 destruct S as [_ S]. split;[|auto]. apply in_DisjointFrom;split;auto.
 intros x X Y1. apply S,in_rmap_iff in Y1 as (y&Y1&->).
 apply (Q _ X),in_map,E,Y1.
Qed.

Lemma meet72 t r : number73 t=4 -> live72 t -> live72 r -> retain72 t r=true.
Proof.
 intros K (W&V&Y) (W1&V1&Y1). unfold retain72.
 destruct (Nat.eqb_spec (number73 r) 4) as [K1|K1];[|reflexivity].
 apply orb_true_iff;right;apply negb_true_iff,N.eqb_neq.
 destruct (full72 _ _ K V Y) as (P&S&E).
 destruct (full72 _ _ K1 V1 Y1) as (P1&S1&E1).
 intro D. apply (apart_inter 3 F R U I W W1 P P1).
 intros x X X1. apply S,in_rmap_iff in X as (y&O&->).
 apply S1,in_rmap_iff in X1 as (z&Q&Z).
 assert (y=z) by (apply (proj1 J);auto);subst z.
 assert (In y (bits (N.land t r))) by (rewrite in_bits,N.land_spec,andb_true_iff,<-!in_bits;auto).
 rewrite D in H0;contradiction.
Qed.

Lemma reduce72 n : star72 g h C n=true ->
 exists P, incl P C /\ amount72 g h P<n /\ (forall r,In r C -> live72 r -> In r P).
Proof.
 unfold star72. rewrite andb_true_iff,Nat.ltb_lt,forallb_forall. intros [D E].
 destruct (split_list C (fun t=>number73 t=4 /\ live72 t)) as [Y|Y].
 - intros t _. destruct (Nat.eq_dec (number73 t) 4) as [K|K];[|right;tauto].
   destruct (split_list (rest49 F a b) (fun W=>within73 t (project73 f L W)=true)) as [Q|Q].
   + intros W _;destruct (within73 _ _);auto;right;discriminate.
   + left;split;auto.
   + right;intros (_&W&V&X);exact (Q _ V X).
 - destruct Y as (t&I1&K&Y). exists (filter (retain72 t) C).
   specialize (E t I1);rewrite (proj2 (Nat.eqb_eq _ _) K) in E;apply Nat.ltb_lt in E.
   split;[intros r V;apply filter_In in V;tauto|]. split;auto.
   intros r V X;apply filter_In;split;auto;apply meet72;auto.
 - exists (filter (retain72 0%N) C).
   split;[intros r V;apply filter_In in V;tauto|]. split;auto.
   intros r V X. apply filter_In;split;auto. unfold retain72.
   apply orb_true_iff;left;apply negb_true_iff,Nat.eqb_neq;intro Z;apply (Y r V);auto.
Qed.

Theorem intersect_bound72 n : star72 g h C n=true -> length (rest49 F a b)<n.
Proof.
 intro S. destruct (reduce72 _ S) as (P&V&Y&X).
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
End Intersect.
