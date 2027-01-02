(** Pair consecutive disjoint four-point tickets and pay for at most
    one of them. Multiple pairs can be used in the same cover. *)
Require Export Score72.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition incompatible46 t r :=
 (number73 t=?4) && (number73 r=?4) && N.eqb (N.land t r) 0.
Fixpoint matched46 g h C :=
 match C with
 | t::r::D =>
   let x:=pay_pair73 g h t in let y:=pay_pair73 g h r in
   (if incompatible46 t r then max x y else x+y)+matched46 g h D
 | _ => amount72 g h C end.

Section Matched.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h:list N).
Hypotheses (U:Regular 4 F) (I:In R F) (AB:a<>b) (J:coords73 R f L).

Lemma pack46 C : exists P, incl P C /\ amount72 g h P<=matched46 g h C /\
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
   cbn [matched46]. destruct (incompatible46 t r) eqn:D1.
   + unfold incompatible46 in D1. rewrite !andb_true_iff,!Nat.eqb_eq in D1.
     destruct D1 as ((D1&D2)&D3). destruct (Y t) as [X|X].
     * assert (Z:~live72 F a b f L r).
       { intro B. pose proof (meet72 _ _ _ _ _ _ U I AB J _ _ D1 X B) as M.
         unfold retain72 in M;rewrite D2,D3 in M;discriminate. }
       exists (t::P);split;[intros u [<-|V];cbn [In];auto|]. split.
       -- unfold amount72 in *;cbn [map fold_right];lia.
       -- intros u [<-|[<-|V]] G;cbn [In];auto;contradiction.
     * exists (r::P);split;[intros u [<-|V];cbn [In];auto|]. split.
       -- unfold amount72 in *;cbn [map fold_right];lia.
       -- intros u [<-|[<-|V]] G;cbn [In];auto;contradiction.
   + exists (t::r::P);split;[intros u [<-|[<-|V]];cbn [In];auto|]. split.
     * unfold amount72 in *;cbn [map fold_right];lia.
     * intros u [<-|[<-|V]] G;cbn [In];auto.
Qed.
End Matched.

Section Bound.
Variables (F:Family) (R:row) (a b:nat) (f:nat->nat) (L:row) (g h C:list N).
Hypotheses (U:Regular 4 F) (I:In R F) (A:In a R) (B:In b R) (AB:a<>b)
 (J:coords73 R f L) (G:represents73 F R a f L g) (H:represents73 F R b f L h)
 (M:masks_ok73 L C=true) (T:witness_test73 g h All73 C L=true).

Theorem matched_bound46 n : matched46 g h C<n -> length (rest49 F a b)<n.
Proof.
 intro S. destruct (pack46 _ _ a b _ _ g h U I AB J C) as (P&V&Y1&X).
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
End Bound.
