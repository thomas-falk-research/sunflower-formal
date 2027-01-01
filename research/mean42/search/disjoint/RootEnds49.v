(** Two obstructions for the equality case at fifty meetings. *)
Require Export RootShapes49.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition seen49 (F:Family) R x D :=
 forall t, In t D -> ~In t R /\ exists B y, In B F /\ In x B /\ In t B /\
  In y R /\ In y B /\ y<>x.

Lemma private49 F R x D : large F R x -> seen49 F R x D -> Disjoint D (supp F R x).
Proof.
 intros (U&I&J&N) S t T Y. destruct (S t T) as (O&B&y&K&V&E&H&Q&P).
 assert (M:In (strip x B) (touch (strip x R) (Lx x F))).
 { apply in_Meeting;split;[apply link_in;auto|].
   intro L;apply (L y);apply in_strip;auto. }
 apply in_points in Y as (A&W&Z).
 apply (separated _ _ (Lx_reg _ _ U) (link_in _ _ _ I J) N _ _ W M t Z).
 apply in_strip;split;auto;congruence.
Qed.

Lemma empty49 (X Y:list nat) : Disjoint X Y -> length (inter X Y)=0.
Proof.
 intro D. destruct (inter X Y) as [|x L] eqn:E;auto.
 assert (I:In x (inter X Y)) by (rewrite E;left;auto).
 apply in_inter_iff in I as [I J];exfalso;apply (D x I J).
Qed.

Lemma large_edge49 F R a b c d D : Frame R a b c d ->
 large F R a -> large F R b -> edge_tail F R c d D ->
 seen49 F R a D -> seen49 F R b D ->
 SetEq (supp F R a) (supp F R b).
Proof.
 intros H A B T P Q.
 pose proof (private49 _ _ _ _ A P) as X. pose proof (private49 _ _ _ _ B Q) as Y.
 destruct (forced_hit _ _ _ _ _ _ _ H A B T) as (i&L&M).
 set (U:=supp F R a) in *. set (V:=supp F R b) in *.
 assert (E:Disjoint (inter U V) D) by
   (intros x I K;apply in_inter_iff in I;apply (X x K);tauto).
 rewrite (empty49 _ _ X),(empty49 _ _ E) in L.
 rewrite (empty49 _ _ Y),(empty49 _ _ E) in M.
 pose proof (split_len (inter U V) D) as W. rewrite (empty49 _ _ E) in W.
 assert (S:length U=6) by (apply six_points,A).
 assert (J:length V=6) by (apply six_points,B).
 pose proof (split_len U V) as N.
 assert (G:length (inter U V)=6).
 { remember (length (setminus (inter U V) D)) as n.
   destruct n as [|[|[|[|[|[|n]]]]]];cbn [few nth] in L;try lia;
   destruct i as [|[|[|i]]];cbn [few nth] in M;lia. }
 assert (K:NoDup (inter U V)) by (unfold U;nd).
 assert (Z:incl U (inter U V)) by (apply NoDup_length_incl;auto;[lia|apply inter_Subset_l]).
 assert (Z':incl V (inter U V)) by (apply NoDup_length_incl;auto;[lia|intros x I;apply in_inter_iff in I;tauto]).
 split;intros x I;[apply Z in I|apply Z' in I];apply in_inter_iff in I;tauto.
Qed.

Theorem same_three49 F R a b c d : Frame R a b c d ->
 full F R a -> large F R b -> large F R c ->
 SetEq (supp F R a) (supp F R b) -> SetEq (supp F R a) (supp F R c) -> False.
Proof.
 intros H A B C X Y.
 pose proof (proj1 (one_full _ _ _ _ _ _ H A B C)) as W.
 pose proof (six_points _ _ _ (proj1 A)) as L.
 assert (I:incl (supp F R a) (inter (inter (supp F R a) (supp F R b)) (supp F R c))).
 { intros z Z;rewrite !in_inter_iff;split;[split;[auto|apply X,Z]|apply Y,Z]. }
 pose proof (NoDup_incl_length (points_NoDup _) I). unfold tri in W;unfold supp in *;lia.
Qed.

(** Pay at most two rows per covering triple, saving one for a known
    row outside the singleton cell. *)
Definition valid_cover49 (F:Family) R x (t:list nat * bool) :=
 NoDup (fst t) /\ length (fst t)=3 /\
 (snd t=true -> exists B, In B F /\ ~In B (cell F R [x]) /\ Subset (fst t) B).
Definition cover_cost49 (C:list (list nat * bool)) :=
 fold_right (fun (t:list nat * bool) k=>if snd t then 1+k else 2+k) 0 C.

Lemma pay49 F R x t : Regular 4 F -> valid_cover49 F R x t ->
 length (filter (containsb (fst t)) (cell F R [x]))<=(if snd t then 1 else 2).
Proof.
 intros U (D&L&K).
 pose proof (@top_link_degree_at_most_two 4 F (fst t) ltac:(lia) (proj1 U)
   (proj1 (proj2 U)) D L (proj2 (proj2 U))) as V.
 set (A:=filter (containsb (fst t)) (cell F R [x])).
 assert (N:NoDup A) by (apply NoDup_filter,NoDup_filter,simple,U).
 assert (I:incl A (filter (containsb (fst t)) F)).
 { intros b H;apply filter_In in H as [H J];apply cell_in in H;apply filter_In;tauto. }
 destruct (snd t).
 - destruct (K eq_refl) as (B&M&G&W).
   assert (Q:NoDup (B::A)).
   { constructor;auto;intro S;apply filter_In in S;tauto. }
   assert (T:incl (B::A) (filter (containsb (fst t)) F)).
   { intros v [<-|H];[apply filter_In;split;auto;apply containsb_true_iff,W|apply I,H]. }
   pose proof (NoDup_incl_length Q T). unfold Spread.deg in V;cbn [length] in *;lia.
 - eapply Nat.le_trans;[apply (NoDup_incl_length N I)|exact V].
Qed.

Theorem cover_bound49 F R x C : Regular 4 F -> In x R ->
 (forall t,In t C -> valid_cover49 F R x t) ->
 (forall B,In B (cell F R [x]) -> exists t,In t C /\ Subset (fst t) B) ->
 s F R x<=cover_cost49 C.
Proof.
 intros U I V H.
 set (bucket:=fun t:list nat*bool=>filter (containsb (fst t)) (cell F R [x])).
 assert (G:incl (cell F R [x]) (flat_map bucket C)).
 { intros B M. destruct (H B M) as (t&Y&T).
   apply in_flat_map;exists t;split;auto;apply filter_In;split;auto;apply containsb_true_iff,T. }
 rewrite <-single_length by auto.
 eapply Nat.le_trans;[eapply NoDup_incl_length;[apply NoDup_filter,simple,U|exact G]|].
 clear H G. induction C as [|t C IH];[reflexivity|].
 pose proof (pay49 _ _ _ _ U (V t (in_eq _ _))) as Q.
 specialize (IH (fun u W=>V u (in_cons _ _ _ W))).
 cbn [flat_map];rewrite app_length. unfold cover_cost49 in *;cbn [fold_right];unfold bucket in *.
 destruct (snd t);lia.
Qed.
