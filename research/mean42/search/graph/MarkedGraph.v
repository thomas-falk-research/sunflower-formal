(** Identify the price bit in each direction of an ordered edge.
    The graph type alone does not determine it. The inverse chart gives
    the actual point name, hence its split status. *)
Require Import GraphFlags MaskMark.
Import ListNotations. Local Open Scope nat_scope.

Lemma edge_stamp F R x y a b : Regular 4 F -> In R F -> Frame R x y a b ->
 stamp (splitb F) (pigment F R b) =
 existsb (splitb F) (others (completions F x y) a b).
Proof.
 intros U I H. frame_split H. unfold pigment. rewrite stamp_mask.
 apply boolProp. rewrite !existsb_exists. split.
 - intros (z&Z&P). exists z. split;auto.
   assert (B:In b R) by (apply inside;auto).
   assert (E:exists A,In A (high F R b)).
   { destruct (high F R b) as [|A L] eqn:D;[|exists A;left;auto].
     unfold tone,ink in Z. unfold high in D. rewrite D in Z. contradiction. }
   destruct E as [A J]. rewrite (high_tone _ _ _ _ U I B J) in Z.
   apply in_setminus_iff in Z as [Z N]. rewrite inside in N.
   apply cell_in in J as [J [_ G]].
   assert (K:forall q,In q R->q<>b->In q A).
   { intros q Q T. assert (V:In q (inter R A)) by (apply G,in_strip;auto).
     apply in_inter_iff in V;tauto. }
   apply other_vertex. split;[intuition congruence|]. split;[intuition congruence|].
   exists (strip y (strip x A)). split.
   + apply link_in;[apply link_in;auto;apply K;[apply inside;auto|congruence]|].
     apply in_strip. split;[apply K;[apply inside;auto|congruence]|congruence].
   + rewrite !in_strip. assert (Q:In a A) by (apply K;[apply inside;auto|congruence]).
     intuition congruence.
 - intros (z&Z&P). exists z. split;auto. apply other_vertex in Z.
   destruct Z as (N&T&A&J&G&V). unfold completions in J.
   rewrite Lx_eq in J. apply in_map_iff in J as (B&<-&J).
   apply filter_In in J as [J Y]. apply memb_true_iff in Y.
   rewrite Lx_eq in J. apply in_map_iff in J as (C&<-&J).
   apply filter_In in J as [J X]. apply memb_true_iff in X.
   rewrite !in_strip in G. rewrite !in_strip in V. rewrite in_strip in Y.
   assert (BC:~In b C).
   { intro L. assert (A:incl R C).
     { intros z0 K. rewrite inside in K. intuition congruence. }
     assert (D:Permutation R C).
     { apply NoDup_Permutation_bis;[exact (proj2 (member_size _ _ U _ I))| |exact A].
       rewrite (proj1 (member_size _ _ U _ I)),(proj1 (member_size _ _ U _ J));lia. }
     assert (Z:In z R) by (eapply Permutation_in;[apply Permutation_sym;exact D|tauto]).
     rewrite inside in Z. intuition congruence. }
   assert (Q:In C (high F R b)).
   { apply cell_in. split;auto. split;intros t Ht.
     - apply in_inter_iff in Ht. apply in_strip. intuition congruence.
     - apply in_strip in Ht. rewrite inside in Ht. apply in_inter_iff.
       rewrite inside. intuition congruence. }
   rewrite (high_tone _ _ _ _ U I ltac:(apply inside;auto) Q).
   apply in_setminus_iff. rewrite inside. intuition congruence.
Qed.

Lemma move_bit f g G a b (c:nat->bool) :
 (forall x:nat,g (f x)=x) -> (forall x:nat,f (g x)=x) -> Distinct G ->
 existsb c (others G a b) =
 existsb (fun i=>c (g i)) (others (image f G) (f a) (f b)).
Proof.
 intros L M D. apply boolProp. rewrite !existsb_exists. split.
 - intros (v&I&E). exists (f v). rewrite L, (other_image f g G L D). auto.
 - intros (v&I&E). exists (g v). split;auto.
   apply (other_image f g G L D). rewrite M. auto.
Qed.

Theorem marked_readback F R x y a b : Regular 4 F -> In R F -> Frame R x y a b ->
 let G:=completions F x y in
 exists K (f g:nat->nat), In K pair_types /\ description K=report G a b /\
  (forall v,g (f v)=v) /\ (forall v,f (g v)=v) /\ f a=0 /\ f b=1 /\ key (rmapF f G)=K /\
  stamp (splitb F) (pigment F R b) = existsb (fun i=>splitb F (g i)) (others (fam K) 0 1) /\
  stamp (splitb F) (pigment F R a) = existsb (fun i=>splitb F (g i)) (others (fam K) 1 0).
Proof.
 intros U I H G. frame_split H.
 assert (B:In (strip y (strip x R)) G).
 { apply link_in;[apply link_in;auto;apply inside;auto|].
   apply in_strip. rewrite inside. intuition congruence. }
 destruct (read_pair F x y _ a b U B ltac:(rewrite !in_strip,inside;intuition congruence)
    ltac:(rewrite !in_strip,inside;intuition congruence) ltac:(congruence))
    as (K&J&E&(f&g&L&M&A&C&V)&_).
 exists K,f,g. repeat split;auto.
 - rewrite (edge_stamp _ _ _ _ _ _ U I H). fold G.
   rewrite (move_bit f g _ _ _ _ L M (proj1 (proj2 (regular_pair F x y U)))).
   unfold image. rewrite A,C,V. reflexivity.
 - assert (H':Frame R x y b a).
   { eapply frame_order;[exact H|]. apply perm_skip,perm_skip,perm_swap. }
   rewrite (edge_stamp _ _ _ _ _ _ U I H'). fold G.
   rewrite (move_bit f g _ _ _ _ L M (proj1 (proj2 (regular_pair F x y U)))).
   unfold image. rewrite A,C,V. reflexivity.
Qed.
