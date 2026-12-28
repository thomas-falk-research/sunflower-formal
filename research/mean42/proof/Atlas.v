Require Export Templates.
Import ListNotations.
Local Open Scope nat_scope.
Ltac frame_split H :=
 let P:=fresh "inside" in
 destruct (frame_facts _ _ _ _ _ H) as (?&?&?&?&?&?&P).
Lemma frame_peel R a b c d : Frame R a b c d -> SetEq (strip a R) [b;c;d].
Proof.
 intro H. frame_split H. split;intros z I.
 - apply in_strip in I. rewrite inside in I. simpl;intuition congruence.
 - apply in_strip. rewrite inside. simpl in I;intuition congruence.
Qed.
Lemma rep_at F R a b c d : Regular 4 F -> In R F -> Frame R a b c d -> marked F R a=true ->
 exists D g h, (forall x:nat,g(h x)=x) /\ (forall x,h(g x)=x) /\
 length D=k F R a /\ chart F R a D h [h b;h c;h d] /\ inspect codes D (h b) (h c) (h d)=true.
Proof.
 intros U I H M. frame_split H. assert (A:In a R) by (apply inside;auto).
 pose proof ((proj2 (proj2 (local_link _ _ _ U I A))) M) as B.
 destruct (census_complete _ B) as (K&E&(g&h&X&Z&C&L)&N). fold (view F R a) in *.
 destruct (template _ E) as [D V].
 destruct (inverse_cover _ _ _ _ X Z C L) as [C1 C2].
 assert (P:SetEq (rmap h (strip a R)) [h b;h c;h d]) by
  (exact (SetEq_map h _ _ (frame_peel _ _ _ _ _ H))).
 assert (J:In (strip a R) (view F R a)).
 { apply in_Meeting. split;[apply link_in;assumption|].
   assert (G:In b (strip a R)) by (apply in_strip;rewrite inside;intuition congruence).
   intro T;exact (T b G G). }
 destruct (C1 (rmap h (strip a R)) (in_map _ _ _ J)) as (W&W1&W2).
 exists (fam K),g,h. split;auto. split;auto. split.
 - unfold fam;rewrite map_length;exact N.
 - split.
   + eapply (mk_chart _ _ _ _ g);[exact A|exact (proj1 (proj2 B))|exact D|exact Z|exact P|exact C1|exact C2].
   + apply (V W);auto. eapply SetEq_trans;[apply SetEq_sym;exact W2|exact P].
Qed.
Lemma from_pair F R a b D h Y : a<>b -> chart F R a D h Y ->
 ct D Y [h b] = pair F R a b /\
 (forall W, slice D Y [h b] W -> exists U, slice F R [a;b] U /\ SetEq (rmap h U) W).
Proof.
 intros E C.
 assert (S:SetEq (strip a [a;b]) [b]) by
  (split;intros x J;[rewrite in_strip in J|rewrite in_strip];simpl in *;intuition congruence).
 assert (N:strip a [a;b]<>[]) by (intro G;rewrite G in S;exact (proj2 S b (in_eq _ _))).
 destruct (C [a;b] [h b] (in_eq _ _) N (SetEq_map h _ _ S)) as [J [_ Q]]. split;auto.
Qed.
Lemma from_tone F R a b c d D h Y : Regular 4 F -> In R F -> Frame R a b c d -> chart F R a D h Y ->
 SetEq (ink D Y [h c;h d]) (rmap h (tone F R b)).
Proof.
 intros U I H C. frame_split H.
 assert (S:SetEq (strip a (strip b R)) [c;d]).
 { split;intros x J;[rewrite !in_strip,inside in J|rewrite !in_strip,inside];simpl in *;intuition congruence. }
 assert (N:strip a (strip b R)<>[]) by (intro G;rewrite G in S;exact (proj2 S c (in_eq _ _))).
 assert (B:In a (strip b R)) by (rewrite in_strip,inside;auto).
 exact (proj1 (proj2 (C (strip b R) [h c;h d] B N (SetEq_map h _ _ S)))
    (ht_cap F R b U I ltac:(apply inside;auto))).
Qed.
Lemma frame_acbd R a b c d : Frame R a b c d -> Frame R a c b d.
Proof. intro H; eapply frame_order;[exact H|apply perm_skip,perm_swap]. Qed.
Lemma frame_adbc R a b c d : Frame R a b c d -> Frame R a d b c.
Proof. intro H; eapply frame_order;[exact H|apply perm_skip,Permutation_sym,(Permutation_middle [b;c] [])]. Qed.
Lemma frame_bacd R a b c d : Frame R a b c d -> Frame R b a c d.
Proof. intro H; eapply frame_order;[exact H|apply perm_swap]. Qed.
Lemma frame_abdc R a b c d : Frame R a b c d -> Frame R a b d c.
Proof. intro H; eapply frame_order;[exact H|apply perm_skip,perm_skip,perm_swap]. Qed.
Lemma frame_cabd R a b c d : Frame R a b c d -> Frame R c a b d.
Proof. intro H; eapply frame_order;[exact H|apply Permutation_sym,(Permutation_middle [a;b] [d])]. Qed.
Lemma frame_dabc R a b c d : Frame R a b c d -> Frame R d a b c.
Proof. intro H; eapply frame_order;[exact H|apply Permutation_sym,(Permutation_middle [a;b;c] [])]. Qed.
Lemma mask_relabel h g (Z:forall x:nat,g(h x)=x) U V :
 N.eqb (rowmask (rmap h U)) (rowmask (rmap h V))=N.eqb (rowmask U) (rowmask V).
Proof. apply boolProp;rewrite !N.eqb_eq,<- !SetEq_mask;apply (rmap_SetEq_iff h g Z). Qed.
Lemma nz_relabel h g (Z:forall x:nat,g(h x)=x) U :
 ne0 (rowmask (rmap h U))=ne0 (rowmask U).
Proof. unfold ne0. f_equal;exact (mask_relabel h g Z U []). Qed.
Definition pigment F R a := rowmask (tone F R a).
Lemma marked_signature F R a b c d :
 Regular 4 F -> In R F -> Frame R a b c d -> marked F R a=true ->
 matches (Profiles.lookup codes (pigment F R b) (pigment F R c) (pigment F R d))
 (pair F R a b) (pair F R a c) (pair F R a d) = true.
Proof.
 intros U I H M. destruct (rep_at _ _ _ _ _ _ U I H M) as (D&g&h&Z&Z'&N&C&L).
 frame_split H. unfold inspect in L. cbv zeta in L. apply andb_true_iff in L as [L _].
 rewrite (proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)) in L.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I H C) as B1.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 apply SetEq_mask in B1,B2,B3. rewrite B1,B2,B3 in L.
 unfold Profiles.lookup,pattern in L. rewrite !(nz_relabel h g Z),!(mask_relabel h g Z) in L. exact L.
Qed.
Print Assumptions marked_signature.
