(** Recognize a complete four-vertex triple system from the labels of a row. *)
Require Export Tetra ExteriorPay.
Import ListNotations. Local Open Scope nat_scope.
Definition shape4 F R x a b c :=
 ne0 (pigment F R a) && N.eqb (pigment F R a) (pigment F R b) &&
 N.eqb (pigment F R a) (pigment F R c) &&
 (pair F R a x <=? 2) && (pair F R b x <=? 2) && (pair F R c x <=? 2) &&
 (5<=?pair F R a x+pair F R b x+pair F R c x).
Definition qualifies F R x :=
 match strip x (sorted_by (splitb F) R) with
 | [a;b;c]=>shape4 F R x a b c
 | _=>false end.
Lemma shape_frame F R x : Regular 4 F -> In R F -> In x R -> qualifies F R x=true ->
 exists a b c, Frame R x a b c /\ shape4 F R x a b c=true.
Proof.
 intros U M X. unfold qualifies.
 pose proof (part_perm (splitb F) R) as P0. fold (sorted_by (splitb F) R) in P0.
 destruct (member_size _ _ U R M) as [L0 N0]. pose proof (Permutation_length P0) as G0.
 pose proof (Permutation_in _ P0 X) as V0.
 destruct (strip_info _ _ (Permutation_NoDup P0 N0) V0) as [ND E0].
 destruct (strip x (sorted_by (splitb F) R)) as [|b [|c [|d [|z W0]]]] eqn:S0;try (cbn [length] in E0;lia).
 assert (F1:Frame R x b c d).
 { split.
   - constructor;auto. rewrite <-S0,in_strip. tauto.
   - rewrite <-S0. split;intros y0 J0.
     + apply (Permutation_in _ P0) in J0. destruct (Nat.eq_dec x y0);[left;auto|right;apply in_strip;split;congruence].
     + eapply Permutation_in;[apply Permutation_sym;exact P0|].
       destruct J0 as [<-|J0];[auto|apply in_strip in J0;tauto]. }
 exists b,c,d;auto.
Qed.
Lemma face_link F R x a b c t : Regular 4 F -> In R F -> Frame R x a b c ->
 tone F R a=[t] -> exists A, In A (Lx x F) /\
 forall z, In z A <-> In z (t::strip x R) /\ z<>a.
Proof.
 intros U I H E. frame_split H.
 pose proof (proj1 (tone_row F R a t U I ltac:(apply inside;auto) E)) as V.
 rewrite inside in V.
 destruct (trirow _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) E) as (B&K&D).
 exists (strip x B). split;[apply link_in;auto;apply D;auto|].
 intro z. unfold four in D. cbn [In]. rewrite !in_strip,D,inside. intuition congruence.
Qed.
Lemma tone_one F R a t : Regular 4 F -> In R F -> In a R ->
 tone F R a=[t] -> ht F R a=1.
Proof. intros U I A W. rewrite <- (tone_size _ _ _ U I A),W;auto. Qed.
Lemma degree_in_face F R x a b c : Regular 4 F -> In R F ->
 Frame R x a b c -> pair F R a x<=2 -> length (starF a (Lx x F))<=5.
Proof.
 intros U I H P. frame_split H. rewrite Lx_eq,through_map.
 rewrite (proj2 (Nat.eqb_neq x a) ltac:(congruence)),(codegree _ _ _ _ _ _ H),
   (full_ct _ _ U I),pair_flip.
 pose proof (ht_cap F R b U I ltac:(apply inside;auto)).
 pose proof (ht_cap F R c U I ltac:(apply inside;auto)). lia.
Qed.
Lemma bounded_shape F R x : Regular 4 F -> In R F -> In x R ->
 qualifies F R x=true -> 9<=k F R x<=10 /\
 bounded_face (Lx x F) (strip x R).
Proof.
 intros U I X E. destruct (shape_frame _ _ _ U I X E) as (a&b&c&H&V).
 unfold shape4 in V. rewrite !andb_true_iff,!Nat.leb_le in V.
 destruct V as [[[[[[N AB] AC] P] Q] W] Sum]. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 assert (C:In c R) by (apply inside;auto).
 destruct (alive _ _ _ U I A N) as (t&T&D).
 pose proof (tone_eq F R a b t U I B T AB) as T1.
 pose proof (tone_eq F R a c t U I C T AC) as T2.
 assert (K:9<=k F R x<=10).
 { rewrite (k_count _ _ _ _ _ _ U I H),(pair_flip F R x a),(pair_flip F R x b),
    (pair_flip F R x c),(tone_one _ _ _ _ U I A T),
    (tone_one _ _ _ _ U I B T1),(tone_one _ _ _ _ U I C T2);lia. }
 split;auto. split;[apply link_in;auto|].
 - split.
   + intros y M. apply in_strip in M. rewrite inside in M.
     destruct M as [[J|[<-|[<-|<-]]] D1];[congruence| | |].
     * exact (degree_in_face _ _ _ _ _ _ U I H P).
     * exact (degree_in_face _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) Q).
     * exact (degree_in_face _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) W).
   + destruct (member_size _ _ U _ I) as [L0 N0].
     destruct (strip_info _ _ N0 X) as [N1 L1].
     assert (D1:~In t (strip x R)) by (rewrite in_strip;tauto).
     assert (G:exists f,tetra (Lx x F) (t::strip x R) f).
     { apply face_choice;[constructor;auto|cbn [length];lia|].
       intros y [<-|J].
       - exists (strip x R). split;[apply link_in;auto|].
         intro z;cbn [In];intuition congruence.
       - apply in_strip in J. rewrite inside in J.
         destruct J as [[J|[<-|[<-|<-]]] D2];[congruence| | |].
         + exact (face_link _ _ _ _ _ _ _ U I H T).
         + exact (face_link _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) T1).
         + exact (face_link _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) T2). }
     destruct G as [f G]. exists (t::strip x R),f. split;auto.
     destruct (proj2 (proj2 G) t (in_eq _ _)) as [J Z].
     assert (M:f t=strip x R).
     { apply (@SetNoDup_setEq_eq _ _ _ (proj1 (proj2 (Lx_reg x F U))) J (link_in _ _ _ I X)).
       split;intros z G0;[rewrite Z in G0|rewrite Z];cbn [In] in *;intuition congruence. }
     apply in_map_iff. exists t;split;auto;left;auto.
Qed.
Lemma shape_facts F R x : Regular 4 F -> In R F -> In x R ->
 qualifies F R x=true -> 9<=k F R x<=10 /\
 (15<=length (starF x F) -> tight_face (Lx x F) (strip x R)).
Proof.
 intros U I X E. destruct (bounded_shape _ _ _ U I X E) as [K [J T]].
 split;auto. intro L. split;auto. split;auto.
 pose proof (dec_sum (strip x R) (Lx x F)) as G. unfold k in K.
 rewrite Lx_eq in K. rewrite Lx_eq,map_length in G. rewrite Lx_eq;lia.
Qed.
Definition chosen F x := filter (fun R=>qualifies F R x) (starF x F).
Theorem four_special F x : Regular 4 F -> 15<=length (starF x F) ->
 length (chosen F x)<=4.
Proof.
 intros U H. rewrite <- (map_length (strip x)). apply (four_tight_faces _ _ (Lx_reg x F U)).
 -
   pose proof (SetNoDup_NoDup (proj1 (proj2 (Lx_reg x F U)))) as N.
   rewrite Lx_eq in N. unfold chosen. revert N. generalize (starF x F).
   intros L. induction L as [|R L IH];[constructor|]. cbn [map filter]. intro G.
   inversion G;subst. destruct (qualifies F R x);[|apply IH;auto].
   constructor;[|apply IH;auto]. intro J. apply in_map_iff in J as (A&E&I).
   apply filter_In in I. apply H2,in_map_iff. exists A;tauto.
 - intros A I. apply in_map_iff in I as (R&<-&I). apply filter_In in I as [J E].
   apply filter_In in J as [I X]. apply memb_true_iff in X.
   exact (proj2 (shape_facts _ _ _ U I X E) H).
Qed.
Print Assumptions four_special.
