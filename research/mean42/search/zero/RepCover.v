(** A source leaf is checked against a representative, with a single
    renaming for its entire incidence structure. Only forward inclusion
    is needed here. Distinctness and length come from the actual link. *)
Require Export FullChart RepData.
Import ListNotations. Local Open Scope nat_scope.

Definition sends K E (R:list N) :=
 forallb (fun m=>existsb (N.eqb m) R)
    (map rowmask (rmapF (encode_all E) (fam K))).
Fixpoint verify_maps d reps leaves (C:list (nat*list nat)) :=
 match leaves,C with
 | [],[] => true
 | K::tail,(j,E)::rest =>
    let R:=nth j reps [] in
    (j<?length reps) && (length R=?d) && sends K E R && verify_maps d reps tail rest
 | _,_=>false
 end.
Lemma maps_ok15 : verify_maps 15 reps15 leaves15 maps15=true.
Proof. exact (eq_refl true <: verify_maps 15 reps15 leaves15 maps15=true). Qed.
Lemma maps_ok16 : verify_maps 16 reps16 leaves16 maps16=true.
Proof. exact (eq_refl true <: verify_maps 16 reps16 leaves16 maps16=true). Qed.

Lemma get_map d reps leaves C K : verify_maps d reps leaves C=true -> In K leaves ->
 exists E R, In R reps /\ length R=d /\
 incl (map rowmask (rmapF (encode_all E) (fam K))) R.
Proof.
 revert C. induction leaves as [|B tail IH];[intros C _ H;contradiction|].
 intros [|[j E] rest] W [<-|I];try discriminate.
 - cbn [verify_maps] in W. rewrite !andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in W.
   destruct W as [[[A L] T] _]. exists E,(nth j reps []). split;[apply nth_In;auto|].
   split;auto. unfold sends in T. rewrite forallb_forall in T.
   intros m J. specialize (T _ J). apply existsb_exists in T as (n&H&Q).
   apply N.eqb_eq in Q. congruence.
 - apply (IH rest);auto. cbn [verify_maps] in W. apply andb_true_iff in W. tauto.
Qed.

Theorem reindex_rep L d book reps C : Regular 3 L -> length L=d ->
 verify_maps d reps book C=true -> covers15 L book ->
 exists K g h, In K reps /\ (forall i:nat,g (h i)=i) /\ Distinct (fam K) /\
 Permutation (map rowmask (rmapF h L)) K /\
 SubFamilySetEq (rmapF h L) (fam K) /\ SubFamilySetEq (fam K) (rmapF h L).
Proof.
 intros G Len T (E&B&N&I&W&P).
 destruct (get_map _ _ _ _ _ T I) as (U&K&J&D&M).
 set (h:=fun i=>encode_all U (encode_all E i)).
 set (g:=fun i=>decode_all E (decode_all U i)).
 assert (A:forall i:nat,g (h i)=i) by (intro i;unfold g,h;rewrite !undo_all;auto).
 assert (X:incl (map rowmask (rmapF h L)) K).
 { intros m H. apply in_map_iff in H as (Y&<-&H).
   apply in_map_iff in H as (R&<-&H). destruct (P _ H) as [R1 R2].
   apply M. apply in_map_iff. exists (rmap (encode_all U) (bits (code E R))). split.
   - rewrite <-(marker _ _ R2). apply SetEq_mask. unfold rmap,h.
     rewrite <- (map_map (encode_all E) (encode_all U) R). apply SetEq_map,bits_seteq.
   - apply in_map,in_map;auto. }
 assert (Y:NoDup (map rowmask (rmapF h L))) by
   (apply NoDup_mask_of_Distinct,(rmapF_Distinct h g A),G).
 assert (Z:length K<=length (map rowmask (rmapF h L))) by
   (rewrite map_length,rmapF_length;lia).
 pose proof (NoDup_incl_NoDup Y Z X) as ND.
 assert (V:Permutation (map rowmask (rmapF h L)) K).
 { apply NoDup_Permutation;auto. intro i. split;[apply X|apply (NoDup_length_incl Y Z X)]. }
 assert (F:Distinct (fam K)).
 { apply Distinct_of_NoDup_mask. rewrite map_mask_fam;auto. }
 exists K,g,h. split;auto. split;auto. split;auto. split;auto. split.
 - intros Q H. exists (bits (rowmask Q)). split.
   + apply in_map. eapply Permutation_in;[exact V|apply in_map;auto].
   + apply SetEq_sym,bits_seteq.
 - intros Q H. apply in_map_iff in H as (m&<-&H). eapply Permutation_in in H;[|apply Permutation_sym,V].
   apply in_map_iff in H as (R&<-&R1). exists R;split;auto. apply bits_seteq.
Qed.
Print Assumptions reindex_rep.
