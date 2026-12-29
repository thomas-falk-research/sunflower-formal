(** Transfer every nonempty trace from the entire link. No separated
    component, small support or split hypothesis is used. *)
Require Export Domain15 TriOrder.
Import ListNotations. Local Open Scope nat_scope.
Lemma whole_pull F R T x : In x R -> In x T -> strip x T<>[] ->
 cell (Lx x F) (strip x R) (strip x T) = map (strip x) (cell F R T).
Proof.
 intros X Y D. rewrite <-(pull_cell _ _ _ _ X Y D). unfold view.
 generalize (Lx x F). intro L. unfold cell,touch,Meeting.
 induction L as [|A L IH];auto. cbn [filter].
 destruct (negb (disjointb (strip x R) A)) eqn:B;[cbn [filter];rewrite IH;auto|].
 destruct (face _ _ _) eqn:C;auto. exfalso.
 apply face_spec in C. apply negb_false_iff,disjointb_correct in B.
 destruct (strip x T) as [|z t];[contradiction|].
 pose proof (proj2 C z (in_eq _ _)) as J. apply in_inter_iff in J. apply (B z);tauto.
Qed.
Lemma whole_chart F R a D g h Y : In a R -> Distinct (Lx a F) -> Distinct D ->
 (forall x:nat,g(h x)=x) -> SetEq (rmap h (strip a R)) Y ->
 SubFamilySetEq (rmapF h (Lx a F)) D -> SubFamilySetEq D (rmapF h (Lx a F)) ->
 chart F R a D h Y.
Proof.
 intros I X Z HG E A B T J AT N EJ.
 destruct (congr_ct _ _ _ _ _ _ (rmapF_Distinct h g HG _ X) Z A B E EJ) as [C K].
 unfold ct in C,K. rewrite (rcell h g HG),rmapF_length,(whole_pull _ _ _ _ I AT N),map_length in C,K.
 split;[symmetry;exact C|]. split.
 - intro H. apply SetEq_sym. specialize (K H). rewrite (rink h g HG) in K.
   unfold ink in *. rewrite (whole_pull _ _ _ _ I AT N) in K.
   destruct (cell F R T) as [|V L];[exact K|]. cbn [map hd] in K. rewrite peel in K by assumption. exact K.
 - intros W (P&L&M). apply cell_in in L as [L G].
   destruct (B P L) as [Q [Q1 Q2]].
   assert (Q3:In Q (cell (rmapF h (Lx a F)) (rmap h (strip a R)) (rmap h (strip a T)))).
   { apply cell_in. split;auto. eapply SetEq_trans;[exact (inter_SetEq_compat _ _ _ _ E (SetEq_sym Q2))|].
     eapply SetEq_trans;[exact G|apply SetEq_sym;exact EJ]. }
   rewrite (rcell h g HG),(whole_pull _ _ _ _ I AT N) in Q3. unfold rmapF in Q3.
   apply in_map_iff in Q3 as (S&<-&Q3). apply in_map_iff in Q3 as (S0&<-&Q3).
   exists (setminus S0 R). split;[exists S0;split;auto;apply SetEq_refl|].
   rewrite <- (peel a S0 R I), <- (rdiff h g HG).
   eapply SetEq_trans;[|exact M]. apply diff_same;[apply SetEq_sym;assumption|assumption].
Qed.
Definition encode_all E x := if memb x E then index_of x E else length E+x.
Definition decode_all E i := if i<?length E then nth i E 0 else i-length E.
Lemma undo_all E x : decode_all E (encode_all E x)=x.
Proof.
 unfold decode_all,encode_all. destruct (memb x E) eqn:A.
 - apply memb_true_iff in A. rewrite (proj2 (Nat.ltb_lt _ _) (index_of_lt _ _ A)),nth_index_of;auto.
 - rewrite (proj2 (Nat.ltb_ge (length E+x) (length E)) ltac:(lia));lia.
Qed.
Lemma marker E A : incl A E -> rowmask (rmap (encode_all E) A)=code E A.
Proof.
 intro H. unfold code,indices,rmap. f_equal. apply map_ext_in.
 intros x X. unfold encode_all. rewrite (proj2 (memb_true_iff _ _) (H x X));auto.
Qed.

Lemma reindex L book : Regular 3 L -> length L=15 ->
 (forall K,In K book -> length K=15 /\ NoDup K) -> covers15 L book ->
 exists K g h, In K book /\ (forall i:nat,g (h i)=i) /\ Distinct (fam K) /\
 Permutation (map rowmask (rmapF h L)) K /\
 SubFamilySetEq (rmapF h L) (fam K) /\ SubFamilySetEq (fam K) (rmapF h L).
Proof.
 intros G Len T (E&K&N&I&W&P).
 destruct (T _ I) as [D U].
 set (h:=encode_all E). set (g:=decode_all E).
 assert (A:forall i:nat,g (h i)=i) by apply undo_all.
 assert (V:Permutation (map rowmask (rmapF h L)) K).
 { apply NoDup_Permutation;[apply NoDup_mask_of_Distinct,(rmapF_Distinct h g A),G|exact U|].
   intros i. unfold rmapF. rewrite !in_map_iff. split.
   - intros (y&<-&Z). apply in_map_iff in Z as (R&<-&J).
     destruct (P _ J) as [R1 R2]. unfold h. rewrite (marker _ _ R2);auto.
   - intro J. destruct (W _ J) as (R&R1&R2&->).
     exists (rmap h R). split;[apply marker;auto|apply in_map;auto]. }
 assert (Z:Distinct (fam K)).
 { apply Distinct_of_NoDup_mask. rewrite map_mask_fam;auto. }
 exists K,g,h. split;auto. split;auto. split;auto. split;auto. split.
 - intros Y J. exists (bits (rowmask Y)). split.
   + apply in_map. eapply Permutation_in;[exact V|apply in_map;auto].
   + apply SetEq_sym,bits_seteq.
 - intros Y J. apply in_map_iff in J as (m&<-&J). eapply Permutation_in in J;[|apply Permutation_sym,V].
   apply in_map_iff in J as (R&<-&R1). exists R;split;auto. apply bits_seteq.
Qed.
