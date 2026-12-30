(** Adapt the minimal representative construction of CensusSearch.node_of_family
    to regular systems of triples, preserving the disjointness bound. *)
Require Export CensusStep.
Import ListNotations.
Local Open Scope nat_scope.
Definition short6 L := Regular 3 L /\ forall A, In A L -> num A L<=6.
Definition eligible13 K := ssorted K /\ MinK K /\ short6 (fam K).

Lemma equal_degree L G A B : Distinct L -> Distinct G -> SetEq A B ->
 SubFamilySetEq L G -> SubFamilySetEq G L -> num A L=num B G.
Proof.
 intros M N E P Q. apply length_SetEq_families;try apply SetNoDup_filter;auto.
 - intros T H. apply in_DisjointFrom in H as [H J]. destruct (P _ H) as (R&I&U).
   exists R;split;auto. apply in_DisjointFrom;split;auto;apply (proj1 (eq_dis _ _ _ _ E U)),J.
 - intros R H. apply in_DisjointFrom in H as [H J]. destruct (Q _ H) as (T&I&U).
   exists T;split;auto. apply in_DisjointFrom;split;auto;apply (proj2 (eq_dis _ _ _ _ E (SetEq_sym U))),J.
Qed.
Lemma covered_short L G : Regular 3 G -> short6 L -> Covered L G -> short6 G.
Proof.
 intros V [[U [D N]] H] (g&h&I&J&P&Q). split;auto.
 intros A W. destruct (Q _ (in_map (rmap g) _ _ W)) as (B&R&E).
 assert (M:Distinct (rmapF g G)).
 { apply SetNoDup_map;[apply V|intros;apply (proj1 (rmap_SetEq_iff g h I _ _));assumption]. }
 rewrite <- (rel_num g h I A G), (equal_degree _ _ _ B M D E Q P). apply H,R.
Qed.

Theorem short_node D : short6 D -> exists K,
 eligible13 K /\ length K=length D /\ Covered D (fam K).
Proof.
 intros H. pose proof H as [[HU [HD Hno]] HI].
  pose proof (NoDup_mask_of_Distinct D HD) as HndD.
  destruct (CensusGen.minimal_relabel D HndD) as [p [Hp [_ Hmin]]].
  set (g := CensusGen.pf p). set (h := CensusGen.pinv p).
  assert (Hhg : forall x, h (g x) = x) by (intros x; apply CensusGen.pinv_pf, Hp).
  assert (Hgh : forall x, g (h x) = x) by (intros x; apply CensusGen.pf_pinv, Hp).
  set (K := CensusGen.key (CensusGen.relab g D)).
  assert (HndA : NoDup (map CensusGen.rowmask (CensusGen.relab g D))).
  { unfold CensusGen.relab; rewrite map_map. apply (CensusGen.NoDup_map_transfer _ _ CensusGen.rowmask _ D HndD).
    intros u w _ _ E. apply (CensusGen.mask_map_inj g h Hhg), E. }
  assert (HK : CensusGen.ssorted K) by (apply CensusGen.sortN_ssorted, HndA).
  (* rows of the node and rows of the relabelled family correspond *)
  assert (Hrow : forall m, In m K -> exists s, In s D /\ m = CensusGen.rowmask (map g s)).
  { intros m Hm. apply CensusGen.in_key in Hm as [s' [Hs' E]]. unfold CensusGen.relab in Hs'.
    apply in_map_iff in Hs' as [s [<- Hs]]. exists s; split; [exact Hs | exact E]. }
  assert (Hrow' : forall s, In s D -> In (CensusGen.rowmask (map g s)) K).
  { intros s Hs. apply CensusGen.in_key. exists (map g s); split; [unfold CensusGen.relab; apply in_map, Hs | reflexivity]. }
  assert (Hcov : Covered D (CensusGen.fam K)).
  { exists h, g. split; [exact Hgh | split; [exact Hhg |]]. split.
    - intros s Hs. exists (rmap h (CensusGen.bits (CensusGen.rowmask (map g s)))). split.
      + unfold rmapF, CensusGen.fam. apply in_map, in_map, Hrow', Hs.
      + split; intros x Hx; unfold rmap in *.
        * apply in_map_iff. exists (g x); split; [apply Hhg |]. apply CensusGen.bits_mask_seteq, in_map, Hx.
        * apply in_map_iff in Hx as [y [<- Hy]]. apply CensusGen.bits_mask_seteq, in_map_iff in Hy as [z [<- Hz]].
          rewrite Hhg; exact Hz.
    - intros X HX. unfold rmapF, CensusGen.fam in HX. rewrite map_map in HX.
      apply in_map_iff in HX as [m [<- Hm]]. destruct (Hrow m Hm) as [s [Hs ->]].
      exists s; split; [exact Hs |]. split; intros x Hx; unfold rmap in *.
      + apply in_map_iff in Hx as [y [<- Hy]]. apply CensusGen.bits_mask_seteq, in_map_iff in Hy as [z [<- Hz]].
        rewrite Hhg; exact Hz.
      + apply in_map_iff. exists (g x); split; [apply Hhg |]. apply CensusGen.bits_mask_seteq, in_map, Hx. }
  assert (Hlen : forall m, In m K -> length (CensusGen.bits m) = 3).
  { intros m Hm. destruct (Hrow m Hm) as [s [Hs ->]]. pose proof HU as HU'. unfold Uniform in HU'. rewrite Forall_forall in HU'.
    destruct (HU' s Hs) as [Hl Hnd].
    rewrite (length_seteq_NoDup _ (map g s) (CensusGen.bits_NoDup _)).
    - rewrite map_length; exact Hl.
    - apply FinFun.Injective_map_NoDup; [intros x y E; rewrite <- (Hhg x), E, Hhg; reflexivity | exact Hnd].
    - apply bits_seteq. }
  exists K. split.
  - split;[exact HK|]. split;[exact Hmin|]. apply (covered_short D);auto.
    split.
    + unfold Uniform. apply Forall_forall. intros r Hr. unfold fam in Hr.
      apply in_map_iff in Hr as [m [<- Hm]]. split; [apply Hlen, Hm|apply bits_NoDup].
    + split.
      * apply Distinct_of_NoDup_mask. rewrite map_mask_fam. apply ssorted_NoDup, HK.
      * intro Hc. apply Hno. apply (ContainsKSunflower_rmapF h g Hgh Hhg) in Hc.
        apply (ContainsKSunflower_SubFamilySetEq Hc). intros X HX.
        unfold rmapF in HX. apply in_map_iff in HX as [Y [<- HY]]. unfold fam in HY.
        apply in_map_iff in HY as [m [<- Hm]]. destruct (Hrow m Hm) as [s [Hs ->]].
        exists s;split;auto. split;intros x Hx;unfold rmap in *.
        -- apply in_map_iff in Hx as [y [<- Hy]]. apply bits_mask_seteq, in_map_iff in Hy as [z [<- Hz]].
           rewrite Hhg;auto.
        -- apply in_map_iff. exists (g x);split;auto. apply bits_mask_seteq,in_map,Hx.
  - split;[unfold K,key,relab;rewrite length_sortN,!map_length;auto|exact Hcov].
Qed.
