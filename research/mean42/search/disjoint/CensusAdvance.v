(** Coverage of every minimal short system by the reflected search. *)
Require Export CensusNode.
Import ListNotations.
Local Open Scope nat_scope.
Lemma all_fast {A:Type} (p:A->bool) l :
 fastall p l=true <-> forall a,In a l -> p a=true.
Proof.
 induction l as [|a l IH];simpl;[intuition|].
 destruct (p a) eqn:E;[rewrite IH;firstorder congruence|].
 split;[discriminate|intro H;specialize (H _ (or_introl eq_refl));congruence].
Qed.
Lemma cap_degree K x : degree K x=num (bits x) (fam K).
Proof.
 assert (E:forall y,away x y=disjointb (bits x) (bits y)).
 { intro y;apply eq_true_iff_eq. unfold away. rewrite N.eqb_eq,disjointb_correct.
   split.
   - intros H z X Y. assert (W:In z (bits (N.land x y))) by (apply in_bits_land;auto).
     rewrite H in W;exact W.
   - intros H. apply bits_mask_eq. split.
     + intros z X. apply in_bits_land in X. exfalso;apply (H z);tauto.
     + intros z V;contradiction. }
 unfold degree,num,fam,miss,DisjointFrom. induction K;[auto|].
 simpl. rewrite <-E. destruct (away x a);simpl;auto.
Qed.
Lemma cap_in K x : short6 (fam K) -> In x K -> degree K x<=6.
Proof. intros [_ H] I;rewrite cap_degree;apply H,in_map,I. Qed.
Lemma past K y : eligible13 (K++[y]) -> eligible13 K.
Proof.
 intros (T&M&U&H). split;[apply (ssorted_snoc _ _ T)|]. split;[apply MinK_parent with y;auto|].
 rewrite fam_app1 in U,H.
 assert (I:incl (fam K) (fam K++[bits y])) by (intros a A;apply in_app_iff;auto).
 assert (V:Regular 3 (fam K)).
 { apply (reg_sub _ _ _ U);auto. apply (NoDup_app_remove_r _ [bits y]),SetNoDup_NoDup,U. }
 split;auto. intros A J. eapply Nat.le_trans;[|apply (H _ (I _ J))].
 apply NoDup_incl_length;[apply NoDup_filter,SetNoDup_NoDup,V|].
 intros B W;apply in_DisjointFrom in W as [W L];apply in_DisjointFrom;auto.
Qed.

(** The same obstruction as in CensusSearch.validb_complete, without
    requiring intersections between every two old rows. *)
Lemma no_core K' y z w : Regular 3 (fam (K'++[y])) ->
 In z K' -> In w K' -> z<>w -> N.land z w=N.land z y -> N.land z y=N.land w y -> False.
Proof.
 rewrite fam_app1. intros [HU [HD Hno]] Hzk Hwk Hzw E1 E2.
  set (F := CensusGen.fam K' ++ [CensusGen.bits y]) in *.
  assert (Hy : In (CensusGen.bits y) F) by (apply in_app_iff; right; left; reflexivity).
  assert (Hz : forall z, In z K' -> In (CensusGen.bits z) F) by (intros r Hr; apply in_app_iff; left; apply in_map, Hr).
  assert (Hdy : forall z, In z K' -> z <> y).
  { intros r Hrk Er. subst r. apply (SetNoDup_last _ _ HD (bits y)); [apply in_map,Hrk|apply SetEq_refl]. }
    apply Hno. set (A := CensusGen.bits z). set (B := CensusGen.bits w). set (C := CensusGen.bits y).
    set (core := CensusGen.bits (N.land z w)).
    assert (Hne : forall u v, u <> v -> ~ SetEq (CensusGen.bits u) (CensusGen.bits v)).
    { intros u v Huv Hs. apply Huv, bits_mask_eq, Hs. }
    assert (Hpair : forall u v, (u = z \/ u = w \/ u = y) -> (v = z \/ v = w \/ v = y) -> u <> v ->
              SetEq (inter (CensusGen.bits u) (CensusGen.bits v)) core).
    { intros u v Hu Hv Huv. eapply SetEq_trans; [apply inter_bits |]. unfold core.
      assert (Hl : N.land u v = N.land z w).
      { destruct Hu as [-> | [-> | ->]]; destruct Hv as [-> | [-> | ->]]; try (exfalso; apply Huv; reflexivity).
        - reflexivity.
        - symmetry; exact E1.
        - rewrite N.land_comm. reflexivity.
        - rewrite <- E2, <- E1. reflexivity.
        - rewrite N.land_comm, <- E1. reflexivity.
        - rewrite N.land_comm, <- E2, <- E1. reflexivity. }
      rewrite Hl. apply SetEq_refl. }
    exists [A; B; C]. split.
    + apply SubFamilySetEq_incl. intros X [<- | [<- | [<- | []]]]; [apply Hz, Hzk | apply Hz, Hwk | exact Hy].
    + split; [reflexivity |]. exists core. split.
      * constructor; [| constructor; [| constructor; [| constructor]]].
        -- intros X [<- | [<- | []]]; [apply Hne, Hzw | apply Hne, Hdy, Hzk].
        -- intros X [<- | []]. apply Hne, Hdy, Hwk.
        -- intros X [].
      * intros X Y HX HY HXY.
        destruct HX as [<- | [<- | [<- | []]]]; destruct HY as [<- | [<- | [<- | []]]];
          try (exfalso; apply HXY; reflexivity).
        all: apply Hpair; [auto | auto |];
             first [ exact Hzw | intro Euv; apply Hzw; symmetry; exact Euv
                   | exact (Hdy z Hzk) | intro Euv; apply (Hdy z Hzk); symmetry; exact Euv
                   | exact (Hdy w Hwk) | intro Euv; apply (Hdy w Hwk); symmetry; exact Euv ].
Qed.
Lemma avoids_ok K y : Regular 3 (fam (K++[y])) -> avoids K y=true.
Proof.
 intro V. assert (U:forall L,incl L K -> NoDup L -> avoids L y=true).
 { induction L as [|x L IH];intros I J;[auto|]. inversion J;subst.
   cbn [avoids]. rewrite IH;[|intros z Z;apply I;right;auto|auto].
   match goal with |- (if ?f then _ else _) = true => assert (HH:f=true); [|rewrite HH;reflexivity] end. apply all_fast. intros z Z.
   destruct (N.eqb_spec (N.land x y) (N.land x z)) as [E|];[|reflexivity].
   destruct (N.eqb_spec (N.land x y) (N.land y z)) as [B|];[|reflexivity].
   rewrite (N.land_comm y z) in B. exfalso;apply (no_core _ _ x z V);try apply I;simpl;auto;congruence. }
 apply U;[apply incl_refl|]. apply (NoDup_app_remove_r _ [y]).
 rewrite <-(map_mask_fam (K++[y])). apply NoDup_mask_of_Distinct,V.
Qed.
Lemma pool_spec n : choices n=pool n.
Proof.
 unfold choices,pools. rewrite nth_error_map. destruct (nth_error (seq 0 18) n) eqn:E;auto.
 assert (n0=n).
 { apply nth_error_In in E as V. apply in_seq in V.
   assert (W:n<18).
   { rewrite <-(seq_length 18 0). apply nth_error_Some. rewrite E;discriminate. }
   assert (Y:nth n (seq 0 18) 0=n) by (rewrite seq_nth;auto).
   rewrite (nth_error_nth _ _ 0 E) in Y;auto. }
 subst;auto.
Qed.
Lemma fresh_choice K y : eligible13 (K++[y]) -> In y (choices (nl (fam K))).
Proof.
 intros (T&M&U&H).
 rewrite pool_spec. apply filter_In;split.
 - apply (last_in_cand 3 K y T M). apply (member_size _ _ U).
   rewrite fam_app1;apply in_app_iff;right;left;auto.
 - apply all_fast. intros i I. apply in_seq in I. apply in_bits.
   assert (N:nl [bits y]<=nl (fam (K++[y]))).
   { apply nl_mono. rewrite fam_app1,concat_app;intros a A;apply in_app_iff;auto. }
   pose proof (MinK_no_gap _ T M i ltac:(lia)) as V.
   rewrite fam_app1,concat_app,in_app_iff in V. destruct V as [V|V].
   + pose proof (nl_bound _ _ V);lia.
   + cbn [concat] in V;rewrite app_nil_r in V;auto.
Qed.
Lemma next_complete K y : eligible13 (K++[y]) -> In (K++[y]) (next_rows K).
Proof.
 intro W. pose proof W as (T&M&V&P).
 assert (A:(last K 0%N <? y)%N=true).
 { apply N.ltb_lt. destruct (ssorted_snoc _ _ T) as [_ Y].
   destruct K as [|x K] using rev_ind.
   - cbn [last]. destruct y;[|reflexivity].
     pose proof (member_size _ _ V [] ltac:(simpl;auto)) as [J _];discriminate.
   - rewrite last_last. apply Y,in_app_iff;right;left;auto. }
 assert (B:fastall (fun z=>negb (away z y)) (tight K)=true).
 { apply all_fast. intros z J. apply filter_In in J as [J C]. apply Nat.leb_le in C.
   pose proof (cap_in _ z (conj V P) (ltac:(apply in_app_iff;auto))) as H.
   unfold degree in *. rewrite filter_app,app_length in H;cbn [filter] in H.
   destruct (away z y);simpl in *;auto;lia. }
 pose proof (cap_in _ y (conj V P) ltac:(apply in_app_iff;right;left;auto)) as H.
 unfold degree in H;rewrite filter_app,app_length in H.
 assert (D:(degree K y<=?6)=true) by (apply Nat.leb_le;unfold degree;lia).
 unfold next_rows. apply in_map_iff. exists y. split;auto. apply filter_In.
 split;[apply fresh_choice,W|]. cbv beta zeta. rewrite A,B,(avoids_ok _ _ V),D;auto.
Qed.
