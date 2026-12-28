(** A cut is valid for every completion that contains its five witnesses.
    We allow repeated witnesses. Row order and point order are immaterial. *)
From Coq Require Import List Arith Bool Lia NArith.
From Sunflower Require Import Sets Sunflower CensusGen CensusSearch.
Import ListNotations.
Definition present (F:Family) x := exists B, In B F /\ SetEq (bits x) B.
Definition hit F x :=
 if existsb (N.eqb x) (map rowmask F) then 1 else 0.
Lemma hit_present F x : hit F x = 1 <-> present F x.
Proof.
  unfold hit.
  assert (E: forall b:bool, (if b then 1 else 0)=1 <-> b=true)
    by (destruct b; intuition discriminate).
  rewrite E, existsb_exists. split.
  - intros (y&H&E1). apply in_map_iff in H as (A&<-&HA).
    exists A; split; auto. apply SetEq_mask. rewrite mask_bits. apply N.eqb_eq; exact E1.
  - intros (A&HA&HE). exists (rowmask A); split; [apply in_map;exact HA|].
    apply SetEq_mask in HE. rewrite mask_bits in HE. apply N.eqb_eq;exact HE.
Qed.
Definition bad z w y :=
 negb (N.eqb z w) && negb (N.eqb z y) && negb (N.eqb w y) &&
 N.eqb (N.land z w) (N.land z y) && N.eqb (N.land z y) (N.land w y).
Lemma bad_sound F z w y : bad z w y = true ->
  present F z -> present F w -> present F y -> ContainsKSunflower 3 F.
Proof.
  unfold bad. rewrite !andb_true_iff, !negb_true_iff, !N.eqb_neq, !N.eqb_eq.
  intros [[[[Hzw Hzy] Hwy] E1] E2] Hz Hw Hy.
    set (A := CensusGen.bits z). set (B := CensusGen.bits w). set (C := CensusGen.bits y).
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
    + intros X [<- | [<- | [<- | []]]]; [exact Hz | exact Hw | exact Hy].
    + split; [reflexivity |]. exists core. split.
      * constructor; [| constructor; [| constructor; [| constructor]]].
        -- intros X [<- | [<- | []]]; [apply Hne, Hzw | apply Hne, Hzy].
        -- intros X [<- | []]. apply Hne, Hwy.
        -- intros X [].
      * intros X Y HX HY HXY.
        destruct HX as [<- | [<- | [<- | []]]]; destruct HY as [<- | [<- | [<- | []]]];
          try (exfalso; apply HXY; reflexivity).
        all: apply Hpair; [auto | auto |];
             first [ exact Hzw | intro Euv; apply Hzw; symmetry; exact Euv
                   | exact Hzy | intro Euv; apply Hzy; symmetry; exact Euv
                   | exact Hwy | intro Euv; apply Hwy; symmetry; exact Euv ].
Qed.
Lemma edge F a b r : ~ContainsKSunflower 3 F ->
 bad a b r = true -> present F r -> hit F a + hit F b <= 1.
Proof.
 intros H Hbad Hr.
 assert (V : forall x, hit F x=1 \/ hit F x=0).
 { intro x. unfold hit. destruct (existsb _ _);auto. }
 destruct (V a) as [A|A], (V b) as [B|B];try lia.
 exfalso. apply H. eapply bad_sound;[exact Hbad|apply hit_present;exact A|apply hit_present;exact B|exact Hr].
Qed.
Record Certificate := cert {a:N;b:N;c:N;d:N;e:N;ab:N;bc:N;cd:N;de:N;ea:N}.
Definition good q :=
 bad (a q) (b q) (ab q) && bad (b q) (c q) (bc q) &&
 bad (c q) (d q) (cd q) && bad (d q) (e q) (de q) && bad (e q) (a q) (ea q).
Definition respects q := forall F, ~ContainsKSunflower 3 F ->
 present F (ab q) -> present F (bc q) -> present F (cd q) ->
 present F (de q) -> present F (ea q) ->
 hit F (a q)+hit F (b q)+hit F (c q)+hit F (d q)+hit F (e q) <= 2.
Theorem odd_cycle q : good q = true -> respects q.
Proof.
 unfold good. rewrite !andb_true_iff. intros [[[[A B] C] D] E] F H U V W X Y.
 pose proof (edge _ _ _ _ H A U). pose proof (edge _ _ _ _ H B V).
 pose proof (edge _ _ _ _ H C W). pose proof (edge _ _ _ _ H D X).
 pose proof (edge _ _ _ _ H E Y). lia.
Qed.
Theorem all_sound L : forallb good L = true -> forall q, In q L -> respects q.
Proof. rewrite forallb_forall. intros H q I. apply odd_cycle, H, I. Qed.
Print Assumptions odd_cycle.
