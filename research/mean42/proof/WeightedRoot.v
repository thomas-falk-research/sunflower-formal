(** Conditional bridge to the actual sunflower-formal definitions.
    The combinatorial realization of ProfileCover is in the research note.
    It is NOT a theorem of this file. No imported certificate shards. *)
From Coq Require Import List ZArith Lia Permutation.
From Sunflower Require Import Sets Sunflower Intersecting IotaRate Stability4 LinkCombine.
Import ListNotations.
Open Scope Z_scope.
Definition root := list nat.
Definition weight := root -> Z.
Fixpoint tally {A : Type} (f : A -> Z) (l : list A) : Z :=
  match l with [] => 0 | a::l' => f a + tally f l' end.
Definition mass {A : Type} (l : list A) := Z.of_nat (length l).
Definition delta (A B : Family) := mass B - mass A.
Definition Flat (g:weight) (A:Family) (v:Z) := forall R, In R A -> g R = v.
Definition Split (F : Family) (g : weight) :=
  exists A B C : Family, Permutation F (A++B++C) /\
  Flat g A (delta A B) /\ Flat g B (delta B A) /\ Flat g C 0.
Definition gain (G:list weight) (R:root) := tally (fun g => g R) G.
Definition ProfileCover (F:Family) : Prop :=
  exists G, Forall (Split F) G /\
            forall R, In R F -> mass (Meeting R F) <= 48 + gain G R.
Lemma tsum_app {X} (f:X->Z) A B :
  tally f (A++B) = tally f A + tally f B.
Proof. induction A; simpl; lia. Qed.
Lemma tsum_perm {X} (f:X->Z) A B (H:Permutation A B) :
  tally f A = tally f B.
Proof. induction H; simpl; lia. Qed.
Lemma flat_sum g A v : Flat g A v -> tally g A = mass A * v.
Proof.
  induction A as [|a A IH]; intro Hv; [reflexivity|].
  assert (Ha:g a=v) by (apply Hv; left; reflexivity).
  assert (Hr:Flat g A v) by (intros b Hb; apply Hv; right; exact Hb).
  change (g a + tally g A = mass (a::A) * v).
  rewrite Ha, (IH Hr). unfold mass. change (v + Z.of_nat (length A) * v = Z.of_nat (S (length A)) * v). rewrite Nat2Z.inj_succ. ring.
Qed.
Lemma split_loss F g : Split F g -> tally g F <= 0.
Proof.
  intros (A&B&C&Hp&Ha&Hb&Hc).
  rewrite (tsum_perm g _ _ Hp), !tsum_app. rewrite
          (flat_sum _ _ _ Ha), (flat_sum _ _ _ Hb), (flat_sum _ _ _ Hc).
  unfold delta. pose proof (Z.square_nonneg (mass A - mass B)). unfold Z.square in *. nia.
Qed.
Lemma swap_tallies F G :
  tally (gain G) F = tally (fun g => tally g F) G.
Proof.
  induction G as [|g G IH].
  - cbn. induction F; simpl; auto.
  - change (tally (gain (g::G)) F = tally g F + tally (fun h => tally h F) G).
    rewrite <- IH. clear IH. induction F; [reflexivity|].
    unfold gain in *. simpl in *. lia.
Qed.
Lemma gain_nonpositive F G : Forall (Split F) G -> tally (gain G) F <= 0.
Proof.
  intros H; rewrite swap_tallies. induction H; simpl; [lia|].
  pose proof (split_loss F x H); lia.
Qed.
Lemma some_nonpositive (f:weight) (F:Family) :
  F<>[] -> tally f F <= 0 -> exists R, In R F /\ f R <= 0.
Proof.
  induction F as [|a F IH]; intros Hne H; [contradiction|].
  simpl in H. destruct (Z_le_gt_dec (f a) 0).
  - exists a; split; [left; reflexivity|assumption].
  - assert (F<>[]) by (intro E; subst; simpl in H; lia).
    destruct (IH H0 ltac:(lia)) as (R&HR&HL).
    exists R; split; [right; assumption|assumption].
Qed.
Theorem small_root F : ProfileCover F -> F<>[] ->
  exists R, In R F /\ (length (Meeting R F) <= 48)%nat.
Proof.
  intros (G&HS&Hm) Hne.
  destruct (some_nonpositive _ _ Hne (gain_nonpositive _ _ HS)) as (R&HR&HL).
  exists R; split; auto. specialize (Hm R HR); unfold mass in Hm; lia.
Qed.
Definition CoversFour : Prop :=
  forall F, Uniform 4 F -> Distinct F -> ~ContainsKSunflower 3 F -> ProfileCover F.

Theorem conditional_68 : CoversFour -> LinkDescent 4 21 54 -> GAtMost 4 68.
Proof.
  intros Hc Hd F HU HD Hno.
  destruct (list_eq_dec (list_eq_dec Nat.eq_dec) F []) as [E|Hne].
  - subst; simpl; lia.
  - destruct (small_root _ (Hc F HU HD Hno) Hne) as (R&HR&HM).
    pose proof (meeting_disjoint_partition R F).
    specialize (Hd F R HU HD Hno HR); lia.
Qed.
Theorem conditional_75 : CoversFour -> IotaAtMost 4 27 -> GAtMost 4 75.
Proof.
  intros Hc Hi F HU HD Hno.
  destruct (list_eq_dec (list_eq_dec Nat.eq_dec) F []) as [E|Hne].
  - subst; simpl; lia.
  - destruct (small_root _ (Hc F HU HD Hno) Hne) as (R&HR&HM).
    pose proof (meeting_disjoint_partition R F).
    assert (Hz:exists z, In z R).
    { destruct R as [|z R].
      - unfold Uniform in HU; rewrite Forall_forall in HU.
        specialize (HU [] HR); unfold UniformSet in HU; simpl in HU; lia.
      - exists z; left; reflexivity. }
    pose proof (DisjointFrom_length_le 4 27 F R Hi HU HD Hno HR Hz); lia.
Qed.
Print Assumptions conditional_68.
Print Assumptions conditional_75.
Check conditional_68.
Check conditional_75.
