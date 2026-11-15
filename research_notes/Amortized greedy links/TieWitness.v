(** A kernel-checked witness that maximum-degree tie choices can change
    the additive chain budget. This is NOT a sunflower upper bound. *)
From Coq Require Import List Arith Lia Bool QArith.
From Sunflower Require Import Sets Sunflower Spread Reflect F23 Intersecting.
Import ListNotations.
Open Scope nat_scope.

Definition witness : Family :=
  [[0;1;3;4]; [0;2;3;4]; [1;2;3;4]; [0;1;2;5];
   [0;2;3;5]; [1;2;3;5]; [0;1;4;5]].

Example witness_uniform : Uniform 4 witness.
Proof. apply uniformb_correct. reflexivity. Qed.

Example witness_distinct : Distinct witness.
Proof. apply distinctb_correct. reflexivity. Qed.

Example witness_free : ~ ContainsKSunflower 3 witness.
Proof.
  intro H. apply sunflower3b_sound in H. vm_compute in H. discriminate.
Qed.

Lemma star_outside_support : forall F y,
  ~ In y (concat F) -> star y F = [].
Proof.
  induction F as [|A F IH]; intros y H; [reflexivity|].
  assert (HA : ~ In y A) by (intro Hy; apply H; apply in_or_app; left; exact Hy).
  assert (HF : ~ In y (concat F))
    by (intro Hy; apply H; apply in_or_app; right; exact Hy).
  change ((if memb y A then A :: star y F else star y F) = []).
  assert (E : memb y A = false) by (apply memb_false_iff; exact HA).
  rewrite E. exact (IH y HF).
Qed.

Definition maxpointb (F : Family) (x : nat) : bool :=
  (0 <? length (star x F)) &&
  forallb (fun y => length (star y F) <=? length (star x F)) (concat F).

Lemma maxpointb_sound : forall F x,
  maxpointb F x = true ->
  (0 < length (star x F)) /\
  (forall y, length (star y F) <= length (star x F)).
Proof.
  intros F x H. unfold maxpointb in H.
  apply andb_true_iff in H as [Hpos Hmax].
  apply Nat.ltb_lt in Hpos. split; [exact Hpos|].
  intro y. destruct (in_dec Nat.eq_dec y (concat F)) as [Hin|Hout].
  - apply forallb_forall with (x := y) in Hmax; [|exact Hin].
    apply Nat.leb_le. exact Hmax.
  - rewrite (star_outside_support F y Hout). simpl. lia.
Qed.

Inductive GreedyChain : Family -> list nat -> Prop :=
| chain_done : GreedyChain [[]] []
| chain_step : forall F x xs,
    0 < length (star x F) ->
    (forall y, length (star y F) <= length (star x F)) ->
    GreedyChain (link [x] F) xs -> GreedyChain F (x :: xs).

Fixpoint greedyb (F : Family) (xs : list nat) : bool :=
  match xs with
  | [] => if list_eq_dec (list_eq_dec Nat.eq_dec) F [[]] then true else false
  | x :: rest => maxpointb F x && greedyb (link [x] F) rest
  end.

Lemma greedyb_sound : forall xs F,
  greedyb F xs = true -> GreedyChain F xs.
Proof.
  induction xs as [|x xs IH]; intros F H; simpl in H.
  - destruct (list_eq_dec (list_eq_dec Nat.eq_dec) F [[]]);
      [subst F; constructor|discriminate].
  - apply andb_true_iff in H as [Hmax Hrest].
    apply maxpointb_sound in Hmax as [Hpos Hmax].
    apply chain_step; [exact Hpos|exact Hmax|apply IH; exact Hrest].
Qed.

Fixpoint cost (F : Family) (xs : list nat) : Q :=
  match xs with
  | [] => 0%Q
  | x :: rest =>
      ((inject_Z (Z.of_nat (length F)) /
        inject_Z (Z.of_nat (length (star x F)))) +
       cost (link [x] F) rest)%Q
  end.

Definition left_choices := [0;1;4;3].
Definition right_choices := [3;2;5;1].

Example left_chain : GreedyChain witness left_choices.
Proof. apply greedyb_sound. vm_compute. reflexivity. Qed.

Example right_chain : GreedyChain witness right_choices.
Proof. apply greedyb_sound. vm_compute. reflexivity. Qed.

Example left_cost : (cost witness left_choices == 197 / 30)%Q.
Proof. vm_compute. reflexivity. Qed.

Example right_cost : (cost witness right_choices == 133 / 20)%Q.
Proof. vm_compute. reflexivity. Qed.

Theorem ties_change_cost :
  ~ (cost witness left_choices == cost witness right_choices)%Q.
Proof. vm_compute. discriminate. Qed.

Print Assumptions witness_free.
Print Assumptions left_chain.
Print Assumptions right_chain.
Print Assumptions ties_change_cost.
