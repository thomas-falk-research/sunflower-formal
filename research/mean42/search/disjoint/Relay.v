(** Universal point argument supplied in the external review of 344d10e6. *)
Require Export SeventySeven.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma avoid_touch_twice P A X x r :
  joined80 P X -> 7 <= length P -> universal78 P x ->
  In x (points A) -> Disjoint (points A) (points X) -> In r X ->
  2 <= length (inter r (points P)).
Proof.
  intros H LP U Xpt D R.
  destruct (le_lt_dec 2 (length (inter r (points P)))); auto.
  destruct (single78 _ _ _ H R ltac:(lia) l) as (y & Yr & Uy).
  pose proof (unique78 _ _ _ (left80 _ _ H) LP U Uy); subst y.
  exfalso. apply (D x Xpt). apply in_points; exists r; auto.
Qed.

Lemma relay_side P A Q X :
  joined80 P X -> joined80 X Q -> 7 <= length P -> 11 <= length Q ->
  (exists x, In x (points A) /\ universal78 P x) ->
  Disjoint (points A) (points X) -> Disjoint (points P) (points Q) ->
  forall S, (forall t, In t S <-> In t (points X) /\ In t (points Q)) ->
  side_two X S.
Proof.
  intros HPX HXQ LP LQ (x & Xpt & Ux) DAX DPQ S HS r R.
  pose proof (avoid_touch_twice P A X x r HPX LP Ux Xpt DAX R) as H2.
  destruct (member_size _ _ (left80 _ _ HXQ) r R) as [M N].
  pose proof (free_upper78 P Q r M N DPQ H2) as Hup.
  pose proof (touch_twice X Q r HXQ R LQ) as Hlo.
  assert (V : Permutation (inter r S) (inter r (points Q))).
  { apply NoDup_Permutation; auto using inter_NoDup.
    intro t; rewrite !in_inter_iff, HS.
    pose proof (member_Subset_points X r R t); tauto. }
  rewrite (Permutation_length V); lia.
Qed.

Theorem universal_relay C2 C3 C4 C5 C6 C7 B4 B5 :
  joined80 C4 C2 -> joined80 C2 B4 -> joined80 B4 C3 ->
  joined80 C5 C7 -> joined80 C7 B5 -> joined80 B5 C6 ->
  joined80 C6 C3 -> joined80 C4 C6 -> joined80 C5 C3 ->
  7 <= length C4 -> 7 <= length C5 ->
  11 <= length C2 -> 11 <= length C3 ->
  11 <= length C6 -> 11 <= length C7 ->
  11 <= length B4 -> 11 <= length B5 ->
  Disjoint (points C4) (points B4) -> Disjoint (points C3) (points C2) ->
  Disjoint (points C5) (points B5) -> Disjoint (points C6) (points C7) ->
  Disjoint (points C2) (points C6) -> Disjoint (points C4) (points C3) ->
  Disjoint (points C7) (points C3) -> Disjoint (points C5) (points C6) ->
  False.
Proof.
  intros J42 J2B4 JB43 J57 J7B5 JB56 J63 J46 J53
         L4 L5 L2 L3 L6 L7 LB4 LB5
         D4B4 D32 D5B5 D67 D26 D43 D73 D56.
  pose proof (common78 C4 C2 B4 C3 J42 J2B4 JB43 ltac:(lia) L2 LB4 L3 D4B4 D32) as U4.
  pose proof (common78 C5 C7 B5 C6 J57 J7B5 JB56 ltac:(lia) L7 LB5 L6 D5B5 D67) as U5.
  set (S := inter (points C6) (points C3)).
  assert (HS : forall t, In t S <-> In t (points C6) /\ In t (points C3))
    by (intro; apply in_inter_iff).
  pose proof (relay_side C4 C2 C3 C6 J46 J63 L4 L3 U4 D26 D43 S HS) as S6.
  pose proof (relay_side C5 C7 C6 C3 J53 (rev80 _ _ J63) L5 L6 U5 D73 D56 S
                ltac:(intro t; rewrite HS; tauto)) as S3.
  pose proof (shared_support_cap C6 C3 S J63 S6 S3 ltac:(apply inter_NoDup, points_NoDup) HS).
  lia.
Qed.
