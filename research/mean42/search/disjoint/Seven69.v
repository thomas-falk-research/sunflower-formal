Require Export Coverage13 SeventhChoice.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma upper34 F r : Regular 4 F -> In r F -> num r F<=34.
Proof.
 intros U I. assert (G:Regular 4 (miss r F)) by (apply reg_filter,U).
 exact (iota34 _ (proj1 G) (proj1 (proj2 G)) (apart_inter _ _ _ U I) (proj2 (proj2 G))).
Qed.
Theorem seven69 F : Regular 4 F -> length F=69 ->
 seven_types F /\ forall r,In r F -> 19<=num r F<=34.
Proof.
 intros U L. destruct (eight69 F U L) as (P&J).
 split;[apply seven_from_eight;auto|]. intros r I;split;[auto|apply upper34;auto].
Qed.
Theorem via_seven :
 (forall F,Regular 4 F -> length F=69 -> seven_types F ->
   (forall r,In r F -> 19<=num r F<=34) -> False) -> GAtMost 4 68.
Proof.
 intro H;apply via_eight. intros F U L _ _. destruct (seven69 _ U L) as (P&J).
 exact (H F U L P J).
Qed.
