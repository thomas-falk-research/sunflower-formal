Require Export Kill11122 Cases12122 Rounds12122 HeavyPair.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma denied12122 : denied earlier12122 seeds12122.
Proof.
 assert (C:catalog12122=patterns12122) by (vm_compute;reflexivity).
 pose proof rounds12122 as D;rewrite C in D.
 refine (finish4 _ _ _ _ ready12122 eq_refl _ checked12122 D).
 vm_compute;reflexivity.
Qed.

Theorem three_choices F : Regular 4 F -> length F=69 -> cycle_in three_reps F.
Proof.
 intros U M. destruct (refine_four _ U M) as [Q|(H&g&E&G&K&T)];auto.
 exfalso;exact (denied12122 F g _ M K).
Qed.

Definition crowded F a b c d e :=
 let S:=[a;b;c;d;e] in
 (21<=load4 F S a b+load4 F S b c+load4 F S c d+load4 F S d e+load4 F S e a /\
 (5<=load4 F S a b \/ 5<=load4 F S b c \/ 5<=load4 F S c d \/
  5<=load4 F S d e \/ 5<=load4 F S e a))%Z.

Definition three_types F := exists a b c d e, circuit F a b c d e /\
 (exists r,In r three_reps /\ In (sides a b c d e) (orbit r)) /\
 crowded F a b c d e /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).

Theorem three69 F : Regular 4 F -> length F=69 ->
 three_types F /\ forall r,In r F -> 19<=num r F<=34.
Proof.
 intros U M;split;[|exact (proj2 (five69 _ U M))].
 destruct (three_choices _ U M) as (a&b&c&d&e&P&Q).
 exists a,b,c,d,e;split;auto;split;auto;split.
 - apply heavy_pair;auto.
 - intros R I;apply (trace _ _ _ _ _ _ _ U P I).
Qed.

Theorem via_three :
 (forall F,Regular 4 F -> length F=69 -> three_types F ->
   (forall r,In r F -> 19<=num r F<=34) -> False) -> GAtMost 4 68.
Proof.
 intro H;apply via_five. intros F U M _ Q;exact (H F U M (proj1 (three69 F U M)) Q).
Qed.
