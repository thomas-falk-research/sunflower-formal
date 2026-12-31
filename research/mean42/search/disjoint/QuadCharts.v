Require Export QuadPrice TraceCuts.
Import ListNotations. Local Open Scope nat_scope.

Definition three_reps : Family := [[1;1;1;1;1];[1;1;1;1;2];[1;1;2;1;2]].
Definition seeds11122 : Family :=
 [[0;5;6;7];[0;1;8;9];[1;2;10;11];[2;3;4;12];[3;4;5;6]].
Definition base11122 := Chart three_reps 13 seeds11122 [].
Definition base12122 := Chart earlier12122 12 seeds12122 book12122.
Lemma ready11122 : ready base11122.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma ready12122 : ready base12122.
Proof. split;[reflexivity|exact certified12122]. Qed.
