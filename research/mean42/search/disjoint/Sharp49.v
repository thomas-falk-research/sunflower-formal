(** The maximum of 49 meetings is attained. The two disjoint copies of
    the ten-triple family are each used at two distinct root positions. *)
From Coq Require Import List Arith Lia Bool.
From Sunflower Require Import Sets Sunflower Reflect F23 LinkCombine.
Import ListNotations. Local Open Scope nat_scope.

Definition ten49 : Family :=
 [[0;1;2];[0;1;3];[0;2;4];[0;3;5];[0;4;5];
  [1;2;5];[1;3;4];[1;4;5];[2;3;4];[2;3;5]].
Definition copy49 i n := map (fun t=>i::map (Nat.add n) t) ten49.
Definition witness49 : Family :=
 [[0;1;2;3];[1;2;3;4];[0;2;3;5];[0;1;3;5];[0;1;2;4];
  [1;2;5;6];[1;2;5;7];[0;3;4;6];[0;3;4;7]] ++
 copy49 0 8 ++ copy49 3 8 ++ copy49 1 14 ++ copy49 2 14.

Lemma witness_valid49 :
 Uniform 4 witness49 /\ Distinct witness49 /\ ~ContainsKSunflower 3 witness49.
Proof.
 split;[apply uniformb_correct;vm_compute;reflexivity|].
 split;[apply distinctb_correct;vm_compute;reflexivity|].
 intro H;apply sunflower3b_sound in H;vm_compute in H;discriminate.
Qed.
Lemma witness_count49 : length witness49=49 /\ In [0;1;2;3] witness49 /\
 length (Meeting [0;1;2;3] witness49)=49.
Proof. split;[reflexivity|split;[left;reflexivity|vm_compute;reflexivity]]. Qed.

Theorem necessary49 k : MeetingBound 4 k -> 49<=k.
Proof.
 intro H. destruct witness_valid49 as (U&D&N);destruct witness_count49 as (_&I&V).
 rewrite <-V;exact (H _ _ U D N I).
Qed.
Theorem impossible48 : ~MeetingBound 4 48.
Proof. intro H;pose proof (necessary49 _ H);lia. Qed.
