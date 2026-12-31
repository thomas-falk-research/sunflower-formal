Require Export Cases11122 Rounds11122 Anchor11122 Five69.
Import ListNotations. Local Open Scope nat_scope.

Lemma denied11122 : denied three_reps seeds11122.
Proof.
 assert (C:catalog11122=patterns11122) by (vm_compute;reflexivity).
 pose proof rounds11122 as D;rewrite C in D.
 refine (finish4 _ _ _ _ ready11122 eq_refl _ checked11122 D).
 vm_compute;reflexivity.
Qed.

Theorem exclude11122 F : Regular 4 F -> length F=69 ->
 oriented F [1;1;1;2;2] -> cycle_in three_reps F.
Proof.
 intros U M T. destruct (decide_cycles three_reps F) as [I|I];auto.
 exfalso. destruct (anchor11122 _ U T I) as (H&g&D&G&K).
 exact (denied11122 F g _ M K).
Qed.

Theorem refine_four F : Regular 4 F -> length F=69 ->
 cycle_in three_reps F \/ final12122 F.
Proof.
 intros U M. destruct (refine_five _ U M) as [(a&b&c&d&e&P&r&I&J)|Q];auto.
 left. destruct I as [I|[I|[I|[I|[]]]]];subst r.
 3: exact (exclude11122 _ U M (orient _ _ _ _ _ _ _ _ _ _ _ U P J)).
 all: exists a,b,c,d,e;split;[auto|eexists;split;[|exact J];unfold three_reps;cbn [In];tauto].
Qed.
