Require Export Anchor11113 Anchor12122 Search11113 SharedLabels.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem exclude11113 F : Regular 4 F -> length F=69 ->
 oriented F [1;1;1;1;3] -> cycle_in earlier11113 F.
Proof.
 intros U M T. destruct (decide_cycles earlier11113 F) as [A|A];auto.
 exfalso. destruct (anchor11113 _ U T A) as (H&g&D&G&N).
 apply (plan_sound _ _ M _ _ _ _ passed_tree _ _ D G N).
 apply initial_respects;exact (proj1 (cuts11113 _ _ _ D G N M)).
Qed.

Definition five_reps := [1;2;1;2;2]::earlier11113.
Definition five_types F := exists a b c d e,circuit F a b c d e /\
 (exists r,In r five_reps /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).
Lemma five_from_six F : Regular 4 F -> length F=69 -> six_types F -> five_types F.
Proof.
 intros U M (a&b&c&d&e&P&(r&I&J)&V).
 destruct I as [I|[I|I]].
 - exists a,b,c,d,e;split;auto;split;auto. exists r;split;[left;auto|auto].
 - subst r. pose proof (orient _ _ _ _ _ _ _ _ _ _ _ U P J) as T.
   destruct (exclude11113 _ U M T) as (s&t&u&v&w&Q&l&L&K).
   exists s,t,u,v,w;split;auto;split.
   + exists l;split;[right;auto|auto].
   + intros R Y;apply (trace _ _ _ _ _ _ _ U Q Y).
 - exists a,b,c,d,e;split;auto;split;auto. exists r;split;auto.
   right;destruct I as [<-|[<-|[<-|[<-|[]]]]];unfold earlier11113;cbn [In];tauto.
Qed.
Theorem five69 F : Regular 4 F -> length F=69 ->
 five_types F /\ forall r,In r F -> 19<=num r F<=34.
Proof.
 intros U M. destruct (six69 _ U M) as (P&Q);split;auto;apply five_from_six;auto.
Qed.
Definition final12122 F := exists H g,
 length H=12 /\ label6 H g /\ numbered_for earlier12122 F g (seq 0 12) seeds12122 /\
 omits F g 12 cut12122 /\
 forall r,In r F -> In (pull g r (seq 0 12)) seeds12122 \/ In (pull g r (seq 0 12)) live12122.
Theorem refine_five F : Regular 4 F -> length F=69 ->
 cycle_in earlier11113 F \/ final12122 F.
Proof.
 intros U M. destruct (decide_cycles earlier11113 F) as [K|K];auto. right.
 destruct (five69 _ U M) as ((a&b&c&d&e&P&r0)&_).
 destruct r0 as ((r&I&J)&V).
 destruct I as [I|I].
 - subst r. assert (N:~cycle_in earlier12122 F).
   { intros (s&t&u&v&w&Q&l&L&Y).
     destruct L as [L|[L|[L|[L|[L|[]]]]]].
     all: subst l.
     3: apply K;apply (exclude11113 _ U M);exact (orient _ _ _ _ _ _ _ _ _ _ _ U Q Y).
     all: apply K;exists s,t,u,v,w;split;auto; eexists;split;[|exact Y];
       unfold earlier11113;cbn [In];tauto. }
   destruct (anchor12122 _ U (orient _ _ _ _ _ _ _ _ _ _ _ U P J) N) as (H&g&D&G&Z).
   exists H,g;split;auto;split;auto;split;auto;apply (cuts12122 _ _ _ D G Z M).
 - exfalso;apply K;exists a,b,c,d,e;split;auto;exists r;auto.
Qed.
Theorem via_five :
 (forall F,Regular 4 F -> length F=69 -> five_types F ->
   (forall r,In r F -> 19<=num r F<=34) -> False) -> GAtMost 4 68.
Proof.
 intro H;apply via_six. intros F U M P Q;exact (H F U M (five_from_six F U M P) Q).
Qed.
