Require Export PeakSix.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Definition focused L x := In x (points L) /\ maximal L x /\ splitb L x=false /\
 13<=length (starF x L)<=17 /\ mx L x<=6 /\
 (length (starF x L)=16 -> 8<=length (points (Lx x L))<=11) /\
 (length (starF x L)=17 -> 9<=length (points (Lx x L))<=10).
Theorem only_short L x : Regular 4 L -> Intersecting L -> length L=35 -> narrow L x -> focused L x.
Proof.
 intros U J N (M&I&S&D&H).
 assert (Q:mx L x<=6).
 { destruct H as [[P _]|[P [T _]]];auto.
   exfalso;exact (eliminate_seven _ _ U J M ltac:(lia) ltac:(lia) P). }
 destruct (short_window _ _ U Q) as [A [B _]].
 unfold deg,mass in A,B;unfold focused.
 split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
 split;intro E;[specialize (A ltac:(lia))|specialize (B ltac:(lia))];lia.
Qed.
Theorem intersecting35 L : Regular 4 L -> Intersecting L -> length L=35 ->
 exists x,focused L x.
Proof.
 intros U J N. destruct (focus35 _ U J N) as [x I];exists x;apply only_short;auto.
Qed.
Theorem reduction69 F : Regular 4 F -> length F=69 ->
 (exists L x,incl L F /\ Regular 4 L /\ Intersecting L /\ length L=35 /\ focused L x) \/
 (eight_types F /\ forall R,In R F -> 19<=num R F).
Proof.
 intros U N. destruct (unrestricted_branches _ U N) as [(L&x&I&V&J&M&H)|Q];auto.
 left;exists L,x;split;auto. split;auto. split;auto. split;auto. apply only_short;auto.
Qed.
Theorem via_eight_short :
 (forall L x,Regular 4 L -> Intersecting L -> length L=35 -> focused L x -> False) ->
 (forall F,Regular 4 F -> length F=69 -> eight_types F ->
   (forall R,In R F -> 19<=num R F) -> False) ->
 GAtMost 4 68.
Proof.
 intros A B;apply via_eight_and_35;auto. intros L x U J N K.
 exact (A L x U J N (only_short _ _ U J N K)).
Qed.
