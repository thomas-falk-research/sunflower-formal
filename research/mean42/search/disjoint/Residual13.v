(** No coverage assumption is used in the necessary condition. *)
Require Export Guards13.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Local Opaque guarded13 guard.
Definition listed13 G := exists K y g h, In (K,y) guarded13 /\ Tolls.names G K g h.
Definition escape13 G := Regular 3 G /\ length G=13 /\
 (forall A, In A G -> num A G<=6) /\ ~listed13 G.

Theorem price13 F x G : Regular 4 F -> Intersecting F -> maximal F x ->
 Regular 3 G -> incl G (Lx x F) -> listed13 G -> length F<=2*length (starF x F).
Proof.
 intros U J M V I (K&y&g&h&A&P).
 pose proof (proj1 (forallb_forall (fun p=>guard (fst p) (snd p)) guarded13) checked13) as B.
 exact (guarded_subfamily _ _ _ _ _ _ y U J M V I P (B _ A)).
Qed.

Theorem must_escape F x : Regular 4 F -> Intersecting F -> length F=35 ->
 focused F x -> exists G,incl G (Lx x F) /\ escape13 G.
Proof.
 intros U J N (_&M&_&D&P&_).
 set (L:=Lx x F).
 assert (B:13<=length L) by (unfold L;rewrite Lx_eq,map_length;lia).
 set (G:=firstn 13 L).
 assert (I:incl G L).
 { unfold G. intros A V;rewrite <- (firstn_skipn 13 L);apply in_app_iff;auto. }
 assert (V:Regular 3 G).
 { apply (reg_sub 3 L);[apply Lx_reg,U| |auto].
   apply (NoDup_app_remove_r _ (skipn 13 L));unfold G;rewrite firstn_skipn.
   apply SetNoDup_NoDup,(proj1 (proj2 (Lx_reg x F U))). }
 exists G;split;auto. split;auto. split;[apply firstn_length_le;auto|]. split.
 - intros A W. destruct (choose_win L ltac:(intro K;rewrite K in B;inversion B)) as [Y T].
   assert (Q:num A G<=num A L).
   { apply NoDup_incl_length;[apply NoDup_filter,SetNoDup_NoDup,V|].
     intros a H;apply in_DisjointFrom in H as (H&E);apply in_DisjointFrom;auto. }
   pose proof (proj2 T _ (I _ W)). unfold mx in P;fold L in P;rewrite (peak_eq _ _ T) in P;lia.
 - intro K. pose proof (price13 _ _ _ U J M V I K);lia.
Qed.

Theorem remaining69 F : Regular 4 F -> length F=69 ->
 (exists G, escape13 G) \/ (eight_types F /\ forall R, In R F -> 19<=num R F).
Proof.
 intros U L. destruct (reduction69 _ U L) as [(A&x&_&V&J&N&P)|T];auto.
 destruct (must_escape _ _ V J N P) as (G&_&E). left;exists G;auto.
Qed.

Theorem via_coverage_and_eight :
 (forall G,Regular 3 G -> length G=13 -> (forall A,In A G -> num A G<=6) -> listed13 G) ->
 (forall F,Regular 4 F -> length F=69 -> eight_types F ->
   (forall R,In R F -> 19<=num R F) -> False) -> GAtMost 4 68.
Proof.
 intros A B. apply via_eight_short;auto.
 intros F x U J N P. destruct (must_escape _ _ U J N P) as (G&_&V&L&H&K).
 apply K,A;auto.
Qed.
