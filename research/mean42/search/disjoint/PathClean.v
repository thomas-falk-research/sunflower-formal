Require Export PathCount.
From Sunflower Require Import IotaRate Counting.
Import ListNotations. Local Open Scope Z_scope.

Definition part80 (X A:Family):=NoDup X /\ incl X A.
Lemma prune80 B k A : NoDup A -> k<=mass A -> 0<=k ->
 exists X,part80 X A /\ mass X=k /\ lack X B<=Z.max 0 (lack A B-(mass A-k)).
Proof.
 revert k. induction A as [|a A IH];intros k N L K.
 - exists [];split;[split;[constructor|apply incl_refl]|]. unfold mass,lack in *;cbn [length tally] in *;lia.
 - inversion N as [|u W G T];subst.
   assert (M:mass (a::A)=mass A+1) by (unfold mass;cbn [length];lia).
   assert (H:lack (a::A) B=mass (Meeting a B)+lack A B) by reflexivity.
   destruct (Z.eq_dec k (mass (a::A))) as [Q|Q].
   { exists (a::A);split;[split;[exact N|apply incl_refl]|lia]. }
   destruct (Z.eq_dec k 0) as [R|R].
   { exists [];split;[split;[constructor|apply incl_nil]|]. unfold mass,lack;cbn [length tally];lia. }
   destruct (Z.eq_dec (mass (Meeting a B)) 0) as [D|D].
   + destruct (IH (k-1) T ltac:(lia) ltac:(lia)) as (X&[P I]&S&V).
     exists (a::X). split.
     * split;[constructor;auto|intros y [<-|Y];[left|right];auto].
     * assert (J:mass (a::X)=mass X+1) by (unfold mass;cbn [length];lia).
       assert (E:lack (a::X) B=mass (Meeting a B)+lack X B) by reflexivity. lia.
   + destruct (IH k T ltac:(lia) K) as (X&[P I]&S&V).
     exists X. split;[split;auto;intros y Y;right;auto|].
     assert (0<=mass (Meeting a B)) by (unfold mass;lia). lia.
Qed.
Lemma clean_count B A : mass B<=mass (isolated B A)+lack B A.
Proof.
 induction B as [|b B IH];[unfold mass,lack,isolated;cbn;lia|].
 assert (H:lack (b::B) A=mass (Meeting b A)+lack B A) by reflexivity.
 assert (K:0<=mass (Meeting b A)) by (unfold mass;lia).
 unfold isolated,mass in *;cbn [filter length]. destruct (forallb (disjf b) A) eqn:G;cbn [length];try lia.
 assert (length (Meeting b A)<>0%nat).
 { intro Z. apply length_zero_iff_nil in Z.
   assert (J:forallb (disjf b) A=true).
   { apply forallb_forall;intros y Y;rewrite disjf_correct.
     rewrite <-disjointb_correct;destruct (disjointb b y) eqn:E;auto.
     assert (V:In y (Meeting b A)) by (unfold Meeting;apply filter_In;rewrite E;auto).
     rewrite Z in V;contradiction. }
   congruence. }
 lia.
Qed.
Lemma cut80 A B : Regular 4 A -> Regular 4 B -> good80 A B ->
 exists X Y,part80 X A /\ part80 Y B /\ length X=11%nat /\ length Y=12%nat /\
 Disjoint (points X) (points Y).
Proof.
 intros U V (H&I&J). destruct (prune80 B 11 _ (simple _ U) ltac:(lia) ltac:(lia)) as (X&P&L&R).
 pose proof (clean_count B X) as T. rewrite (lack_flip B X) in T.
 assert (M:(12<=length (isolated B X))%nat) by (unfold mass,row in *;lia).
 destruct (take_rows _ _ (reg_filter _ _ _ V) M) as (W&K&N).
 exists X,(firstn 12 (isolated B X)). split;auto. split.
 - split;[apply simple,W|intros y Y;apply N,iso_spec in Y;tauto].
 - split;[unfold mass in L;lia|]. split;auto. intros z S Q.
   apply in_points in S as [x [A1 A2]];apply in_points in Q as [y [B1 B2]].
   apply N,iso_spec in B1 as [_ E]. apply (E x A1 z);auto.
Qed.

Definition joined80 A B := Regular 4 (A++B) /\ Intersecting (A++B).
Lemma keep80 A B X Y : joined80 A B -> part80 X A -> part80 Y B -> joined80 X Y.
Proof.
 intros [U J] [N L] [M K].
 assert (I:incl (X++Y) (A++B)) by (intros y;rewrite !in_app_iff;intros [P|P];auto).
 split;[|intros v w V W;apply J;auto].
 apply (reg_sub 4 _ _ U);auto. apply NoDup_app_disjoint;auto.
 intros x V W. pose proof (simple _ U) as Q. specialize (L x V);specialize (K x W).
 clear -Q L K. induction A as [|a A IH];[contradiction|].
 inversion Q;subst. destruct L as [<-|L];[apply H1,in_app_iff;auto|auto].
Qed.
Lemma rev80 A B : joined80 A B -> joined80 B A.
Proof.
 intros [U J]. pose proof (Permutation_app_comm A B) as P.
 assert (I:incl (B++A) (A++B)) by (intros x X;apply (Permutation_in _ (Permutation_sym P));auto).
 split;[apply (reg_sub 4 _ _ U);auto;apply (Permutation_NoDup P),simple,U|intros x y X Y;apply J;auto].
Qed.
Lemma side80 F A B C D E : large80 F -> five_groups F A B C D E ->
 Regular 4 A /\ joined80 A B.
Proof.
 intros U W. pose proof (proj1 (segment80 _ _ _ _ _ _ U W)) as K.
 split;[|split;[auto|apply W]].
 eapply reg_sub;[exact K|apply (NoDup_app_remove_r A B),simple,K|apply incl_appl,incl_refl].
Qed.
Theorem clean_path F : large80 F -> exists P A B Q,
 joined80 P A /\ joined80 A B /\ joined80 B Q /\
 length P=11%nat /\ length A=12%nat /\ length B=12%nat /\ length Q=11%nat /\
 Disjoint (points P) (points B) /\ Disjoint (points Q) (points A).
Proof.
 intro U. destruct (two_good _ U) as (X&Y&Z&T&W&G&H&K).
 pose proof (spin80 _ _ _ _ _ _ G) as G1. pose proof (spin80 _ _ _ _ _ _ G1) as G2.
 destruct (side80 _ _ _ _ _ _ U G) as [VX XY]. destruct (side80 _ _ _ _ _ _ U G1) as [VY YZ].
 destruct (side80 _ _ _ _ _ _ U G2) as [VZ ZT].
 destruct (side80 _ _ _ _ _ _ U (spin80 _ _ _ _ _ _ G2)) as [VT TW].
 assert (R:good80 T Y) by (unfold good80 in *;rewrite lack_flip;lia).
 destruct (cut80 _ _ VX VZ H) as (P&B&PX&BZ&LP&LB&D).
 destruct (cut80 _ _ VT VY R) as (Q&A&QT&AY&LQ&LA&E).
 exists P,A,B,Q. split;[exact (keep80 _ _ _ _ XY PX AY)|]. split;[exact (keep80 _ _ _ _ YZ AY BZ)|].
 split;[exact (keep80 _ _ _ _ ZT BZ QT)|auto 8].
Qed.
