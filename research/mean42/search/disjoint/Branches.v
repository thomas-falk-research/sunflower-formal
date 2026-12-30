(** Unconditional restrictions on each side of the 69-row reduction. *)
Require Export Thin TenSeeds.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma take_rows F n : Regular 4 F -> n<=length F ->
 Regular 4 (firstn n F) /\ length (firstn n F)=n /\ incl (firstn n F) F.
Proof.
 intros U L. assert (I:incl (firstn n F) F) by
  (intros v V;rewrite <-(firstn_skipn n F);apply in_app_iff;auto).
 split;[|split;auto;apply firstn_length_le;auto]. apply (reg_sub 4 F);auto.
 apply (NoDup_app_remove_r _ (skipn n F));rewrite firstn_skipn;apply simple,U.
Qed.
Lemma stable35 F : Regular 4 F -> length F=69 -> bipartite F -> large_stable F 35.
Proof.
 intros U L (X&Y&P&A&B).
 assert (C:forall Z, incl Z F -> Intersecting Z -> NoDup Z -> 35<=length Z -> large_stable F 35).
 { intros Z I J N K. destruct (take_rows Z 35 (reg_sub 4 F Z U N I) K) as (V&W&T).
   exists (firstn 35 Z). split;[exact (incl_tran T I)|]. split;[apply simple,V|].
   split;auto. intros a b Ia Ib;apply J;auto. }
 pose proof (Permutation_length P);rewrite app_length in H.
 pose proof (Permutation_NoDup P (simple _ U)) as N.
 destruct (le_dec 35 (length X)).
 - apply (C X);auto using (NoDup_app_remove_r X Y).
   intros z I;eapply Permutation_in;[apply Permutation_sym,P|apply in_app_iff;auto].
 - apply (C Y);[|auto|apply (NoDup_app_remove_l X Y),N|lia].
   intros z I;eapply Permutation_in;[apply Permutation_sym,P|apply in_app_iff;auto].
Qed.
Definition narrow L x:= maximal L x /\ In x (points L) /\ splitb L x=false /\
 13<=length (starF x L)<=17 /\
 ((mx L x<=6 /\
   (16<=length (starF x L) -> 8<=length (points (Lx x L))<=11)) \/
  (mx L x=7 /\ length (starF x L)<=16 /\
   forall Y, In Y (Lx x L) -> num Y (Lx x L)=7 ->
   exists K g h,In K left7 /\ Tolls.names (miss Y (Lx x L)) K g h)).
Theorem focus35 L : Regular 4 L -> Intersecting L -> length L=35 -> exists x,narrow L x.
Proof.
 intros U J N. destruct (focus17 L U J ltac:(lia)) as (x&I&M&D&S&Q&T&W).
 specialize (T ltac:(unfold mass;lia)).
 assert (A:13<=length (starF x L)<=17) by (unfold deg,mass in *;lia).
 assert (B:17<=length (starF x L) -> mx L x<=6).
 { intro B. apply W;unfold deg,mass in *;lia. }
 exists x;split;auto;split;auto;split;auto;split;auto.
 destruct (le_dec (mx L x) 6) as [G|G].
 - left;split;auto;intro H. destruct (short_window _ _ U G) as [V [R _]].
   unfold deg,mass in V,R. destruct (Nat.eq_dec (length (starF x L)) 16);lia.
 - assert (C:13<=length (starF x L)<=16) by lia.
   assert (mx L x<>8) by (intro H;pose proof (peak_eight _ _ U J M C H);lia).
   right;split;[lia|]. split;[lia|]. intros Y Y1 Y2. apply (peak_seven _ _ _ U J M C ltac:(lia) Y1 Y2).
Qed.
Theorem both_branches F : Regular 4 F -> length F=69 ->
 (exists L x, incl L F /\ Regular 4 L /\ Intersecting L /\ length L=35 /\ narrow L x) \/
 (ten F /\ forall R, In R F -> 19<=num R F).
Proof.
 intros U L. destruct (bipartite_or_ten _ U L) as [B|T].
 - destruct (stable35 _ U L B) as (G&I&D&J&Q).
   pose proof (reg_sub _ _ _ U D I) as P.
   destruct (focus35 G P J Q) as (x&H);left;exists G,x;auto.
 - right;split;auto;exact (floor19 _ U L).
Qed.
Theorem via_ten_and_35 :
 (forall L x, Regular 4 L -> Intersecting L -> length L=35 -> narrow L x -> False) ->
 (forall F, Regular 4 F -> length F=69 -> ten F ->
   (forall R, In R F -> 19<=num R F) -> False) ->
 GAtMost 4 68.
Proof.
 intros A B H U D S. destruct (le_lt_dec (length H) 68);auto.
 destruct (take_rows H 69 (conj U (conj D S)) ltac:(lia)) as (V&W&_).
 exfalso. destruct (both_branches _ V W) as [(L&x&_&P&J&N&K)|[T Q]].
 - exact (A L x P J N K).
 - exact (B _ V W T Q).
Qed.
