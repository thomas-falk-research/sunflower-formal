(** Local data for a rotation, with explicit surplus on the H graph. *)
Require Export FrameCells.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Record postH := PostH {rowsH :> list (list nat); costH : Z}.
Definition atH F k a b x y := PostH (cellH F b x y) (extraH F k a).
Definition size_atH (A B C:Z) := 8+A+B+C.
Definition wingH (A B C D E F G H:postH) :=
 0<=costH A /\ mass A=size_atH (costH H) (costH A) (costH B) /\
 joined80 A (C++F) /\ limited78 (costH A) (B++E) A /\ limited78 (costH A) (E++H) A.
Definition bandsH (A B C D E F G H:postH) :=
 wingH A B C D E F G H /\ wingH B C D E F G H A /\
 wingH C D E F G H A B /\ wingH D E F G H A B C /\
 wingH E F G H A B C D /\ wingH F G H A B C D E /\
 wingH G H A B C D E F /\ wingH H A B C D E F G.
Lemma turnH A B C D E F G H : bandsH A B C D E F G H -> bandsH B C D E F G H A.
Proof. intros (I&J&K&M&N&O&Q&R);unfold bandsH;auto 9. Qed.

Lemma wingsH F k a b c d x y z t : dense_frame F k -> 3*k-mass F=8 ->
 full8 F a b c d x y z t ->
 wingH (atH F k a b x y) (atH F k x t c a) (atH F k c d z x) (atH F k z y b c)
       (atH F k b a t z) (atH F k t x d b) (atH F k d c y t) (atH F k y z a d).
Proof.
 intros U L P. pose proof (rotate8 _ _ _ _ _ _ _ _ _ P) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 pose proof (blockH _ _ _ _ _ _ _ _ _ _ U P7) as J.
 pose proof (blockH _ _ _ _ _ _ _ _ _ _ U P2) as K.
 unfold wingH,atH;cbn [costH rowsH].
 split.
 - pose proof (proj1 (proj1 P)) as A.
   assert (M:incl (miss a F) (zoneH F a)).
   { intros v V;apply in_DisjointFrom in V as [V D]. apply filter_In;split;auto.
     apply hb_ok,link9;auto;apply U. }
   assert (T:NoDup (miss a F)) by (apply NoDup_filter,simple,U). pose proof (NoDup_incl_length T M).
   pose proof (near_floor _ _ _ (proj1 U) A). unfold extraH,mass,row in *;lia.
 - split;[unfold size_atH,extraH;pose proof (sizeH _ _ _ _ _ _ _ _ _ _ U P);lia|].
   split;[apply (blockH _ _ _ _ _ _ _ _ _ _ U P)|]. split.
   + apply (allowH _ _ _ _ _ _ _ _ _ _ _ U P).
     * apply simple,(left80 _ _ (rev80 _ _ J)).
     * intros v V;rewrite in_app_iff,!memberH,!markH_one in V;apply filter_In;rewrite hb_ok;tauto.
   + apply (allowH _ _ _ _ _ _ _ _ _ _ _ U P).
     * apply simple,(left80 _ _ (rev80 _ _ K)).
     * intros v V;rewrite in_app_iff,!memberH,!markH_one in V;apply filter_In;rewrite hb_ok;tauto.
Qed.

Lemma get_bandsH F k a b c d x y z t : dense_frame F k -> 3*k-mass F=8 ->
 full8 F a b c d x y z t ->
 bandsH (atH F k a b x y) (atH F k x t c a) (atH F k c d z x) (atH F k z y b c)
        (atH F k b a t z) (atH F k t x d b) (atH F k d c y t) (atH F k y z a d).
Proof.
 intros U L P. unfold bandsH.
 do 7 (split;[apply (wingsH _ _ _ _ _ _ _ _ _ _ U L P)|apply rotate8 in P]).
 apply (wingsH _ _ _ _ _ _ _ _ _ _ U L P).
Qed.

Lemma traceH k A B Q : 0<=k<=1 -> limited78 k Q A -> joined80 B Q -> 14<=mass Q ->
 small_trace77 B A.
Proof.
 intros [K L] P J M r R.
 pose proof (sparse_upper_k _ _ _ A _ K (rev80 _ _ J) ltac:(lia) R) as V.
 assert (E:cheap_k k Q A=A).
 { clear V. unfold cheap_k. induction A as [|v A IH];auto. simpl.
   rewrite (proj2 (Z.leb_le _ _) (P v ltac:(left;auto))). f_equal;apply IH.
   intros w W;apply P;right;auto. }
 rewrite E in V;exact V.
Qed.
