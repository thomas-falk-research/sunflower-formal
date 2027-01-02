(** Exclude a root of score 46 at order 71. All exterior tests
    concern the meeting rows, so they have the same demands as at 72. *)
Require Export Shapes71.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma keep_at71 F R a b c d : Regular 4 F -> length F=71 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 In (root49 F R a b c d) shapes46 -> In (root49 F R a b c d) remaining46.
Proof.
 intros U N I M H V. apply filter_In;split;auto.
 apply negb_true_iff,not_true_is_false;intro Q.
 cbn [root49 fst snd ps Profiles.i rejected46] in Q.
 rewrite !andb_true_iff,orb_true_iff,negb_true_iff,Nat.eqb_neq,!Nat.leb_le in Q.
 assert (K:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H).
   exact (Permutation_app_comm [a;b] [c;d]). }
 apply (strong_at71 _ _ _ _ _ _ U N I M K);lia.
Qed.

Lemma keep_seven_at71 F R a b c d : Regular 4 F -> length F=71 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 In (root49 F R a b c d) last16 -> In (root49 F R a b c d) last7.
Proof.
 intros U N I M H V. unfold last7;apply filter_In;split;[exact V|].
 apply negb_true_iff,not_true_is_false;intro Q.
 cbn [root49 fst snd ps Profiles.i Profiles.l has79] in Q.
 rewrite andb_true_iff,orb_true_iff,!andb_true_iff,!Nat.eqb_eq,!Nat.leb_le in Q.
 destruct Q as [Y [X|X]].
 - assert (K:Frame R c d a b).
   { apply (frame_order _ _ _ _ _ _ _ _ _ H).
     exact (Permutation_app_comm [a;b] [c;d]). }
   apply (seven_nine_at71 _ _ _ _ _ _ U N I M K);lia.
 - assert (K:Frame R a d b c).
   { apply (frame_order _ _ _ _ _ _ _ _ _ H).
     apply perm_skip. exact (Permutation_app_comm [b;c] [d]). }
   apply (seven_nine_at71 _ _ _ _ _ _ U N I M K);lia.
Qed.

Lemma keep26_at71 F R a b c d : Regular 4 F -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 In (root49 F R a b c d) remaining46 -> In (root49 F R a b c d) last26.
Proof.
 intros U I M H V.
 unfold last26;apply filter_In;split;[exact V|]. apply negb_true_iff,not_true_is_false.
 unfold among_bare46;intro W. apply existsb_exists in W as ([S p]&J&Q).
 apply andb_true_iff in Q as [A B];cbn [fst snd] in A,B.
 apply eq6_sound49 in B. unfold list_eq_dec49 in A.
 destruct (list_eq_dec _ _ _) as [D|D];try discriminate.
 unfold root49 in D,B;cbn [fst snd] in D,B. subst S p.
 destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y&K&R1&R2).
 rewrite R1 in J. exact (run_root46 _ _ _ _ _ _ K (eq_trans R2 M) J).
Qed.

Lemma keep16_at71 F R a b c d : Regular 4 F -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 In (root49 F R a b c d) last26 -> In (root49 F R a b c d) last16.
Proof.
 intros U I M H V.
 unfold last16;apply filter_In;split;[exact V|]. apply negb_true_iff,not_true_is_false.
 unfold among_covered46;intro W. apply existsb_exists in W as ([S p]&J&Q).
 apply andb_true_iff in Q as [A B];cbn [fst snd] in A,B.
 apply eq6_sound49 in B. unfold list_eq_dec49 in A.
 destruct (list_eq_dec _ _ _) as [D|D];try discriminate.
 unfold root49 in D,B;cbn [fst snd] in D,B. subst S p.
 destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y&K&R1&R2).
 rewrite R1 in J. exact (run_more46 _ _ _ _ _ _ K (eq_trans R2 M) J).
Qed.

Theorem exclude46_at71 F R : Regular 4 F -> length F=71 -> In R F ->
 length (Meeting R F)=46 -> False.
Proof.
 intros U N I M. destruct (shape_at71 _ _ U I N M) as (a&b&c&d&H&V0).
 pose proof (keep_at71 _ _ _ _ _ _ U N I M H V0) as V1.
 pose proof (keep26_at71 _ _ _ _ _ _ U I M H V1) as V2.
 pose proof (keep16_at71 _ _ _ _ _ _ U I M H V2) as V3.
 pose proof (keep_seven_at71 _ _ _ _ _ _ U N I M H V3) as V.
 pose proof arrange_all46 as P.
 apply forallb_forall with (x:=root49 F R a b c d) in P;[|exact V].
 change (any_order accept46 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true) in P.
 destruct (find_final46_orders _ _ _ (find_final46_here F R) _ _ _ _ H P)
   as (x&y&z&t&H1&E).
 destruct (move_root49 _ _ _ _ _ _ U I H1) as (F1&Y&K&R1&R2).
 unfold root49 in E. rewrite R1 in E.
 exact (run_final46 _ _ _ _ _ _ K (eq_trans R2 M) E).
Qed.

Theorem cap45_at71 F : Regular 4 F -> length F=71 ->
 forall R,In R F -> length (Meeting R F)<=45.
Proof.
 intros U N R I. pose proof (cap46_at69 _ U ltac:(lia) R I).
 destruct (le_dec (length (Meeting R F)) 45);auto.
 exfalso;apply (exclude46_at71 _ _ U N I);lia.
Qed.

Theorem exact45_at71 F : Regular 4 F -> length F=71 ->
 exists R,In R F /\ length (Meeting R F)=45.
Proof.
 intros U N. destruct (remaining_window69 _ U ltac:(lia)) as (R&I&Y&K).
 pose proof (cap45_at71 _ U N R I). exists R;split;auto;lia.
Qed.

Theorem g4_70_of_no45 :
 (forall F R,Regular 4 F -> length F=71 -> In R F -> length (Meeting R F)<>45) ->
 GAtMost 4 70.
Proof.
 intros K F U D N. destruct (le_dec (length F) 70);auto.
 destruct (take_rows F 71 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 destruct (exact45_at71 _ Y L) as (R&I&M). exfalso;exact (K _ _ Y L I M).
Qed.
