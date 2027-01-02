(** Nine of the sixteen remaining shapes contain a 7+9 pair. *)
Require Export Sixteen SevenNine.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition has79 (q:list nat*Counts) :=
 let p:=snd q in
 match fst q with
 | [a;b;c;d] =>
   (d=?9) && (((c=?7)&&(15<=?a+b+Profiles.i p)&&(1<=?Profiles.i p)) ||
    ((a=?7)&&(15<=?b+c+Profiles.l p)&&(1<=?Profiles.l p)))
 | _ => false end.
Definition last7 := filter (fun q=>negb (has79 q)) last16.
Lemma count7 : length last7=7.
Proof. vm_compute;reflexivity. Qed.

Lemma keep7 F R a b c d : Regular 4 F -> length F=72 -> In R F ->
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
   apply (seven_nine46 _ _ _ _ _ _ U N I M K);lia.
 - assert (K:Frame R a d b c).
   { apply (frame_order _ _ _ _ _ _ _ _ _ H).
     apply perm_skip. exact (Permutation_app_comm [b;c] [d]). }
   apply (seven_nine46 _ _ _ _ _ _ U N I M K);lia.
Qed.

Theorem residual7 F : Regular 4 F -> length F=72 ->
 exists R a b c d,In R F /\ length (Meeting R F)=46 /\ Frame R a b c d /\
 In (root49 F R a b c d) last7.
Proof.
 intros U N. destruct (residual16 _ U N) as (R&a&b&c&d&I&M&H&V).
 exists R,a,b,c,d;split;[exact I|]. split;[exact M|]. split;[exact H|].
 exact (keep7 _ _ _ _ _ _ U N I M H V).
Qed.

Theorem g4_71_of_last7 :
 (forall F R a b c d, Regular 4 F -> length F=72 -> In R F ->
  length (Meeting R F)=46 -> Frame R a b c d ->
  In (root49 F R a b c d) last7 -> False) -> GAtMost 4 71.
Proof.
 intros K F U D N. destruct (le_dec (length F) 71);auto.
 destruct (take_rows F 72 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 destruct (residual7 _ Y L) as (R&a&b&c&d&I&M&H&V).
 exfalso;exact (K _ _ _ _ _ _ Y L I M H V).
Qed.
