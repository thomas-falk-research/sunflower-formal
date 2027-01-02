(** Remove ten more cases using the direct cover search. *)
Require Export TwentySix Covered46.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition among_covered46 (q:list nat*Counts) :=
 existsb (fun x=>list_eq_dec49 (fst q) (fst x) && eq6_49 (snd q) (snd x)) covered46.
Definition last16 := filter (fun q=>negb (among_covered46 q)) last26.
Lemma count16 : length covered46=10 /\ length last16=16.
Proof. vm_compute;split;reflexivity. Qed.

Theorem residual16 F : Regular 4 F -> length F=72 ->
 exists R a b c d,In R F /\ length (Meeting R F)=46 /\ Frame R a b c d /\
 In (root49 F R a b c d) last16.
Proof.
 intros U N. destruct (residual26 _ U N) as (R&a&b&c&d&I&M&H&V).
 exists R,a,b,c,d;split;[exact I|]. split;[exact M|]. split;[exact H|].
 unfold last16;apply filter_In;split;[exact V|]. apply negb_true_iff,not_true_is_false.
 unfold among_covered46;intro W. apply existsb_exists in W as ([S p]&J&Q).
 apply andb_true_iff in Q as [A B];cbn [fst snd] in A,B.
 apply eq6_sound49 in B. unfold list_eq_dec49 in A.
 destruct (list_eq_dec _ _ _) as [D|D];try discriminate.
 unfold root49 in D,B;cbn [fst snd] in D,B. subst S p.
 destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y&K&R1&R2).
 rewrite R1 in J. exact (run_more46 _ _ _ _ _ _ K (eq_trans R2 M) J).
Qed.

Theorem g4_71_of_last16 :
 (forall F R a b c d, Regular 4 F -> length F=72 -> In R F ->
  length (Meeting R F)=46 -> Frame R a b c d ->
  In (root49 F R a b c d) last16 -> False) -> GAtMost 4 71.
Proof.
 intros K F U D N. destruct (le_dec (length F) 71);auto.
 destruct (take_rows F 72 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 destruct (residual16 _ Y L) as (R&a&b&c&d&I&M&H&V).
 exfalso;exact (K _ _ _ _ _ _ Y L I M H V).
Qed.
