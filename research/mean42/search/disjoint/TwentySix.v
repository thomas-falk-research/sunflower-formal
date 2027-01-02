(** Combine the two-group reduction with the empty exterior searches. *)
Require Export Remaining46 Bare46.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition among_bare46 (q:list nat*Counts) :=
 existsb (fun x=>list_eq_dec49 (fst q) (fst x) && eq6_49 (snd q) (snd x)) bare46.
Definition last26 := filter (fun q=>negb (among_bare46 q)) remaining46.
Lemma count26 : length bare46=20 /\ length last26=26.
Proof. vm_compute;split;reflexivity. Qed.

Theorem residual26 F : Regular 4 F -> length F=72 ->
 exists R a b c d,In R F /\ length (Meeting R F)=46 /\ Frame R a b c d /\
 In (root49 F R a b c d) last26.
Proof.
 intros U N. destruct (residual46 _ U N) as (R&a&b&c&d&I&M&H&V).
 exists R,a,b,c,d;split;[exact I|]. split;[exact M|]. split;[exact H|].
 unfold last26;apply filter_In;split;[exact V|]. apply negb_true_iff,not_true_is_false.
 unfold among_bare46;intro W. apply existsb_exists in W as ([S p]&J&Q).
 apply andb_true_iff in Q as [A B];cbn [fst snd] in A,B.
 apply eq6_sound49 in B. unfold list_eq_dec49 in A.
 destruct (list_eq_dec _ _ _) as [D|D];try discriminate.
 unfold root49 in D,B;cbn [fst snd] in D,B. subst S p.
 destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y&K&R1&R2).
 rewrite R1 in J. exact (run_root46 _ _ _ _ _ _ K (eq_trans R2 M) J).
Qed.

Theorem g4_71_of_last26 :
 (forall F R a b c d, Regular 4 F -> length F=72 -> In R F ->
  length (Meeting R F)=46 -> Frame R a b c d ->
  In (root49 F R a b c d) last26 -> False) -> GAtMost 4 71.
Proof.
 intros K F U D N. destruct (le_dec (length F) 71);auto.
 destruct (take_rows F 72 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 destruct (residual26 _ Y L) as (R&a&b&c&d&I&M&H&V).
 exfalso;exact (K _ _ _ _ _ _ Y L I M H V).
Qed.
