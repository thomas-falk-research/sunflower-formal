(** Combine the degree obstruction with both high-score exclusions. *)
Require Export ThresholdNine Cap69.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem score_window69 F : Regular 4 F -> 69<=length F<=74 ->
 exists R, In R F /\ 44<=length (Meeting R F)<=47 /\
 (length F<=72 -> length F<=length (Meeting R F)+26) /\
 length F<=length (Meeting R F)+27.
Proof.
 intros U N. pose proof (cap47_at69 _ U ltac:(lia)) as C.
 destruct (Nat.eq_dec (length F) 69) as [E|E].
 - destruct (sparse69_25 _ U E) as (R&I&D&H);exists R;specialize (C R I);split;auto;lia.
 - destruct (le_dec (length F) 72).
   + destruct (large_meeting72 _ U ltac:(lia)) as (R&I&D&H).
     exists R;specialize (C R I);split;auto;lia.
   + destruct (large_meeting74 _ U N) as (R&I&H).
     exists R;specialize (C R I);split;auto;lia.
Qed.

Theorem exact47_at74 F : Regular 4 F -> length F=74 ->
 exists R,In R F /\ length (Meeting R F)=47.
Proof.
 intros U N. destruct (score_window69 _ U ltac:(lia)) as (R&I&D&H).
 exists R;split;auto;lia.
Qed.

Theorem g4_73_of_no47 :
 (forall F R,Regular 4 F -> length F=74 -> In R F -> length (Meeting R F)<>47) ->
 GAtMost 4 73.
Proof.
 intros H;apply g4_73_of_cap46;intros F R U N I.
 pose proof (cap47_at69 _ U ltac:(lia) R I);specialize (H F R U N I);lia.
Qed.

Theorem g4_68_of_window69 :
 (forall F R,Regular 4 F -> length F=69 -> In R F -> 44<=length (Meeting R F)<=47 -> False) ->
 GAtMost 4 68.
Proof.
 intros H F U D N. destruct (le_dec (length F) 68);auto.
 destruct (take_rows F 69 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 destruct (score_window69 _ Y ltac:(lia)) as (R&I&T&_);exfalso;eapply H;eauto.
Qed.
