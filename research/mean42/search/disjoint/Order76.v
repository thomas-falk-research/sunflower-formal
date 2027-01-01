(** A necessary configuration for every 76-row family. *)
Require Export Prices76 TwoSizes49.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Lemma forced_root76 F : Regular 4 F -> length F=76 ->
 exists R, In R F /\ length (Meeting R F)=49.
Proof.
 intros U L.
 destruct (split_list F (fun R=>length (Meeting R F)=49)) as [P|P].
 - intros R _;destruct (Nat.eq_dec (length (Meeting R F)) 49);auto.
 - exact P.
 - exfalso. assert (H:at76 F).
   { split;auto. split;auto. intros R I.
     destruct U as (G&D&N). specialize (P R I).
     pose proof (meeting49 _ _ G D N I);lia. }
   destruct (groups76 _ H) as (A&B&C&D&E&W).
   exact (no_groups76 _ _ _ _ _ _ H W).
Qed.

Theorem pair_obligation76 F : Regular 4 F -> length F=76 ->
 exists R a b c d, In R F /\ length (Meeting R F)=49 /\ Frame R a b c d /\
  9<=s F R a /\ s F R a<=s F R b /\ s F R b<=10 /\ 6<=s F R c /\
  pair_need49 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d /\
  length (miss R F)=27 /\ 41<=length (rest49 F a b).
Proof.
 intros U L. destruct (forced_root76 _ U L) as (R&I&M).
 destruct (rest_load49 _ _ U I M ltac:(lia)) as (a&b&c&d&H&A&B&C&D&K&X&Y).
 pose proof (meeting_disjoint_partition R F).
 pose proof (rest_partition49 _ _ _ _ _ H F).
 assert (T:14<=pair_need49 (s F R a) (s F R b)).
 { unfold pair_need49;repeat destruct (_=?_);lia. }
 exists R,a,b,c,d. split;[exact I|]. split;[exact M|].
 split;[exact H|];unfold miss in *;repeat split;lia.
Qed.
