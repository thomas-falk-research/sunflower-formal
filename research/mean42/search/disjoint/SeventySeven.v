(** Unconditional four-uniform bound, three petals. *)
Require Export TenCorner.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope Z_scope.

Lemma apart_points78 A B : limited78 0 B A -> Disjoint (points A) (points B).
Proof.
 intros H x I J. apply in_points in I as (a&V&X);apply in_points in J as (b&W&Y).
 assert (K:In b (Meeting a B)).
 { apply filter_In;split;auto. apply negb_true_iff.
   destruct (disjointb a b) eqn:E;auto;apply disjointb_correct in E;exfalso;exact (E x X Y). }
 specialize (H _ V);unfold mass in H;destruct (Meeting a B);[contradiction|cbn [length] in H;lia].
Qed.

Lemma last_impossible78 P A B Q E :
 joined80 P A -> joined80 A B -> joined80 B Q -> joined80 Q E -> joined80 E P ->
 limited78 0 B P -> limited78 0 Q P -> limited78 0 A Q -> limited78 6 A E ->
 last78 (mass P) (mass A) (mass B) (mass Q) (mass E)=true -> False.
Proof.
 intros H J K M N I V G T S. unfold last78 in S;rewrite !andb_true_iff,!Z.eqb_eq in S.
 unfold mass,row in S.
 pose proof (apart_points78 _ _ I) as D. pose proof (apart_points78 _ _ G) as D'.
 destruct (common78 _ _ _ _ H J K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D D') as (x&_&X).
 pose proof (avoids78 _ _ _ _ _ _ H J K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D D' T X) as Y.
 exact (ten_corner78 _ _ _ _ (rev80 _ _ N) (rev80 _ _ M) ltac:(lia) ltac:(lia) ltac:(lia)
   (apart_points78 _ _ V) X Y).
Qed.

Lemma ends_impossible78 F A B C D E : at78 F -> five_groups F A B C D E ->
 ends78 (mass A) (mass B) (mass C) (mass D) (mass E)=true -> False.
Proof.
 intros U W. pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 pose proof (proj1 (segment78 _ _ _ _ _ _ U W)) as AB.
 pose proof (proj1 (segment78 _ _ _ _ _ _ U X)) as BC.
 pose proof (proj1 (segment78 _ _ _ _ _ _ U Y)) as CD.
 pose proof (proj1 (segment78 _ _ _ _ _ _ U Z)) as DE.
 pose proof (proj1 (segment78 _ _ _ _ _ _ U T)) as EA.
 destruct (losses78 _ _ _ _ _ _ U W) as [AC AD].
 unfold ends78;rewrite orb_true_iff;intros [S|S].
 - pose proof S as G;unfold last78 in G;rewrite !andb_true_iff,!Z.eqb_eq in G.
   pose proof (proj2 (losses78 _ _ _ _ _ _ U Z)) as DB.
   pose proof (proj1 (losses78 _ _ _ _ _ _ U T)) as EB.
   replace (mass C+mass D-28) with 0 in AC,AD by lia.
   replace (mass A+mass B-28) with 0 in DB by lia.
   replace (mass B+mass C-28) with 6 in EB by lia.
   exact (last_impossible78 _ _ _ _ _ AB BC CD DE EA AC AD DB EB S).
 - pose proof S as G;unfold last78 in G;rewrite !andb_true_iff,!Z.eqb_eq in G.
   pose proof (proj1 (losses78 _ _ _ _ _ _ U Y)) as CE.
   pose proof (proj2 (losses78 _ _ _ _ _ _ U X)) as BE.
   replace (mass C+mass D-28) with 0 in AC,AD by lia.
   replace (mass E+mass A-28) with 0 in CE by lia.
   replace (mass D+mass E-28) with 6 in BE by lia.
   exact (last_impossible78 _ _ _ _ _ (rev80 _ _ EA) (rev80 _ _ DE) (rev80 _ _ CD)
     (rev80 _ _ BC) (rev80 _ _ AB) AD AC CE BE S).
Qed.

Theorem exclude78 F : Regular 4 F -> length F=78%nat -> False.
Proof.
 intros V L. assert (U:at78 F) by (split;auto).
 destruct (groups78 _ U) as (A&B&C&D&E&W).
 pose proof (spin80 _ _ _ _ _ _ W) as X. pose proof (spin80 _ _ _ _ _ _ X) as Y.
 pose proof (spin80 _ _ _ _ _ _ Y) as Z. pose proof (spin80 _ _ _ _ _ _ Z) as T.
 pose proof (sizes78 _ _ _ _ _ _ U W) as G. unfold cases78 in G;rewrite !orb_true_iff in G.
 destruct G as [[[[G|G]|G]|G]|G];
  [exact (ends_impossible78 _ _ _ _ _ _ U W G)|exact (ends_impossible78 _ _ _ _ _ _ U X G)|
   exact (ends_impossible78 _ _ _ _ _ _ U Y G)|exact (ends_impossible78 _ _ _ _ _ _ U Z G)|
   exact (ends_impossible78 _ _ _ _ _ _ U T G)].
Qed.

Theorem g4_77 : GAtMost 4 77.
Proof.
 intros F U D N. destruct (le_dec (length F) 77);auto.
 destruct (take_rows F 78 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude78 _ Y L).
Qed.
Theorem upper_bound_4_3_78 : UpperBound 4 3 78.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_77. Qed.
