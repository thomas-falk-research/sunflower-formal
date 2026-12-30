Require Export Corners Fifty.
Import ListNotations. Local Open Scope nat_scope.
Lemma safe_fan : safe fan.
Proof.
 intros F R a b c d U I H. apply Bool.not_true_iff_false.
 unfold fan,ps;cbn [Profiles.u Profiles.k Profiles.v].
 rewrite !andb_true_iff,Nat.eqb_eq,!Nat.leb_le,Nat.ltb_lt.
 intros (((((A&B)&C)&P)&Q)&J). frame_split H.
 apply (no_fan F _ _ _ _ _ H);unfold full,large;repeat first [assumption|split|apply inside;solve [auto]|lia].
Qed.
Lemma safe_square : safe square_test.
Proof.
 intros F R a b c d U I H. apply Bool.not_true_iff_false.
 unfold square_test,ps;cbn [Profiles.u Profiles.j Profiles.v Profiles.i].
 rewrite !andb_true_iff,!Nat.eqb_eq,!Nat.leb_le,!Nat.ltb_lt.
 intros (((((((A&B)&C)&D)&P)&Q)&J)&K). frame_split H.
 apply (no_square F _ _ _ _ _ H);unfold full,large;repeat first [assumption|split|apply inside;solve [auto]|lia].
Qed.
Theorem meeting50 : MeetingBound 4 50.
Proof.
 exact (cap_from_table _ _ (safe_orders _ (safe_either _ _ safe_fork
      (safe_either _ _ safe_fan safe_square))) table50).
Qed.
Theorem floor19 F : Regular 4 F -> length F=69 -> forall R,In R F -> 19<=num R F.
Proof.
 intros (U&D&V) L R I. pose proof (meeting50 F R U D V I).
 pose proof (meeting_disjoint_partition R F);unfold num,miss;lia.
Qed.
