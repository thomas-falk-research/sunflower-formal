(** A named consequence independent of the census at degree fifteen. *)
Require Export FivePatterns Identities Force.
Import ListNotations. Local Open Scope nat_scope.

Lemma gap3 x y z i j k : five x y z i j k=true ->
 1+i+occupied y+occupied z<>3.
Proof.
 unfold five,solo,paired,uniform3,occupied,ind.
 rewrite !orb_true_iff,!andb_true_iff,!negb_true_iff,!Nat.eqb_eq,!Nat.leb_le,!N.eqb_eq.
 repeat match goal with |- (_ \/ _ -> _) => intros [A|A];revert A end;
 intro B;repeat match goal with H:(_ /\ _) |- _=>destruct H end;
 destruct (ne0 x) eqn:X,(ne0 y) eqn:Y,(ne0 z) eqn:Z;try congruence;lia.
Qed.

Theorem no_codegree_three F x y : Regular 4 F -> x<>y -> splitb F x=false ->
 Energy.deg F x=16%Z -> qxy F x y<>3%Z.
Proof.
 intros G N E D. rewrite named_pair by auto. unfold mass.
 destruct (starF y (starF x F)) as [|R L] eqn:H;[discriminate|].
 assert (J:In R (starF y (starF x F))) by (rewrite H;left;auto).
 apply filter_In in J as [J Y]. apply filter_In in J as [J X].
 apply memb_true_iff in X,Y.
 destruct (pick_frame _ _ _ _ G J X Y N) as (b&c&A). frame_split A.
 pose proof (gap3 _ _ _ _ _ _ (roots16 _ _ _ _ _ _ G J A E D)) as U.
 rewrite !pigment_n in U by (auto;apply inside;auto).
 rewrite <-H,(codegree _ _ _ _ _ _ A),(full_ct _ _ G J). lia.
Qed.
Print Assumptions no_codegree_three.
