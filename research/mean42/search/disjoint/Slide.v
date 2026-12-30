(** A triple overlap leaves at least seven replacements on the opposite
    vertex after excluding all triple traces on either neighbour. *)
Require Export Graph50.
Import ListNotations. Local Open Scope nat_scope.

Lemma touches_high F B x R : Regular 4 F -> In B F -> In x B -> In R F ->
 ~In x R -> 3<=width B R -> In R (high F B x).
Proof.
 intros U I J K N W.
 destruct (member_size _ _ U _ I) as [L M].
 apply cell_in;split;auto. apply Subset_eq_length_SetEq;[nd| |].
 - intros u V. apply in_strip. apply in_inter_iff in V. intuition congruence.
 - destruct (strip_info B x M J). unfold width in W;lia.
Qed.
Definition free F b c d e :=
 filter (fun R=>disjointb c R && (width R b <? 3) && (width e R <? 3)) (miss d F).
Lemma in_free F b c d e R : In R (free F b c d e) <->
 In R F /\ Disjoint d R /\ Disjoint c R /\ width R b<3 /\ width e R<3.
Proof.
 unfold free. rewrite filter_In,in_DisjointFrom,!andb_true_iff,disjointb_correct,!Nat.ltb_lt;tauto.
Qed.
Theorem seven_free F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 width c d=3 -> 7<=length (free F b c d e).
Proof.
 intros U L P T. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U P) as (_&_&BC&_&DE&_).
 rewrite <-disjointb_correct, Bool.not_true_iff_false,disjointb_false_iff in BC,DE.
 destruct BC as (x&X1&X2),DE as (y&Y1&Y2).
 destruct (member_size _ _ U _ C) as [LC NC].
 assert (W:length (setminus c d)=1) by (pose proof (split_len c d);unfold width in T;lia).
 destruct (setminus c d) as [|z [|p t]] eqn:Z;try discriminate.
 assert (J:In z c) by (assert (In z (setminus c d)) by (rewrite Z;auto using in_eq);apply in_setminus_iff in H;tauto).
 assert (Q:incl (miss d F) (cell F c [z] ++ high F b x ++ high F e y ++ free F b c d e)).
 { intros R I;apply in_DisjointFrom in I as [I M].
   rewrite !in_app_iff.
   destruct (disjointb c R) eqn:V.
   - apply disjointb_correct in V. right.
     destruct (le_dec 3 (width R b)) as [O|O].
     + left. apply (touches_high _ _ _ _ U B X1 I (V x X2)).
       change (3<=ov b R);rewrite (ov_swap b R);[auto|apply (member_size _ _ U _ B)|apply (member_size _ _ U _ I)].
     + right;destruct (le_dec 3 (width e R)) as [G|G].
       * left;exact (touches_high _ _ _ _ U E Y2 I (M y Y1) G).
       * right;apply in_free;repeat split;auto;lia.
   - left. apply cell_in;split;auto.
     apply disjointb_false_iff in V as (p&H&K).
     assert (S:forall v, In v (inter c R) -> In v [z]).
     { intros v B1. rewrite <-Z;apply in_inter_iff in B1;apply in_setminus_iff;split;[tauto|].
       intro B2;apply (M v);tauto. }
     split;[exact S|]. intros v [<-|[]].
     specialize (S p ltac:(apply in_inter_iff;auto));destruct S as [->|[]];apply in_inter_iff;auto. }
 pose proof (NoDup_incl_length (NoDup_filter _ (simple _ U)) Q) as Bound.
 rewrite !app_length in Bound. pose proof (floor19 _ U L d D) as M.
 pose proof (ht_cap _ _ _ U B X1). pose proof (ht_cap _ _ _ U E Y2).
 pose proof (singleton_bound _ _ _ U C J) as V. rewrite <-single_length in V by auto.
 unfold ct in V;unfold num,miss,DisjointFrom in M;unfold ht in *;lia.
Qed.
