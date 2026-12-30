Require Export CornerCount.
Import ListNotations. Local Open Scope nat_scope.
Lemma one_meet s r t : width s r=1 -> In t s -> In t r -> SetEq (inter s r) [t].
Proof.
 intros H I J. apply SetEq_sym,Subset_eq_length_SetEq.
 - repeat constructor;simpl;tauto.
 - intros z [<-|[]];apply in_inter_iff;auto.
 - unfold width in H;rewrite H;auto.
Qed.
Lemma tip F a b c d e : corner5 F a b c d e ->
 exists t, In t d /\ In t e /\ (forall r,Disjoint a r -> ~Disjoint e r ->
 In t r /\ width e r=1).
Proof.
 intros H. destruct H as (U&P&(_&_&_&DE&EA)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (induced _ _ _ _ _ _ U P) as (_&_&_&_&W&_).
 rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in W.
 destruct W as (t&X&Y). exists t;split;auto;split;auto.
 destruct P as (_&_&_&_&da&_).
 destruct (member_size _ _ U _ E) as (L&M).
 assert (I:SetEq [t] (setminus e a)).
 { apply Subset_eq_length_SetEq.
   - repeat constructor;simpl;tauto.
   - intros z [<-|[]];apply in_setminus_iff;split;auto;exact (da _ X).
   - pose proof (split_len e a);unfold width in EA;cbn [length];lia. }
 intros r J K. split.
 - rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in K.
   destruct K as (z&Z&T).
   assert (V:In z [t]) by (apply (proj2 I),in_setminus_iff;split;auto;intro V;apply (J z V T)).
   destruct V as [->|[]];auto.
 - pose proof (complement_le _ _ _ _ U E J);pose proof (hit_width _ _ K);lia.
Qed.
Lemma miss_ab F a b c d e r : corner5 F a b c d e -> In r F ->
 Disjoint a r -> Disjoint b r -> ~Disjoint e r /\ 2<=width c r.
Proof.
 intros H R X Y. destruct H as (U&P&(AB&BC&CD&DE&EA)&N).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (I&ac&bd&ce&da&eb).
 assert (Q:circuit F a b c r e).
 { split;[intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];auto|auto 8 using Disjoint_sym]. }
 destruct (induced _ _ _ _ _ _ U Q) as (_&_&_&W&V&_).
 split;auto using Disjoint_sym.
 pose proof (hit_width _ _ W);pose proof (hit_width _ _ V).
 pose proof (complement_le _ _ _ _ U E X) as G. rewrite (width_sym _ _ _ U E R) in G.
 destruct (le_dec 2 (width c r));auto;exfalso.
 apply (no_low5 _ _ _ _ _ _ Q N);unfold sides;repeat f_equal;lia.
Qed.
