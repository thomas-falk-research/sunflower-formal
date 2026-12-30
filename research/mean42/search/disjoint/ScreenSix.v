Require Export ProjectSix.
Import ListNotations. Local Open Scope nat_scope.
Section Indexed.
Context {avoid : Family}.
Definition screened_path a b c d q :=
 if disjointb a c && disjointb b d && disjointb c q && disjointb d a && disjointb b q then
 avoids_table avoid (width a b) (width b c) (width c d) (width d q) (width a q)
 else true.
Lemma chain_ok F g W L a b c d r : numbered_for avoid F g W L ->
 In a L -> In b L -> In c L -> In d L -> In r F ->
 screened_path a b c d (pull g r W)=true.
Proof.
 intros (U&N&_&(h&J)&S) A B C D R.
 destruct (S _ A) as (NA&IA&u&I&K).
 destruct (S _ B) as (NB&IB&v&V&M).
 destruct (S _ C) as (NC&IC&w&Z&O).
 destruct (S _ D) as (ND&ID&z&Y&P).
 pose proof (proj2 (member_size _ _ U _ I)) as DU.
 pose proof (proj2 (member_size _ _ U _ V)) as DV.
 pose proof (proj2 (member_size _ _ U _ Z)) as DW.
 pose proof (proj2 (member_size _ _ U _ Y)) as DZ.
 unfold screened_path. destruct (_ && _) eqn:E;[|auto].
 rewrite !andb_true_iff,!disjointb_correct,<- !width_zero in E.
 rewrite (vis_pair _ _ _ _ _ _ J NA DU K O),(vis_pair _ _ _ _ _ _ J NB DV M P),
  (vis_width _ _ _ _ _ _ J NC IC DW O),(vis_pair _ _ _ _ _ _ J ND DZ P K),
  (vis_width _ _ _ _ _ _ J NB IB DV M) in E.
 rewrite !width_zero in E.
 rewrite (vis_pair _ _ _ _ _ _ J NA DU K M),(vis_pair _ _ _ _ _ _ J NB DV M O),
  (vis_pair _ _ _ _ _ _ J NC DW O P),(vis_width _ _ _ _ _ _ J ND ID DZ P),
  (vis_width _ _ _ _ _ _ J NA IA DU K),(width_sym _ _ _ U I R).
 apply (avoid_six_ok F u v w z r);auto. split.
 - intros x [<-|[<-|[<-|[<-|[<-|[]]]]]];auto.
 - destruct E as [[[[H1 H2] H3] H4] H5];auto 7 using Disjoint_sym.
Qed.
Definition two6 a b q :=
 seteqf a b || negb (seteqf (inter a b) (inter a q) && seteqf (inter a b) (inter b q)).
Lemma project_core g h W a r u : (forall i,h (g i)=i) ->
 incl a W -> SetEq (rmap g a) u ->
 SetEq (inter u r) (rmap g (inter a (pull g r W))).
Proof.
 intros J I E;apply equiv;intro z.
 rewrite in_inter_iff,<- (proj1 (equiv _ _) E),!in_rmap_iff.
 split.
 - intros [(i&A&->) B];exists i;rewrite in_inter_iff,ipull;auto.
 - intros (i&A&->);rewrite in_inter_iff,ipull in A;split;[exists i;tauto|tauto].
Qed.
Lemma two_ok F g W L a b r : numbered_for avoid F g W L -> In a L -> In b L -> In r F ->
 two6 a b (pull g r W)=true.
Proof.
 intros (U&N&_&(h&J)&S) A B R.
 destruct (S _ A) as (NA&IA&u&I&K).
 destruct (S _ B) as (NB&IB&v&V&M).
 unfold two6. apply orb_true_iff. destruct (seteqf a b) eqn:L1;auto. right.
 apply negb_true_iff,Bool.not_true_iff_false. rewrite andb_true_iff,!seteqf_correct.
 intros [E H].
 assert (D:~SetEq u v).
 { intro D. apply Bool.not_true_iff_false in L1;apply L1,seteqf_correct,equiv.
   intro x;rewrite <- (image g h _ x J),<- (image g h b x J).
   rewrite (proj1 (equiv _ _) K),(proj1 (equiv _ _) M);apply (proj1 (equiv _ _) D). }
 assert (P:SetEq (inter u v) (rmap g (inter a b))).
 { eapply SetEq_trans;[apply (project_core _ _ _ _ v _ J IA K)|].
   apply SetEq_map,equiv;intro x;rewrite !in_inter_iff,(proj1 (equiv _ _) (vis_pull _ _ _ _ _ J IB M));tauto. }
 assert (Q:SetEq (inter u r) (inter u v)).
 { eapply SetEq_trans;[apply (project_core _ _ _ _ _ _ J IA K)|].
   eapply SetEq_trans;[|apply SetEq_sym,P];apply SetEq_map,SetEq_sym,E. }
 assert (T:SetEq (inter v r) (inter u v)).
 { eapply SetEq_trans;[apply (project_core _ _ _ _ _ _ J IB M)|].
   eapply SetEq_trans;[|apply SetEq_sym,P];apply SetEq_map,SetEq_sym,H. }
 assert (Y:forall s t,In s F -> In t F -> Subset s t -> SetEq s t).
 { intros s t X Z W1. apply Subset_eq_length_SetEq;auto.
   - apply (member_size _ _ U _ X).
   - rewrite (proj1 (member_size _ _ U _ X)),(proj1 (member_size _ _ U _ Z));auto. }
 apply (Link23.three_sunflower _ (proj2 (proj2 U)) u v r (inter u v) I V R);auto using SetEq_refl.
 - intros [C _];apply D,Y;auto;intros x X.
   assert (Z:In x (inter u r)) by (apply in_inter_iff;auto). apply (proj1 Q),in_inter_iff in Z;tauto.
 - intros [C _];apply D,SetEq_sym,Y;auto;intros x X.
   assert (Z:In x (inter v r)) by (apply in_inter_iff;auto). apply (proj1 T),in_inter_iff in Z;tauto.
Qed.
End Indexed.
Definition chain6 := @screened_path sixrep.
