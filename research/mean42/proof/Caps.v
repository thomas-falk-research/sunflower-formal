Require Export Force.
From Sunflower Require Export Counting.
Import ListNotations. Local Open Scope nat_scope.
Lemma pair_not_high F R a b c d A : Frame R a b c d ->
 In A (cell F R [a;b]) -> ~ In A (high F R c).
Proof.
 intros H I J. frame_split H.
 destruct (double _ _ _ _ _ I) as (_&_&_&P). destruct (raised _ _ _ _ J) as [_ Q].
 assert (W:In d R) by (apply inside;auto). destruct (P _ W (proj2 (Q _ W) ltac:(congruence)));congruence.
Qed.
Lemma pair_force_limit F R a b c d :
 Regular 4 F -> In R F -> Frame R a b c d ->
 pair F R a b <= limit (if marked F R a then pigment F R b else 0%N) (pigment F R c) (pigment F R d).
Proof.
 intros U I H. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 assert (C:In c R) by (apply inside;auto). assert (D:In d R) by (apply inside;auto).
 assert (V:=pair_cap _ _ _ _ U I A B ltac:(congruence)).
 destruct (marked F R a) eqn:M;[|exact V]. unfold limit.
 destruct (ne0 (pigment F R b)) eqn:E;[|exact V].
 destruct (alive _ _ _ U I B E) as [q [W Q]].
 set (L:=cell F R [a;b]).
 set (P:=fun x=> if N.eqb (pigment F R b) (pigment F R x) then high F R x else []).
 assert (G:forall x,In x R -> length (P x)= ind (N.eqb (pigment F R b) (pigment F R x))).
 { intros x J. unfold P. destruct (N.eqb _ _) eqn:T;[|reflexivity].
   change (ht F R x=1). rewrite <- (tone_size _ _ _ U I J),(tone_eq _ _ _ _ _ U I J W T);auto. }
 assert (K:forall x S, In x R -> In S (P x) -> In S (high F R x) /\ In q S).
 { intros x S J. unfold P. destruct (N.eqb _ _) eqn:T;[|contradiction]. intro TT.
   split;auto. apply (tone_eq _ _ _ _ _ U I J W) in T.
   rewrite (high_tone _ _ _ _ U I J TT) in T.
   assert (In q (setminus S R)) by (rewrite T;left;auto). apply in_setminus_iff in H6;tauto. }
 assert (PN:forall x,NoDup (P x)).
 { intro x. unfold P. destruct (N.eqb _ _);[apply NoDup_filter,SetNoDup_NoDup,U|constructor]. }
 assert (N:NoDup (L++P c++P d)).
 { apply NoDup_app_disjoint.
   - apply NoDup_filter,SetNoDup_NoDup,U.
   - apply NoDup_app_disjoint;try apply PN. intros S X Y.
     destruct (raised _ _ _ _ (proj1 (K _ _ C X))) as [_ J].
     destruct (raised _ _ _ _ (proj1 (K _ _ D Y))) as [_ J'].
     exact ((proj1 (J c C)) (proj2 (J' c C) ltac:(congruence)) eq_refl).
   - intros S Z T. apply in_app_iff in T as [T|T].
     + exact (pair_not_high _ _ _ _ _ _ _ H Z (proj1 (K _ _ C T))).
     + exact (pair_not_high _ _ _ _ _ _ _ (frame_abdc _ _ _ _ _ H) Z (proj1 (K _ _ D T))). }
 assert (Incl:incl (L++P c++P d) (filter (containsb [a;b;q]) F)).
 { intros S Z. assert (J:In S F /\ In a S /\ In b S /\ In q S).
   { rewrite !in_app_iff in Z. destruct Z as [Z|[Z|Z]].
     - destruct (double _ _ _ _ _ Z) as (Z1&Z2&Z3&_);repeat split;auto.
       exact (force _ _ _ _ _ _ _ U I H M W S Z).
     - destruct (K _ _ C Z) as [Z1 Z2]. destruct (raised _ _ _ _ Z1) as [Z3 Z4].
       split;[assumption|]. rewrite (Z4 a A),(Z4 b B);auto.
     - destruct (K _ _ D Z) as [Z1 Z2]. destruct (raised _ _ _ _ Z1) as [Z3 Z4].
       split;[assumption|]. rewrite (Z4 a A),(Z4 b B);auto. }
   apply filter_In. split;[tauto|]. apply containsb_true_iff. intros t [<-|[<-|[<-|[]]]];tauto. }
 pose proof (NoDup_incl_length N Incl) as Bnd.
 assert (a<>q) by (intro e;congruence). assert (b<>q) by (intro e;congruence).
 assert (NN:NoDup [a;b;q]) by (repeat constructor;simpl;intuition congruence).
 destruct U as (U&D0&N0).
 pose proof (@top_link_degree_at_most_two 4 F [a;b;q] ltac:(lia) U D0 NN eq_refl N0) as T.
 unfold deg in T. rewrite !app_length,G,G in Bnd by assumption.
 unfold pair,ct. unfold L in Bnd. lia.
Qed.
Lemma pc_two F R a b c d :
 Regular 4 F -> In R F -> Frame R a b c d ->
 let x:=if marked F R a then pigment F R b else 0%N in
 let y:=if marked F R b then pigment F R a else 0%N in
 pair F R a b <= (if ne0 x && ne0 y && negb (N.eqb x y) then 1 else 3).
Proof.
 intros U I H. cbv zeta. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 assert (V:=pair_cap _ _ _ _ U I A B ltac:(congruence)).
 destruct (marked F R a) eqn:M;[|exact V].
 destruct (marked F R b) eqn:N;[|rewrite andb_false_r;exact V].
 destruct (ne0 (pigment F R b) && ne0 (pigment F R a) && negb _) eqn:K;[|exact V].
 rewrite !andb_true_iff,negb_true_iff in K. destruct K as [[X Y] Z].
 destruct (alive _ _ _ U I B X) as (q&Q&Q0). destruct (alive _ _ _ U I A Y) as (r&T&T0).
 assert (W:q<>r) by exact (diff_tone _ _ _ _ _ _ Q T Z).
 assert (J:forall S,In S (cell F R [a;b]) -> In S F /\ Subset [a;b;q;r] S).
 { intros S L. destruct (double _ _ _ _ _ L) as (L1&L2&L3&_).
   assert (L4:=force _ _ _ _ _ _ _ U I H M Q S L).
   assert (L5:In r S).
   { apply (force _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) N T S).
     apply cell_in in L as [L G]. apply cell_in. split;auto.
     eapply SetEq_trans;[exact G|split;unfold Subset;simpl;intuition]. }
   split;auto. intros v [<-|[<-|[<-|[<-|[]]]]];auto. }
 assert (NN:NoDup [a;b;q;r]) by (repeat constructor;simpl;intuition congruence).
 assert (D:NoDup (cell F R [a;b])) by (apply NoDup_filter,SetNoDup_NoDup,U).
 unfold pair,ct. destruct (cell F R [a;b]) as [|S [|P L]];simpl;try lia.
 destruct (J S (in_eq _ _)) as [A1 A2]. destruct (J P (in_cons _ _ _ (in_eq _ _))) as [B1 B2].
 assert (S=P) by exact (uniq_four F S P [a;b;q;r] U A1 B1 eq_refl NN A2 B2).
 subst P. inversion D;subst. exfalso;auto using in_eq.
Qed.
Lemma cap_all F R a b c d :
 Regular 4 F -> In R F -> Frame R a b c d ->
 pair F R a b<=Profiles.cap (marked F R a) (marked F R b)
  (pigment F R a) (pigment F R b) (pigment F R c) (pigment F R d).
Proof.
 intros U I H. unfold Profiles.cap. apply Nat.min_glb;[exact (pc_two _ _ _ _ _ _ U I H)|].
 apply Nat.min_glb;[exact (pair_force_limit _ _ _ _ _ _ U I H)|].
 rewrite pair_flip. exact (pair_force_limit _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H)).
Qed.
