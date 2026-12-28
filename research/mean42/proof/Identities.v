(** Named pair and triple indices. Missing neighbours have multiplicity zero.
    Ordered sums avoid division by two or six in the objective. *)
Require Export PairMultiplicity NeighbourControl.
Import ListNotations. Local Open Scope Z_scope.
Definition completions F x y := Lx y (Lx x F).
Definition qxy F x y := Energy.deg (Lx x F) y.
Definition rxyz F x y z := Energy.deg (completions F x y) z.
Lemma strips_commute x y A : strip y (strip x A)=strip x (strip y A).
Proof.
 unfold strip,setminus. rewrite !filter_filter_comm. apply filter_ext. intro a. apply andb_comm.
Qed.
Lemma star_cons x A F : Lx x (A::F)=
 if memb x A then strip x A::Lx x F else Lx x F.
Proof. rewrite !Lx_eq. unfold starF. cbn [filter]. destruct (memb x A);reflexivity. Qed.
Lemma other_member a b A : a<>b -> memb b (strip a A)=memb b A.
Proof. intro H. apply boolProp. rewrite !memb_true_iff,in_strip. intuition congruence. Qed.
Theorem shared_completions F x y : completions F x y=completions F y x.
Proof.
 destruct (Nat.eq_dec x y) as [->|D];auto.
 unfold completions. induction F as [|A F IH];[reflexivity|].
 rewrite (star_cons x A),(star_cons y A). destruct (memb x A) eqn:X,(memb y A) eqn:Y;
 repeat rewrite star_cons;rewrite ?(other_member x y A D),?(other_member y x A (not_eq_sym D)),?X,?Y,?IH,?(strips_commute x y A);auto.
Qed.
Lemma named_pair F x y : x<>y -> qxy F x y=mass (starF y (starF x F)).
Proof.
 intro D. unfold qxy,Energy.deg,mass. rewrite Lx_eq,through_map,(proj2 (Nat.eqb_neq _ _) D);auto.
Qed.
Lemma named_triple F x y z : x<>y -> x<>z -> y<>z ->
 rxyz F x y z=mass (starF z (starF y (starF x F))).
Proof.
 intros D E G. unfold rxyz,Energy.deg,completions,mass. f_equal.
 induction F as [|A F IH];[reflexivity|]. rewrite (star_cons x A). unfold starF in *.
 cbn [filter]. destruct (memb x A);auto. rewrite star_cons,(other_member _ _ _ D).
 cbn [filter]. destruct (memb y A);auto. cbn [filter]. rewrite (other_member _ _ _ G),(other_member _ _ _ E).
 destruct (memb z A);cbn [length];lia.
Qed.
Lemma regular_pair F x y : Regular 4 F -> Regular 2 (completions F x y).
Proof.
 intro U. exact (reg_link _ _ [y] (Lx_reg x F U) ltac:(repeat constructor;auto)).
Qed.
Lemma mass_link F x : mass (Lx x F)=Energy.deg F x.
Proof. unfold mass,Energy.deg. rewrite Lx_eq,map_length;auto. Qed.
Theorem pair_budget F x : Regular 4 F -> tally (qxy F x) (points (Lx x F))=3*Energy.deg F x.
Proof. intro U. change (tally (Energy.deg (Lx x F)) (points (Lx x F))=3*Energy.deg F x). rewrite (incidence_budget _ _ (Lx_reg x F U)),mass_link;auto. Qed.
Theorem triple_budget F x y : Regular 4 F ->
 tally (rxyz F x y) (points (completions F x y))=2*qxy F x y.
Proof.
 intro U. change (tally (Energy.deg (completions F x y)) (points (completions F x y))=2*qxy F x y). rewrite (incidence_budget _ _ (regular_pair _ x y U)).
 unfold completions,qxy. rewrite mass_link;auto.
Qed.
Lemma multiplicity_caps F x y z : Regular 4 F -> qxy F x y<=6 /\ rxyz F x y z<=2.
Proof.
 intro U. pose proof (regular_pair F x y U) as W. split.
 - unfold qxy. rewrite <-mass_link. change (mass (completions F x y)<=6).
   destruct W as (G&D&N). unfold mass. destruct (le_dec (length (completions F x y)) 6);[lia|].
   exfalso;apply N,f_2_3_upper;auto;lia.
 - unfold rxyz. rewrite <-mass_link.
   destruct W as (G&D&N).
   pose proof (@top_link_degree_at_most_two 2 (completions F x y) [z]
     ltac:(lia) G D ltac:(repeat constructor;auto) eq_refl N) as A.
   rewrite <-length_link in A. unfold mass,Lx;lia.
Qed.

Definition Q2 F := tally (fun x=>square_sum (Lx x F)) (points F).
Definition R2 F := tally (fun x=>Q2 (Lx x F)) (points F).
Lemma q_lift n F : Regular (S n) F ->
 pairsum (lift (lift unit_price)) F=Q2 F.
Proof.
 intro U. rewrite (lift_exact _ _ _ U). apply sum_same. intros x I.
 apply (squares n). pose proof (reg_link _ _ [x] U ltac:(repeat constructor;auto)) as H. cbn [length Nat.sub] in H. rewrite Nat.sub_0_r in H;exact H.
Qed.
Lemma r_lift F : Regular 4 F ->
 pairsum (lift (lift (lift unit_price))) F=R2 F.
Proof.
 intro U. rewrite (lift_exact _ _ _ U). apply sum_same. intros x I.
 apply (q_lift 2),Lx_reg,U.
Qed.
Definition falling1 := lift unit_price.
Definition falling2 := lift falling1.
Definition falling3 := lift falling2.
Lemma exact_row A L : length A=4%nat -> NoDup A ->
 6*mass (Meeting A L)+6*Z.of_nat (ct L A A)=
 6*tally (kernel falling1 A) L-3*tally (kernel falling2 A) L+tally (kernel falling3 A) L.
Proof.
 intros E N. induction L as [|B L IH];[reflexivity|].
 rewrite cnt_cons. unfold mass,Meeting in *. cbn [filter tally].
 rewrite Nat2Z.inj_add. unfold kernel at 1 3 5.
 pose proof (NoDup_incl_length (@inter_NoDup A B N) (@inter_Subset_l A B)) as D.
 assert (V:face A A B=true <-> length (inter A B)=4%nat).
 { rewrite face_spec. split.
   - intros J. rewrite (length_seteq_NoDup _ _ (@inter_NoDup A B N) N J);auto.
   - intros J. apply Subset_eq_length_SetEq;[apply inter_NoDup,N|apply inter_Subset_l|lia]. }
 assert (T:disjointb A B=true <-> length (inter A B)=0%nat).
 { rewrite disjointb_correct. split;[intros H;rewrite (@Disjoint_inter_empty _ _ H);auto|].
   intros H x P Q. assert (X:In x (inter A B)) by (apply in_inter_iff;auto).
   destruct (inter A B);[contradiction|discriminate]. }
 destruct (inter A B) as [|a [|b [|c [|d [|t J]]]]];cbn [length] in V,T,D |- *;try lia;
   destruct (face A A B),(disjointb A B);try (exfalso;intuition discriminate);
   unfold falling3,falling2,falling1,lift,unit_price in *;cbn [negb bit length Nat.sub];lia.
Qed.
Theorem meeting_identity F : Regular 4 F ->
 6*total_meetings F=6*square_sum F-3*Q2 F+R2 F-6*mass F.
Proof.
 intro U. rewrite <- (squares _ _ U),<-(q_lift 3 F U),<-(r_lift F U).
 unfold total_meetings,pairsum. fold falling1 falling2 falling3.
 assert (G:forall L,incl L F ->
   6*tally (fun A=>mass (Meeting A F)) L=
   6*tally (fun A=>tally (kernel falling1 A) F) L-
   3*tally (fun A=>tally (kernel falling2 A) F) L+
   tally (fun A=>tally (kernel falling3 A) F) L-6*mass L).
 { induction L as [|A L IH];intros J;[reflexivity|].
   specialize (IH (fun x I=>J _ (or_intror I))). specialize (J A (in_eq _ _)).
   destruct (member_size _ _ U A J) as [E N]. pose proof (exact_row _ F E N) as H.
   rewrite (full_ct _ _ U J) in H. cbn [tally]. unfold mass in *. cbn [length]. lia. }
 apply G,incl_refl.
Qed.
Print Assumptions shared_completions. Print Assumptions pair_budget.
Print Assumptions triple_budget. Print Assumptions multiplicity_caps.
Check meeting_identity. Print Assumptions meeting_identity.

Lemma triple_in_frame F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 rxyz F a b c=1+Z.of_nat (ht F R d).
Proof.
 intros U I H. frame_split H.
 rewrite (named_triple F a b c ltac:(congruence) ltac:(congruence) ltac:(congruence)).
 assert (G:forall L,length (starF c (starF b (starF a L)))=(ct L R R+ht L R d)%nat).
 { intro L. change (length (starF c (starF b (starF a L)))=(ct L R R+ct L R (strip d R))%nat). induction L as [|A L IH];[reflexivity|].
   assert (D:face R R A=true <-> In a A /\ In b A /\ In c A /\ In d A).
   { rewrite face_spec. split.
     - intros [_ V]. assert (T:forall y,In y R -> In y A) by (intros y J;apply V,in_inter_iff in J;tauto).
       repeat split;apply T,inside;auto.
     - intros P. split;[apply inter_Subset_l|]. intros y J. apply in_inter_iff;split;auto.
       apply inside in J. destruct J as [<-|[<-|[<-|<-]]];tauto. }
   assert (E:face R (strip d R) A=true <-> In a A /\ In b A /\ In c A /\ ~In d A).
   { rewrite face_spec. split.
     - intros [V W]. assert (T:forall y,In y R -> y<>d -> In y A).
       { intros y J Z. assert (In y (strip d R)) by (apply in_strip;auto).
         apply W,in_inter_iff in H6;tauto. }
       repeat split;try (apply T;[apply inside;auto|congruence]).
       intro J. assert (In d (inter R A)) by (apply in_inter_iff;split;auto;apply inside;auto).
       apply V,in_strip in H6;tauto.
     - intros P. split;intros y J.
       + apply in_inter_iff in J. apply in_strip. intuition congruence.
       + apply in_strip in J. apply in_inter_iff. split;[tauto|].
         rewrite inside in J. destruct J as [[<-|[<-|[<-|<-]]] Z];tauto. }
   rewrite <- !memb_true_iff in D,E. rewrite !cnt_cons.
   assert (D1:face R R A=(memb a A && memb b A && memb c A && memb d A)).
   { apply boolProp. rewrite D,!andb_true_iff. tauto. }
   assert (E1:face R (strip d R) A=(memb a A && memb b A && memb c A && negb (memb d A))).
   { apply boolProp. rewrite E,!andb_true_iff,negb_true_iff,Bool.not_true_iff_false. tauto. }
   rewrite D1,E1. unfold starF in *. cbn [filter]. destruct (memb a A);cbn [filter andb bit];try lia.
   destruct (memb b A);cbn [filter andb bit];try lia.
   destruct (memb c A),(memb d A);cbn [andb negb length bit];lia. }
 unfold mass. rewrite G,(full_ct _ _ U I);lia.
Qed.
Theorem incidence_identity F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 Z.of_nat (k F R a)=qxy F a b+qxy F a c+qxy F a d-
 (rxyz F a b c+rxyz F a b d+rxyz F a c d)+1.
Proof.
 intros U I H. frame_split H.
 pose proof (frame_acbd _ _ _ _ _ H) as C. pose proof (frame_adbc _ _ _ _ _ H) as D.
 rewrite (triple_in_frame _ _ _ _ _ _ U I H),
    (triple_in_frame _ _ _ _ _ _ U I (frame_abdc _ _ _ _ _ H)),
    (triple_in_frame _ _ _ _ _ _ U I (frame_abdc _ _ _ _ _ C)).
 rewrite (named_pair F a b ltac:(congruence)),(named_pair F a c ltac:(congruence)),
   (named_pair F a d ltac:(congruence)). unfold mass.
 rewrite (codegree _ _ _ _ _ _ H),(codegree _ _ _ _ _ _ C),(codegree _ _ _ _ _ _ D),
   (full_ct _ _ U I),(k_count _ _ _ _ _ _ U I H). lia.
Qed.
Check incidence_identity. Print Assumptions incidence_identity.
Example objective_control : 6*1640=6*square_sum Sharp.W50-3*Q2 Sharp.W50+R2 Sharp.W50-6*50.
Proof. vm_compute;reflexivity. Qed.
