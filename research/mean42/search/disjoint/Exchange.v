Require Export Quartets.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition seedb (S:Family) (R:row) := if in_dec (list_eq_dec Nat.eq_dec) R S then true else false.
Lemma seedb_spec S R : seedb S R=true <-> In R S.
Proof. unfold seedb;destruct (in_dec _ _ _);intuition discriminate. Qed.
Definition hits5 a b c d e R:=adj a R+adj b R+adj c R+adj d R+adj e R.
Theorem exchange_at F a b c d e : Regular 4 F -> length F=69%nat -> (forall R,In R F -> 15<=mass (miss R F)) -> circuit F a b c d e ->
 exists R,In R F /\ ~In R [a;b;c;d;e] /\ 2<=hits5 a b c d e R.
Proof.
 intros U L floor P. set (S:=[a;b;c;d;e]).
 destruct (split_list F (fun R=>~In R S /\ 2<=hits5 a b c d e R)) as [I|I].
 - intros R J. destruct (in_dec (list_eq_dec Nat.eq_dec) R S),(Z_le_dec 2 (hits5 a b c d e R));tauto.
 - exact I.
 - exfalso. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
   destruct P as (W&ac&bd&ce&da&eb).
   assert (J:tally (hits5 a b c d e) F<=tally (fun R=>1+Pentagon.bit (seedb S R)) F).
   { apply sum_lte;intros R V. specialize (I _ V). destruct (seedb S R) eqn:H;cbn [Pentagon.bit].
     - pose proof (adj_edge F R a c U V A C ac);pose proof (adj_edge F R b d U V B D bd).
       pose proof (adj_edge F R c e U V C E ce);pose proof (adj_edge F R d a U V D A da).
       pose proof (adj_edge F R e b U V E B eb). unfold hits5;lia.
     - assert (~In R S) by (rewrite <-seedb_spec;congruence). assert (~(2<=hits5 a b c d e R)) by (intro T;apply I;auto). lia. }
   unfold hits5 in J. rewrite !linear_add,linear_const,!count_adj,counted in J.
   assert (N:incl (filter (seedb S) F) S) by
     (intros R K;apply filter_In in K;apply seedb_spec;tauto).
   pose proof (NoDup_incl_length (NoDup_filter _ (simple _ U)) N) as Q.
   assert (T:mass (filter (seedb S) F)<=5) by (unfold mass;change (length (filter (seedb S) F)<=5)%nat in Q;lia).
   pose proof (floor _ A);pose proof (floor _ B);
   pose proof (floor _ C);pose proof (floor _ D);pose proof (floor _ E).
   assert (mass F=69) by (unfold mass;rewrite L;auto). clear - J T H H0 H1 H2 H3 H4. unfold mass,miss,row in *. lia.
Qed.

Local Open Scope nat_scope.
Lemma fill_side a b c : length b=4 -> NoDup a -> NoDup b -> Disjoint a c ->
 width a b=2 -> width b c=2 -> forall x,In x b -> In x a \/ In x c.
Proof.
 intros B P Q D L R x X. set (Y:=inter a b++inter b c).
 assert (N:NoDup Y).
 { apply cat_nodup;auto using inter_NoDup. intros y J K;apply in_inter_iff in J,K;apply (D y);tauto. }
 assert (I:incl Y b) by (apply incl_app;[apply inter_Subset_r|apply inter_Subset_l]).
 assert (W:length Y=length b) by (unfold Y;rewrite app_length;unfold width in *;lia).
 assert (M:In x Y) by (apply (proj2 (Subset_eq_length_SetEq _ _ N I ltac:(lia)));exact X).
 unfold Y in M;rewrite in_app_iff,!in_inter_iff in M;tauto.
Qed.
Definition different F:=exists a b c d e,circuit F a b c d e /\ sides a b c d e<>[2;2;2;2;2].
Lemma shift_row F a b c d e R : Regular 4 F -> circuit F a b c d e ->
 In R F -> R<>a -> Disjoint c R -> Disjoint d R -> different F.
Proof.
 intros U P V J M N.
 assert (Q:circuit F R b c d e).
 { destruct P as (I&ac&bd&ce&da&eb). unfold circuit.
   split;[intros x [<-|K];[exact V|apply I;right;auto]|auto 8 using Disjoint_sym]. }
 destruct (list_eq_dec Nat.eq_dec (sides a b c d e) [2;2;2;2;2]) as [Y|Y];
   [|exists a,b,c,d,e;auto].
 destruct (list_eq_dec Nat.eq_dec (sides R b c d e) [2;2;2;2;2]) as [Z|Z];
   [|exists R,b,c,d,e;auto].
 exfalso. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (member_size _ _ U _ A) as [La Na].
 destruct (member_size _ _ U _ B) as [Lb Nb].
 destruct (member_size _ _ U _ D) as [Ld Nd].
 destruct (member_size _ _ U _ E) as [Le Ne].
 destruct (member_size _ _ U _ V) as [Lr Nr].
 destruct Q as (_&rc&_&_&dr&_). destruct P as (_&ac&_&_&da&eb).
 unfold sides in Y,Z. injection Y as Y1 Y2 Y3 Y4 Y5. injection Z as Z1 Z2 Z3 Z4 Z5.
 apply J,(@SetNoDup_setEq_eq F R a (proj1 (proj2 U)) V A).
 apply Subset_eq_length_SetEq;[assumption| |lia]. intros x X.
 destruct (fill_side _ _ _ Lr Ne Nr eb Z5 Z1 x X) as [G|G].
 - destruct (fill_side _ _ _ Le Nd Ne da Y4 Y5 x G);[exfalso;apply (N x);auto|auto].
 - destruct (fill_side _ _ _ Lb Na Nb ac Y1 Y2 x G);[auto|exfalso;apply (M x);auto].
Qed.
Lemma next_circuit F a b c d e : circuit F a b c d e -> circuit F b c d e a.
Proof.
 intros (P&ac&bd&ce&da&eb). split;[|auto 7].
 intros x [<-|[<-|[<-|[<-|[<-|[]]]]]];apply P;simpl;tauto.
Qed.
Lemma shifted F a b c d e : Regular 4 F -> length F=69 ->
 (forall R,In R F -> (15<=mass (miss R F))%Z) -> circuit F a b c d e -> different F.
Proof.
 intros U L H P. destruct (exchange_at _ _ _ _ _ _ U L H P) as (R&V&N&X).
 pose proof (next_circuit _ _ _ _ _ _ P) as P1.
 pose proof (next_circuit _ _ _ _ _ _ P1) as P2.
 pose proof (next_circuit _ _ _ _ _ _ P2) as P3.
 pose proof (next_circuit _ _ _ _ _ _ P3) as P4.
 assert (J:(adj c R=1 /\ adj d R=1 \/ adj d R=1 /\ adj e R=1 \/
             adj e R=1 /\ adj a R=1 \/ adj a R=1 /\ adj b R=1 \/ adj b R=1 /\ adj c R=1)%Z).
 { destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
   destruct P as (_&ac&bd&ce&da&eb). unfold hits5 in X.
   pose proof (adj_edge F R a c U V A C ac);pose proof (adj_edge F R b d U V B D bd).
   pose proof (adj_edge F R c e U V C E ce);pose proof (adj_edge F R d a U V D A da).
   pose proof (adj_edge F R e b U V E B eb).
   pose proof (adj01 a R);pose proof (adj01 b R);pose proof (adj01 c R);
   pose proof (adj01 d R);pose proof (adj01 e R). lia. }
 rewrite !adj_one in J. simpl in N.
 destruct J as [(M&G)|[(M&G)|[(M&G)|[(M&G)|(M&G)]]]].
 - eapply (shift_row _ _ _ _ _ _ _ U P V);intuition congruence.
 - eapply (shift_row _ _ _ _ _ _ _ U P1 V);intuition congruence.
 - eapply (shift_row _ _ _ _ _ _ _ U P2 V);intuition congruence.
 - eapply (shift_row _ _ _ _ _ _ _ U P3 V);intuition congruence.
 - eapply (shift_row _ _ _ _ _ _ _ U P4 V);intuition congruence.
Qed.
Definition eleven F:=exists a b c d e,circuit F a b c d e /\
 (exists r,In r (tl shapes) /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).
Theorem different_eleven F : Regular 4 F -> different F -> eleven F.
Proof.
 intros U (a&b&c&d&e&P&N). exists a,b,c,d,e;split;auto.
 split;[|intros R I;apply (trace _ _ _ _ _ _ _ U P I)].
 destruct (proj2 (Pentagon.classify _ _ _ _ _ _ U P)) as (r&[E|I]&K).
 - subst r. change (In (sides a b c d e) (repeat [2;2;2;2;2] 10)) in K.
   apply repeat_spec in K;contradiction.
 - exists r;auto.
Qed.
