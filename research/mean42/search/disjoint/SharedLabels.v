(** Global exterior incidences. H is any visible set on the actual ground.
    An edge is witnessed by an entirely visible member. *)
Require Export TicketSix Exterior.
Import ListNotations. Local Open Scope nat_scope.
Definition exterior_edge F H a b :=
 In a F /\ In b F /\ a<>b /\
 exists s, In s F /\ s<>a /\ s<>b /\ incl s H /\
 SetEq (inter s a) (inter (inter a b) H) /\
 SetEq (inter s b) (inter (inter a b) H).
Theorem edge_overlap F H a b : Regular 4 F -> exterior_edge F H a b ->
 exists x, ~In x H /\ In x a /\ In x b.
Proof.
 intros U (A&B&D&s&S&X&Y&I&P&Q).
 destruct (split_list (inter a b) (fun x=> ~In x H)) as [(x&J&T)|N].
 - intros x K;destruct (in_dec_nat x H);tauto.
 - apply in_inter_iff in J;exists x;tauto.
 - exfalso. apply (Link23.three_sunflower _ (proj2 (proj2 U)) s a b (inter (inter a b) H) S A B);try assumption.
   + intro C;apply X;apply (@SetNoDup_setEq_eq F);auto;apply U.
   + intro C;apply Y;apply (@SetNoDup_setEq_eq F);auto;apply U.
   + intro C;apply D;apply (@SetNoDup_setEq_eq F);auto;apply U.
   + apply equiv;intro x;rewrite (in_inter_iff x (inter a b) H).
     destruct (in_dec_nat x H) as [J|J];[tauto|split;[intro R;exfalso;apply (N x R J)|tauto]].
Qed.
Definition single_slot F H a := In a F /\ width a H=3.
Lemma slot_unique F H a x y : Regular 4 F -> single_slot F H a ->
 ~In x H -> In x a -> ~In y H -> In y a -> x=y.
Proof.
 intros U (A&W) X P Y Q.
 assert (I:In x (setminus a H)) by (apply in_setminus_iff;tauto).
 assert (J:In y (setminus a H)) by (apply in_setminus_iff;tauto).
 pose proof (split_len a H). pose proof (proj1 (member_size _ _ U _ A)).
 unfold width in W. destruct (setminus a H) as [|u [|v l]];cbn [length] in *;try lia.
 destruct I as [->|[]],J as [J|[]];auto.
Qed.
Inductive joined F H a : row -> Prop :=
 | start_slot : single_slot F H a -> joined F H a a
 | via_slot : forall b c, joined F H a b -> exterior_edge F H b c ->
     single_slot F H c -> joined F H a c.
Definition attached F H a c := joined F H a c \/
 exists b, joined F H a b /\ exterior_edge F H b c.

Lemma joined_point F H a b x : Regular 4 F -> joined F H a b ->
 ~In x H -> In x a -> single_slot F H b /\ In x b.
Proof.
 intros U J X I. induction J as [M|b c J [S K] E M];[auto|].
 destruct (edge_overlap _ _ _ _ U E) as (y&Y&P&Q).
 rewrite (slot_unique _ _ _ _ _ U S X K Y P);auto.
Qed.
Theorem forced_point F H a : Regular 4 F -> single_slot F H a ->
 exists x, ~In x H /\ In x a /\ forall b,attached F H a b -> In b F /\ In x b.
Proof.
 intros U (A&W). pose proof (split_len a H).
 pose proof (proj1 (member_size _ _ U _ A)). unfold width in W.
 destruct (setminus a H) as [|x l] eqn:E;[simpl in *;lia|].
 assert (I:In x (setminus a H)) by (rewrite E;left;auto).
 apply in_setminus_iff in I as (I&X). exists x;split;auto;split;auto.
 intros b [J|(c&J&K)].
 - destruct (joined_point _ _ _ _ _ U J X I) as ((B&L)&P);auto.
 - destruct (joined_point _ _ _ _ _ U J X I) as (S&P).
   destruct (edge_overlap _ _ _ _ U K) as (y&Y&T&Q).
   rewrite (slot_unique _ _ _ _ _ U S X P Y T);destruct K as (_&B&_);auto.
Qed.

Theorem attachment_limits F H a L : Regular 4 F -> single_slot F H a ->
 NoDup L -> (forall b, In b L -> attached F H a b) ->
 length L<=20 /\
 (forall y, In y H -> length (starF y L)<=6) /\
 (forall y z, In y H -> In z H -> y<>z ->
   length (filter (containsb [y;z]) L)<=2).
Proof.
 intros U A N C. destruct (forced_point _ _ _ U A) as (x&X&I&K).
 assert (P:forall b,In b L -> In b F /\ In x b) by (intros b B;apply K,C,B).
 assert (R:Regular 4 L) by (apply (reg_sub _ F);auto;intros b B;apply P,B).
 split.
 - assert (T:incl L (starF x F)).
   { intros b B;apply filter_In;rewrite memb_true_iff;apply P,B. }
   eapply Nat.le_trans;[exact (NoDup_incl_length N T)|].
   apply Nat2Z.inj_le;exact (all_degrees _ U x ltac:(apply in_points;exists a;split;[apply A|auto])).
 - split.
   + intros y Y. apply (both_points _ x y);[apply reg_filter,R|intro V;subst;tauto|].
     intros b B;apply filter_In in B as (B&E);split;[apply P,B|apply memb_true_iff,E].
   + intros y z Y Z D.
     eapply Nat.le_trans;[|apply (three_limit L [x;y;z] R);[repeat constructor;cbn [In];intuition congruence|auto]].
     apply NoDup_incl_length;[apply NoDup_filter,N|].
     intros b B;apply filter_In in B as (B&E). apply filter_In;split;auto.
     rewrite containsb_true_iff in E |- *. intros t [<-|V];[apply P,B|apply E,V].
Qed.
Theorem joined_distinct F H a b c :
 Regular 4 F -> single_slot F H a -> joined F H a b -> joined F H a c ->
 SetEq (inter b H) (inter c H) -> b=c.
Proof.
 intros U A B C E. destruct (forced_point _ _ _ U A) as (x&X&I&_).
 destruct (joined_point _ _ _ _ _ U B X I) as (S&P).
 destruct (joined_point _ _ _ _ _ U C X I) as (T&Q).
 apply (@SetNoDup_setEq_eq F);[apply U|apply S|apply T|].
 apply equiv;intro z;destruct (in_dec_nat z H) as [J|J].
 - specialize (proj1 (equiv _ _) E z) as K;rewrite !in_inter_iff in K;tauto.
 - split;intro R.
   + rewrite (slot_unique _ _ _ _ _ U S J R X P);auto.
   + rewrite (slot_unique _ _ _ _ _ U T J R X Q);auto.
Qed.
Theorem two_slots F H b x y z :
 Regular 4 F -> In b F -> width b H=2 ->
 ~In x H -> ~In y H -> ~In z H ->
 In x b -> In y b -> In z b -> x=y \/ y=z \/ x=z.
Proof.
 intros U B W X Y Z P Q R.
 destruct (Nat.eq_dec x y),(Nat.eq_dec y z),(Nat.eq_dec x z);auto.
 assert (N:NoDup [x;y;z]) by (repeat constructor;cbn [In];intuition).
 assert (K:incl [x;y;z] (setminus b H)).
 { intros t [<-|[<-|[<-|[]]]];apply in_setminus_iff;auto. }
 pose proof (NoDup_incl_length N K). pose proof (split_len b H).
 pose proof (proj1 (member_size _ _ U _ B)). unfold width in W;cbn [length] in *;lia.
Qed.
