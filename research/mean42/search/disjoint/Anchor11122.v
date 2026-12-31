Require Export Oriented QuadCharts.
Import ListNotations. Local Open Scope nat_scope.
Lemma anchor11122 F : Regular 4 F -> oriented F [1;1;1;2;2] ->
 ~cycle_in three_reps F ->
 exists H g,length H=13 /\ label6 H g /\ numbered_for three_reps F g (seq 0 13) seeds11122.
Proof.
 intros U (a&b&c&d&e&P&T) Z. unfold sides in T.
 injection T as AB BC CD DE EA.
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (support_size _ _ _ _ _ _ U P) as M.
 unfold sides in M;rewrite AB,BC,CD,DE,EA in M;cbn [fold_right] in M.
 destruct (member_size _ _ U _ A) as (LA&NA),(member_size _ _ U _ B) as (LB&NB),
  (member_size _ _ U _ C) as (LC&NC),(member_size _ _ U _ D) as (LD&ND),
  (member_size _ _ U _ E) as (LE&NE).
 destruct P as (_&ac&bd&ce&da&eb).
 pose proof (rest6_len a b e NA LA (@Disjoint_sym _ _ eb)) as XA.
 pose proof (rest6_len b c a NB LB (@Disjoint_sym _ _ ac)) as XB.
 pose proof (rest6_len c d b NC LC (@Disjoint_sym _ _ bd)) as XC.
 pose proof (rest6_len d e c ND LD (@Disjoint_sym _ _ ce)) as XD.
 pose proof (rest6_len e a d NE LE (@Disjoint_sym _ _ da)) as XE.
 rewrite (width_sym _ _ _ U A E) in XA;rewrite (width_sym _ _ _ U B A) in XB;
 rewrite (width_sym _ _ _ U C B) in XC;rewrite (width_sym _ _ _ U D C) in XD;
 rewrite (width_sym _ _ _ U E D) in XE.
 pose proof (split6 a b e) as A1;pose proof (split6 b c a) as B1;
 pose proof (split6 c d b) as C1;pose proof (split6 d e c) as D1;pose proof (split6 e a d) as E1.
 unfold width in *.
 destruct (inter a b) as [|i [|xx tt0]];cbn [length] in AB;try lia.
 destruct (inter b c) as [|j [|xx tt0]];cbn [length] in BC;try lia.
 destruct (inter c d) as [|k [|xx tt0]];cbn [length] in CD;try lia.
 destruct (inter d e) as [|l [|m [|xx tt0]]];cbn [length] in DE;try lia.
 destruct (inter e a) as [|n [|o [|xx tt0]]];cbn [length] in EA;try lia.
 destruct (rest6 a b e) as [|p [|xx tt0]];cbn [length] in XA;try lia.
 destruct (rest6 b c a) as [|q [|u [|xx tt0]]];cbn [length] in XB;try lia.
 destruct (rest6 c d b) as [|v [|w [|xx tt0]]];cbn [length] in XC;try lia.
 destruct (rest6 d e c) as [|z [|xx tt0]];cbn [length] in XD;try lia.
 destruct (rest6 e a d);cbn [length] in XE;try lia.
 cbn [app] in A1,B1,C1,D1,E1.
 set (H:=[i;j;k;l;m;n;o;p;q;u;v;w;z]).
 assert (NN:NoDup H).
 { unfold H. eapply Permutation_NoDup;[apply (@NoDup_Permutation_bis _ (points [a;b;c;d;e]) _)|apply points_NoDup].
   + apply points_NoDup.
   + cbn [length];lia.
   + intros x X;apply in_points in X as (r&J&X).
     destruct J as [<-|[<-|[<-|[<-|[<-|[]]]]]];
     [apply (proj1 A1) in X|apply (proj1 B1) in X|apply (proj1 C1) in X|
      apply (proj1 D1) in X|apply (proj1 E1) in X];cbn [In] in X |- *;tauto. }
 destruct (number6 _ NN) as (g&G).
 exists H,g;split;[auto|split;auto].
 split;[auto|split;[auto|split;[apply seq_NoDup|split;[apply G|]]]].
 assert (K:forall x,In x seeds11122 -> NoDup x /\ incl x (seq 0 13)).
 { assert (S:forallb (fun x=>cg_nodupb x && containsb x (seq 0 13)) seeds11122=true) by reflexivity.
   rewrite forallb_forall in S;intros x X;specialize (S _ X).
   apply andb_true_iff in S as (J&O);split;[apply nodupb_NoDup,J|apply containsb_true_iff,O]. }
 intros x X. destruct (K _ X) as (MX&Q). split;auto;split;auto.
 assert (V:rmap g x=map (fun t=>nth t H 0) x).
 { apply map_ext_in;intros t J. apply (proj2 G). apply Q,in_seq in J;exact (proj2 J). }
 rewrite V. destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]].
 - exists a;split;[auto|]. change (SetEq [i;n;o;p] a).
   rewrite equiv in A1. apply equiv;intro x;rewrite A1;cbn [In];tauto.
 - exists b;split;[auto|]. change (SetEq [i;j;q;u] b).
   rewrite equiv in B1. apply equiv;intro x;rewrite B1;cbn [In];tauto.
 - exists c;split;[auto|]. change (SetEq [j;k;v;w] c).
   rewrite equiv in C1. apply equiv;intro x;rewrite C1;cbn [In];tauto.
 - exists d;split;[auto|]. change (SetEq [k;l;m;z] d).
   rewrite equiv in D1. apply equiv;intro x;rewrite D1;cbn [In];tauto.
 - exists e;split;[auto|]. change (SetEq [l;m;n;o] e).
   rewrite equiv in E1. apply equiv;intro x;rewrite E1;cbn [In];tauto.
Qed.
