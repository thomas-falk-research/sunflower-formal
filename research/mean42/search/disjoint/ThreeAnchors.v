Require Export Three69.
Import ListNotations. Local Open Scope nat_scope.
Definition one_rep : Family := [[1;1;1;1;1]].
Definition two_reps : Family := [[1;1;1;1;1];[1;1;1;1;2]].
Definition seeds11111 : Family := [[0;4;5;6];[0;1;7;8];[1;2;9;10];[2;3;11;12];[3;4;13;14]].
Lemma anchor11111 F : Regular 4 F -> oriented F [1;1;1;1;1] ->
 ~cycle_in [] F ->
 exists H g,length H=15 /\ label6 H g /\ numbered_for [] F g (seq 0 15) seeds11111.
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
 destruct (inter d e) as [|l [|xx tt0]];cbn [length] in DE;try lia.
 destruct (inter e a) as [|m [|xx tt0]];cbn [length] in EA;try lia.
 destruct (rest6 a b e) as [|n [|o [|xx tt0]]];cbn [length] in XA;try lia.
 destruct (rest6 b c a) as [|p [|q [|xx tt0]]];cbn [length] in XB;try lia.
 destruct (rest6 c d b) as [|u [|v [|xx tt0]]];cbn [length] in XC;try lia.
 destruct (rest6 d e c) as [|w [|z [|xx tt0]]];cbn [length] in XD;try lia.
 destruct (rest6 e a d) as [|y [|r [|xx tt0]]];cbn [length] in XE;try lia.
 cbn [app] in A1,B1,C1,D1,E1.
 set (H:=[i;j;k;l;m;n;o;p;q;u;v;w;z;y;r]).
 assert (NN:NoDup H).
 { unfold H. eapply Permutation_NoDup;[apply (@NoDup_Permutation_bis _ (points [a;b;c;d;e]) _)|apply points_NoDup].
   + apply points_NoDup.
   + cbn [length];lia.
   + intros x X;apply in_points in X as (rr&J&X).
     destruct J as [<-|[<-|[<-|[<-|[<-|[]]]]]];
     [apply (proj1 A1) in X|apply (proj1 B1) in X|apply (proj1 C1) in X|
      apply (proj1 D1) in X|apply (proj1 E1) in X];cbn [In] in X |- *;tauto. }
 destruct (number6 _ NN) as (g&G).
 exists H,g;split;[auto|split;auto].
 split;[auto|split;[auto|split;[apply seq_NoDup|split;[apply G|]]]].
 assert (K:forall x,In x seeds11111 -> NoDup x /\ incl x (seq 0 15)).
 { assert (S:forallb (fun x=>cg_nodupb x && containsb x (seq 0 15)) seeds11111=true) by reflexivity.
   rewrite forallb_forall in S;intros x X;specialize (S _ X).
   apply andb_true_iff in S as (J&O);split;[apply nodupb_NoDup,J|apply containsb_true_iff,O]. }
 intros x X. destruct (K _ X) as (MX&Q). split;auto;split;auto.
 assert (V:rmap g x=map (fun t=>nth t H 0) x).
 { apply map_ext_in;intros t J. apply (proj2 G). apply Q,in_seq in J;exact (proj2 J). }
 rewrite V. destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]].
 - exists a;split;[auto|]. change (SetEq [i;m;n;o] a).
   rewrite equiv in A1. apply equiv;intro x;rewrite A1;cbn [In];tauto.
 - exists b;split;[auto|]. change (SetEq [i;j;p;q] b).
   rewrite equiv in B1. apply equiv;intro x;rewrite B1;cbn [In];tauto.
 - exists c;split;[auto|]. change (SetEq [j;k;u;v] c).
   rewrite equiv in C1. apply equiv;intro x;rewrite C1;cbn [In];tauto.
 - exists d;split;[auto|]. change (SetEq [k;l;w;z] d).
   rewrite equiv in D1. apply equiv;intro x;rewrite D1;cbn [In];tauto.
 - exists e;split;[auto|]. change (SetEq [l;m;y;r] e).
   rewrite equiv in E1. apply equiv;intro x;rewrite E1;cbn [In];tauto.
Qed.
Definition seeds11112 : Family := [[0;4;5;6];[0;1;7;8];[1;2;9;10];[2;3;11;12];[3;4;5;13]].
Lemma anchor11112 F : Regular 4 F -> oriented F [1;1;1;1;2] ->
 ~cycle_in one_rep F ->
 exists H g,length H=14 /\ label6 H g /\ numbered_for one_rep F g (seq 0 14) seeds11112.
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
 destruct (inter d e) as [|l [|xx tt0]];cbn [length] in DE;try lia.
 destruct (inter e a) as [|m [|n [|xx tt0]]];cbn [length] in EA;try lia.
 destruct (rest6 a b e) as [|o [|xx tt0]];cbn [length] in XA;try lia.
 destruct (rest6 b c a) as [|p [|q [|xx tt0]]];cbn [length] in XB;try lia.
 destruct (rest6 c d b) as [|u [|v [|xx tt0]]];cbn [length] in XC;try lia.
 destruct (rest6 d e c) as [|w [|z [|xx tt0]]];cbn [length] in XD;try lia.
 destruct (rest6 e a d) as [|y [|xx tt0]];cbn [length] in XE;try lia.
 cbn [app] in A1,B1,C1,D1,E1.
 set (H:=[i;j;k;l;m;n;o;p;q;u;v;w;z;y]).
 assert (NN:NoDup H).
 { unfold H. eapply Permutation_NoDup;[apply (@NoDup_Permutation_bis _ (points [a;b;c;d;e]) _)|apply points_NoDup].
   + apply points_NoDup.
   + cbn [length];lia.
   + intros x X;apply in_points in X as (rr&J&X).
     destruct J as [<-|[<-|[<-|[<-|[<-|[]]]]]];
     [apply (proj1 A1) in X|apply (proj1 B1) in X|apply (proj1 C1) in X|
      apply (proj1 D1) in X|apply (proj1 E1) in X];cbn [In] in X |- *;tauto. }
 destruct (number6 _ NN) as (g&G).
 exists H,g;split;[auto|split;auto].
 split;[auto|split;[auto|split;[apply seq_NoDup|split;[apply G|]]]].
 assert (K:forall x,In x seeds11112 -> NoDup x /\ incl x (seq 0 14)).
 { assert (S:forallb (fun x=>cg_nodupb x && containsb x (seq 0 14)) seeds11112=true) by reflexivity.
   rewrite forallb_forall in S;intros x X;specialize (S _ X).
   apply andb_true_iff in S as (J&O);split;[apply nodupb_NoDup,J|apply containsb_true_iff,O]. }
 intros x X. destruct (K _ X) as (MX&Q). split;auto;split;auto.
 assert (V:rmap g x=map (fun t=>nth t H 0) x).
 { apply map_ext_in;intros t J. apply (proj2 G). apply Q,in_seq in J;exact (proj2 J). }
 rewrite V. destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]].
 - exists a;split;[auto|]. change (SetEq [i;m;n;o] a).
   rewrite equiv in A1. apply equiv;intro x;rewrite A1;cbn [In];tauto.
 - exists b;split;[auto|]. change (SetEq [i;j;p;q] b).
   rewrite equiv in B1. apply equiv;intro x;rewrite B1;cbn [In];tauto.
 - exists c;split;[auto|]. change (SetEq [j;k;u;v] c).
   rewrite equiv in C1. apply equiv;intro x;rewrite C1;cbn [In];tauto.
 - exists d;split;[auto|]. change (SetEq [k;l;w;z] d).
   rewrite equiv in D1. apply equiv;intro x;rewrite D1;cbn [In];tauto.
 - exists e;split;[auto|]. change (SetEq [l;m;n;y] e).
   rewrite equiv in E1. apply equiv;intro x;rewrite E1;cbn [In];tauto.
Qed.
Definition seeds11212 : Family := [[0;5;6;7];[0;1;8;9];[1;2;3;10];[2;3;4;11];[4;5;6;12]].
Lemma anchor11212 F : Regular 4 F -> oriented F [1;1;2;1;2] ->
 ~cycle_in two_reps F ->
 exists H g,length H=13 /\ label6 H g /\ numbered_for two_reps F g (seq 0 13) seeds11212.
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
 destruct (inter c d) as [|k [|l [|xx tt0]]];cbn [length] in CD;try lia.
 destruct (inter d e) as [|m [|xx tt0]];cbn [length] in DE;try lia.
 destruct (inter e a) as [|n [|o [|xx tt0]]];cbn [length] in EA;try lia.
 destruct (rest6 a b e) as [|p [|xx tt0]];cbn [length] in XA;try lia.
 destruct (rest6 b c a) as [|q [|u [|xx tt0]]];cbn [length] in XB;try lia.
 destruct (rest6 c d b) as [|v [|xx tt0]];cbn [length] in XC;try lia.
 destruct (rest6 d e c) as [|w [|xx tt0]];cbn [length] in XD;try lia.
 destruct (rest6 e a d) as [|z [|xx tt0]];cbn [length] in XE;try lia.
 cbn [app] in A1,B1,C1,D1,E1.
 set (H:=[i;j;k;l;m;n;o;p;q;u;v;w;z]).
 assert (NN:NoDup H).
 { unfold H. eapply Permutation_NoDup;[apply (@NoDup_Permutation_bis _ (points [a;b;c;d;e]) _)|apply points_NoDup].
   + apply points_NoDup.
   + cbn [length];lia.
   + intros x X;apply in_points in X as (rr&J&X).
     destruct J as [<-|[<-|[<-|[<-|[<-|[]]]]]];
     [apply (proj1 A1) in X|apply (proj1 B1) in X|apply (proj1 C1) in X|
      apply (proj1 D1) in X|apply (proj1 E1) in X];cbn [In] in X |- *;tauto. }
 destruct (number6 _ NN) as (g&G).
 exists H,g;split;[auto|split;auto].
 split;[auto|split;[auto|split;[apply seq_NoDup|split;[apply G|]]]].
 assert (K:forall x,In x seeds11212 -> NoDup x /\ incl x (seq 0 13)).
 { assert (S:forallb (fun x=>cg_nodupb x && containsb x (seq 0 13)) seeds11212=true) by reflexivity.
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
 - exists c;split;[auto|]. change (SetEq [j;k;l;v] c).
   rewrite equiv in C1. apply equiv;intro x;rewrite C1;cbn [In];tauto.
 - exists d;split;[auto|]. change (SetEq [k;l;m;w] d).
   rewrite equiv in D1. apply equiv;intro x;rewrite D1;cbn [In];tauto.
 - exists e;split;[auto|]. change (SetEq [m;n;o;z] e).
   rewrite equiv in E1. apply equiv;intro x;rewrite E1;cbn [In];tauto.
Qed.
