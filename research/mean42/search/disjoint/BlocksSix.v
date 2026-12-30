Require Export TableSix NumberSix.
Import ListNotations. Local Open Scope nat_scope.
Definition target6 a b c d e := width a b=1 /\ width b c=1 /\
 width c d=2 /\ width d e=2 /\ width e a=2.
Definition rest6 a b c := setminus (setminus a b) c.
Lemma rest6_len a b c : NoDup a -> length a=4 -> Disjoint b c ->
 length (rest6 a b c)+width a b+width a c=4.
Proof.
 intros N L D.
 assert (Q:SetEq (inter (setminus a b) c) (inter a c)).
 { apply equiv;intro x;rewrite !in_inter_iff,in_setminus_iff;specialize (D x);tauto. }
 pose proof (same_len (inter (setminus a b) c) (inter a c) ltac:(nd) (@inter_NoDup _ _ N)
   (proj1 (equiv _ _) Q)).
 pose proof (split_len a b);pose proof (split_len (setminus a b) c).
 unfold rest6,width;lia.
Qed.
Lemma split6 a b c : SetEq a (inter a b++inter c a++rest6 a b c).
Proof.
 apply equiv;intro x;unfold rest6;rewrite !in_app_iff,!in_inter_iff,!in_setminus_iff.
 destruct (in_dec Nat.eq_dec x b),(in_dec Nat.eq_dec x c);tauto.
Qed.
Lemma origin6 F a b c d e : Regular 4 F -> circuit F a b c d e ->
 target6 a b c d e ->
 exists i j k l m n o p q u v w:nat,
 NoDup [i;j;k;l;m;n;o;p;q;u;v;w] /\
 SetEq [i;o;p;q] a /\ SetEq [i;j;u;v] b /\ SetEq [j;k;l;w] c /\
 SetEq [k;l;m;n] d /\ SetEq [m;n;o;p] e.
Proof.
 intros U P T.
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (support_size _ _ _ _ _ _ U P) as M.
 destruct T as (AB&BC&CD&DE&EA).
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
 destruct (inter a b) as [|i [|i' it]];cbn [length] in AB;try lia.
 destruct (inter b c) as [|j [|j' jt]];cbn [length] in BC;try lia.
 destruct (inter c d) as [|k [|l [|l' lt]]];cbn [length] in CD;try lia.
 destruct (inter d e) as [|m [|n [|n' nt]]];cbn [length] in DE;try lia.
 destruct (inter e a) as [|o [|p [|p' pt]]];cbn [length] in EA;try lia.
 destruct (rest6 a b e) as [|q [|q' qt]];cbn [length] in XA;try lia.
 destruct (rest6 b c a) as [|u [|v [|v' vt]]];cbn [length] in XB;try lia.
 destruct (rest6 c d b) as [|w [|w' wt]];cbn [length] in XC;try lia.
 destruct (rest6 d e c);cbn [length] in XD;try lia.
 destruct (rest6 e a d);cbn [length] in XE;try lia.
 exists i,j,k,l,m,n,o,p,q,u,v,w.
 cbn [app] in A1,B1,C1,D1,E1.
 split.
 - eapply Permutation_NoDup;[apply (@NoDup_Permutation_bis _ (points [a;b;c;d;e]) _)|apply points_NoDup].
   + apply points_NoDup.
   + cbn [length];lia.
   + intros x X;apply in_points in X as (r&J&X).
     destruct J as [<-|[<-|[<-|[<-|[<-|[]]]]]];
     [apply (proj1 A1) in X|apply (proj1 B1) in X|apply (proj1 C1) in X|
      apply (proj1 D1) in X|apply (proj1 E1) in X];cbn [In] in X |- *;tauto.
 - refine (conj _ (conj _ (conj _ (conj _ _))));
   [rewrite equiv in A1|rewrite equiv in B1|rewrite equiv in C1|rewrite equiv in D1|rewrite equiv in E1];
   apply equiv;intro x; [rewrite A1|rewrite B1|rewrite C1|rewrite D1|rewrite E1];cbn [In];tauto.
Qed.
