Require Export Labels.
Import ListNotations. Local Open Scope nat_scope.
Definition finish F R x := completes (singletons F R x).
Definition full F R x:=large F R x /\ s F R x=10.
Lemma residual_inter P u v : u<>v -> SetEq (inter (u::P) (v::P)) P.
Proof. intro N;apply equiv;intro z;rewrite in_inter_iff;simpl;intuition congruence. Qed.
Lemma reps F R a b c P u v w :
 In a R -> In b R -> In c R -> a<>b -> a<>c -> b<>c -> Regular 4 F ->
 finish F R a P u -> finish F R b P v -> finish F R c P w ->
 (u=v -> v=w -> False) /\ (u=v \/ u=w \/ v=w).
Proof.
 intros I J K N O Q G [_ A] [_ B] [_ C].
 destruct (restore _ _ _ _ C) as (D&E&W&Y).
 assert (T:~In a E) by (rewrite Y;specialize (D a I);tauto).
 assert (U:~In b E) by (rewrite Y;specialize (D b J);tauto).
 assert (V:forall z, ~In z R -> In z E <-> In z (w::P)).
 { intros z Z;rewrite Y;intuition congruence. }
 pose proof (fun core=>collision _ _ _ _ _ _ _ _ core G I J N A B W T U D V) as X.
 split.
 - intros -> ->. apply (X (w::P));apply equiv;intro z;rewrite in_inter_iff;tauto.
 - destruct (Nat.eq_dec u v),(Nat.eq_dec u w),(Nat.eq_dec v w);auto.
   exfalso;apply (X P);apply residual_inter;auto.
Qed.
Lemma forbidden_double F R a b c d P :
 Frame R a b c d ->
 large F R a -> doubled (singletons F R a) P -> doubled (singletons F R b) P ->
 (exists w,finish F R c P w) -> False.
Proof.
 intros H (G&_&I&_) (u&v&U&V&N) (s&t&S&T&M) (w&W).
 destruct (frame_facts _ _ _ _ _ H) as (N1&N2&_&N3&_&_&L).
 pose proof (reps F R a b c P) as A.
 assert (B:In b R) by (apply L;auto).
 assert (C:In c R) by (apply L;auto).
 pose proof (A u s w I B C N1 N2 N3 G U S W) as H1.
 pose proof (A u t w I B C N1 N2 N3 G U T W) as H2.
 pose proof (A v s w I B C N1 N2 N3 G V S W) as H3.
 pose proof (A v t w I B C N1 N2 N3 G V T W) as H4.
 clear - N M H1 H2 H3 H4.
 destruct H1 as [A B],H2 as [C D],H3 as [E G],H4 as [H I].
 destruct B as [B|[B|B]],D as [D|[D|D]],G as [G|[G|G]],I as [I|[I|I]];
 try congruence;first [apply A;congruence|apply C;congruence|apply E;congruence|apply H;congruence].
Qed.

Lemma two_full F R a b c d : Frame R a b c d -> full F R a -> full F R b -> large F R c ->
 tri (supp F R a) (supp F R b) (supp F R c)<=1.
Proof.
 intros H [A E] [B G] C.
 remember (inter (inter (supp F R a) (supp F R b)) (supp F R c)) as P eqn:Q.
 unfold tri;rewrite <-Q.
 assert (N:NoDup P) by (rewrite Q;nd).
 destruct P as [|u [|v T]];[simpl;lia|simpl;lia|exfalso].
 assert (I:incl [u;v] (inter (inter (supp F R a) (supp F R b)) (supp F R c))).
 { rewrite <-Q;intros z Z;simpl in *;tauto. }
 assert (M:NoDup [u;v]).
 { inversion N;subst;constructor;[simpl in *;tauto|]. inversion H3;subst;repeat constructor;simpl in *;tauto. }
 apply (forbidden_double F R a b c d [u;v] H A).
 - apply (proj2 (all_pairs F R a _ A M eq_refl ltac:(intros z Z;apply I in Z;sets_in;tauto))),E.
 - apply (proj2 (all_pairs F R b _ B M eq_refl ltac:(intros z Z;apply I in Z;sets_in;tauto))),G.
 - apply (proj1 (all_pairs F R c _ C M eq_refl ltac:(intros z Z;apply I in Z;sets_in;tauto))).
Qed.
Lemma three_or_more F R a b c d T :
 Frame R a b c d -> full F R a -> large F R b -> large F R c ->
 NoDup T -> 3<=length T -> incl T (supp F R a) -> incl T (supp F R b) ->
 incl T (supp F R c) ->
 length T=3 /\ (incl (inter (supp F R b) (supp F R c)) T ->
 incl (supp F R b) (supp F R a)).
Proof.
 intros H [A E] B C N L X Y Z.
 assert (V:forall t, In t (supp F R b) -> length T=3 /\
   (incl (inter (supp F R b) (supp F R c)) T -> In t (supp F R a))).
 { intros t J. destruct (spread_three _ _ _ _ _ B N L Y J) as (P&M&D&I&Q).
   pose proof (proj2 (all_pairs _ _ _ _ A M D (incl_tran I X)) E) as G.
   pose proof (proj1 (all_pairs _ _ _ _ C M D (incl_tran I Z))) as W.
   destruct Q as [Q|[Q K]].
   - exfalso;exact (forbidden_double _ _ _ _ _ _ _ H A G Q W).
   - split;auto. intro U;destruct K as [K|K];[apply X,K|].
     destruct G as (u&v&F1&F2&NE), W as (w&R1).
     destruct (frame_facts _ _ _ _ _ H) as (N1&N2&_&N3&_&_&_).
     destruct A as (Reg&_&Ia&_);destruct B as (_&_&Ib&_);destruct C as (_&_&Ic&_).
     destruct (Nat.eq_dec t w) as [->|NW].
     + apply X,U,in_inter_iff;split;auto. apply (support_in _ _ _ _ (proj2 R1)),in_eq.
     + pose proof (proj2 (reps _ _ _ _ _ _ _ _ _ Ia Ib Ic N1 N2 N3 Reg F1 K R1)) as H1.
       pose proof (proj2 (reps _ _ _ _ _ _ _ _ _ Ia Ib Ic N1 N2 N3 Reg F2 K R1)) as H2.
       assert (u=t \/ v=t) by (clear - NE NW H1 H2;intuition congruence).
       destruct H0 as [<-|<-];[apply (support_in _ _ _ _ (proj2 F1)),in_eq|
        apply (support_in _ _ _ _ (proj2 F2)),in_eq]. }
 split.
 - destruct T;[simpl in L;lia|]. apply (proj1 (V n (Y _ (in_eq _ _)))).
 - intros W t J;apply (proj2 (V t J)),W.
Qed.
Lemma one_full F R a b c d : Frame R a b c d -> full F R a -> large F R b -> large F R c ->
 let X:=supp F R a in let Y:=supp F R b in let Z:=supp F R c in
 tri X Y Z<=3 /\ (tri X Y Z=3 -> 3<ov Y Z).
Proof.
 intros H A B C X Y Z. set (T:=inter (inter X Y) Z).
 change (length T<=3 /\ (length T=3 -> 3<ov Y Z)).
 destruct (le_dec 3 (length T)) as [L|L];[|lia].
 assert (N:NoDup T) by (unfold T;nd).
 assert (I:incl T X) by (intros u J;unfold T in J;sets_in;tauto).
 assert (J:incl T Y) by (intros u K;unfold T in K;sets_in;tauto).
 assert (K:incl T Z) by (intros u W;unfold T in W;sets_in;tauto).
 destruct (three_or_more _ _ _ _ _ _ _ H A B C N L I J K) as [Q D].
 split;[lia|]. intro M. destruct (le_dec (ov Y Z) 3) as [O|O];[|lia].
 assert (G:incl (inter Y Z) T) by (apply NoDup_length_incl;[auto|unfold ov in O;lia|intros u W;apply in_inter_iff;auto]).
 specialize (D G).
 assert (D':incl Z X).
 { apply (proj2 (three_or_more _ _ _ _ _ _ _ (frame_acbd _ _ _ _ _ H) A C B N L I K J)).
   intros u W;apply G;sets_in;tauto. }
 assert (P:incl X Y) by (apply NoDup_length_incl;[nd|unfold X,Y;rewrite (six_points _ _ _ B),(six_points _ _ _ (proj1 A));lia|auto]).
 assert (incl Z T) by (intros u W;apply G,in_inter_iff;auto).
 pose proof (NoDup_incl_length (points_NoDup _) H0);change (length (supp F R c)<=length T) in H1;rewrite (six_points _ _ _ C) in H1;lia.
Qed.
