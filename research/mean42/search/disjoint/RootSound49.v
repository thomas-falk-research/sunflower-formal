(** Soundness of the local checks on a normalized root. *)
Require Export RootSearch49.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition wide_row49 b := exists i j, i<4 /\ j<4 /\ i<>j /\ In i b /\ In j b.
Definition based49 F n B :=
 forall b,In b B -> present F b /\ wide_row49 b /\ (forall t,In t b -> t<n).
Definition marked49 F R S :=
 Regular 4 F /\ In R F /\ SetEq R root4 /\ (forall i,i<4 -> nth i S 0=s F R i).

Lemma root_mem49 R i : SetEq R root4 -> (In i R <-> i<4).
Proof. intro H;rewrite (proj1 (equiv _ _) H);unfold root4;cbn [In];lia. Qed.

Lemma proj49 x y z : sun49 x y z=true ->
 forall t, ((In t x /\ In t y) <-> (In t y /\ In t z)) /\
           ((In t x /\ In t z) <-> (In t y /\ In t z)).
Proof.
 unfold sun49;destruct (forallb _ x) eqn:H;try discriminate.
 intro J;rewrite forallb_forall in H,J. intro t.
 assert (G:In t x -> (In t y <-> In t z)).
 { intro X;specialize (H _ X);rewrite Bool.eqb_true_iff in H.
   rewrite <- !memb_true_iff,H;tauto. }
 assert (K:In t y -> In t z -> In t x).
 { intros Y Z;specialize (J _ Y);apply memb_true_iff in Z;rewrite Z in J;apply memb_true_iff,J. }
 tauto.
Qed.

Lemma found49 x B : conflict49 x B=true -> exists y z,In y B /\ In z B /\ sun49 x y z=true.
Proof.
 induction B as [|y B IH];[discriminate|]. cbn [conflict49].
 destruct (existsb _ B) eqn:H.
 - apply existsb_exists in H as (z&I&V). intros _. exists y,z;cbn [In];auto.
 - intro G;destruct (IH G) as (v&w&I&J&K). exists v,w;cbn [In];auto.
Qed.

Lemma safe_add49 F n B X x :
 Regular 4 F -> based49 F n B -> In X F ->
 (forall t,t<n -> (In t x <-> In t X)) ->
 (forall b, In b B -> ~SetEq X b) -> conflict49 x B=false.
Proof.
 intros U P I T J;apply Bool.not_true_iff_false;intro L.
 destruct (found49 _ _ L) as (y&z&Y&Z&W).
 destruct (P y Y) as ((v&V&E)&_&D).
 destruct (P z Z) as ((w&M&G)&_&Q).
 assert (A:~SetEq X v) by (intro K;apply (J _ Y);eapply SetEq_trans;[exact K|apply SetEq_sym,E]).
 assert (C:~SetEq X w) by (intro K;apply (J _ Z);eapply SetEq_trans;[exact K|apply SetEq_sym,G]).
 rewrite equiv in E,G.
 assert (K:forall t, ((In t X /\ In t v) <-> (In t v /\ In t w)) /\
                     ((In t X /\ In t w) <-> (In t v /\ In t w))).
 { intro t;pose proof (proj49 _ _ _ W t). rewrite <-E,<-G.
   destruct (lt_dec t n);[rewrite <-T;tauto|].
   specialize (D t);specialize (Q t);intuition. }
 apply (Link23.three_sunflower _ (proj2 (proj2 U)) X v w (inter v w) I V M A C).
 - intro Same;apply A,SetEq_sym,Subset_eq_length_SetEq.
   + apply (member_size _ _ U _ V).
   + intros t R;specialize (K t);pose proof (proj1 Same t R);tauto.
   + rewrite (proj1 (member_size _ _ U _ I)),(proj1 (member_size _ _ U _ V));lia.
 - apply equiv;intro t;rewrite !in_inter_iff;apply K.
 - apply equiv;intro t;rewrite !in_inter_iff;apply K.
 - apply equiv;tauto.
Qed.

Lemma wide_out49 R b x : SetEq R root4 -> wide_row49 b -> ~SetEq (inter R b) [x].
Proof.
 intros H (i&j&L&M&N&I&J) G.
 pose proof (proj1 G i (proj2 (in_inter_iff _ _ _) (conj (proj2 (root_mem49 _ _ H) L) I))).
 pose proof (proj1 G j (proj2 (in_inter_iff _ _ _) (conj (proj2 (root_mem49 _ _ H) M) J))).
 cbn [In] in *;intuition congruence.
Qed.

Lemma covers_sound49 F R S n B fuel U k :
 marked49 F R S -> based49 F n B ->
 (forall t, In t U -> NoDup t /\ ~In 0 t) ->
 cover49 fuel B U k=true ->
 exists C,cover_cost49 C<k /\ (forall t,In t C -> valid_cover49 F R 0 t) /\
  (forall t,In t U -> exists p,In p C /\ Subset (fst p) (0::t)).
Proof.
 intros M G. revert U k. induction fuel as [|fuel IH];intros [|t U] k H E;
 try (exists [];split;[apply Nat.ltb_lt,E|split;intros x A;contradiction]);[discriminate|].
 cbn [cover49] in E;apply existsb_exists in E as (p&I&P).
 destruct (length p=?2) eqn:L;try discriminate. apply Nat.eqb_eq in L.
 set (bit:=has49 (0::p) B) in *.
 destruct (IH (filter (fun a=>negb (containsb p a)) (t::U)) (k-(if bit then 1 else 2)) ltac:(intros u A;apply filter_In in A;apply H;tauto) P) as (C&W&D&Y).
 exists ((0::p,bit)::C).
 split.
 - unfold cover_cost49 in *;cbn [fold_right snd]. destruct bit;lia.
 - split.
   + intros q [<-|J];[|apply D,J]. destruct (H t (in_eq _ _)) as [N Z].
     unfold valid_cover49;cbn [fst snd]. split.
     * constructor;[intro K;apply Z,(subs_le_Subset _ _ _ I),K|apply (subs_le_elem_NoDup _ _ _ N I)].
     * split;[cbn [length];lia|]. unfold bit,has49;intro K.
       apply existsb_exists in K as (b&V&T). apply containsb_true_iff in T.
       destruct (G _ V) as ((A&X&Q)&O&_).
       exists A;split;auto;split.
       -- intro J;apply cell_in in J as [_ J].
          apply (wide_out49 R b 0 (proj1 (proj2 (proj2 M))) O).
          apply equiv;intro i;rewrite !in_inter_iff,(proj1 (equiv _ _) Q).
          rewrite <- (proj1 (equiv _ _) J),in_inter_iff;tauto.
       -- intros v K1;apply Q,T,K1.
   + intros u X. destruct (containsb (0::p) (0::u)) eqn:E1.
     * exists (0::p,bit);split;[left;auto|apply containsb_true_iff,E1].
     * assert (N:containsb p u=false).
       { destruct (containsb p u) eqn:J;auto. apply containsb_true_iff in J.
         assert (containsb (0::p) (0::u)=true).
         { apply containsb_true_iff;intros z [<-|K];[left|right;apply J];auto. }
         congruence. }
       destruct (Y _ ltac:(apply filter_In;split;[exact X|rewrite N;auto])) as (q&Q&T).
       exists q;split;[right|];auto.
Qed.

Theorem small_stop49 F R S n B : marked49 F R S -> based49 F n B ->
 cover49 4 B (filter (fun t=>negb (conflict49 (0::t) B)) (subs_le 3 (seq 4 (n-4)))) (nth 0 S 0)=true -> False.
Proof.
 intros M G H. pose proof M as (U&I&E&A).
 set (Y:=seq 4 (n-4)).
 set (T:=filter (fun t=>negb (conflict49 (0::t) B)) (subs_le 3 Y)) in *.
 assert (P:forall t,In t T -> NoDup t /\ ~In 0 t).
 { intros t L. apply filter_In in L as [L _]. split.
   - exact (subs_le_elem_NoDup _ _ _ (seq_NoDup _ _) L).
   - intro K. apply (subs_le_Subset _ _ _ L) in K;apply in_seq in K;lia. }
 destruct (covers_sound49 _ _ _ _ _ _ _ _ M G P H) as (C&L&V&W).
 rewrite (A 0 ltac:(lia)) in L. refine (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ L
   (cover_bound49 _ _ _ _ U (proj2 (root_mem49 R 0 E) ltac:(lia)) V _))).
 intros X O. apply cell_in in O as [X1 X2].
 assert (K:forall z,z<4 -> (In z X <-> z=0)).
 { intros z Z. specialize (proj1 (equiv _ _) X2 z) as D;rewrite in_inter_iff, (root_mem49 _ _ E) in D.
   cbn [In] in D;clear - D Z;split;[intro T;destruct (proj1 D (conj Z T));[symmetry;auto|contradiction]|intro T;subst;tauto]. }
 set (t:=filter (fun z=>memb z X) Y).
 assert (J:forall z,In z t <-> 4<=z<n /\ In z X).
 { intro z. unfold t,Y;rewrite filter_In,in_seq,memb_true_iff;clear;intuition lia. }
 assert (D:forall z,z<n -> (In z (0::t)<->In z X)).
 { intros z Z;cbn [In];rewrite J;destruct (lt_dec z 4);[rewrite (K z l)|];(try clear - Z l);(try clear - Z n0);intuition lia. }
 assert (N:NoDup (0::t)).
 { constructor;[rewrite J;intros [[]];lia|apply NoDup_filter,seq_NoDup]. }
 assert (Q:Subset (0::t) X).
 { intros z [<-|Z];[apply K;lia|apply J in Z;tauto]. }
 assert (Y1:length t<=3).
 { pose proof (NoDup_incl_length N Q). rewrite (proj1 (member_size _ _ U _ X1)) in H0.
   cbn [length] in H0;lia. }
 assert (X3:In t T).
 { apply filter_In;split;[apply filter_in_subs_le,Y1|].
   apply negb_true_iff. apply (safe_add49 _ _ _ _ _ U G X1 D).
   intros b Z J1;apply (wide_out49 _ _ 0 E (proj1 (proj2 (G _ Z)))).
   apply equiv;intro z;rewrite <- (proj1 (equiv _ _) X2),!in_inter_iff,
     (proj1 (equiv _ _) J1);tauto. }
 destruct (W t X3) as (p&Z&Q1). exists p;split;auto. intros v S1;apply Q,Q1,S1.
Qed.

Lemma seen_support49 F R S n B i D : marked49 F R S -> based49 F n B ->
 i<4 -> (forall t,In t D -> ~In t R /\ has49 [i;t] B=true) -> seen49 F R i D.
Proof.
 intros (_&_&E&_) G L M t T. destruct (M t T) as [N K].
 unfold has49 in K;apply existsb_exists in K as (b&X&A).
 apply containsb_true_iff in A.
 destruct (G _ X) as ((r&I&J)&(x&y&P&Q&H&W&V)&_).
 split;auto. destruct (Nat.eq_dec x i) as [Z|Z].
 - subst;exists r,y;repeat split;auto.
   + apply J,A;left;auto.
   + apply J,A;right;left;auto.
   + apply (root_mem49 _ _ E);auto.
   + apply J,V.
 - exists r,x;repeat split;auto.
   + apply J,A;left;auto.
   + apply J,A;right;left;auto.
   + apply (root_mem49 _ _ E);auto.
   + apply J,W.
Qed.

Lemma clear_link49 F R S n B i j k :
 marked49 F R S -> based49 F n B -> Frame R i j 0 k ->
 large F R i -> large F R j -> cleared49 B i j k=true ->
 SetEq (supp F R i) (supp F R j).
Proof.
 intros M G H U V L. unfold cleared49 in L;apply existsb_exists in L as (b&X&K).
 apply andb_true_iff in K as [P Q]. apply seteqf_correct in P.
 destruct (G _ X) as ((r&I&J)&_). pose proof M as (_&_&E&_).
 assert (T:edge_tail F R 0 k (setminus r R)).
 { exists r;split;auto;apply cell_in;split;auto.
   eapply SetEq_trans;[|exact P]. apply equiv;intro t;rewrite !in_inter_iff,
     (proj1 (equiv _ _) J),(proj1 (equiv _ _) E);tauto. }
 assert (W:forall t,In t (setminus r R) ->
    ~In t R /\ has49 [i;t] B=true /\ has49 [j;t] B=true).
 { intros t A;apply in_setminus_iff in A as [A D];split;auto. apply andb_true_iff.
   apply (proj1 (forallb_forall _ _) Q);apply in_setminus_iff.
   rewrite (proj1 (equiv _ _) J),<-(proj1 (equiv _ _) E);tauto. }
 apply (large_edge49 _ _ _ _ _ _ _ H U V T).
 - apply (seen_support49 _ _ _ _ _ _ _ M G);[apply (root_mem49 _ _ E),U|intros;specialize (W _ H0);tauto].
 - apply (seen_support49 _ _ _ _ _ _ _ M G);[apply (root_mem49 _ _ E),V|intros;specialize (W _ H0);tauto].
Qed.

Theorem end_sound49 F R S n B : marked49 F R S -> based49 F n B -> end49 S n B=true -> False.
Proof.
 intros M G. unfold end49. destruct (supports49 S B) eqn:H.
 2:{ apply (small_stop49 _ _ _ _ _ M G). }
 intro. pose proof M as (U&I&E&Y). unfold supports49 in H.
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Nat.leb_le,Nat.eqb_eq in H.
 destruct H as (((A&C)&D)&T).
 assert (X:large F R 1) by (unfold large;rewrite <-Y by lia;split;[exact U|];split;[auto|];split;[apply (root_mem49 _ _ E);lia|exact A]).
 assert (Z:large F R 2) by (unfold large;rewrite <-Y by lia;split;[exact U|];split;[auto|];split;[apply (root_mem49 _ _ E);lia|exact C]).
 assert (W:full F R 3) by (unfold full,large;rewrite <-Y by lia;split;[split;[exact U|];split;[auto|];split;[apply (root_mem49 _ _ E)|]|];lia).
 assert (L:Frame R 1 2 0 3 /\ Frame R 1 3 0 2 /\ Frame R 2 3 0 1 /\ Frame R 3 1 2 0).
 { clear - E. split;[|split;[|split]];split;
     [repeat constructor;cbn;intuition congruence|apply equiv;intro t;rewrite (proj1 (equiv _ _) E);cbn [root4 In];tauto
     |repeat constructor;cbn;intuition congruence|apply equiv;intro t;rewrite (proj1 (equiv _ _) E);cbn [root4 In];tauto
     |repeat constructor;cbn;intuition congruence|apply equiv;intro t;rewrite (proj1 (equiv _ _) E);cbn [root4 In];tauto
     |repeat constructor;cbn;intuition congruence|apply equiv;intro t;rewrite (proj1 (equiv _ _) E);cbn [root4 In];tauto]. }
 destruct L as (A1&A2&A3&A4).
 pose proof (clear_link49 _ _ _ _ _ _ _ _ M G A1 X Z) as BC.
 pose proof (clear_link49 _ _ _ _ _ _ _ _ M G A2 X (proj1 W)) as BD.
 pose proof (clear_link49 _ _ _ _ _ _ _ _ M G A3 Z (proj1 W)) as CD.
 apply (same_three49 _ _ _ _ _ _ A4 W X Z);
   destruct T as [[(P&Q)|(P&Q)]|(P&Q)];eauto 5 using SetEq_sym,SetEq_trans.
Qed.
