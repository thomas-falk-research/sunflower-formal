(** A C5 in a pair graph and a link of size 16. This result is
    independent of Eight.v and uses the same sound rooted search. *)
Require Export SplitLinks CycleTest.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.

Lemma sees E A B : incl A E -> incl B E ->
 adjacent (code E A) (code E B)=true <-> disjointb A B=false.
Proof.
 intros I J. unfold adjacent. rewrite negb_true_iff,N.eqb_neq,disjointb_false_iff.
 split.
 - intro H. destruct (disjointb A B) eqn:M;[|apply disjointb_false_iff;auto].
   exfalso. apply H,N.bits_inj_iff. intro i. rewrite N.land_spec,N.bits_0.
   destruct (_ && _)%bool eqn:G;auto. exfalso. unfold code,indices in G.
   rewrite andb_true_iff,!rowmask_bit,!inb_iff,!in_map_iff in G.
   destruct G as [(x&P&X) (y&Q&Y)].
   assert (x=y) by (rewrite <- (nth_index_of x E (I x X)),<-(nth_index_of y E (J y Y)),P,Q;auto).
   subst y. exact (proj1 (disjointb_correct _ _) M _ X Y).
 - intros (x&X&Y) Z.
   apply (f_equal (fun a=>N.testbit a (N.of_nat (index_of x E)))) in Z.
   cbv beta in Z. rewrite N.land_spec,N.bits_0,(proj2 (code_bit E A x I) X),
     (proj2 (code_bit E B x J) Y) in Z;discriminate.
Qed.

Lemma at_end L D : Regular 3 L -> length L=16 ->
 (exists Y B C,In Y L /\ In B (touch Y L) /\ In C (touch Y L) /\ Disjoint B C) ->
 continues L D complete_cycle.
Proof.
 intros G Len (Y&B&C&I&J&M&S) E K H N W. unfold complete_cycle.
 destruct (Nat.leb_spec 16 (length (nodup N.eq_dec K))) as [T|];[|reflexivity].
 set (covered:=fun A=>forallb (fun x=>memb x E) A).
 assert (cov:forall A,covered A=true <-> incl A E).
 { intro A. unfold covered,incl. rewrite forallb_forall. split;intros P x X;apply memb_true_iff,P,X. }
 set (R:=filter covered L).
 assert (U:incl (nodup N.eq_dec K) (map (code E) R)).
 { intros a Z. apply nodup_In in Z. destruct (W _ Z) as (A&A1&A2&->).
   apply in_map,filter_In;split;auto. apply cov;auto. }
 assert (P:length (nodup N.eq_dec K)<=length R).
 { pose proof (NoDup_incl_length (NoDup_nodup N.eq_dec K) U) as P. rewrite map_length in P;auto. }
 assert (V:incl (map (code E) R) (nodup N.eq_dec K)).
 { apply NoDup_length_incl;auto using NoDup_nodup. rewrite map_length. unfold R.
   eapply Nat.le_trans;[exact (filter_length_le covered L)|rewrite Len;exact T]. }
 assert (A:incl L R).
 { apply NoDup_length_incl;[apply SetNoDup_NoDup,(reg_filter _ _ covered G)|rewrite Len;exact (Nat.le_trans _ _ _ T P)|].
   intros x X. apply filter_In in X;tauto. }
 assert (Q:forall a,In a L -> In (code E a) K /\ incl a E).
 { intros a Z. specialize (A a Z). split.
   - apply (proj1 (nodup_In N.eq_dec K _)),V,in_map;auto.
   - apply filter_In in A. apply cov;tauto. }
 apply filter_In in J as [J F]. apply filter_In in M as [M R0].
 destruct (Q Y I) as [Y1 Y2]. destruct (Q B J) as [B1 B2]. destruct (Q C M) as [C1 C2].
 apply negb_true_iff in F,R0. cbn [andb]. apply Bool.not_true_iff_false.
 unfold transitive_bits. rewrite forallb_forall. intro Z.
 assert (pair:forall b c, In b K -> In c K ->
     adjacent b c=Bool.eqb (adjacent 7 b) (adjacent 7 c)).
 { intros b c I1 I2. specialize (Z _ I1). rewrite forallb_forall in Z.
   apply Bool.eqb_true_iff,Z,I2. }
 apply (proj2 (sees _ _ _ Y2 B2)) in F. apply (proj2 (sees _ _ _ Y2 C2)) in R0.
 assert (P1:adjacent (code E B) (code E C)=true).
 { rewrite (pair _ _ Y1 B1) in F. rewrite (pair _ _ Y1 C1) in R0.
   rewrite (pair _ _ B1 C1). rewrite Bool.eqb_true_iff in F,R0.
   apply Bool.eqb_true_iff. congruence. }
 rewrite (sees _ _ _ B2 C2),(proj2 (disjointb_correct _ _) S) in P1;discriminate.
Qed.

Lemma left_nd {A} (P Q:list A) : NoDup (P++Q) -> NoDup P.
Proof. induction P;cbn;intro B;[constructor|inversion B;subst;constructor;auto using in_or_app;intro;apply H1;apply in_or_app;auto]. Qed.
Lemma size_limited L D P S r : Regular 3 L -> NoDup D -> length D=6 ->
 stored L D cycle -> ready L D P S -> limited P r=true -> length S<r.
Proof.
 intros G N H K (X&Y&Z) W. destruct (le_dec r (length S));[|lia]. exfalso.
 assert (R:ready L D P (firstn r S)).
 { assert (J:incl (firstn r S) S).
   { intros A I. rewrite <- (firstn_skipn r S). apply in_or_app;left;auto. }
   split;[|split;first [eapply incl_tran;eassumption|intros A I;apply Z,J,I]].
   rewrite <- (firstn_skipn r S) in X. eapply left_nd;exact X. }
 assert (O:continues L D stop) by (intros E A A1 A2 A3;reflexivity).
 pose proof (run_complete _ _ _ _ r _ G R ltac:(rewrite firstn_length;lia) O
     D _ (more D) N K) as Q.
 rewrite H in Q. unfold limited in W. congruence.
Qed.

Definition choose_side x (b:bool) T :=
 filter (fun A=>if b then memb x A else negb (memb x A)) T.
Definition segment a b c (i j:bool) L :=
 choose_side c j (choose_side b i (choose_side a false L)).
Definition address (i j:bool) :=
 ((3,(if i then [1] else [])++(if j then [2] else [])) : trace_slot).
Lemma seen x b T A : In A (choose_side x b T) <-> In A T /\ (b=true <-> In x A).
Proof.
 unfold choose_side. rewrite filter_In,<-memb_true_iff.
 destruct b,(memb x A);intuition congruence.
Qed.
Lemma segment_ready L a b c d e f i j : Regular 3 L ->
 ready L [a;b;c;d;e;f] (address i j) (segment a b c i j L).
Proof.
 intro G. split.
 - apply SetNoDup_NoDup,(reg_filter _ _ _ (reg_filter _ _ _ (reg_filter _ _ _ G))).
 - split;intros A I;unfold segment in I;rewrite !seen in I;[tauto|].
   unfold Packing.matches,address. split;[cbn;lia|].
   split;[destruct i,j;cbn;repeat constructor;cbn;intuition congruence|].
   split;[destruct i,j;intros h J;cbn in J;intuition lia|].
   intros h B. destruct h as [|[|[|h]]];try lia;destruct i,j;cbn in *;intuition congruence.
Qed.

Lemma seed_eq L a b c d e f : NoDup [a;b;c;d;e;f] -> stored L [a;b;c;d;e;f] cycle ->
 exists Y, In Y L /\ SetEq Y [a;b;c].
Proof.
 set (D:=[a;b;c;d;e;f]). intros N K.
 destruct (K 7%N (in_eq _ _)) as (Y&J&B&H).
 assert (T:incl [a;b;c] D).
 { unfold D. intros x [<-|[<-|[<-|[]]]];cbn;auto. }
 assert (U:code D [a;b;c]=7%N).
 { unfold code,indices. cbn [map].
   pose proof (index_of_nth _ 0 N ltac:(unfold D;cbn;lia)) as A1.
   pose proof (index_of_nth _ 1 N ltac:(unfold D;cbn;lia)) as A2.
   pose proof (index_of_nth _ 2 N ltac:(unfold D;cbn;lia)) as A3.
   change (index_of a D=0) in A1. change (index_of b D=1) in A2.
   change (index_of c D=2) in A3. rewrite A1,A2,A3;reflexivity. }
 exists Y. split;auto. split;intro x;
 rewrite <-(code_bit _ _ x T),<-(code_bit _ _ x B),U,H;auto.
Qed.

Lemma segment_count a b c L :
 length (segment a b c true true L)+length (segment a b c true false L)+
 length (segment a b c false true L)+length (segment a b c false false L)+
 length (filter (memb a) L)=length L.
Proof.
 unfold segment,choose_side. cbv iota.
 replace (fun A : list nat => memb c A) with (memb c) by reflexivity.
 replace (fun A : list nat => memb b A) with (memb b) by reflexivity.
 pose proof (filter_length (memb a) L).
 pose proof (filter_length (memb b) (filter (fun A=>negb (memb a A)) L)).
 pose proof (filter_length (memb c) (filter (memb b) (filter (fun A=>negb (memb a A)) L))).
 pose proof (filter_length (memb c) (filter (fun A=>negb (memb b A))
                 (filter (fun A=>negb (memb a A)) L))).
 lia.
Qed.
Lemma last_segment L Y a b c : SetEq Y [a;b;c] ->
 length (segment a b c false false L)<=num Y L.
Proof.
 intro E. unfold segment,choose_side,num,miss,DisjointFrom.
 induction L as [|A L IH];[reflexivity|]. cbn [filter].
 assert (P:memb a A=false -> memb b A=false -> memb c A=false -> disjointb Y A=true).
 { intros A1 B1 C1. apply disjointb_correct. intros x V W. apply memb_true_iff in W.
   destruct (proj1 E x V) as [<-|[<-|[<-|[]]]];congruence. }
 destruct (memb a A) eqn:U,(memb b A) eqn:V,(memb c A) eqn:W,(disjointb Y A) eqn:X;
   cbn [negb filter length];try rewrite V;cbn [negb filter length];try rewrite W;
   cbn [negb filter length];try lia;congruence.
Qed.

Lemma pick_cycle (f:nat->nat->nat->bool) r i j :
 survey f=true ->
 r<2 -> i<4 -> j<4 -> 3<=r+i+j -> f r i j=true.
Proof.
 intros P A B C D. unfold survey in P.
 rewrite forallb_forall in P. specialize (P r ltac:(apply in_seq;lia)).
 rewrite forallb_forall in P. specialize (P i ltac:(apply in_seq;lia)).
 rewrite forallb_forall in P. specialize (P j ltac:(apply in_seq;lia)).
 rewrite (proj2 (Nat.leb_le _ _) D) in P. auto.
Qed.

Theorem cycle_split F x a b c d e f : Regular 4 F -> length (Lx x F)=16 ->
 NoDup [a;b;c;d;e;f] -> length (filter (memb a) (Lx x F))=5 ->
 stored (Lx x F) [a;b;c;d;e;f] cycle -> splitb F x=true.
Proof.
 intros G Len N Count K. destruct (splitb F x) eqn:E;[reflexivity|]. exfalso.
 pose proof (Lx_reg x _ G) as U. pose proof (split_peak _ _ G E) as Peak.
 unfold mx in Peak. apply obstruction in E.
 set (L:=Lx x F) in *. set (D:=[a;b;c;d;e;f]) in *.
 destruct (seed_eq _ _ _ _ _ _ _ N K) as (Y&Y1&Y2).
 destruct (choose_win L ltac:(intro H;rewrite H in Len;discriminate)) as (Z&M).
 rewrite (peak_eq _ _ M) in Peak.
 pose proof (last_segment L _ _ _ _ Y2) as T. pose proof (proj2 M _ Y1) as V.
 pose proof (segment_count a b c L) as S.
 pose proof (segment_ready _ a b c d e f true true U) as R.
 pose proof (segment_ready _ a b c d e f true false U) as I.
 pose proof (segment_ready _ a b c d e f false true U) as J.
 pose proof (segment_ready _ a b c d e f false false U) as O.
 assert (H:length D=6) by reflexivity.
 destruct (proj1 (andb_true_iff _ _) cycle_limits) as [CL CL3].
 destruct (proj1 (andb_true_iff _ _) CL) as [CL1 CL2].
 pose proof (size_limited _ _ _ _ _ U N H K R CL1) as A.
 pose proof (size_limited _ _ _ _ _ U N H K I CL2) as B.
 pose proof (size_limited _ _ _ _ _ U N H K J CL3) as C.
 pose proof cycles_closed as TT.
 pose proof (pick_cycle cycle_test _ _ _ TT A B C ltac:(clear - T V Peak S Count Len;lia)) as P.
 set (r:=length (segment a b c true true L)) in *.
 set (i:=length (segment a b c true false L)) in *.
 set (j:=length (segment a b c false true L)) in *.
 pose proof (at_end L D U Len E) as Q.
 pose proof (run_complete _ _ _ _ r _ U R eq_refl
   (run_complete _ _ _ _ i _ U I eq_refl
   (run_complete _ _ _ _ j _ U J eq_refl
   (run_complete _ _ _ _ (11-(r+i+j)) _ U O ltac:(clear - S Count Len;lia) Q)))) as Check.
 specialize (Check D _ (more D) N K). rewrite H in Check.
 unfold cycle_test in P. exact (Bool.diff_true_false (eq_trans (eq_sym P) Check)).
Qed.
Print Assumptions cycle_split.

Corollary five_cycle F x a b c d e f :
 Regular 4 F -> length (Lx x F)=16 -> NoDup [a;b;c;d;e;f] ->
 length (filter (memb a) (Lx x F))=5 ->
 (forall T, In T [[a;b;c];[a;c;e];[a;b;f];[a;d;e];[a;d;f]] ->
    exists Y,In Y (Lx x F) /\ SetEq Y T) ->
 splitb F x=true.
Proof.
 intros G Len N H Q. eapply cycle_split;[exact G|exact Len|exact N|exact H|].
 set (D:=[a;b;c;d;e;f]) in *.
 assert (A: index_of a D=0) by (apply (index_of_nth D 0 N);unfold D;cbn;lia).
 assert (B: index_of b D=1) by (apply (index_of_nth D 1 N);unfold D;cbn;lia).
 assert (C: index_of c D=2) by (apply (index_of_nth D 2 N);unfold D;cbn;lia).
 assert (M: index_of d D=3) by (apply (index_of_nth D 3 N);unfold D;cbn;lia).
 assert (O: index_of e D=4) by (apply (index_of_nth D 4 N);unfold D;cbn;lia).
 assert (P: index_of f D=5) by (apply (index_of_nth D 5 N);unfold D;cbn;lia).
 intros w [<-|[<-|[<-|[<-|[<-|[]]]]]];
   [specialize (Q [a;b;c])|specialize (Q [a;c;e])|specialize (Q [a;b;f])|
    specialize (Q [a;d;e])|specialize (Q [a;d;f])].
 all: destruct (Q ltac:(cbn;auto 7)) as (Y&I&J);
   exists Y;split;[exact I|];split;
   [intros z X;apply (proj1 J) in X;clear - X;unfold D;cbn in X |- *;tauto|
    rewrite (code_same D _ _ J);unfold code,indices;cbn [map];
    rewrite ?A,?B,?C,?M,?O,?P;reflexivity].
Qed.
Print Assumptions five_cycle.
