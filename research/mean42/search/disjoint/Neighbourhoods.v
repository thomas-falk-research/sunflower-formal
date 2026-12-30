(** Disjointness on actual rows, with no bound on labels. *)
Require Export Energy.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition loop5 F := exists a b c d e,
 incl [a;b;c;d;e] F /\ Disjoint a b /\ Disjoint b c /\ Disjoint c d /\
 Disjoint d e /\ Disjoint e a.
Definition stable_cap (F:Family) n :=
 forall L, incl L F -> NoDup L -> Intersecting L -> length L <= n.
Definition large_stable (F:Family) n :=
 exists L, incl L F /\ NoDup L /\ Intersecting L /\ length L = n.
Definition bipartite (F:Family) :=
 exists X Y, Permutation F (X++Y) /\ Intersecting X /\ Intersecting Y.

Lemma simple F : Regular 4 F -> NoDup F.
Proof. intros H;apply SetNoDup_NoDup,H. Qed.
Lemma nonloop F : Regular 4 F -> forall a, In a F -> ~ Disjoint a a.
Proof. intros H a A D. destruct (positive_row _ _ _ H A) as (x&I). exact (D _ I I). Qed.
Lemma triangle F : Regular 4 F -> forall a b c, In a F -> In b F -> In c F ->
 Disjoint a b -> Disjoint b c -> ~ Disjoint c a.
Proof.
 intros H a b c A B C I J K. apply (apart_inter 3 F a H A b c);try apply in_DisjointFrom;auto using Disjoint_sym.
Qed.
Lemma split_list {T} (L:list T) (p:T->Prop) :
 (forall a,In a L -> p a \/ ~p a) ->
 (exists a,In a L /\ p a) \/ (forall a,In a L -> ~p a).
Proof.
 induction L as [|a L IH];intro D;[right;intros x []|].
 destruct (D a (in_eq _ _)) as [J|J];[left;exists a;auto using in_eq|].
 destruct (IH (fun x H=>D x (or_intror H))) as [(x&I&H)|Q].
 - left;exists x;auto using in_cons.
 - right;intros x [<-|K];auto.
Qed.
Lemma loop_dec F : loop5 F \/ ~loop5 F.
Proof.
 assert (D:forall a b,Disjoint a b \/ ~Disjoint a b).
 { intros a b;rewrite <-disjointb_correct;destruct (disjointb a b);intuition discriminate. }
 assert (L:loop5 F <->
   exists a,In a F /\ exists b,In b F /\ exists c,In c F /\ exists d,In d F /\ exists e,In e F /\
    Disjoint a b /\ Disjoint b c /\ Disjoint c d /\ Disjoint d e /\ Disjoint e a).
 { unfold loop5. split.
   - intros (a&b&c&d&e&I&P);exists a;split;[apply I;simpl;tauto|].
     exists b;split;[apply I;simpl;tauto|]. exists c;split;[apply I;simpl;tauto|].
     exists d;split;[apply I;simpl;tauto|]. exists e;split;[apply I;simpl;tauto|auto].
   - intros (a&A&b&B&c&C&d&D'&e&E&P);exists a,b,c,d,e;split;auto.
     intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];auto. }
 assert (E:forall p:row->Prop, (forall a,In a F -> p a \/ ~p a) ->
    (exists a,In a F /\ p a) \/ ~(exists a,In a F /\ p a)).
 { intros p J;destruct (split_list F p J) as [X|X];[auto|right;intros (a&H&G);auto using (X a H)]. }
 rewrite L. apply E;intros a A. apply E;intros b B. apply E;intros c C. apply E;intros d J. apply E;intros e K.
 specialize (D a b) as H. repeat rewrite <- disjointb_correct.
 destruct (disjointb a b),(disjointb b c),(disjointb c d),(disjointb d e),(disjointb e a);intuition discriminate.
Qed.

Definition reaches (X:Family) a := existsb (fun b=>disjointb b a) X.
Lemma reaches_spec X a : reaches X a=true <-> exists b, In b X /\ Disjoint b a.
Proof. unfold reaches. rewrite existsb_exists. setoid_rewrite disjointb_correct. tauto. Qed.
Definition sealed X Z := forall a b, In a X -> In b Z -> ~Disjoint a b.
Lemma layers F v : Regular 4 F -> ~loop5 F -> In v F ->
 exists X Y Z, Permutation F (X++Y++Z) /\ length X=num v F /\
   Intersecting X /\ Intersecting Y /\ sealed X Z /\
   (forall y, In y Y -> exists x, In x X /\ Disjoint x y) /\ X=miss v F.
Proof.
 intros U N I. set (X:=miss v F). set (L:=touch v F).
 exists X,(filter (reaches X) L),(filter (fun a=> negb (reaches X a)) L).
 split;[eapply Permutation_trans;[apply (part_perm (disjointb v))|apply Permutation_app_head,part_perm]|].
 split;[reflexivity|]. split;[exact (apart_inter 3 _ _ U I)|].
 split.
 - intros a b A B K. apply filter_In in A as [A P]. apply filter_In in B as [B Q].
   apply reaches_spec in P as (c&C&H). apply reaches_spec in Q as (d&D&T).
   apply in_DisjointFrom in C as [C V]. apply in_DisjointFrom in D as [D W].
   apply in_Meeting in A. apply in_Meeting in B.
   apply N. exists v,c,a,b,d. split;[intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];tauto|repeat split;auto using Disjoint_sym].
 - split.
   + intros a b A B K. apply filter_In in B as [_ B]. rewrite negb_true_iff in B.
     apply Bool.not_true_iff_false in B. apply B,reaches_spec. exists a;auto.
   + split;[|reflexivity]. intros y J;apply filter_In in J as [_ J];apply reaches_spec,J.
Qed.

From Coq Require Import ListDec.
Fixpoint tuples (F:Family) (k:nat) : list Family :=
 match k with 0=>[[]] | S n=> flat_map (fun a=>map (cons a) (tuples F n)) F end.
Lemma incl_nil {T} (L:list T): incl [] L. Proof. intros x []. Qed.
Lemma tuple_spec F n L : In L (tuples F n) <-> incl L F /\ length L=n.
Proof.
 revert L;induction n as [|n IH];intro L.
 - destruct L;simpl;intuition try discriminate;apply incl_nil.
 - cbn [tuples];rewrite in_flat_map. split.
   + intros (a&I&H);apply in_map_iff in H as (Q&<-&K);apply IH in K as [P R].
     simpl;auto using incl_cons.
   + destruct L as [|a L];[simpl;intuition discriminate|]. intros [I E].
     exists a;split;[apply I;left;auto|]. apply in_map,IH. simpl in E. split;[intros b B;apply I;right;auto|lia].
Qed.
Lemma stable_choice F k : large_stable F (S k) \/ stable_cap F k.
Proof.
 destruct (split_list (tuples F (S k)) (fun L=>NoDup L /\ Intersecting L)) as [D|D].
 - intros L _. rewrite <-intersectingb_correct.
   destruct (NoDup_dec (list_eq_dec Nat.eq_dec) L),(intersectingb L);intuition discriminate.
 - left;destruct D as (L&E&H);apply tuple_spec in E. exists L;tauto.
 - right;intros L P N J. destruct (le_lt_dec (length L) k);auto. exfalso.
   assert (A:incl (firstn (S k) L) L) by (intros b B;rewrite <- (firstn_skipn (S k) L);apply in_or_app;auto).
   apply (D (firstn (S k) L)).
   + apply tuple_spec;split;[eapply incl_tran;eauto|rewrite firstn_length;lia].
   + split;[eapply NoDup_app_remove_r;rewrite firstn_skipn;auto|]. intros x y X Y. apply J;auto.
Qed.

Lemma subperm {T} (L A B:list T) : Permutation L (A++B) ->
 incl A L /\ incl B L /\ (NoDup L -> NoDup A /\ NoDup B).
Proof.
 intro P;split;[intros x X;eapply Permutation_in;[apply Permutation_sym,P|apply in_or_app;auto]|].
 split;[intros x X;eapply Permutation_in;[apply Permutation_sym,P|apply in_or_app;auto]|].
 intro N;apply (Permutation_NoDup P) in N. split;eauto using NoDup_app_remove_l, NoDup_app_remove_r.
Qed.
Lemma graft {T} (X Y Z L:list T) : NoDup (X++Y++Z) -> NoDup L -> incl L Z -> NoDup (X++L).
Proof.
 induction X as [|x X IH];simpl;auto. rewrite !NoDup_cons_iff. intros [D N] R I;split;auto.
 rewrite !in_app_iff in *. intros [J|J];apply D;auto.
Qed.
Lemma join_stable X L : Intersecting X -> Intersecting L -> sealed X L -> Intersecting (X++L).
Proof.
 intros I J K a b. rewrite !in_app_iff. unfold sealed in K;unfold Intersecting in I,J;intros [A|A] [B|B] D;[apply (I a b A B D)|apply (K _ _ A B D)|apply (K _ _ B A),Disjoint_sym,D|apply (J a b A B D)].
Qed.
Lemma pieces F X Y Z k : Regular 4 F -> stable_cap F k -> Permutation F (X++Y++Z) ->
 Intersecting X -> Intersecting Y -> sealed X Z ->
 length F=length X+length Y+length Z /\ length X<=k /\ length Y<=k /\
 incl Y F /\ incl Z F /\ Regular 4 Z /\ stable_cap Z (k-length X).
Proof.
 intros U C P I J K. pose proof (simple _ U) as N.
 destruct (subperm _ _ _ P) as (A&B&H);destruct (H N) as [NX NYZ].
 destruct (subperm _ _ _ (Permutation_refl (Y++Z))) as (B1&B2&D);destruct (D NYZ) as [NY NZ].
 assert (YI:incl Y F) by (eapply incl_tran;eauto). assert (ZI:incl Z F) by (eapply incl_tran;eauto).
 pose proof (Permutation_length P);rewrite !app_length in H0.
 split;[lia|]. split;[auto|]. split;[auto|]. split;auto. split;auto. split;[eapply reg_sub;eauto|].
 intros L E T M. assert (V:length (X++L)<=k).
 { apply C;[apply incl_app;eauto using incl_tran|eapply graft;[eapply Permutation_NoDup;eauto|auto|exact E]|].
   apply join_stable;auto. intros a b a' b';apply K;auto. }
 rewrite app_length in V. lia.
Qed.
Lemma num_cap F a k : Regular 4 F -> stable_cap F k -> In a F -> num a F<=k.
Proof.
 intros U K I;apply K;[intros b B;apply in_DisjointFrom in B;tauto|apply NoDup_filter,simple,U|exact (apart_inter 3 _ _ U I)].
Qed.
Fixpoint bound (k b:nat) := match k with 0=>0 | S m=> S (Nat.min b k + bound m b) end.
Lemma small_order k b F : Regular 4 F -> stable_cap F k ->
 (forall a, In a F -> num a F<=b) -> length F<=bound k b.
Proof.
 revert F;induction k as [|k IH];intros [|a F] U C D;try (simpl;lia).
 - exfalso. specialize (C [a] (incl_cons (in_eq _ _) (incl_nil _))
       (ltac:(constructor;[simpl;tauto|constructor]))).
   assert (J:Intersecting [a]) by (intros x y [<-|[]] [<-|[]];apply (nonloop _ U);left;auto).
   specialize (C J);simpl in C;lia.
 - pose proof (simple _ U) as N. apply NoDup_cons_iff in N as [A N].
   set (L:=touch a F). assert (I:incl L F) by (intros x X;apply in_Meeting in X;tauto).
   assert (R:Regular 4 L) by (eapply reg_sub;[exact U|apply NoDup_filter;auto|apply incl_tl;auto]).
   assert (K:stable_cap L k).
   { intros Q E T J. specialize (C (a::Q)).
     assert (V:incl Q F) by (eapply incl_tran;eauto).
     assert (H:Intersecting (a::Q)).
     { intros x y [<-|X] [<-|Y];[apply (nonloop _ U);left;auto| | |apply J;auto].
       - apply E in Y;apply in_Meeting in Y;tauto.
       - apply E in X;apply in_Meeting in X as [_ X]. intro B;auto using Disjoint_sym. }
     assert (O:length (a::Q)<=S k) by (apply C;[intros x [<-|X];simpl;auto|constructor;auto|auto]).
     simpl in O;lia. }
   assert (W:forall x G, NoDup G -> incl G (a::F) -> num x G <= num x (a::F)).
   { intros x G T E. apply NoDup_incl_length;[apply NoDup_filter;auto|].
     intros y B;apply in_DisjointFrom in B;apply in_DisjointFrom;intuition. }
   assert (T:length L<=bound k b).
   { apply IH;auto. intros x X;eapply Nat.le_trans;[apply W;[apply simple,R|apply incl_tl,I]|apply D;right;auto]. }
   pose proof (W a F N (incl_tl _ (incl_refl _))).
   pose proof (D a (in_eq _ _)). pose proof (num_cap _ _ _ U C (in_eq _ _)).
   pose proof (meeting_disjoint_partition a F). unfold L,touch,num,miss in *. cbn [bound length];lia.
Qed.

Lemma shrink F L : incl L F -> ~loop5 F -> ~loop5 L.
Proof. intros I N (a&b&c&d&e&P&K);apply N;exists a,b,c,d,e;split;[eapply incl_tran;eauto|auto]. Qed.
Lemma residual F k : Regular 4 F -> ~loop5 F -> stable_cap F k -> k<=5 -> length F<11+k.
Proof.
 intros U N C K. destruct (le_lt_dec (length F) 5);[lia|].
 destruct (choose_win F ltac:(intro E;subst;simpl in *;lia)) as (v&V&D).
 destruct (le_lt_dec (num v F) 2).
 - pose proof (small_order k 2 F U C (ltac:(intros a A;specialize (D a A);lia))).
   do 6 (destruct k;[cbn [bound Nat.min] in *;lia|]);lia.
 - destruct (layers _ _ U N V) as (X&Y&Z&P&E&I&J&H&_).
   destruct (pieces _ _ _ _ _ U C P I J H) as (L&A&B&_&_&R&S).
   assert (Q:stable_cap Z 2) by (intros G G1 G2 G3;specialize (S _ G1 G2 G3);lia).
   pose proof (small_order 2 2 Z R Q (fun x=>num_cap Z x 2 R Q)).
   cbn [bound Nat.min] in *;lia.
Qed.

Local Open Scope Z_scope.
Definition flow A B := tally (fun a=>mass (miss a B)) A.
Lemma reverse_flow A B : flow A B=flow B A.
Proof.
 unfold flow. induction B as [|b B IH].
 - induction A as [|a A IH];[reflexivity|cbn [tally];rewrite IH;reflexivity].
 - rewrite add_column,IH. cbn [tally]. ring.
Qed.
Lemma flow_split X Y Z L : Permutation L (X++Y++Z) ->
 forall G, flow L G=flow X G+flow Y G+flow Z G.
Proof. intros P G. unfold flow. rewrite (tsum_perm _ _ _ P),!tsum_app. ring. Qed.
Lemma flow_zero A B : sealed A B -> flow A B=0.
Proof.
 induction A as [|a A IH];intros S;[reflexivity|].
 assert (E:miss a B=[]).
 { destruct (miss a B) as [|b L] eqn:E;auto.
   assert (H:In b (miss a B)) by (rewrite E;left;auto).
   apply in_DisjointFrom in H as [H D]. exfalso;apply (S a b (in_eq _ _) H D). }
 unfold flow in *. cbn [tally]. rewrite E,IH;[reflexivity|intros x y X;apply S;right;auto].
Qed.
Lemma cut_bound F X Y Z : Permutation F (X++Y++Z) -> Intersecting X -> Intersecting Y -> sealed X Z ->
 ordered F=2*flow Y F+flow Z Z.
Proof.
 intros P I J K. change (flow F F=2*flow Y F+flow Z Z).
 rewrite (flow_split _ _ _ _ P), (reverse_flow X F),(reverse_flow Z F),(reverse_flow Y F).
 rewrite !(flow_split _ _ _ _ P), (reverse_flow Z X),(reverse_flow Y X),(reverse_flow Z Y).
 rewrite (flow_zero X X I),(flow_zero Y Y J),(flow_zero X Z K). ring.
Qed.
Theorem edges69 F : Regular 4 F -> length F=69%nat -> 1450<=ordered F.
Proof.
 intros U L. destruct (twice F U) as (p&E).
 pose proof (partition_sum F F) as P. destruct U as (U&D&N).
 pose proof (average48 _ U D N) as A. unfold ordered,mass in *. rewrite L in A,P. lia.
Qed.
Local Open Scope nat_scope.
Theorem graph69 F : Regular 4 F -> length F=69 -> large_stable F 30 \/ loop5 F.
Proof.
 intros U L. destruct (loop_dec F) as [N|N];auto.
 destruct (stable_choice F 29) as [C|C];[auto|]. exfalso.
 destruct (choose_win F ltac:(intro E;rewrite E in L;discriminate)) as (v&W).
 destruct (layers _ _ U N (proj1 W)) as (X&Y&Z&P&E&I&J&H&_).
 destruct (pieces _ _ _ _ _ U C P I J H) as (Len&A&B&YI&ZI&R&S).
 destruct (le_lt_dec 24 (length X)).
 - pose proof (residual _ _ R (shrink _ _ ZI N) S ltac:(lia));lia.
 - pose proof (edges69 F U L) as D.
   pose proof (charge_ceiling F F v W (incl_refl _)) as D1.
   pose proof (charge_ceiling F Y v W YI) as D2.
   assert (D3:(flow Z Z<=mass Z*Z.of_nat (29-length X))%Z).
   { apply sum_below;intros z T. apply Nat2Z.inj_le,num_cap;auto. }
   pose proof (cut_bound _ _ _ _ P I J H). unfold ordered,flow,num,mass in *.
   assert (length X=22 \/ length X=23) by lia. destruct H1;rewrite <-E in * || idtac;nia.
Qed.
