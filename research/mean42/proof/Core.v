From Coq Require Export List Arith Lia Bool Permutation.
From Sunflower Require Export Sets Sunflower Spread F23 Intersecting DirectSum Stability4 LinkCombine LinkLP Link23 CensusGen CensusSearch LinkCeiling.
Require Export TripleCensus.
Export ListNotations.
Open Scope nat_scope.
Definition row := list nat.
Definition Regular n F := Uniform n F /\ Distinct F /\ ~ ContainsKSunflower 3 F.
Definition miss := DisjointFrom.
Definition touch := Meeting.
Definition num Y L := length (miss Y L).
Definition win F Y := In Y F /\ forall A, In A F -> num A F <= num Y F.
Lemma choose_win F : F <> [] -> exists Y, win F Y.
Proof. apply exists_max_link. Qed.
Lemma reg_sub n F L : Regular n F -> NoDup L -> incl L F -> Regular n L.
Proof.
 intros [U [D H]] N I. split.
 - unfold Uniform in *. rewrite Forall_forall in *. auto.
 - split; [exact (@SetNoDup_incl L F D N I)|].
   intro E. apply H. eapply ContainsKSunflower_SubFamilySetEq;[exact E|].
   apply SubFamilySetEq_incl,I.
Qed.
Lemma reg_filter n F p : Regular n F -> Regular n (filter p F).
Proof.
 intro H. eapply reg_sub;[exact H|apply NoDup_filter,SetNoDup_NoDup,H|intros x A;apply filter_In in A;tauto].
Qed.
Lemma member_size n L : Regular n L -> forall A, In A L -> length A=n /\ NoDup A.
Proof. intros [U _]. unfold Uniform in U. rewrite Forall_forall in U. exact U. Qed.
Lemma positive_row n L A : Regular (S n) L -> In A L -> exists z, In z A.
Proof.
 intros U I. destruct (member_size _ _ U A I) as [H _].
 destruct A; [discriminate|eauto using in_eq].
Qed.
Lemma apart_inter n L Y : Regular (S n) L -> In Y L -> Intersecting (miss Y L).
Proof.
 intros H I A B J K E. apply in_DisjointFrom in J as [J A1].
 apply in_DisjointFrom in K as [K B1]. apply (proj2 (proj2 H)).
 exact (Stability4.three_disjoint_sunflower L A B Y J K I
   (positive_row _ _ _ H J) (positive_row _ _ _ H K) E
   (@Disjoint_sym _ _ A1) (@Disjoint_sym _ _ B1)).
Qed.
Lemma apart_PB n L Y : Regular (S n) L -> In Y L -> PB (S n) (miss Y L).
Proof.
 intros H I. assert (T:Regular (S n) (miss Y L)) by (apply reg_filter,H).
 destruct T as (U&D&N); split;[assumption|split;[assumption|split;[eapply apart_inter;eauto|assumption]]].
Qed.
Lemma reg_link n F T : Regular n F -> NoDup T -> Regular (n-length T) (link T F).
Proof.
 intros [U [D H]] N. split.
 - exact (@link_uniform n T F U N).
 - split; [exact (@link_distinct T F D)|intros K;apply H;exact (@link_sunflower_lift T F 3 K)].
Qed.
Lemma flip_dis A B : Disjoint A B <-> Disjoint B A.
Proof. split;apply Disjoint_sym. Qed.
Lemma rel_dis g h (I:forall x:nat, h (g x)=x) A B :
 Disjoint (rmap g A) (rmap g B) <-> Disjoint A B.
Proof.
 split.
 - intros E x H K. apply (E (g x));apply in_map;assumption.
 - intros E x H K. apply in_rmap_iff in H as (a&Ha&->).
   apply in_rmap_iff in K as (b&Hb&E1). apply (relabel_inj g h I) in E1;subst. eapply E;eauto.
Qed.
Lemma eq_dis A A' B B' : SetEq A A' -> SetEq B B' ->
 (Disjoint A B <-> Disjoint A' B').
Proof. intros [X Y] [U V]. unfold Disjoint, Subset in *. firstorder. Qed.
Lemma rel_parts g h (I:forall x:nat,h (g x)=x) Y L :
 miss (rmap g Y) (rmapF g L)=rmapF g (miss Y L) /\
 touch (rmap g Y) (rmapF g L)=rmapF g (touch Y L).
Proof.
 induction L as [|A L [I1 I2]]; [split;reflexivity|].
 assert (D:disjointb (rmap g Y) (rmap g A)=disjointb Y A).
 { apply eq_true_iff_eq. rewrite !disjointb_correct. exact (rel_dis g h I Y A). }
 unfold miss,DisjointFrom,touch,Meeting,rmapF in *. simpl. rewrite D,I1,I2.
 destruct (disjointb Y A);split;reflexivity.
Qed.
Lemma rel_num g h (I:forall x:nat,h (g x)=x) Y L :
 num (rmap g Y) (rmapF g L)=num Y L.
Proof. unfold num. rewrite (proj1 (rel_parts g h I Y L)),rmapF_length. reflexivity. Qed.
Lemma rel_win g h (I:forall x:nat,h (g x)=x) Y L :
 win L Y -> win (rmapF g L) (rmap g Y).
Proof.
 intros [I1 I2]. split;[apply in_map;exact I1|].
 intros X J. apply in_map_iff in J as (A&<-&K).
 rewrite !(rel_num g h I);auto.
Qed.
Lemma inverse_cover H D g h (I:forall x:nat,h (g x)=x) (J:forall x,g (h x)=x) :
 SubFamilySetEq D (rmapF g H) -> SubFamilySetEq (rmapF g H) D ->
 SubFamilySetEq (rmapF h D) H /\ SubFamilySetEq H (rmapF h D).
Proof.
 intros C E. split.
 - intros X K. apply in_map_iff in K as (A&<-&L).
   destruct (C _ L) as (Z&U&W). apply in_map_iff in U as (B&<-&U).
   exists B. split;auto. pose proof (SetEq_map h _ _ W) as V.
   rewrite (rmap_left_inverse g h I) in V. exact V.
 - intros A K. destruct (E (rmap g A) (in_map _ _ _ K)) as (B&U&W).
   exists (rmap h B). split;[apply in_map,U|].
   pose proof (SetEq_map h _ _ W) as V. rewrite (rmap_left_inverse g h I) in V. exact V.
Qed.
Lemma rep_miss L Y : Regular 3 L -> In Y L ->
 exists K g h, (forall x:nat,h (g x)=x) /\ (forall x,g (h x)=x) /\
 In K catalogue /\ length K=num Y L /\
 SubFamilySetEq (miss (rmap h Y) (rmapF h L)) (fam K) /\
 SubFamilySetEq (fam K) (miss (rmap h Y) (rmapF h L)).
Proof.
 intros U H. destruct (census_complete _ (apart_PB 2 L Y U H)) as
 (K&C&(g&h&I&J&A&B)&W).
 exists K,g,h. split;[assumption|]. split;[assumption|]. split;[assumption|].
 split;[exact W|]. rewrite (proj1 (rel_parts h g J Y L)).
 exact (inverse_cover _ _ g h I J A B).
Qed.
