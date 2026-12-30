(** A one-sided test for two large singleton cells.  Fix the footprint D
    of a complementary row and the desired trace C on D.  For any h-point
    target S off D some triple with trace C hits S at most [few] times. *)
Require Export Crowns.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition few n r c h :=
 nth h (match r,c with
 | 0,0 => [0;0;0;1;1;2;3]
 | 1,0 => [0;0;1;if 10<=?n then 1 else 2;2;3]
 | 1,1 => [0;0;if 10<=?n then 0 else 1;1;1;2]
 | 2,0 => [0;1;2;if 10<=?n then 2 else 3;3]
 | 2,1 => if 10<=?n then [0;0;1;1;2] else [0;1;1;2;2]
 | _,_ => [0;if 10<=?n then 0 else 1;1;1;1]
 end) 3.

Definition test_few K :=
 let G:=fam K in let X:=points G in
 if 9<=?length K then
 (length X =? 6) &&
 forallb (fun D=>forallb (fun C=>forallb (fun S=>
   if disjf S D then
   existsb (fun A=>seteqf (inter A D) C &&
    (length (inter S A)<=?few (length K) (length D) (length C) (length S))) G
   else true) (subs_le 6 X)) (subs_le 2 D)) (subs_le 2 X)
 else true.
Lemma few_table : forallb test_few catalogue=true.
Proof. exact (eq_refl true <: forallb test_few catalogue=true). Qed.

Lemma same_len (A B:row) : NoDup A -> NoDup B -> (forall x, In x A <-> In x B) ->
 length A=length B.
Proof. intros. apply Permutation_length,NoDup_Permutation;auto. Qed.
Lemma equiv (A B:row) : SetEq A B <-> (forall x, In x A <-> In x B).
Proof. unfold SetEq. firstorder. Qed.
Definition pull (g:nat->nat) S := filter (fun x=>memb (g x) S).
Lemma ipull g S X x : In x (pull g S X) <-> In x X /\ In (g x) S.
Proof. unfold pull. rewrite filter_In,memb_true_iff. tauto. Qed.
Lemma image g h X y (I:forall x:nat,h (g x)=x) : In (g y) (rmap g X) <-> In y X.
Proof.
 split;[intro W;apply in_rmap_iff in W as (z&J&E);apply (relabel_inj g h I) in E;subst|apply in_map];auto.
Qed.
Lemma pull_size g h X S : (forall x:nat,h (g x)=x) -> NoDup X -> NoDup S ->
 incl S (rmap g X) -> length (pull g S X)=length S.
Proof.
 intros I N M B. rewrite <- (map_length g). apply same_len;[apply (rmap_NoDup _ _ I),NoDup_filter;auto|auto|].
 intro y. change (In y (rmap g (pull g S X)) <-> In y S). rewrite in_rmap_iff. split.
 - intros (x&J&->);apply ipull in J;tauto.
 - intro J. specialize (B _ J). apply in_rmap_iff in B as (x&H&->). exists x;rewrite ipull;auto.
Qed.
Definition singletons F R x:=miss (strip x R) (Lx x F).
Definition supp F R x:=points (singletons F R x).
Definition large F R x:=Regular 4 F /\ In R F /\ In x R /\ 9<=s F R x.
Lemma typed F R x : large F R x ->
 exists K g h, In K catalogue /\ Tolls.names (singletons F R x) K g h /\ length K=s F R x.
Proof.
 intros (U&I&J&L). destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg x F U) (link_in _ _ _ I J)))
 as (K&C&(g&h&T)&E). exists K,g,h;auto.
Qed.
Lemma is_support G K g h : Tolls.names G K g h -> SetEq (points G) (rmap g (points (fam K))).
Proof.
 intros (_&_&U&V);split;intros x J.
 - apply in_points in J as (A&I&L). destruct (U _ I) as (B&P&E).
   apply in_map_iff in P as (C&<-&W). apply (proj1 E) in L. apply in_rmap_iff in L as (z&M&->).
   apply in_map,in_points. eauto.
 - apply in_rmap_iff in J as (z&Z&->). apply in_points in Z as (T&T1&T2).
   destruct (V _ (in_map (rmap g) _ _ T1)) as (D&W&E). apply in_points;exists D.
   split;auto. apply (proj1 E),in_map,T2.
Qed.

Lemma few_entry K : In K catalogue -> 9<=length K ->
 length (points (fam K))=6 /\
 forall D C S, In D (subs_le 2 (points (fam K))) ->
 In C (subs_le 2 D) -> In S (subs_le 6 (points (fam K))) ->
 Disjoint S D -> exists A, In A (fam K) /\ SetEq (inter A D) C /\
 length (inter S A)<=few (length K) (length D) (length C) (length S).
Proof.
 intros I H. pose proof few_table as T;rewrite forallb_forall in T.
 specialize (T K I);unfold test_few in T;cbv zeta in T. apply Nat.leb_le in H;rewrite H in T.
 rewrite andb_true_iff,Nat.eqb_eq,forallb_forall in T. destruct T as [B T];split;auto.
 intros D C S P Q R J. specialize (T _ P);rewrite forallb_forall in T.
 specialize (T _ Q);rewrite forallb_forall in T. specialize (T _ R).
 apply disjf_correct in J;rewrite J,existsb_exists in T.
 destruct T as (A&W&M);rewrite andb_true_iff,seteqf_correct,Nat.leb_le in M;eauto.
Qed.
Lemma six_points F R x : large F R x -> length (supp F R x)=6.
Proof.
 intro H. destruct (typed _ _ _ H) as (K&g&h&I&E&N).
 pose proof (is_support _ _ _ _ E) as W.
 destruct E as (J&_). erewrite same_len;[|apply points_NoDup|apply (rmap_NoDup _ _ J),points_NoDup|apply equiv,W].
 unfold rmap;rewrite map_length. apply (proj1 (few_entry K I ltac:(rewrite N;apply H))).
Qed.
Definition present G A:=exists B,In B G /\ SetEq A B.
Lemma few_hit F R x D C S : large F R x -> NoDup D -> incl D (supp F R x) -> length D<=2 ->
 NoDup C -> incl C D -> NoDup S -> incl S (supp F R x) -> Disjoint S D ->
 exists A, present (singletons F R x) A /\ SetEq (inter A D) C /\
 length (inter S A)<=few (s F R x) (length D) (length C) (length S).
Proof.
 intros H ND ID LD NC IC NS IS J. destruct (typed _ _ _ H) as (K&g&h&I&E&N).
 pose proof (proj1 (is_support _ _ _ _ E)) as W.
 destruct E as (T&V&_&M). set (X:=points (fam K)).
 assert (NX:NoDup X) by apply points_NoDup.
 pose proof (pull_size g h X D T NX ND (incl_tran ID W)) as A.
 pose proof (pull_size g h X S T NX NS (incl_tran IS W)) as B.
 assert (P:incl C (rmap g (pull g D X))).
 { intros u L. specialize (IC _ L). pose proof (W _ (ID _ IC)) as U.
   apply in_rmap_iff in U as (q&Q&->). apply in_map,ipull;auto. }
 pose proof (pull_size g h _ C T (NoDup_filter _ NX) NC P) as L.
 assert (LC:length C<=length D) by (apply NoDup_incl_length;auto).
 assert (LS:length S<=6) by (rewrite <-(six_points _ _ _ H);apply NoDup_incl_length;auto).
 destruct (proj2 (few_entry K I ltac:(rewrite N;apply H)) (pull g D X)
   (pull g C (pull g D X)) (pull g S X)) as (Y&U&Q&Z).
 - unfold pull in *. apply filter_in_subs_le. fold X. rewrite A;auto.
 - unfold pull in *. apply filter_in_subs_le. fold X. rewrite L;lia.
 - unfold pull in *. apply filter_in_subs_le. fold X. rewrite B;auto.
 - intros y S1 D1;apply ipull in S1,D1;apply (J (g y));tauto.
 - exists (rmap g Y). split;[apply M,in_map,U|]. split.
   + apply equiv. intro y. rewrite <- (V y),in_inter_iff,(image g h _ _ T).
     pose proof (proj1 (equiv _ _) Q (h y)) as Z1.
     rewrite in_inter_iff,!ipull in Z1. assert (J1:In (h y) Y -> In (h y) X).
     { intro;apply in_points;exists Y;auto. }
     assert (J2:In (g (h y)) C -> In (h y) X).
     { intro J2. apply (image g h _ _ T),W,ID,IC,J2. }
     specialize (IC (g (h y)));tauto.
   + unfold pull in Z,L,A,B. rewrite L,A,B,N in Z. rewrite <- (map_length g) in Z.
     erewrite same_len;[exact Z|apply inter_NoDup,NS|apply (rmap_NoDup _ _ T),inter_NoDup,NoDup_filter,NX|].
     intro y. rewrite <- (V y),in_inter_iff.
     change (In (g (h y)) S /\ In (g (h y)) (rmap g Y) <-> In (g (h y)) (rmap g (inter (pull g S X) Y))). rewrite (image g h Y _ T),(image g h (inter _ _) _ T),in_inter_iff,ipull.
     assert (In (h y) Y -> In (h y) X) by (intro;apply in_points;exists Y;auto). tauto.
Qed.
