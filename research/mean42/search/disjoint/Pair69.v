(** Two large singleton groups force a short trace bottleneck or a
    small family avoiding both points. *)
Require Export Extra69.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma singleton_witness69 F R a S : 9<=s F R a -> incl (supp F R a) S ->
 exists X, In X F /\ (forall t,In t X -> t=a \/ In t S).
Proof.
 intros A K. change (9<=length (singletons F R a)) in A.
 destruct (singletons F R a) as [|w l] eqn:E;[simpl in A;lia|].
 assert (H:present (singletons F R a) w).
 { exists w;split;[rewrite E;left;auto|apply equiv;tauto]. }
 destruct (proj2 (restore _ _ _ _ H)) as (X&I&J).
 exists X;split;auto. intros t T;apply J in T;destruct T;auto.
 right;apply K,(support_in _ _ _ _ H);auto.
Qed.

Theorem reject69 F R a b c d i j t k C f :
 Regular 4 F -> In R F -> 69<=length F -> Frame R a b c d ->
 9<=s F R a ->
 need48 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 34+overhead49 i j <= length (rest49 F a b) ->
 linked49 F R a b i j t f ->
 s F R a=nine_ten49 i -> s F R b=nine_ten49 j ->
 check_plan49 i j (t,k,C)=true -> fits49 i j (t,k,C)=true -> False.
Proof.
 intros U R1 LF D1 XA Y1 N1 Link Ea Eb V V2.
 destruct (frame_facts _ _ _ _ _ D1) as (E&_&_&_&_&_&O).
 assert (A:In a R) by (apply O;auto). assert (B:In b R) by (apply O;auto).
 destruct Link as (J&G&H&J1).
 set (L:=points_pair49 t) in *.
 change (masks_ok49 L C &&
   (fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) <? target49 i j k)
   && witness_test49 (lhs49 i) (rhs49 j t) k C L=true) in V.
 rewrite !andb_true_iff,Nat.ltb_lt in V;destruct V as ((M&N)&K).
 pose proof (apply_paid49 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as P.
 destruct J as (Q&D&I&W).

 assert (D2:NoDup (rest49 F a b)) by (apply NoDup_filter,simple,U).
 assert (Pay:forall X n,paid_pair49 F R a b (Meeting X (rest49 F a b)) n ->
   length (Meeting X (rest49 F a b))<=n).
 { intros X n;apply paid_bound49;auto.
   - apply NoDup_filter;auto.
   - intros w Z;apply filter_In in Z;tauto. }
 destruct k.
 - assert (M1:paid_pair49 F R a b (rest49 F a b) 33).
   { apply P;[assumption|cbn [fits49] in V2;apply Nat.ltb_lt in V2;lia|apply incl_refl|auto]. }
   pose proof (paid_bound49 _ _ _ _ _ U A B E D2 (incl_refl _) _ M1);lia.
 - cbn [fits49 short48] in V2. apply Nat.ltb_lt in V2.
   rewrite <-Ea,<-Eb in V2.
   assert (M1:paid_pair49 F R a b (Meeting R (rest49 F a b)) (need48 (s F R a) (s F R b)-1)).
   { apply P;[assumption|lia| |].
     - intros X X1;apply filter_In in X1;tauto.
     - intros X X1;apply in_Meeting in X1 as (X1&X2).
       apply in_rest49 in X1 as (X1&_). apply Nat.leb_le,(full_project49 _ _ _ R);auto.
       exact (proj1 (member_size _ _ U _ X1)). }
   pose proof (Pay _ _ M1) as Z;rewrite (meet_rest49 _ _ _ _ _ _ D1) in Z;lia.
 - assert (M1:paid_pair49 F R a b (Meeting (rmap f L) (rest49 F a b)) (overhead49 i j)).
   { apply P;[assumption|cbn [fits49] in V2;apply Nat.leb_le in V2;lia| |].
     - intros X X1;apply filter_In in X1;tauto.
     - intros X X1;apply in_Meeting in X1 as (_&X2);apply meets_project49,X2. }
   destruct (singleton_witness69 _ _ _ _ XA J1) as (X&IX&L1).
   pose proof (two_group34 _ _ b _ _ [] U IX L1 (NoDup_nil _) (incl_nil_l _) ltac:(contradiction)) as Z.
   change (length (rest49 F a b)+0<=34+length (Meeting (rmap f L) (rest49 F a b))) in Z.
   pose proof (Pay _ _ M1).
   assert (D3:overhead49 i j<=2) by (unfold overhead49;destruct i,j;cbn;lia).
   pose proof (extra_miss69 _ _ _ _ _ U R1 A B LF XA J1 ltac:(lia));lia.
Qed.
