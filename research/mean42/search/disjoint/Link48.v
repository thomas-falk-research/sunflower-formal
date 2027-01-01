Require Export TopPair48.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition short48 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 match k with
 | Short49 => fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C)
    <? need48 (nine_ten49 i) (nine_ten49 j)
 | _ => true end.
Definition ready48 i j u :=
 exists p q t k C,
  reversible49 i p=true /\ reversible49 j q=true /\
  action49 p q t=u /\ clean_plan49 j (t,k,C)=true /\ check_plan49 i j (t,k,C)=true /\ short48 i j (t,k,C)=true.

Lemma ready_via48 i j P Q Z :
 orbit_check49 i j P Q Z=true ->
 forallb (check_plan49 i j) Z=true ->
 forallb (reversible49 i) P=true ->
 forallb (reversible49 j) Q=true ->
 forallb (clean_plan49 j) Z=true ->
 forallb (short48 i j) Z=true ->
 forall t,matching49 t -> ready48 i j t.
Proof.
 unfold orbit_check49. rewrite !andb_true_iff,!forallb_forall.
 intros ((A&B)&H) C D E K F t M.
 assert (V:forall v,In v (flat_map (spread49 P Q) Z) -> length v=6).
 { intros v I. apply in_flat_map in I as (z&_&I).
   apply in_flat_map in I as (p&_&I). apply in_map_iff in I as (q&<-&J).
   specialize (B q J);unfold perm_ok49 in B;rewrite !andb_true_iff in B.
   unfold action49;rewrite map_length. apply Nat.eqb_eq;tauto. }
 pose proof (cover_sound49 _ _ _ H V _ (match_in49 _ M) (proj1 M) (proj1 (proj2 M))) as I.
 apply in_flat_map in I as ([[z k] L]&J&I).
 apply in_flat_map in I as (p&U&I). apply in_map_iff in I as (q&Y&W).
 exists p,q,z,k,L;repeat split;auto.
Qed.

Theorem ready_all48 i j : (i=true -> j=true) ->
 forall t,matching49 t -> ready48 i j t.
Proof.
 destruct i,j;intro M.
 - apply (ready_via48 _ _ _ _ _ orbits10_10 finite10_10);vm_compute;reflexivity.
 - discriminate (M eq_refl).
 - apply (ready_via48 _ _ _ _ _ orbits9_10 finite9_10);vm_compute;reflexivity.
 - apply (ready_via48 _ _ _ _ _ orbits9_9 finite9_9);vm_compute;reflexivity.
Qed.

Theorem reject48 F R a b c d i j t k C f :
 Regular 4 F -> In R F -> Frame R a b c d ->
 9<=s F R a -> 6<=s F R c ->
 need48 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 26<=length (miss R F) -> 40<=length (rest49 F a b) ->
 linked49 F R a b i j t f ->
 s F R a=nine_ten49 i -> s F R b=nine_ten49 j ->
 check_plan49 i j (t,k,C)=true -> short48 i j (t,k,C)=true -> False.
Proof.
 intros U R1 D1 XA XC Y1 B1 N1 Link Ea Eb V V2.
 destruct (frame_facts _ _ _ _ _ D1) as (E&_&_&_&_&_&O).
 assert (A:In a R) by (apply O;auto). assert (B:In b R) by (apply O;auto).
 destruct Link as (J&G&H&J1).
 set (L:=points_pair49 t) in *.
 change (masks_ok49 L C &&
   (fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) <? target49 i j k)
   && witness_test49 (lhs49 i) (rhs49 j t) k C L=true) in V.
 rewrite !andb_true_iff,Nat.ltb_lt in V;destruct V as ((M&N)&K).
 pose proof (apply_paid49 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as P.
 pose proof (concrete49 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as Y.
 destruct J as (Q&D&I&W).

 assert (D2:NoDup (rest49 F a b)) by (apply NoDup_filter,simple,U).
 assert (Pay:forall X n,paid_pair49 F R a b (Meeting X (rest49 F a b)) n ->
   length (Meeting X (rest49 F a b))<=n).
 { intros X n;apply paid_bound49;auto.
   - apply NoDup_filter;auto.
   - intros w Z;apply filter_In in Z;tauto. }
 destruct k.
 - assert (M1:paid_pair49 F R a b (rest49 F a b) 39).
   { apply P;[assumption|cbn [target49] in N;lia|apply incl_refl|auto]. }
   pose proof (paid_bound49 _ _ _ _ _ U A B E D2 (incl_refl _) _ M1);lia.
 - cbn [short48] in V2. apply Nat.ltb_lt in V2.
   rewrite <-Ea,<-Eb in V2.
   assert (M1:paid_pair49 F R a b (Meeting R (rest49 F a b)) (need48 (s F R a) (s F R b)-1)).
   { apply P;[assumption|lia| |].
     - intros X X1;apply filter_In in X1;tauto.
     - intros X X1;apply in_Meeting in X1 as (X1&X2).
       apply in_rest49 in X1 as (X1&_). apply Nat.leb_le,(full_project49 _ _ _ R);auto.
       exact (proj1 (member_size _ _ U _ X1)). }
   pose proof (Pay _ _ M1) as Z;rewrite (meet_rest49 _ _ _ _ _ _ D1) in Z;lia.
 - assert (M1:paid_pair49 F R a b (Meeting (rmap f L) (rest49 F a b)) 2).
   { apply P;[assumption|cbn [target49] in N;lia| |].
     - intros X X1;apply filter_In in X1;tauto.
     - intros X X1;apply in_Meeting in X1 as (_&X2);apply meets_project49,X2. }
   assert (Z:length (miss R F)<=25).
   { apply (rare_trace49 _ _ _ _ _ _ _ U R1 D1 XC A XA J1 (Pay _ _ M1));[|auto].
     intros X X1 X2. specialize (Y _ X1 (meets_project49 _ _ _ X2)).
     unfold enough49 in Y;apply andb_true_iff in Y as (V&_).
     apply Nat.eqb_eq in V. rewrite (projected_size49 _ _ _ Q D I) in V.
     rewrite <-V. apply same_len.
     - apply in_rest49 in X1 as (X1&_). apply NoDup_filter;exact (proj2 (member_size _ _ U _ X1)).
     - apply NoDup_filter;apply (local_nd49 _ _ Q _ (incl_refl _)),D.
     - intro x;rewrite !in_inter_iff;tauto. }
   lia.
Qed.
