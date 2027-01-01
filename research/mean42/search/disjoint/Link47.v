(** At score 47, lower the required remaining meetings to 15, 13
    and 11 respectively. Only the short-cover test needs strengthening. *)
Require Export TopPair47.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition short47 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 match k with
 | Short49 => fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C)
    <? need47 (nine_ten49 i) (nine_ten49 j)
 | _ => true end.
Definition lower47 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 let n:=fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) in
 match k with
 | Rare49 => n<=?overhead49 i j
 | Short49 => short47 i j z
 | All49 =>
   if n<?34 then true else
   let short:=(t,Short49,filter (fun w=>number49 w<=?3) C) in
   check_plan49 i j short && short47 i j short
 end.

Definition fits47 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 let n:=fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) in
 match k with
 | Rare49 => n<=?overhead49 i j
 | Short49 => short47 i j z
 | All49 => n<?34
 end.

Definition ready47 i j u :=
 exists p q t k C,
  reversible49 i p=true /\ reversible49 j q=true /\
  action49 p q t=u /\ clean_plan49 j (t,k,C)=true /\
  check_plan49 i j (t,k,C)=true /\ fits47 i j (t,k,C)=true.

Lemma ready_via47 i j P Q Z :
 orbit_check49 i j P Q Z=true ->
 forallb (check_plan49 i j) Z=true ->
 forallb (reversible49 i) P=true ->
 forallb (reversible49 j) Q=true ->
 forallb (clean_plan49 j) Z=true ->
 forallb (lower47 i j) Z=true ->
 forall t,matching49 t -> ready47 i j t.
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
 specialize (F _ J). specialize (C _ J). specialize (K _ J).
 exists p,q,z. destruct k.
 - cbn [lower47] in F.
   destruct (fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j z)) L) <? 34) eqn:R.
   + exists All49,L;repeat split;auto.
   + apply andb_true_iff in F as [F1 F2].
     exists Short49,(filter (fun w=>number49 w<=?3) L);repeat split;auto.
 - exists Short49,L;repeat split;auto.
 - exists Rare49,L;repeat split;auto.
Qed.

Theorem ready_all47 i j : (i=true -> j=true) ->
 forall t,matching49 t -> ready47 i j t.
Proof.
 destruct i,j;intro M.
 - apply (ready_via47 _ _ _ _ _ orbits10_10 finite10_10);vm_compute;reflexivity.
 - discriminate (M eq_refl).
 - apply (ready_via47 _ _ _ _ _ orbits9_10 finite9_10);vm_compute;reflexivity.
 - apply (ready_via47 _ _ _ _ _ orbits9_9 finite9_9);vm_compute;reflexivity.
Qed.

Theorem reject47 F R a b c d i j t k C f :
 Regular 4 F -> In R F -> 69<=length F -> Frame R a b c d ->
 9<=s F R a ->
 need47 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 34+overhead49 i j <= length (rest49 F a b) ->
 linked49 F R a b i j t f ->
 s F R a=nine_ten49 i -> s F R b=nine_ten49 j ->
 check_plan49 i j (t,k,C)=true -> fits47 i j (t,k,C)=true -> False.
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
   { apply P;[assumption|cbn [fits47] in V2;apply Nat.ltb_lt in V2;lia|apply incl_refl|auto]. }
   pose proof (paid_bound49 _ _ _ _ _ U A B E D2 (incl_refl _) _ M1);lia.
 - cbn [fits47 short47] in V2. apply Nat.ltb_lt in V2.
   rewrite <-Ea,<-Eb in V2.
   assert (M1:paid_pair49 F R a b (Meeting R (rest49 F a b)) (need47 (s F R a) (s F R b)-1)).
   { apply P;[assumption|lia| |].
     - intros X X1;apply filter_In in X1;tauto.
     - intros X X1;apply in_Meeting in X1 as (X1&X2).
       apply in_rest49 in X1 as (X1&_). apply Nat.leb_le,(full_project49 _ _ _ R);auto.
       exact (proj1 (member_size _ _ U _ X1)). }
   pose proof (Pay _ _ M1) as Z;rewrite (meet_rest49 _ _ _ _ _ _ D1) in Z;lia.
 - assert (M1:paid_pair49 F R a b (Meeting (rmap f L) (rest49 F a b)) (overhead49 i j)).
   { apply P;[assumption|cbn [fits47] in V2;apply Nat.leb_le in V2;lia| |].
     - intros X X1;apply filter_In in X1;tauto.
     - intros X X1;apply in_Meeting in X1 as (_&X2);apply meets_project49,X2. }
   destruct (singleton_witness69 _ _ _ _ XA J1) as (X&IX&L1).
   pose proof (two_group34 _ _ b _ _ [] U IX L1 (NoDup_nil _) (incl_nil_l _) ltac:(contradiction)) as Z.
   change (length (rest49 F a b)+0<=34+length (Meeting (rmap f L) (rest49 F a b))) in Z.
   pose proof (Pay _ _ M1).
   assert (D3:overhead49 i j<=2) by (unfold overhead49;destruct i,j;cbn;lia).
   pose proof (extra_miss69 _ _ _ _ _ U R1 A B LF XA J1 ltac:(lia));lia.
Qed.
