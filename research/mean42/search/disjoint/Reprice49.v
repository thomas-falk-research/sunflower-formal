(** For three placements replace the expensive full cover by a short
    one. Keep track of the exact cost in the rare-trace alternative. *)
Require Export At75 MissTickets.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition overhead49 i j := 20-(nine_ten49 i+nine_ten49 j).
Definition lower49 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 let n:=fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) in
 match k with
 | Rare49 => n<=?overhead49 i j
 | Short49 => short48 i j z
 | All49 =>
   if n<?34 then true else
   let short:=(t,Short49,filter (fun w=>number49 w<=?3) C) in
   check_plan49 i j short && short48 i j short
 end.

Definition fits49 i j (z:plan49_type) :=
 let '(t,k,C):=z in
 let n:=fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) in
 match k with
 | Rare49 => n<=?overhead49 i j
 | Short49 => short48 i j z
 | All49 => n<?34
 end.

Definition ready69 i j u :=
 exists p q t k C,
  reversible49 i p=true /\ reversible49 j q=true /\
  action49 p q t=u /\ clean_plan49 j (t,k,C)=true /\
  check_plan49 i j (t,k,C)=true /\ fits49 i j (t,k,C)=true.

Lemma ready_via69 i j P Q Z :
 orbit_check49 i j P Q Z=true ->
 forallb (check_plan49 i j) Z=true ->
 forallb (reversible49 i) P=true ->
 forallb (reversible49 j) Q=true ->
 forallb (clean_plan49 j) Z=true ->
 forallb (lower49 i j) Z=true ->
 forall t,matching49 t -> ready69 i j t.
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
 - cbn [lower49] in F.
   destruct (fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j z)) L) <? 34) eqn:R.
   + exists All49,L;repeat split;auto.
   + apply andb_true_iff in F as [F1 F2].
     exists Short49,(filter (fun w=>number49 w<=?3) L);repeat split;auto.
 - exists Short49,L;repeat split;auto.
 - exists Rare49,L;repeat split;auto.
Qed.

Theorem ready_all69 i j : (i=true -> j=true) ->
 forall t,matching49 t -> ready69 i j t.
Proof.
 destruct i,j;intro M.
 - apply (ready_via69 _ _ _ _ _ orbits10_10 finite10_10);vm_compute;reflexivity.
 - discriminate (M eq_refl).
 - apply (ready_via69 _ _ _ _ _ orbits9_10 finite9_10);vm_compute;reflexivity.
 - apply (ready_via69 _ _ _ _ _ orbits9_9 finite9_9);vm_compute;reflexivity.
Qed.
