(** Store the direction of both relabelings and verify the small
    support conditions used for transporting each representative. *)
Require Export ApplyPlan49.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition pick49 b := if b:bool then nth 71 catalogue [] else nth 70 catalogue [].
Definition nine_ten49 b := if b:bool then 10 else 9.
Lemma pick_named49 K : In K catalogue -> 9<=length K ->
 K=pick49 (10<=?length K) /\ length K=nine_ten49 (10<=?length K).
Proof.
 assert (T:forallb (fun k=>if 9<=?length k then
   (if list_eq_dec N.eq_dec k (pick49 (10<=?length k)) then true else false)
   && (length k=?nine_ten49 (10<=?length k)) else true) catalogue=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in T;intros I B;specialize (T _ I).
 rewrite (proj2 (Nat.leb_le _ _) B) in T;apply andb_true_iff in T as (X&Y).
 destruct (list_eq_dec _ _ _);[split;[auto|apply Nat.eqb_eq,Y]|discriminate].
Qed.
Lemma pick_support49 i : SetEq (points (fam (pick49 i))) six49.
Proof. apply seteqf_correct;destruct i;vm_compute;reflexivity. Qed.
Lemma in_six49 x : In x six49 <-> x<6.
Proof. change (In x (seq 0 6) <-> x<6);rewrite in_seq;lia. Qed.
Definition prev49 p x := hd 6 (filter (fun y=>side49 p y=?x) six49).
Definition reversible49 b p :=
 ((length p=?6) && forallb (fun r=>existsb (seteqf (map (side49 p) r)) (fam (pick49 b))) (design_pair49 b)) && forallb (fun x=>(side49 p x<?6) && (prev49 p x<?6) &&
    (side49 p (prev49 p x)=?x) && (prev49 p (side49 p x)=?x)) six49 &&
 forallb (fun r=>existsb (seteqf (map (prev49 p) r)) (fam (pick49 b))) (design_pair49 b).
Definition distinct_masks49 (g:list N) :=
 (length (nodup N.eq_dec g)=?length g).
Definition clean_plan49 j (z:plan49_type) :=
 let t:=fst (fst z) in let L:=points_pair49 t in
 cg_nodupb L && forallb (fun x=>x<?12) L &&
 distinct_masks49 (rhs49 j t) &&
 forallb (fun y=>(side49 t y<=?6) && memb (fresh49 t y) L) six49.

Definition ready49 i j u :=
 exists p q t k C,
  reversible49 i p=true /\ reversible49 j q=true /\
  action49 p q t=u /\ clean_plan49 j (t,k,C)=true /\ check_plan49 i j (t,k,C)=true.

Lemma ready_via49 i j P Q Z :
 orbit_check49 i j P Q Z=true ->
 forallb (check_plan49 i j) Z=true ->
 forallb (reversible49 i) P=true ->
 forallb (reversible49 j) Q=true ->
 forallb (clean_plan49 j) Z=true ->
 forall t,matching49 t -> ready49 i j t.
Proof.
 unfold orbit_check49. rewrite !andb_true_iff,!forallb_forall.
 intros ((A&B)&H) C D E K t M.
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

Theorem ready_all49 i j : (i=true -> j=true) ->
 forall t,matching49 t -> ready49 i j t.
Proof.
 destruct i,j;intro M.
 - apply (ready_via49 _ _ _ _ _ orbits10_10 finite10_10);vm_compute;reflexivity.
 - discriminate (M eq_refl).
 - apply (ready_via49 _ _ _ _ _ orbits9_10 finite9_10);vm_compute;reflexivity.
 - apply (ready_via49 _ _ _ _ _ orbits9_9 finite9_9);vm_compute;reflexivity.
Qed.
