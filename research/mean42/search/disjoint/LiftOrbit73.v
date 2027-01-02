(** Bind partial identifications to checked representative plans. *)
Require Export MapTickets73 OrbitData73.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition valid_index73 i := In i (seq 59 13).
Lemma pick_support73 i : valid_index73 i ->
 SetEq (points (fam (pick73 i))) (base73 i).
Proof.
 assert (M:forallb (fun x=>seteqf (points (fam (pick73 x))) (base73 x)) (seq 59 13)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in M;intro H;apply seteqf_correct,M,H.
Qed.
Lemma in_six73 x : In x six73 <-> x<6.
Proof. change (In x (seq 0 6) <-> x<6);rewrite in_seq;lia. Qed.
Definition prev73 p x := hd 7 (filter (fun y=>side73 p y=?x) (seq 0 (length p))).
Definition reversible73 b p :=
 ((length p=?width73 b) && forallb (fun r=>existsb (seteqf (map (side73 p) r)) (fam (pick73 b))) (design_pair73 b)) && forallb (fun x=>(side73 p x<?width73 b) && (prev73 p x<?width73 b) &&
    (side73 p (prev73 p x)=?x) && (prev73 p (side73 p x)=?x)) (base73 b) &&
 forallb (fun r=>existsb (seteqf (map (prev73 p) r)) (fam (pick73 b))) (design_pair73 b).
Definition distinct_masks73 (g:list N) :=
 (length (nodup N.eq_dec g)=?length g).
Definition clean_plan73 i j (z:plan73_type) :=
 let t:=fst (fst z) in let L:=points_pair73 i t in
 cg_nodupb L && forallb (fun x=>x<?13) L &&
 distinct_masks73 (rhs73 j t) &&
 forallb (fun y=>((side73 t y<?width73 i)||(side73 t y=?7)) && memb (fresh73 t y) L) six73.

Definition ready73 i j u :=
 exists p q t k C,
  reversible73 i p=true /\ reversible73 j q=true /\
  action73 p q t=u /\ clean_plan73 i j (t,k,C)=true /\ check_plan73 i j (t,k,C)=true.

Lemma ready_via73 i j P Q Z :
 orbit_check73 i j P Q Z=true ->
 forallb (check_plan73 i j) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 j) Q=true ->
 forallb (clean_plan73 i j) Z=true ->
 width73 j=6 -> forall t,matching73 i t -> ready73 i j t.
Proof.
 unfold orbit_check73. rewrite !andb_true_iff,!forallb_forall.
 intros ((A&B)&H) C D E K J0 t M.
 assert (V:forall v,In v (flat_map (spread73 P Q) Z) -> length v=6).
 { intros v I. apply in_flat_map in I as (z&_&I).
   apply in_flat_map in I as (p&_&I). apply in_map_iff in I as (q&<-&J).
   specialize (B q J);unfold perm_ok73 in B;rewrite !andb_true_iff in B.
   unfold action73;rewrite map_length. rewrite <-J0;apply Nat.eqb_eq;tauto. }
 assert (W:forall x,In x t -> x<=7) by (intros x X;pose proof (proj1 (proj2 M) x X);pose proof (width_bound73 i);lia).
 pose proof (cover_sound73 _ _ _ H V _ (match_in73 _ _ M) (proj1 M) W) as I.
 apply in_flat_map in I as ([[z k] L]&J&I).
 apply in_flat_map in I as (p&U&I). apply in_map_iff in I as (q&Y&W2).
 exists p,q,z,k,L;repeat split;auto.
Qed.

Definition kinds73 := [(59,71);(60,71);(61,71);(62,71);(63,71);(64,71);(65,71);(66,71);(67,70);(67,71);(68,70);(68,71);(69,70);(69,71);(70,70)].
Theorem ready_all73 i j : In (i,j) kinds73 ->
 forall t,matching73 i t -> ready73 i j t.
Proof.
 intros H. cbn [kinds73 In] in H.
 repeat (destruct H as [H|H];[inversion H;subst;clear H|]);try contradiction.
 - apply (ready_via73 _ _ _ _ _ orbits73_59_71 finite73_59_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_60_71 finite73_60_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_61_71 finite73_61_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_62_71 finite73_62_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_63_71 finite73_63_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_64_71 finite73_64_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_65_71 finite73_65_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_66_71 finite73_66_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_67_70 finite73_67_70);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_67_71 finite73_67_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_68_70 finite73_68_70);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_68_71 finite73_68_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_69_70 finite73_69_70);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_69_71 finite73_69_71);vm_compute;reflexivity.
 - apply (ready_via73 _ _ _ _ _ orbits73_70_70 finite73_70_70);vm_compute;reflexivity.
Qed.
