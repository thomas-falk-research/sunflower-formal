(** Tighten the total price at order 73. For an expensive full
    cover, retest the complementary singleton or pair demand. *)
Require Export SeventyThree.
Import ListNotations. Local Open Scope nat_scope.

Definition total_at73 i j :=
 if slim73 i j then if length (pick73 i)=?7 then 42 else 41 else 40.
Definition short_list73 C := filter (fun x=>number73 x<=?3) C.
Definition tiny_list73 C := filter (fun x=>number73 x<=?2) C.
Definition cheap73 i j t k C :=
 match k with
 | All73 => fold_right Nat.add 0 (map (pay_pair73 (lhs73 i) (rhs73 j t)) C) <? total_at73 i j
 | _ => true end.
Definition retest73 i j (z:plan73_type) :=
 let '(t,k,C):=z in
 if cheap73 i j t k C then true else
 if check_plan73 i j (t,Short73,short_list73 C) then true
 else check_plan73 i j (t,Tiny73,tiny_list73 C).

Definition ready_at73 i j u :=
 exists p q t k C,
  reversible73 i p=true /\ reversible73 j q=true /\
  action73 p q t=u /\ clean_plan73 i j (t,k,C)=true /\ check_plan73 i j (t,k,C)=true /\
  cheap73 i j t k C=true.

Lemma via_at73 i j P Q Z :
 orbit_check73 i j P Q Z=true ->
 forallb (check_plan73 i j) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 j) Q=true ->
 forallb (clean_plan73 i j) Z=true ->
 forallb (retest73 i j) Z=true ->
 width73 j=6 -> forall t,matching73 i t -> ready_at73 i j t.
Proof.
 unfold orbit_check73. rewrite !andb_true_iff,!forallb_forall.
 intros ((A&B)&H) C D E K R J0 t M.
 assert (V:forall v,In v (flat_map (spread73 P Q) Z) -> length v=6).
 { intros v I. apply in_flat_map in I as (z&_&I).
   apply in_flat_map in I as (p&_&I). apply in_map_iff in I as (q&<-&J).
   specialize (B q J);unfold perm_ok73 in B;rewrite !andb_true_iff in B.
   unfold action73;rewrite map_length. rewrite <-J0;apply Nat.eqb_eq;tauto. }
 assert (W:forall x,In x t -> x<=7) by (intros x X;pose proof (proj1 (proj2 M) x X);pose proof (width_bound73 i);lia).
 pose proof (cover_sound73 _ _ _ H V _ (match_in73 _ _ M) (proj1 M) W) as I.
 apply in_flat_map in I as ([[z k] L]&J&I).
 apply in_flat_map in I as (p&U&I). apply in_map_iff in I as (q&Y&W2).
 specialize (R _ J);cbn [retest73] in R.
 destruct (cheap73 i j z k L) eqn:Y1.
 - exists p,q,z,k,L;repeat split;auto.
 - destruct (check_plan73 i j (z,Short73,short_list73 L)) eqn:Y2.
   + exists p,q,z,Short73,(short_list73 L);repeat split;auto;exact (K _ J).
   + exists p,q,z,Tiny73,(tiny_list73 L);repeat split;auto;exact (K _ J).
Qed.

Theorem all_at73 i j : In (i,j) kinds73 ->
 forall t,matching73 i t -> ready_at73 i j t.
Proof.
 intros H. cbn [kinds73 In] in H.
 repeat (destruct H as [H|H];[inversion H;subst;clear H|]);try contradiction.
 - apply (via_at73 _ _ _ _ _ orbits73_59_71 finite73_59_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_60_71 finite73_60_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_61_71 finite73_61_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_62_71 finite73_62_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_63_71 finite73_63_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_64_71 finite73_64_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_65_71 finite73_65_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_66_71 finite73_66_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_67_70 finite73_67_70);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_67_71 finite73_67_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_68_70 finite73_68_70);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_68_71 finite73_68_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_69_70 finite73_69_70);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_69_71 finite73_69_71);vm_compute;reflexivity.
 - apply (via_at73 _ _ _ _ _ orbits73_70_70 finite73_70_70);vm_compute;reflexivity.
Qed.
