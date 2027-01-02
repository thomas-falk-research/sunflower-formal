(** Check the matched-ticket prices against the 26 outside rows.
    A replacement for one of the original plans must independently
    cover every allowed trace on the very same overlap. *)
Require Export TicketData46.
Import ListNotations. Local Open Scope nat_scope.

Definition load46 i j := 31-(length (pick73 i)+length (pick73 j)).
Definition fits46 i j t k C :=
 let g:=lhs73 i in let h:=rhs73 j t in let z:=load46 i j in
 match k with
 | All73 => matched46 g h C <? 26+z
 | Short73 => amount72 g h C <? z
 | Tiny73 => slim73 i j && (amount72 g h C =? 0)
 | Rare73 => 34+amount72 g h C <? 26+z
 end.
Definition valid46 i j t k C := masks_ok73 (points_pair73 i t) C &&
 witness_test73 (lhs73 i) (rhs73 j t) k C (points_pair73 i t) && fits46 i j t k C.
Definition retest46 i j (z:plan73_type) :=
 let '(t,k,C):=z in
 if fits46 i j t k C then true else
 existsb (fun p=>let '((a,b),(u,l,D)):=p in
  if (a=?i)&&(b=?j)&&list_eq_dec49 u t then valid46 i j t l D else false) patches46.

Lemma certified46 i j t k C : check_plan73 i j (t,k,C)=true ->
 retest46 i j (t,k,C)=true -> exists l D,valid46 i j t l D=true.
Proof.
 intros V K. cbn [retest46] in K. destruct (fits46 i j t k C) eqn:H.
 - exists k,C. change (masks_ok73 (points_pair73 i t) C &&
   (amount72 (lhs73 i) (rhs73 j t) C <? target73 i j k) &&
   witness_test73 (lhs73 i) (rhs73 j t) k C (points_pair73 i t)=true) in V.
   unfold valid46;rewrite !andb_true_iff in *;tauto.
 - apply existsb_exists in K as ([[a b] [[u l] D]]&_&W).
   destruct ((a=?i)&&(b=?j)&&list_eq_dec49 u t);try discriminate. exists l,D;auto.
Qed.

Definition ready46 i j u :=
 exists p q t k C,
  reversible73 i p=true /\ reversible73 j q=true /\
  action73 p q t=u /\ clean_plan73 i j (t,k,C)=true /\ valid46 i j t k C=true.

Lemma via46 i j P Q Z :
 orbit_check73 i j P Q Z=true ->
 forallb (check_plan73 i j) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 j) Q=true ->
 forallb (clean_plan73 i j) Z=true ->
 forallb (retest46 i j) Z=true ->
 width73 j=6 -> forall t,matching73 i t -> ready46 i j t.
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

 destruct (certified46 _ _ _ _ _ (C _ J) (R _ J)) as (l&O&N).
 exists p,q,z,l,O;repeat split;auto;exact (K _ J).
Qed.

Definition kinds46 := (70,71)::kinds73.
Theorem all_plans46 i j : In (i,j) kinds46 ->
 forall t,matching73 i t -> ready46 i j t.
Proof.
 intros H. cbn [kinds46 kinds73 In] in H.
 repeat (destruct H as [H|H];[inversion H;subst;clear H|]);try contradiction.
 - apply (via46 _ _ _ _ _ orbits46_70_71 finite46_70_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_59_71 finite73_59_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_60_71 finite73_60_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_61_71 finite73_61_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_62_71 finite73_62_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_63_71 finite73_63_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_64_71 finite73_64_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_65_71 finite73_65_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_66_71 finite73_66_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_67_70 finite73_67_70);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_67_71 finite73_67_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_68_70 finite73_68_70);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_68_71 finite73_68_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_69_70 finite73_69_70);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_69_71 finite73_69_71);vm_compute;reflexivity.
 - apply (via46 _ _ _ _ _ orbits73_70_70 finite73_70_70);vm_compute;reflexivity.
Qed.
