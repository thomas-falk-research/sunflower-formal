(** Reprice both branches at 25 disjoint neighbors. *)
Require Export SevenNine StrongPair46.
Import ListNotations. Local Open Scope nat_scope.

Definition patches71 : list (nat*nat*plan73_type) := [
 ((60,71),([1;7;7;7;7;7],All73,[773%N;5144%N;1285%N;2584%N;2565%N;1304%N;5125%N;792%N;6149%N;808%N;17%N;13%N;28%N;44%N;4864%N;3328%N;6400%N;3584%N;5632%N;777%N;1289%N;2569%N;5129%N;6153%N;788%N;1300%N;2580%N;5140%N;6164%N;804%N;1316%N;2596%N;5156%N;6180%N;6168%N;1320%N;2600%N;5160%N;6184%N]));
 ((61,71),([0;7;7;7;7;7],Tiny73,[]));
 ((61,71),([1;7;7;7;7;7],Tiny73,[]));
 ((61,71),([2;7;7;7;7;7],Tiny73,[]));
 ((63,71),([0;7;7;7;7;7],Tiny73,[]));
 ((64,71),([0;7;7;7;7;7],All73,[774%N;5160%N;1286%N;2600%N;2566%N;1320%N;5126%N;808%N;6150%N;816%N;12%N;38%N;26%N;50%N;4864%N;3328%N;6400%N;3584%N;5632%N;778%N;1290%N;2570%N;5130%N;6154%N;786%N;1298%N;2578%N;5138%N;6162%N;788%N;1300%N;2580%N;5140%N;6164%N;6184%N;1328%N;2608%N;5168%N;6192%N]));
 ((66,71),([0;7;7;7;7;7],Tiny73,[]));
 ((67,70),([1;7;5;6;7;7],Short73,[17%N;13%N;28%N;6400%N]));
 ((68,70),([1;7;7;7;7;7],Tiny73,[]));
 ((68,70),([3;7;7;7;7;7],Tiny73,[]));
 ((68,70),([7;0;7;7;7;7],Tiny73,[]));
 ((68,71),([1;7;7;7;7;7],All73,[773%N;5144%N;1285%N;2584%N;2565%N;1304%N;5125%N;792%N;6149%N;816%N;13%N;21%N;41%N;49%N;28%N;44%N;4864%N;3328%N;6400%N;3584%N;5632%N;777%N;1289%N;2569%N;5129%N;6153%N;785%N;1297%N;2577%N;5137%N;6161%N;804%N;1316%N;2596%N;5156%N;6180%N;6168%N;1328%N;2608%N;5168%N;6192%N]));
 ((68,71),([3;7;7;7;7;7],All73,[771%N;5140%N;1283%N;2580%N;2563%N;1300%N;5123%N;788%N;6147%N;804%N;7%N;19%N;21%N;49%N;38%N;50%N;4864%N;3328%N;6400%N;3584%N;5632%N;773%N;1285%N;2565%N;5125%N;6149%N;801%N;1313%N;2593%N;5153%N;6177%N;786%N;1298%N;2578%N;5138%N;6162%N;6164%N;1316%N;2596%N;5156%N;6180%N]));
 ((69,70),([0;7;7;7;7;7],All73,[774%N;5160%N;1286%N;2600%N;1542%N;6184%N;2566%N;1320%N;5126%N;808%N;6150%N;788%N;778%N;5130%N;1290%N;2570%N;1546%N;6154%N;1300%N;2580%N;1556%N;6164%N;5140%N;1576%N;816%N;1328%N;1584%N;2608%N;5168%N;6192%N;12%N;38%N;26%N;50%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((70,70),([1;7;7;7;7;7],All73,[773%N;5144%N;1285%N;2584%N;1541%N;6168%N;2565%N;1304%N;5125%N;792%N;13%N;21%N;41%N;49%N;28%N;44%N;4864%N;3328%N;6400%N;3584%N;5632%N;6149%N;777%N;1289%N;1545%N;2569%N;5129%N;6153%N;804%N;1316%N;1572%N;2596%N;5156%N;6180%N;1560%N;816%N;1328%N;1584%N;2608%N;5168%N;6192%N]));
 ((70,70),([7;0;7;7;7;7],All73,[646%N;3112%N;1158%N;4648%N;4614%N;1192%N;3078%N;680%N;6150%N;688%N;38%N;26%N;50%N;28%N;44%N;1664%N;2688%N;5248%N;6272%N;3584%N;5632%N;650%N;1162%N;4618%N;3082%N;6154%N;652%N;1164%N;4620%N;3084%N;6156%N;660%N;1172%N;4628%N;3092%N;6164%N;6184%N;1200%N;4656%N;3120%N;6192%N]));
 ((60,70),([5;7;7;7;7;7],All73,[801%N;5153%N;1313%N;2593%N;1569%N;6177%N;774%N;5126%N;1286%N;2566%N;1542%N;6150%N;778%N;5130%N;1290%N;2570%N;1546%N;6154%N;780%N;5132%N;1292%N;2572%N;1548%N;6156%N;816%N;5168%N;1328%N;2608%N;1584%N;6192%N;17%N;7%N;11%N;13%N;22%N;26%N;28%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((62,70),([4;7;7;7;7;7],All73,[773%N;5125%N;1285%N;2565%N;1541%N;6149%N;801%N;5153%N;1313%N;2593%N;1569%N;6177%N;778%N;5130%N;1290%N;2570%N;1546%N;6154%N;802%N;5154%N;1314%N;2594%N;1570%N;6178%N;780%N;1292%N;1548%N;2572%N;5132%N;6156%N;3%N;13%N;41%N;38%N;44%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((62,70),([0;7;7;7;4;7],All73,[1074%N;1052%N;808%N;5160%N;1050%N;1304%N;1560%N;38%N;522%N;4106%N;546%N;4130%N;770%N;1282%N;1538%N;5122%N;44%N;524%N;4108%N;1284%N;1540%N;1312%N;1568%N;4864%N;5632%N]));
 ((65,70),([5;7;7;7;7;7],All73,[777%N;5129%N;1289%N;2569%N;1545%N;6153%N;785%N;5137%N;1297%N;2577%N;1553%N;6161%N;786%N;5138%N;1298%N;2578%N;1554%N;6162%N;804%N;5156%N;1316%N;2596%N;1572%N;6180%N;6%N;12%N;11%N;21%N;26%N;4864%N;3328%N;6400%N;3584%N;5632%N]))].

Definition fits71 i j t k C :=
 let g:=lhs73 i in let h:=rhs73 j t in let z:=load46 i j in
 match k with
 | All73 => clash_price46 g h C <? 25+z
 | Short73 => amount72 g h C <? z
 | Tiny73 => (14<=?z) && (amount72 g h C =? 0)
 | Rare73 => 34+amount72 g h C <? 25+z
 end.
Definition valid71 i j t k C := masks_ok73 (points_pair73 i t) C &&
 witness_test73 (lhs73 i) (rhs73 j t) k C (points_pair73 i t) && fits71 i j t k C.
Definition retest71 i j (z:plan73_type) :=
 let '(t,k,C):=z in
 if fits71 i j t k C then true else
 existsb (fun p=>let '((a,b),(u,l,D)):=p in
  if (a=?i)&&(b=?j)&&list_eq_dec49 u t then valid71 i j t l D else false) patches71.

Lemma certified71 i j t k C : check_plan73 i j (t,k,C)=true ->
 retest71 i j (t,k,C)=true -> exists l D,valid71 i j t l D=true.
Proof.
 intros V K. cbn [retest71] in K. destruct (fits71 i j t k C) eqn:H.
 - exists k,C. change (masks_ok73 (points_pair73 i t) C &&
   (amount72 (lhs73 i) (rhs73 j t) C <? target73 i j k) &&
   witness_test73 (lhs73 i) (rhs73 j t) k C (points_pair73 i t)=true) in V.
   unfold valid71;rewrite !andb_true_iff in *;tauto.
 - apply existsb_exists in K as ([[a b] [[u l] D]]&_&W).
   destruct ((a=?i)&&(b=?j)&&list_eq_dec49 u t);try discriminate. exists l,D;auto.
Qed.

Definition ready71 i j u :=
 exists p q t k C,
  reversible73 i p=true /\ reversible73 j q=true /\
  action73 p q t=u /\ clean_plan73 i j (t,k,C)=true /\ valid71 i j t k C=true.

Lemma via71 i j P Q Z :
 orbit_check73 i j P Q Z=true ->
 forallb (check_plan73 i j) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 j) Q=true ->
 forallb (clean_plan73 i j) Z=true ->
 forallb (retest71 i j) Z=true ->
 width73 j=6 -> forall t,matching73 i t -> ready71 i j t.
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

 destruct (certified71 _ _ _ _ _ (C _ J) (R _ J)) as (l&O&N).
 exists p,q,z,l,O;repeat split;auto;exact (K _ J).
Qed.

Theorem all_plans71 i j : In (i,j) kinds46 ->
 forall t,matching73 i t -> ready71 i j t.
Proof.
 intros H. cbn [kinds46 kinds73 In] in H.
 repeat (destruct H as [H|H];[inversion H;subst;clear H|]);try contradiction.
 - apply (via71 _ _ _ _ _ orbits46_70_71 finite46_70_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_59_71 finite73_59_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_60_71 finite73_60_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_61_71 finite73_61_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_62_71 finite73_62_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_63_71 finite73_63_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_64_71 finite73_64_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_65_71 finite73_65_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_66_71 finite73_66_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_67_70 finite73_67_70);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_67_71 finite73_67_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_68_70 finite73_68_70);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_68_71 finite73_68_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_69_70 finite73_69_70);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_69_71 finite73_69_71);vm_compute;reflexivity.
 - apply (via71 _ _ _ _ _ orbits73_70_70 finite73_70_70);vm_compute;reflexivity.
Qed.

Lemma cert79_at71 i t k C : checked79 i (t,k,C)=true ->
 retest71 i 70 (t,k,C)=true -> exists l D,valid71 i 70 t l D=true.
Proof.
 intros V K. cbn [retest71] in K. destruct (fits71 i 70 t k C) eqn:H.
 - exists k,C. cbn [checked79] in V. unfold valid71;rewrite !andb_true_iff in *;tauto.
 - apply existsb_exists in K as ([[a b] [[u l] D]]&_&W).
   destruct ((a=?i)&&(b=?70)&&list_eq_dec49 u t);try discriminate. exists l,D;auto.
Qed.

Lemma via79_at71 i P Q Z :
 orbit_check73 i 70 P Q Z=true ->
 forallb (checked79 i) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 70) Q=true ->
 forallb (clean_plan73 i 70) Z=true ->
 forallb (retest71 i 70) Z=true ->
 width73 70=6 -> forall t,matching73 i t -> ready71 i 70 t.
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
 destruct (cert79_at71 _ _ _ _ (C _ J) (R _ J)) as (l&O&N).
 exists p,q,z,l,O;repeat split;auto;exact (K _ J).
Qed.

Theorem covered79_at71 i : In i seven79 -> forall t,matching73 i t -> ready71 i 70 t.
Proof.
 intros H. cbn [seven79 In] in H.
 repeat (destruct H as [H|H];[subst i|]);try contradiction.
 - apply (via79_at71 _ _ _ _ orbits79_59 finite79_59);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_60 finite79_60);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_61 finite79_61);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_62 finite79_62);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_63 finite79_63);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_64 finite79_64);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_65 finite79_65);vm_compute;reflexivity.
 - apply (via79_at71 _ _ _ _ orbits79_66 finite79_66);vm_compute;reflexivity.
Qed.
