(** Prices for score 47 with only 22 disjoint rows.
    Rare traces are tested with the extra disjoint neighbor at the larger group. *)
Require Export ClashSound Reprice46.
Import ListNotations. Local Open Scope nat_scope.

Definition patches69 : list (nat*nat*plan73_type) := [
 ((59,71),([0;7;7;7;7;7],Tiny73,[]));
 ((59,71),([4;7;7;7;7;7],All73,[102%N;774%N;1286%N;2566%N;106%N;778%N;1290%N;2570%N;108%N;780%N;1292%N;2572%N;3%N;13%N;769%N;1281%N;2561%N;5121%N;6145%N;4864%N;3328%N;6400%N;3584%N;5632%N;5126%N;6150%N;5130%N;6154%N;5132%N;6156%N]));
 ((59,71),([1;5;6;7;7;7],All73,[6178%N;6192%N;5186%N;5200%N;3084%N;116%N;1076%N;2132%N;5140%N;2136%N;6164%N;1080%N;7172%N;120%N;7176%N;3120%N;4208%N;3152%N;17%N;13%N;97%N;1057%N;2113%N;5121%N;6145%N;28%N;5144%N;6168%N;3168%N]));
 ((59,71),([2;5;6;7;7;7],Short73,[3%N;17%N;26%N]));
 ((60,71),([0;7;7;7;7;7],Tiny73,[]));
 ((60,71),([5;7;7;7;7;7],All73,[801%N;5153%N;1313%N;2593%N;6177%N;774%N;1286%N;2566%N;5126%N;816%N;6150%N;1328%N;778%N;5130%N;1290%N;2570%N;6154%N;2608%N;780%N;5132%N;1292%N;2572%N;6156%N;5168%N;17%N;7%N;11%N;13%N;22%N;26%N;28%N;4864%N;3328%N;6400%N;3584%N;5632%N;6192%N]));
 ((60,71),([1;5;7;7;7;7],Short73,[17%N;13%N;28%N;6148%N;6152%N;3584%N;5632%N]));
 ((61,71),([5;7;7;7;7;7],Tiny73,[]));
 ((61,71),([1;5;7;7;7;7],Tiny73,[]));
 ((61,71),([4;5;7;7;7;7],Tiny73,[]));
 ((62,71),([1;7;7;7;7;7],Tiny73,[]));
 ((62,71),([2;7;7;7;7;7],Short73,[3%N;41%N;49%N;26%N;50%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((62,71),([4;7;7;7;7;7],All73,[773%N;5125%N;1285%N;2565%N;6149%N;801%N;1313%N;2593%N;5153%N;778%N;6177%N;1290%N;2570%N;5130%N;6154%N;802%N;1314%N;2594%N;5154%N;780%N;6178%N;1292%N;3%N;13%N;41%N;38%N;44%N;4864%N;3328%N;6400%N;3584%N;5632%N;2572%N;5132%N;6156%N]));
 ((64,71),([2;7;7;7;7;7],Tiny73,[]));
 ((64,71),([4;7;7;7;7;7],Short73,[12%N;7%N;11%N;41%N;38%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((65,71),([1;7;7;7;7;7],All73,[777%N;5129%N;1289%N;2569%N;6153%N;792%N;1304%N;2584%N;5144%N;816%N;6168%N;1328%N;12%N;21%N;41%N;49%N;772%N;1284%N;2564%N;5124%N;6148%N;4864%N;3328%N;6400%N;3584%N;5632%N;2608%N;5168%N;6192%N]));
 ((65,71),([2;7;7;7;7;7],Tiny73,[]));
 ((67,70),([1;7;7;7;7;7],Short73,[17%N;13%N;28%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((67,70),([7;0;7;7;7;7],Tiny73,[]));
 ((67,70),([0;5;7;7;7;7],Tiny73,[]));
 ((67,70),([1;5;7;7;7;7],Short73,[17%N;13%N;28%N;3584%N;5632%N]));
 ((67,70),([5;1;7;7;7;7],Short73,[17%N;13%N;28%N;3584%N;5632%N]));
 ((67,70),([0;7;5;7;7;7],Tiny73,[]));
 ((67,70),([0;7;7;7;5;7],Tiny73,[]));
 ((67,70),([5;7;7;7;6;7],Short73,[17%N;7%N;11%N;13%N;22%N;26%N;28%N;4864%N;5632%N]));
 ((67,70),([7;1;7;7;5;7],Short73,[17%N;13%N;28%N;1664%N;5248%N;5632%N]));
 ((67,70),([5;6;7;7;1;7],Short73,[17%N;13%N;28%N;5632%N]));
 ((67,70),([1;7;5;6;7;7],Short73,[17%N;13%N;28%N;6400%N]));
 ((67,70),([5;7;6;7;7;1],Short73,[17%N;13%N;28%N;3328%N]));
 ((67,71),([0;7;7;7;7;7],All73,[102%N;774%N;1286%N;2566%N;106%N;778%N;1290%N;2570%N;108%N;780%N;1292%N;2572%N;22%N;26%N;28%N;784%N;1296%N;2576%N;5136%N;6160%N;4864%N;3328%N;6400%N;3584%N;5632%N;5126%N;6150%N;5130%N;6154%N;5132%N;6156%N]));
 ((67,71),([1;5;7;7;7;7],Short73,[17%N;13%N;28%N;3584%N;5632%N]));
 ((67,71),([1;5;7;7;6;7],Short73,[17%N;13%N;28%N;5632%N]));
 ((68,70),([7;5;7;7;7;7],Tiny73,[]));
 ((68,70),([7;1;7;7;4;7],Tiny73,[]));
 ((68,70),([7;3;7;7;5;7],Tiny73,[]));
 ((68,71),([5;7;7;7;7;7],All73,[777%N;5129%N;1289%N;2569%N;6153%N;785%N;1297%N;2577%N;5137%N;774%N;6161%N;1286%N;2566%N;5126%N;6150%N;786%N;1298%N;2578%N;5138%N;780%N;6162%N;1292%N;2572%N;5132%N;7%N;11%N;19%N;13%N;21%N;26%N;28%N;4864%N;3328%N;6400%N;3584%N;5632%N;6156%N]));
 ((69,70),([4;7;7;7;7;7],Short73,[12%N;7%N;11%N;41%N;38%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((69,70),([7;0;7;7;7;7],All73,[646%N;3078%N;1158%N;4614%N;6150%N;660%N;650%N;3082%N;1162%N;4618%N;6154%N;1172%N;4628%N;3092%N;6164%N;680%N;1192%N;4648%N;3112%N;688%N;6184%N;1200%N;12%N;38%N;26%N;50%N;1664%N;2688%N;5248%N;6272%N;3584%N;5632%N;4656%N;3120%N;6192%N]));
 ((69,70),([7;2;7;7;7;7],Tiny73,[]));
 ((69,71),([0;7;7;7;7;7],Short73,[12%N;38%N;26%N;50%N;4864%N;3328%N;6400%N;3584%N;5632%N]));
 ((69,71),([2;7;7;7;7;7],All73,[771%N;5123%N;1283%N;2563%N;6147%N;785%N;1297%N;2577%N;5137%N;802%N;6161%N;1314%N;2594%N;5154%N;11%N;41%N;49%N;26%N;50%N;776%N;1288%N;2568%N;5128%N;6152%N;4864%N;3328%N;6400%N;3584%N;5632%N;6178%N]));
 ((70,70),([7;1;7;7;7;7],All73,[645%N;3077%N;1157%N;4613%N;6149%N;649%N;1161%N;4617%N;3081%N;676%N;6153%N;1188%N;4644%N;3108%N;6180%N;664%N;1176%N;4632%N;3096%N;688%N;6168%N;1200%N;4656%N;3120%N;13%N;21%N;41%N;49%N;28%N;44%N;1664%N;2688%N;5248%N;6272%N;3584%N;5632%N;6192%N]))].

Definition load69 i j := 32-(length (pick73 i)+length (pick73 j)).
Definition fits69 i j t k C :=
 let g:=lhs73 i in let h:=rhs73 j t in let z:=load69 i j in
 match k with
 | All73 => clash_price46 g h C <? 22+z
 | Short73 => amount72 g h C <? z
 | Tiny73 => slim73 i j && (amount72 g h C =? 0)
 | Rare73 => 33+amount72 g h C <? 22+z
 end.
Definition valid69 i j t k C := masks_ok73 (points_pair73 i t) C &&
 witness_test73 (lhs73 i) (rhs73 j t) k C (points_pair73 i t) && fits69 i j t k C.
Definition retest69 i j (z:plan73_type) :=
 let '(t,k,C):=z in
 if fits69 i j t k C then true else
 existsb (fun p=>let '((a,b),(u,l,D)):=p in
  if (a=?i)&&(b=?j)&&list_eq_dec49 u t then valid69 i j t l D else false) patches69.

Lemma certified69 i j t k C : check_plan73 i j (t,k,C)=true ->
 retest69 i j (t,k,C)=true -> exists l D,valid69 i j t l D=true.
Proof.
 intros V K. cbn [retest69] in K. destruct (fits69 i j t k C) eqn:H.
 - exists k,C. change (masks_ok73 (points_pair73 i t) C &&
   (amount72 (lhs73 i) (rhs73 j t) C <? target73 i j k) &&
   witness_test73 (lhs73 i) (rhs73 j t) k C (points_pair73 i t)=true) in V.
   unfold valid69;rewrite !andb_true_iff in *;tauto.
 - apply existsb_exists in K as ([[a b] [[u l] D]]&_&W).
   destruct ((a=?i)&&(b=?j)&&list_eq_dec49 u t);try discriminate. exists l,D;auto.
Qed.

Definition ready69 i j u :=
 exists p q t k C,
  reversible73 i p=true /\ reversible73 j q=true /\
  action73 p q t=u /\ clean_plan73 i j (t,k,C)=true /\ valid69 i j t k C=true.

Lemma via69 i j P Q Z :
 orbit_check73 i j P Q Z=true ->
 forallb (check_plan73 i j) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 j) Q=true ->
 forallb (clean_plan73 i j) Z=true ->
 forallb (retest69 i j) Z=true ->
 width73 j=6 -> forall t,matching73 i t -> ready69 i j t.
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

 destruct (certified69 _ _ _ _ _ (C _ J) (R _ J)) as (l&O&N).
 exists p,q,z,l,O;repeat split;auto;exact (K _ J).
Qed.

Theorem all_plans69 i j : In (i,j) kinds73 ->
 forall t,matching73 i t -> ready69 i j t.
Proof.
 intros H. cbn [kinds73 In] in H.
 repeat (destruct H as [H|H];[inversion H;subst;clear H|]);try contradiction.
 - apply (via69 _ _ _ _ _ orbits73_59_71 finite73_59_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_60_71 finite73_60_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_61_71 finite73_61_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_62_71 finite73_62_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_63_71 finite73_63_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_64_71 finite73_64_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_65_71 finite73_65_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_66_71 finite73_66_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_67_70 finite73_67_70);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_67_71 finite73_67_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_68_70 finite73_68_70);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_68_71 finite73_68_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_69_70 finite73_69_70);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_69_71 finite73_69_71);vm_compute;reflexivity.
 - apply (via69 _ _ _ _ _ orbits73_70_70 finite73_70_70);vm_compute;reflexivity.
Qed.
