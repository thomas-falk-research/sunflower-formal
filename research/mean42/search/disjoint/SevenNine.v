(** The load from a pair of singleton groups of sizes seven and nine. *)
Require Export ClashData ClashSound.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition reached79 i u :=
 exists p q t k C,
  reversible73 i p=true /\ reversible73 70 q=true /\
  action73 p q t=u /\ clean_plan73 i 70 (t,k,C)=true /\ checked79 i (t,k,C)=true.
Lemma via79 i P Q Z :
 orbit_check73 i 70 P Q Z=true ->
 forallb (checked79 i) Z=true ->
 forallb (reversible73 i) P=true ->
 forallb (reversible73 70) Q=true ->
 forallb (clean_plan73 i 70) Z=true ->
 width73 70=6 -> forall t,matching73 i t -> reached79 i t.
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

Definition seven79 : list nat := [59;60;61;62;63;64;65;66].
Theorem covered79 i : In i seven79 -> forall t,matching73 i t -> reached79 i t.
Proof.
 intros H. cbn [seven79 In] in H.
 repeat (destruct H as [H|H];[subst i|]);try contradiction.
 - apply (via79 _ _ _ _ orbits79_59 finite79_59);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_60 finite79_60);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_61 finite79_61);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_62 finite79_62);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_63 finite79_63);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_64 finite79_64);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_65 finite79_65);vm_compute;reflexivity.
 - apply (via79 _ _ _ _ orbits79_66 finite79_66);vm_compute;reflexivity.
Qed.


Lemma catalog79 K H : In K catalogue -> In H catalogue -> length K=7 -> length H=9 ->
 exists i,In i seven79 /\ K=pick73 i /\ H=pick73 70.
Proof.
 assert (T:forallb (fun X=>forallb (fun Y=>
    if (length X=?7)&&(length Y=?9) then
      existsb (fun i=> (if list_eq_dec N.eq_dec X (pick73 i) then true else false) &&
                      (if list_eq_dec N.eq_dec Y (pick73 70) then true else false)) seven79
    else true) catalogue) catalogue=true) by (vm_compute;reflexivity).
 intros X Y A B. rewrite forallb_forall in T;specialize (T _ X).
 rewrite forallb_forall in T;specialize (T _ Y).
 rewrite A,B in T. apply existsb_exists in T as (i&I&W).
 apply andb_true_iff in W as [G L].
 destruct (list_eq_dec _ _ _) in G;try discriminate.
 destruct (list_eq_dec _ _ _) in L;try discriminate. exists i;auto.
Qed.
Theorem reject79 F R a b c d i t k C f :
 Regular 4 F -> In R F -> Frame R a b c d -> 7<=s F R a ->
 41<=length (rest49 F a b) ->
 15<=s F R c+s F R d+pair F R c d ->
 1<=pair F R c d ->
 linked73 F R a b i 70 t f ->
 checked79 i (t,k,C)=true -> False.
Proof.
 intros U R1 D1 XA N1 Y1 T1 (J&G&H&J1) V.
 destruct (frame_facts _ _ _ _ _ D1) as (E&_&_&_&_&_&O).
 assert (A:In a R) by (apply O;auto). assert (B:In b R) by (apply O;auto).
 set (L:=points_pair73 i t) in *.
 cbn [checked79] in V;rewrite !andb_true_iff in V;destruct V as ((M&N)&K).
 unfold price_test46,amount72 in N.
 set (n:=fold_right Nat.add 0 (map (pay_pair73 (lhs73 i) (rhs73 70 t)) C)) in *.
 pose proof (apply_paid73 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as P.
 assert (D2:NoDup (rest49 F a b)) by (apply NoDup_filter,simple,U).
 assert (Pay:forall X,NoDup X -> incl X (rest49 F a b) ->
   (forall W,In W X -> applies73 k (project73 f L W)=true) -> length X<=n).
 { intros X DX IX S. apply (paid_bound49 _ _ _ _ _ U A B E DX IX).
   apply P;auto. }
 destruct k.
 - apply Nat.ltb_lt in N. pose proof (clash_bound79 _ _ _ _ _ _ _ _ _ U R1 A B E J G H M K _ N);lia.
 - apply Nat.ltb_lt in N.
   assert (V:length (Meeting R (rest49 F a b))<=n).
   { apply Pay;[apply NoDup_filter,D2|intros w I;apply filter_In in I;tauto|].
     intros w I;apply in_Meeting in I as (I&T). apply in_rest49 in I as (I&_).
     destruct J as (Q&D&W&Z). apply Nat.leb_le,(full_project73 _ _ _ R);auto.
     exact (proj1 (member_size _ _ U _ I)). }
   rewrite (meet_rest49 _ _ _ _ _ _ D1) in V;lia.
 - assert (V:length (Meeting (rmap f L) (rest49 F a b))<=n).
   { apply Pay;[apply NoDup_filter,D2|intros w I;apply filter_In in I;tauto|].
     intros w I;apply in_Meeting in I as (_&T);apply meets_project73,T. }
   destruct (one_single73 _ _ _ _ XA J1) as (X&IX&L1).
   pose proof (two_group34 _ _ b _ _ [] U IX L1 (NoDup_nil _) (incl_nil_l _) ltac:(contradiction)) as Z.
   change (length (rest49 F a b)+0<=34+length (Meeting (rmap f L) (rest49 F a b))) in Z.
   apply Nat.ltb_lt in N;lia.
 - apply Nat.ltb_lt in N.
   destruct (pair_project73 _ _ _ _ _ _ _ _ U D1 J) as (I&Y).
   assert (V:length (cell F R [c;d])<=n).
   { apply Pay;[apply NoDup_filter,simple,U|auto|].
     intros w R2;apply Nat.leb_le,Y,R2. }
   unfold pair,ct in T1;lia.
Qed.


Theorem seven_nine46 F R a b c d : Regular 4 F -> length F=72 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 s F R a=7 -> s F R b=9 ->
 15<=s F R c+s F R d+pair F R c d -> 1<=pair F R c d -> False.
Proof.
 intros U N I M H X Y V T0.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg a F U) (link_in _ _ _ I A)))
   as (K&CK&(g&h&G)&Ea).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg b F U) (link_in _ _ _ I B)))
   as (L&CL&(u&v&W)&Eb).
 change (length K=s F R a) in Ea. change (length L=s F R b) in Eb.

 destruct (catalog79 _ _ CK CL ltac:(lia) ltac:(lia)) as (i&J&->&->).
 assert (VI:valid_index73 i).
 { unfold valid_index73;rewrite in_seq;cbn [seven79 In] in J;lia. }
 assert (VJ:valid_index73 70) by (unfold valid_index73;rewrite in_seq;lia).
 assert (S:matching73 i (overlap73 i h u)).
 { apply overlap_matching73.
   - intros x y D. apply (f_equal g) in D;rewrite !(proj1 (proj2 G)) in D;exact D.
   - intros x y D. apply (f_equal v) in D;rewrite !(proj1 W) in D;exact D. }
 destruct (covered79 i J _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2).
 pose proof (assembled73 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VI VJ eq_refl G W P1 Q1 E C1) as T.
 pose proof (rest_partition49 _ _ _ _ _ H F).
 pose proof (meeting_disjoint_partition R F). unfold miss in *.
 refine (reject79 _ _ _ _ _ _ _ _ _ _ _ U I H ltac:(lia) _ V T0 T C2);lia.
Qed.
