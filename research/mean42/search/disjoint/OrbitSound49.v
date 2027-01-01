(** Every partial identification reaches a checked plan, modulo
    permutations preserving the two displayed triple systems. *)
From Coq Require Import List Arith NArith Bool Lia Permutation.
Require Export OrbitData49.
Import ListNotations. Local Open Scope nat_scope.

Definition matching49 (t:line49) :=
 length t=6 /\ (forall x,In x t -> x<=6) /\ NoDup (filter (fun x=>x<?6) t).

Lemma match_in49 t : matching49 t -> In t (partial49 6 six49).
Proof.
 intros (L&Q&N). replace 6 with (length t) at 1 by lia.
 assert (M:forall x,In x t -> x<6 -> In x six49).
 { intros x X B. change (In x (seq 0 6));apply in_seq;lia. }
 clear L. generalize dependent six49. induction t as [|x t IH];intros W M.
 - simpl;auto.
 - cbn [length partial49]. apply in_flat_map;exists x;split.
   + destruct (Nat.eq_dec x 6);[left;auto|right;apply M;[left;auto|specialize (Q x (in_eq _ _));lia]].
   + apply in_map. apply IH.
     * intros y Y. exact (Q y (in_cons _ _ _ Y)).
     * cbn [filter] in N. destruct (x<?6);[inversion N|];auto.
     * intros y Y E. apply in_in_remove;[|apply M;auto;right;auto].
       intro J;subst. cbn [filter] in N.
       rewrite (proj2 (Nat.ltb_lt _ _) E) in N. inversion N as [|? ? D B];subst.
       apply D,filter_In;split;auto. apply Nat.ltb_lt;auto.
Qed.

Lemma branch_spec49 x y V : In y (branch49 x V) <->
 exists z,In z V /\ hd 7 z=x /\ tl z=y.
Proof.
 unfold branch49;rewrite in_map_iff. split.
 - intros (z&E&J). apply filter_In in J as (J&H). apply Nat.eqb_eq in H;eauto.
 - intros (z&J&H&E). exists z;split;auto. apply filter_In;split;auto;apply Nat.eqb_eq;auto.
Qed.
Lemma cover_sound49 n W V : covered49 n W V=true ->
 (forall v,In v V -> length v=n) ->
 forall t,In t W -> length t=n -> (forall x,In x t -> x<=6) -> In t V.
Proof.
 revert W V. induction n as [|n IH];intros [|w W] V C H t I L K;try contradiction.
 - destruct t;[|discriminate]. destruct V as [|v V];[discriminate|].
   specialize (H v (in_eq _ _));destruct v;[left;auto|discriminate].
 - destruct t as [|x t];[discriminate|].
   assert (E:In x (6::six49)).
   { specialize (K x (in_eq _ _)).
     destruct (Nat.eq_dec x 6) as [->|Y];[left;auto|right;change (In x (seq 0 6));apply in_seq;lia]. }
   change (forallb (fun x=>covered49 n (branch49 x (w::W)) (branch49 x V)) (6::six49)=true) in C.
   rewrite forallb_forall in C;specialize (C _ E).
   assert (M:forall v,In v (branch49 x V) -> length v=n).
   { intros v J;apply branch_spec49 in J as (u&J&_&<-);specialize (H u J);destruct u;cbn in *;lia. }
   assert (B:In t (branch49 x (w::W))) by (apply branch_spec49;exists (x::t);auto).
   pose proof (IH _ _ C M t B ltac:(cbn in L;lia) ltac:(intros;apply K;right;auto)) as A.
   apply branch_spec49 in A as (z&J&D&T);specialize (H z J);destruct z;[discriminate|].
   cbn in D,T;subst;auto.
Qed.

Definition located49 i j t :=
 exists p q z,perm_ok49 i p=true /\ perm_ok49 j q=true /\
   action49 p q (fst (fst z))=t /\ check_plan49 i j z=true /\
   matching49 (fst (fst z)).
Definition matchingb49 t := (length t=?6) &&
 forallb (fun x=>x<=?6) t &&
 let L:=filter (fun x=>x<?6) t in (length (nodup Nat.eq_dec L)=?length L).
Lemma matching_ok49 t : matchingb49 t=true -> matching49 t.
Proof.
 unfold matchingb49;cbv zeta. rewrite !andb_true_iff,!Nat.eqb_eq,forallb_forall.
 intros ((L&V)&N). split;auto. split;[intros;apply Nat.leb_le,V;auto|].
 remember (filter _ t) as M. apply (Permutation_NoDup (l:=nodup Nat.eq_dec M));[|apply NoDup_nodup].
 apply NoDup_Permutation_bis;[apply NoDup_nodup|lia|].
 intros y Y;apply nodup_In in Y;auto.
Qed.

Theorem via_orbit49 i j P Q Z :
 orbit_check49 i j P Q Z=true ->
 forallb (check_plan49 i j) Z=true ->
 forallb (fun z=>matchingb49 (fst (fst z))) Z=true ->
 forall t,matching49 t -> located49 i j t.
Proof.
 unfold orbit_check49. rewrite !andb_true_iff,!forallb_forall.
 intros ((A&B)&H) C D t M.
 assert (V:forall v,In v (flat_map (spread49 P Q) Z) -> length v=6).
 { intros v I. apply in_flat_map in I as (z&_&I).
   apply in_flat_map in I as (p&_&I). apply in_map_iff in I as (q&<-&J).
   specialize (B q J);unfold perm_ok49 in B;rewrite !andb_true_iff in B.
   unfold action49;rewrite map_length. apply Nat.eqb_eq;tauto. }
 pose proof (cover_sound49 _ _ _ H V _ (match_in49 _ M) (proj1 M) (proj1 (proj2 M))) as I.
 apply in_flat_map in I as (z&J&I).
 apply in_flat_map in I as (p&K&I). apply in_map_iff in I as (q&E&L).
 exists p,q,z;split;[auto|]. split;[auto|]. split;[auto|].
 split;[auto|apply matching_ok49,D,J].
Qed.

Theorem all_matchings49 i j : (i=true -> j=true) ->
 forall t,matching49 t -> located49 i j t.
Proof.
 destruct i,j;intro M.
 - apply (via_orbit49 _ _ _ _ _ orbits10_10 finite10_10);vm_compute;reflexivity.
 - discriminate (M eq_refl).
 - apply (via_orbit49 _ _ _ _ _ orbits9_10 finite9_10);vm_compute;reflexivity.
 - apply (via_orbit49 _ _ _ _ _ orbits9_9 finite9_9);vm_compute;reflexivity.
Qed.
