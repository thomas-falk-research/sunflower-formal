(** Every genuine normalized instance has a surviving path until
    the terminal obstruction. *)
Require Export RootAdd49.
From Sunflower Require Import CensusGen.
Import ListNotations. Local Open Scope nat_scope.

Definition task49 (r:list nat*nat) :=
 let t:=fst r in let m:=snd r in
 cg_nodupb t && containsb t root4 && negb (seteqf root4 t) &&
 (((length t=?2) && (m<=?3)) || ((length t=?3) && (m<=?1))).
Fixpoint valid49 (tasks:list (list nat*nat)) :=
 match tasks with
 | [] => true
 | (t,m)::ts => task49 (t,m) &&
    forallb (fun r=>negb (seteqf t (fst r))) ts && valid49 ts
 end.
Lemma valid_all49 : forallb (fun q=>forallb (fun H=>valid49 (plan49 (snd q) H))
 (subs_le 4 root4)) shapes49=true.
Proof. vm_compute;reflexivity. Qed.
Lemma valid_task49 t m : task49 (t,m)=true ->
 NoDup t /\ incl t root4 /\ ~SetEq root4 t /\ size49 t m.
Proof.
 unfold task49,size49;cbn [fst snd]. rewrite !andb_true_iff,orb_true_iff,
 !andb_true_iff,!Nat.eqb_eq,!Nat.leb_le,containsb_true_iff,negb_true_iff.
 intros (((A&B)&C)&D);split;[apply nodupb_NoDup,A|]. split;[exact B|].
 split;[intro E;apply seteqf_correct in E;congruence|exact D].
Qed.
Lemma tasks49 ts r : valid49 ts=true -> In r ts -> task49 r=true.
Proof.
 induction ts as [|[t m] ts IH];[intros _ []|]. cbn [valid49].
 rewrite !andb_true_iff. intros ((A&_)&G) [<-|I];auto.
Qed.

Definition remaining49 F R B (tasks:list (list nat*nat)) :=
 forall t m,In (t,m) tasks -> ct F R t=m /\ forall b,In b B -> ~traces49 t b.

Theorem walk_sound49 ts F R S n B :
 marked49 F R S -> length S=4 -> based49 F n B -> 4<=n -> valid49 ts=true ->
 remaining49 F R B ts -> walk49 S ts n B=true -> False.
Proof.
 revert F R n B. induction ts as [|[t m] ts IH];intros F R n B U W J N V D T.
 - exact (end_sound49 _ _ _ _ _ U J T).
 - cbn [valid49] in V. rewrite !andb_true_iff in V;destruct V as ((A&M)&Y).
   destruct (valid_task49 _ _ A) as (D1&D2&D3&D4).
   destruct (D t m (in_eq _ _)) as [L E].
   destruct (cell_shape49 _ _ _ _ (proj1 U) (proj1 (proj2 U)) (proj1 (proj2 (proj2 U))) D1 D4 L)
     as (P&Q&Z&H&X).
   destruct (compress49 _ _ _ N Q Z H) as (f&g&u&G&K&I&Perm).
   destruct (extend49 _ _ _ _ _ _ _ U J N G K) as (U1&J1&C).
   pose proof (map_bundle49 f _ _ _ _ X) as Map.
   assert (F1:map f t=t).
   { apply map_same49. intros i O;apply K. specialize (D2 i O);unfold root4 in D2;cbn in D2;lia. }
   rewrite F1 in Map.
   destruct (perm_bundle49 _ _ _ _ _ Perm Map) as (rows&R1&R2).
   destruct (base_bundle49 _ _ _ _ _ _ N D1 D2 D4 I R1) as (ND&BQ).
   set (n':=n+(points_needed49 t m-length u)).
   assert (J2:based49 (rmapF f F) n' B).
   { intros b b1;destruct (J1 _ b1) as (b2&b3&b4);split;[auto|split;auto].
     intros i O;unfold n';specialize (b4 _ O);lia. }
   destruct (add_ok49 _ _ _ _ _ _ U1 W J2 ND) as (B'&Y1&Y2&Y3).
   + intros b O;split;[apply R2,O|]. destruct (BQ _ O) as [P1 [P2 _]];split;auto.
   + intros x y O O1;apply (trace_diff49 t);[apply (BQ _ O)|apply E,O1].
   + apply (IH _ _ _ _ U1 W Y2 ltac:(unfold n';lia) Y).
     * intros a b O. destruct (D a b (in_cons _ _ _ O)) as [P1 P2].
       pose proof (valid_task49 _ _ (tasks49 _ _ Y O)) as (_&H1&_).
       split;[rewrite C;auto|]. intros w P3. apply Y3,in_app_iff in P3 as [P3|P3];[|apply P2,P3].
       rewrite forallb_forall in M;specialize (M _ O);cbn [fst] in M.
       rewrite negb_true_iff in M. intro H2.
       assert (Z1:SetEq t a) by (eapply SetEq_trans;[apply SetEq_sym;exact (proj2 (proj2 (BQ _ P3)))|exact H2]).
       apply seteqf_correct in Z1;congruence.
     * cbn [walk49] in T. unfold step49 in T. rewrite forallb_forall in T;specialize (T _ I).
       rewrite forallb_forall in T;specialize (T _ R1). rewrite Y1 in T;exact T.
Qed.
