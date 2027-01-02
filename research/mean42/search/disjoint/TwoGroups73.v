(** Exclude both complementary-pair demands with arbitrary outside labels.
    Here a and b are the two large singleton groups. *)
Require Export ApplyPlan73.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma identify73 K H : In K catalogue -> In H catalogue ->
 7<=length K -> length K<=length H -> length H<=10 ->
 (length K+length H=17 \/ length K+length H=18) ->
 exists i j,In (i,j) kinds73 /\ K=pick73 i /\ H=pick73 j.
Proof.
 assert (T:forallb (fun X=>forallb (fun Y=>
    if (7<=?length X)&&(length X<=?length Y)&&(length Y<=?10)&&
      ((length X+length Y=?17)||(length X+length Y=?18)) then
      existsb (fun z=> (if list_eq_dec N.eq_dec X (pick73 (fst z)) then true else false) &&
                      (if list_eq_dec N.eq_dec Y (pick73 (snd z)) then true else false)) kinds73
    else true) catalogue) catalogue=true) by (vm_compute;reflexivity).
 intros X Y A B C D. rewrite forallb_forall in T;specialize (T _ X).
 rewrite forallb_forall in T;specialize (T _ Y).
 assert (Q:(7<=?length K)&&(length K<=?length H)&&(length H<=?10)&&
      ((length K+length H=?17)||(length K+length H=?18))=true)
  by (rewrite !andb_true_iff,orb_true_iff,!Nat.leb_le,!Nat.eqb_eq;tauto).
 rewrite Q in T;apply existsb_exists in T as ([i j]&I&W).
 apply andb_true_iff in W as [G L]. cbn [fst snd] in G,L.
 destruct (list_eq_dec _ _ _) in G;try discriminate.
 destruct (list_eq_dec _ _ _) in L;try discriminate. exists i,j;auto.
Qed.

Lemma indices73 i j : In (i,j) kinds73 ->
 valid_index73 i /\ valid_index73 j /\ width73 j=6.
Proof.
 intro I. unfold valid_index73;rewrite !in_seq. cbn [kinds73 In] in I.
 repeat (destruct I as [I|I];[inversion I;subst;clear I|]);try contradiction.
 all:split;[lia|split;[lia|reflexivity]].
Qed.

Theorem two_groups73 F R a b c d : Regular 4 F -> length F=74 -> In R F ->
 length (Meeting R F)=47 -> Frame R a b c d ->
 7<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 ((s F R a+s F R b=17 /\ 15<=s F R c+s F R d+pair F R c d /\ 1<=pair F R c d) \/
  (s F R a+s F R b=18 /\ 14<=s F R c+s F R d+pair F R c d)) -> False.
Proof.
 intros U N I M H X Y Z V.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg a F U) (link_in _ _ _ I A)))
   as (K&CK&(g&h&G)&Ea).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg b F U) (link_in _ _ _ I B)))
   as (L&CL&(u&v&W)&Eb).
 change (length K=s F R a) in Ea. change (length L=s F R b) in Eb.
 destruct (identify73 _ _ CK CL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (i&j&J&->&->).
 destruct (indices73 _ _ J) as (VI&VJ&WJ).
 assert (S:matching73 i (overlap73 i h u)).
 { apply overlap_matching73.
   - intros x y D. apply (f_equal g) in D;rewrite !(proj1 (proj2 G)) in D;exact D.
   - intros x y D. apply (f_equal v) in D;rewrite !(proj1 W) in D;exact D. }
 destruct (ready_all73 i j J _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2).
 pose proof (assembled73 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VI VJ WJ G W P1 Q1 E C1) as T.
 pose proof (rest_partition49 _ _ _ _ _ H F).
 pose proof (meeting_disjoint_partition R F). unfold miss in *.
 refine (reject73 _ _ _ _ _ _ _ _ _ _ _ _ U I H X _ _ _ T C2).
 all:unfold target73,slim73;destruct (Nat.eqb_spec (length (pick73 i)+length (pick73 j)) 17);lia.
Qed.
