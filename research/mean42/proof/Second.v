(** The degree-15 extension requires a second split neighbour. *)
Require Export Obstruction SecondCert.
Import ListNotations. Local Open Scope nat_scope.

Lemma second_slot F R x a b c w v : Regular 4 F -> In R F -> Frame R x a b c ->
 splitb F a=true -> tone F R x=[w] ->
 demand (Lx x F) [b;a;c;w;v] (4,[1;3]) (pair F R x a).
Proof.
 intros G I H E W. frame_split H.
 pose proof (proj1 (tone_row F R x w G I ltac:(apply inside;auto) W)) as O.
 unfold pair.
 apply trace_demand;[auto|left;auto|]. intros A J.
 destruct (Force.double _ _ _ _ _ J) as (_&X&B&K).
 assert (P:In w A).
 { apply (edge_force _ _ _ _ _ _ _ G I (frame_bacd _ _ _ _ _ H)
     (valid_split F R a I ltac:(apply inside;auto) E) W).
   apply cell_in in J as [J T]. apply cell_in. split;auto.
   eapply SetEq_trans;[exact T|split;unfold Subset;cbn;intuition]. }
 unfold Packing.matches. split;[cbn;lia|]. split;[repeat constructor;cbn;intuition congruence|].
 split;[intros t [<-|[<-|[]]];lia|].
 assert (Nb:~In b A) by (intro Z;destruct (K b ltac:(apply inside;auto) Z);congruence).
 assert (Nc:~In c A) by (intro Z;destruct (K c ltac:(apply inside;auto) Z);congruence).
 assert (w<>x) by (intro Z;apply O;apply inside;auto).
 intros i L. destruct i as [|[|[|[|i]]]];try lia;cbn [nth];rewrite in_strip;cbn [In];intuition congruence.
Qed.

Lemma second_reject r s i j u :
 r<=1 -> s<=1 -> 2<=i<=3 -> j<=3 -> u<=3 -> 8<=2+r+s+i+j+u ->
 second_test r s i j u (15-(2+r+s+i+j+u))=true.
Proof.
 intros A B C D E H.
 pose proof (two_bits second_sweep r s no_failed_15 A B) as P.
 unfold second_sweep in P. rewrite forallb_forall in P.
 specialize (P i ltac:(cbn;lia)). rewrite forallb_forall in P.
 specialize (P j ltac:(apply in_seq;lia)). rewrite forallb_forall in P.
 specialize (P u ltac:(apply in_seq;lia)). cbv zeta in P.
 rewrite (proj2 (Nat.leb_le _ _) H) in P;exact P.
Qed.

Theorem second_obstruction F R x a b c w v : Regular 4 F -> In R F ->
 Frame R x a b c -> Energy.deg F x=15%Z ->
 tone F R x=[w] -> tone F R a=[v] -> w<>v -> splitb F a=true -> splitb F b=true ->
 pair F R x a<=1.
Proof.
 intros G I H S W V N E E2. destruct (le_dec (pair F R x a) 1);auto. exfalso.
 frame_split H.
 assert (X:In x R) by (apply inside;auto).
 assert (A:In a R) by (apply inside;auto).
 assert (B:In b R) by (apply inside;auto).
 assert (C:In c R) by (apply inside;auto).
 pose proof (proj1 (tone_row _ _ _ _ G I X W)) as OW.
 pose proof (proj1 (tone_row _ _ _ _ G I A V)) as OV.
 set (D:=[a;b;c;w;v]).
 assert (ND:NoDup D) by (unfold D;repeat constructor;cbn;intuition congruence).
 assert (K:stored (Lx x F) D [7;22]%N).
 { apply (seeds F R x a b c v D 4 G I H V ND).
   intros i q [P|[P|[P|[P|[]]]]];inversion P;subst;unfold D;cbn;split;auto;lia. }
 assert (L:s F R x<=7).
 { destruct (le_dec 8 (s F R x)) as [T|];[|lia].
   pose proof (local_consistent _ _ _ _ _ _ G I H T) as U.
   unfold consistent,edge_ok,distinct_forces,pigment in U.
   rewrite E,W,V in U.
   assert (eq0:forall p,ne0 (rowmask [p])=true).
   { intro p. unfold ne0. apply negb_true_iff,N.eqb_neq.
     change (rowmask [p]<>rowmask []). rewrite <- SetEq_mask. intros [J _]. exact (J p (in_eq _ _)). }
   assert (Z:N.eqb (rowmask [v]) (rowmask [w])=false).
   { apply N.eqb_neq. rewrite <- SetEq_mask. intros [J _]. apply N.
     destruct (J v (in_eq _ _)) as [Q|[]];auto. }
   rewrite !eq0,Z in U. cbn [negb andb] in U.
   rewrite !andb_true_iff in U. destruct U as [[U _] _]. apply Nat.leb_le in U;lia. }
 pose proof (k_count _ _ _ _ _ _ G I H) as M.
 pose proof (tone_size _ _ _ G I A) as T. rewrite V in T. cbn [length] in T.
 pose proof (dec_sum (strip x R) (Lx x F)) as Y.
 change (s F R x + k F R x=length (Lx x F)) in Y. rewrite Lx_eq,map_length in Y.
 unfold Energy.deg,mass in S.
 pose proof (pair_cap _ _ _ _ G I X A ltac:(congruence)) as PA.
 pose proof (pair_cap _ _ _ _ G I X B ltac:(congruence)) as PB.
 pose proof (pair_cap _ _ _ _ G I X C ltac:(congruence)) as PC.
 pose proof (second_reject _ _ _ _ _ (ht_cap _ _ _ G I B) (ht_cap _ _ _ G I C)
    (conj (ltac:(lia):2<=pair F R x a) PA) PB PC ltac:(lia)) as Q.
 replace (15-(2+ht F R b+ht F R c+pair F R x a+pair F R x b+pair F R x c)) with (s F R x) in Q by lia.
 destruct (root_cells _ _ _ _ _ _ [w;v] G H) as (P1&P2&_&_&P5&P6).
 pose proof (forced_slot _ _ _ _ _ _ _ v G I H E W) as P3.
 pose proof (second_slot _ _ _ _ _ _ _ v G I (frame_acbd _ _ _ _ _ H) E2 W) as P4.
 pose proof (Lx_reg x _ G) as U.
 assert (Z:continues (Lx x F) D stop) by (intros D' K' J J1 J2;reflexivity).
 pose proof (take_slot _ _ _ _ _ U P1 (take_slot _ _ _ _ _ U P2
   (take_slot _ _ _ _ _ U P3 (take_slot _ _ _ _ _ U P4 (take_slot _ _ _ _ _ U P5
   (take_slot _ _ _ _ _ U P6 Z)))))) as Check.
 specialize (Check D _ (more D) ND K). unfold second_test in Q. change (length D) with 5 in Check. exact (Bool.diff_true_false (eq_trans (eq_sym Q) Check)).
Qed.

Lemma second_edge F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 Energy.deg F x=15%Z -> splitb F a=true -> splitb F b=true ->
 edge_ok (pigment F R x) (pigment F R a) (pair F R x a)=true.
Proof.
 intros G I H S E E2. unfold edge_ok,distinct_forces. frame_split H.
 destruct (_ && _)%bool eqn:Q;auto. apply Nat.leb_le.
 rewrite !andb_true_iff,negb_true_iff in Q. destruct Q as [[A B] C].
 destruct (alive F R a G I ltac:(apply inside;auto) A) as (v&V&_).
 destruct (alive F R x G I ltac:(apply inside;auto) B) as (w&W&_).
 eapply second_obstruction;[exact G|exact I|exact H|exact S|exact W|exact V| |exact E|exact E2].
 intro L. apply (diff_tone _ _ _ _ _ _ V W C);auto.
Qed.

Print Assumptions second_obstruction.
