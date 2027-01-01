(** The ordinary complete Wagner blow-up condition. Classes are nonempty.
    Consecutive and opposite positions are joined by all disjoint edges.
    Each of the eight other maximal independent sets is intersecting. *)
Require Export PairLock WTable.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition sep77 A B := Disjoint (points A) (points B).
Definition arc77 A B C E F :=
 A<>[] /\ sep77 A B /\ sep77 A E /\ Intersecting (A++C++F).
Definition ring77 L A B C D E F G H :=
 Permutation L (A++B++C++D++E++F++G++H) /\
 arc77 A B C E F /\ arc77 B C D F G /\ arc77 C D E G H /\ arc77 D E F H A /\
 arc77 E F G A B /\ arc77 F G H B C /\ arc77 G H A C D /\ arc77 H A B D E.

Lemma shift77 L A B C D E F G H : ring77 L A B C D E F G H -> ring77 L B C D E F G H A.
Proof.
 intros (P&I&J&K&M&N&O&Q&R). unfold ring77;split;[|auto 9].
 eapply Permutation_trans;[exact P|].
 apply Permutation_trans with ((B++C++D++E++F++G++H)++A).
 - apply Permutation_app_comm.
 - rewrite <-!app_assoc;reflexivity.
Qed.

Lemma triple77 L A B C D E F G H : Regular 4 L -> ring77 L A B C D E F G H ->
 joined80 A (C++F).
Proof.
 intros U (P&(_&_&_&I)&_).
 assert (T:Permutation L ((A++C++F)++B++D++E++G++H)).
 { eapply Permutation_trans;[exact P|]. rewrite <-!app_assoc. apply Permutation_app_head.
   eapply Permutation_trans;[apply Permutation_app_swap_app|]. apply Permutation_app_head.
   rewrite (app_assoc D E (F++G++H)), (app_assoc B (D++E) (F++G++H)).
   eapply Permutation_trans;[apply Permutation_app_swap_app|].
   rewrite <-!app_assoc;reflexivity. }
 split;auto. eapply (reg_sub _ _ _ U).
 - eapply NoDup_app_remove_r;apply (Permutation_NoDup T),simple,U.
 - intros x X;apply (Permutation_in _ (Permutation_sym T)),in_app_iff;auto.
Qed.
Lemma circle_join77 X Y Z : joined80 X (Y++Z) -> joined80 Y (Z++X).
Proof.
 intros [U I]. assert (P:Permutation (X++Y++Z) (Y++Z++X)) by apply Permutation_app_rot.
 split.
 - eapply (reg_sub _ _ _ U);[apply (Permutation_NoDup P),simple,U|].
   intros x V;apply (Permutation_in _ (Permutation_sym P));auto.
 - intros x y A B;apply I;apply (Permutation_in _ (Permutation_sym P));auto.
Qed.
Lemma part_join77 X Y Z : joined80 X (Y++Z) -> joined80 X Y.
Proof.
 intro J. apply (keep80 _ _ _ _ J (self79 _ (left80 _ _ J))).
 split.
 - eapply NoDup_app_remove_r;apply simple,(left80 _ _ (rev80 _ _ J)).
 - intros y V;apply in_app_iff;auto.
Qed.
Lemma sep_rev77 X Y : sep77 X Y -> sep77 Y X.
Proof. intro;apply Disjoint_sym;auto. Qed.
Lemma sep_cat77 X Y Z : sep77 X Y -> sep77 X Z -> sep77 X (Y++Z).
Proof.
 intros H K t A B. apply in_points in B as (r&R&T);apply in_app_iff in R as [R|R];
 [apply (H t A)|apply (K t A)];apply in_points;exists r;auto.
Qed.

Definition wing77 A B C D E F G H :=
 A<>[] /\ sep77 A B /\ sep77 A E /\ sep77 A H /\
 joined80 A (C++F) /\ joined80 A (D++G).
Lemma wings77 L A B C D E F G H : Regular 4 L -> ring77 L A B C D E F G H ->
 wing77 A B C D E F G H.
Proof.
 intros U P. pose proof (triple77 _ _ _ _ _ _ _ _ _ U P) as T.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ P) as P1.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (shift77 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (circle_join77 _ _ _ (triple77 _ _ _ _ _ _ _ _ _ U P6)) as S.
 destruct P as (_&(I&J&K&_)&_&_&_&_&_&_&(_&Q&_)).
 unfold wing77;auto 8 using sep_rev77.
Qed.

Definition bands77 A B C D E F G H :=
 wing77 A B C D E F G H /\ wing77 B C D E F G H A /\
 wing77 C D E F G H A B /\ wing77 D E F G H A B C /\
 wing77 E F G H A B C D /\ wing77 F G H A B C D E /\
 wing77 G H A B C D E F /\ wing77 H A B C D E F G.

Lemma turn77 A B C D E F G H : bands77 A B C D E F G H -> bands77 B C D E F G H A.
Proof. intros (I&J&K&M&N&O&Q&R);unfold bands77;auto 9. Qed.
Lemma get_bands77 L A B C D E F G H : Regular 4 L -> ring77 L A B C D E F G H ->
 bands77 A B C D E F G H.
Proof.
 intros U P. unfold bands77.
 do 7 (split;[apply (wings77 _ _ _ _ _ _ _ _ _ U P)|apply shift77 in P]).
 apply (wings77 _ _ _ _ _ _ _ _ _ U P).
Qed.

Ltac unfold_bands77 R :=
 unfold bands77,wing77 in R;
 destruct R as ((na&ab&ae&ah&acf&adg)&(nb&bc&bf&ba&bdg&beh)&
 (nc&cd&cg&cb&ceh&cfa)&(nd&de&dh&dc&dfa&dgb)&
 (ne&ef&ea&ed&egb&ehc)&(nf&fg&fb&fe&fhc&fad)&
 (ng&gh&gc&gf&gad&gbe)&(nh&ha&hd&hg&hbe&hcf)).

Local Open Scope Z_scope.
Lemma edge_bond77 A B C D E F G H : bands77 A B C D E F G H ->
 strong77 (mass A) (mass B) (mass C) (mass D) (mass E) (mass F) (mass G) (mass H)=true ->
 ~ ~bond77 A C.
Proof.
 intros R L;unfold_bands77 R.
 unfold strong77,wide77,mass,row in L;rewrite !andb_true_iff,!Z.leb_le in L.
 apply force_bond77;[| |lia].
 - unfold locked77. split;[lia|]. split;[apply (part_join77 _ _ _ acf)|]. split.
   + apply (cut_trace77 _ _ _ ceh);[rewrite app_length;lia|].
     apply sep_rev77,sep_cat77;auto.
   + exists G. split;auto. split;[apply rev80,(part_join77 _ _ _ gad)|]. split;auto.
     apply (cut_trace77 _ _ _ gbe);[rewrite app_length;lia|]. apply sep_rev77,sep_cat77;auto.
 - unfold locked77. split;[lia|]. split;[apply rev80,(part_join77 _ _ _ acf)|]. split.
   + apply (cut_trace77 _ _ _ adg);[rewrite app_length;lia|].
     apply sep_rev77,sep_cat77;auto.
   + exists E. split;auto. split;[apply (part_join77 _ _ _ ceh)|]. split;auto.
     apply (cut_trace77 _ _ _ egb);[rewrite app_length;lia|]. apply sep_rev77,sep_cat77;auto.
Qed.

Lemma pattern_impossible77 A B C D E F G H : bands77 A B C D E F G H ->
 pattern77 (mass A) (mass B) (mass C) (mass D) (mass E) (mass F) (mass G) (mass H)=true ->
 False.
Proof.
 intros R L. pose proof (turn77 _ _ _ _ _ _ _ _ R) as R1.
 pose proof (turn77 _ _ _ _ _ _ _ _ R1) as R2. pose proof (turn77 _ _ _ _ _ _ _ _ R2) as R3.
 pose proof (turn77 _ _ _ _ _ _ _ _ R3) as R4. pose proof (turn77 _ _ _ _ _ _ _ _ R4) as R5.
 pose proof (turn77 _ _ _ _ _ _ _ _ R5) as R6. clear R1 R2 R3 R4 R5.
 unfold pattern77 in L;rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le in L.
 destruct L as [[[M [N|N]]|((G1&H1)&[(S&T)|(S&T)])]|Q].
 - apply (edge_bond77 _ _ _ _ _ _ _ _ R M). unfold_bands77 R.
   apply (no_big_bond77 _ _ (part_join77 _ _ _ acf));unfold mass,row in *;lia.
 - apply (edge_bond77 _ _ _ _ _ _ _ _ R M);intro I.
   apply (edge_bond77 _ _ _ _ _ _ _ _ R6 N). intro J. unfold_bands77 R.
   refine (no_double_bond77 _ _ _ (left80 _ _ acf) _ nc ng cg I J).
   unfold strong77,wide77,mass,row in M;rewrite !andb_true_iff,!Z.leb_le in M;lia.
 - unfold_bands77 R. apply (no_path_ge11 _ _ _ _ gad (rev80 _ _ fad) (part_join77 _ _ _ fhc));
     try (unfold mass,row in *;rewrite ?app_length;lia).
   + exact gf.
   + apply sep_cat77;auto.
 - unfold_bands77 R. apply (no_path_ge11 _ _ _ _ (part_join77 _ _ _ gad) acf (rev80 _ _ hcf));
     try (unfold mass,row in *;rewrite ?app_length;lia).
   + apply sep_cat77;auto.
   + exact ha.
 - unfold_bands77 R.
   refine (universal_relay C D E F G H (F++A) (B++E)
    (rev80 _ _ (part_join77 _ _ _ ceh)) cfa (rev80 _ _ dfa)
    (part_join77 _ _ _ fhc) hbe (rev80 _ _ gbe)
    (rev80 _ _ (part_join77 _ _ _ dgb)) (part_join77 _ _ _ egb) (rev80 _ _ (part_join77 _ _ _ dfa))
    _ _ _ _ _ _ _ _ (sep_cat77 _ _ _ ef ea) dc (sep_cat77 _ _ _ fb fe) gh cg ed hd fg);
     unfold mass,row in *;rewrite ?app_length;lia.
Qed.
