Require Export PathGroups.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition five_groups F A B C D E :=
 Permutation F (A++B++C++D++E) /\
 Intersecting (A++B) /\ Intersecting (B++C) /\ Intersecting (C++D) /\
 Intersecting (D++E) /\ Intersecting (E++A) /\
 A<>[] /\ B<>[] /\ C<>[] /\ D<>[] /\ E<>[].
Lemma spin80 F A B C D E : five_groups F A B C D E -> five_groups F B C D E A.
Proof.
 intros (P&Q&R&S&T&V&A1&B1&C1&D1&E1).
 split;[|repeat apply conj;auto].
 eapply Permutation_trans;[exact P|].
 rewrite !app_assoc. rewrite <-!app_assoc. rewrite (app_assoc D E A),(app_assoc C (D++E) A),(app_assoc B (C++D++E) A).
 apply Permutation_app_comm.
Qed.
Lemma partition80 F a b c d e : large80 F -> circuit F a b c d e ->
 Permutation F (group F c d++group F d e++group F e a++group F a b++group F b c).
Proof.
 intros U P. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 assert (W:forall v,In v F ->
   (if col80 F c d v then 1 else 0)+(if col80 F d e v then 1 else 0)+
   (if col80 F e a v then 1 else 0)+(if col80 F a b v then 1 else 0)+
   (if col80 F b c v then 1 else 0)=1).
 { intros v V. pose proof (htotal _ _ _ _ _ _ _ U P V) as L.
   destruct P as (_&ac&bd&ce&da&eb).
   pose proof (hconf _ _ _ _ U A C V ac);pose proof (hconf _ _ _ _ U B D V bd);
   pose proof (hconf _ _ _ _ U C E V ce);pose proof (hconf _ _ _ _ U D A V da);
   pose proof (hconf _ _ _ _ U E B V eb).
   unfold col80. unfold Pentagon.bit in *.
   destruct (hb F a v),(hb F b v),(hb F c v),(hb F d v),(hb F e v);simpl in *;lia. }
 apply (Permutation_count_occ (list_eq_dec Nat.eq_dec)). intro x.
 rewrite !count_occ_app. unfold group. generalize (incl_refl F).
 generalize F at 1 3 5 7 9 11 13. intro L.
 induction L as [|v L IH];intro I;[reflexivity|].
 specialize (IH (fun y Y=>I y (or_intror Y))). specialize (W v (I v (in_eq _ _))).
 cbn [filter count_occ]. destruct (col80 F c d v),(col80 F d e v),(col80 F e a v),
 (col80 F a b v),(col80 F b c v);try solve [exfalso;lia];
 cbn [count_occ];destruct (list_eq_dec Nat.eq_dec v x);lia.
Qed.
Lemma stable_pair F a b c : large80 F -> In b F -> Intersecting (group F a b++group F b c).
Proof.
 intros U B.
 assert (J:forall x,In x (group F a b++group F b c) -> In x F /\ apart80 F b x).
 { intros x;rewrite in_app_iff,!group_in;tauto. }
 intros x y X Y D. destruct (J x X) as [I L];destruct (J y Y) as [K M].
 exact (no3 _ _ _ _ U B I K L (ap_edge _ _ _ U I K D) M).
Qed.
Lemma occupied80 F a b c d e : large80 F -> circuit F a b c d e -> group F c d<>[].
Proof.
 intros U P;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (I:In a (group F c d)) by (rewrite group_in;auto using ap_edge,Disjoint_sym).
 intro Q;rewrite Q in I;contradiction.
Qed.
Theorem groups80 F : large80 F -> exists A B C D E,five_groups F A B C D E.
Proof.
 intros U. destruct (take_rows F 69 (proj1 U) ltac:(rewrite (proj2 U);lia)) as (Y&N&I).
 destruct (proj1 (eight69 _ Y N)) as (a&b&c&d&e&[L K]&_).
 assert (P:circuit F a b c d e) by (split;[exact (incl_tran L I)|exact K]).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (next_circuit _ _ _ _ _ _ P) as Q. pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S. pose proof (next_circuit _ _ _ _ _ _ S) as T.
 do 5 eexists. split;[apply (partition80 _ _ _ _ _ _ U P)|].
 repeat apply conj;try (apply stable_pair;auto);eapply occupied80;eauto.
Qed.
