(** At a failed edge to a split point, the local meeting family is
    not intersecting. The corresponding disjoint count is at most seven. *)
Require Export PeakPrice.
Import ListNotations. Local Open Scope nat_scope.

Lemma local_consistent F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 8<=s F R a ->
 consistent (splitb F b) (splitb F c) (splitb F d)
   (pigment F R a) (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R a b) (pair F R a c) (pair F R a d)=true.
Proof.
 intros U I H S. frame_split H.
 assert (V:Intersecting (view F R a)).
 { apply (cross_inter _ _ (Lx_reg a F U) (link_in a _ _ I ltac:(apply inside;auto)) S). }
 assert (G:forall x y z, Frame R a x y z -> In x R ->
   (if splitb F x then edge_ok (pigment F R a) (pigment F R x) (pair F R a x) else true)=true).
 { intros x y z P X. destruct (splitb F x) eqn:E;auto.
   exact (local_edge _ _ _ _ _ _ U I P V (valid_split _ _ _ I X E)). }
 unfold consistent. rewrite (G _ _ _ H),(G _ _ _ (frame_acbd _ _ _ _ _ H)),
   (G _ _ _ (frame_adbc _ _ _ _ _ H));auto;apply inside;auto.
Qed.

Lemma debit_mono mode j k : j<=k -> (debit mode k<=debit mode j)%Z.
Proof.
 intro L. unfold debit.
 destruct (Nat.leb_spec 8 k),(Nat.leb_spec 7 k),(Nat.leb_spec 6 k),
   (Nat.leb_spec 8 j),(Nat.leb_spec 7 j),(Nat.leb_spec 6 j);
   try lia;destruct mode;lia.
Qed.

Section Charges.
Variable mode : tariff.
Local Open Scope Z_scope.
Lemma peak_incidence F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 strip a (sorted_by (splitb F) R)=[b;c;d] ->
 pay4 mode F R a <=
 if splitb F a then reward4 mode F R a b c d else
 -estimate mode (k F R a) (splitb F b) (splitb F c) (splitb F d)
   (pigment F R a) (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R a b) (pair F R a c) (pair F R a d).
Proof.
 intros U I H X. unfold pay4. rewrite X. destruct (splitb F a) eqn:E;[reflexivity|].
 unfold estimate. apply Z.opp_le_mono. rewrite !Z.opp_involutive. apply debit_mono. frame_split H.
 pose proof (cost_floor _ _ a U I ltac:(apply inside;auto) E) as G.
 pose proof (dec_sum (strip a R) (Lx a F)) as L.
 change (s F R a+k F R a=length (Lx a F))%nat in L. rewrite Lx_eq,map_length in L.
 destruct (consistent _ _ _ _ _ _ _ _ _ _) eqn:T;[lia|].
 assert (~(8<=s F R a)%nat) by (intro J;rewrite (local_consistent _ _ _ _ _ _ U I H J) in T;discriminate).
 lia.
Qed.
Theorem peak_row F R : Regular 4 F -> in_band F -> In R F -> (tally (pay4 mode F R) R<=0)%Z.
Proof.
 intros U B I. destruct (sort_four F R (splitb F) U I) as (a&b&c&d&m&H&P&E&Len&A&J&C&D).
 pose proof (exterior_raw mode (raw F R a b c d) _ m (all_counts _ _ _ _ _ _ U I H)) as V.
 cbv zeta in V. rewrite A,J,C,D in V.
 assert (X:edges_ok (raw F R a b c d) (ps F R a b c d)
  (splitb F a) (splitb F b) (splitb F c) (splitb F d)=true).
 { unfold edges_ok. rewrite !andb_true_iff. pose proof (frame_bacd _ _ _ _ _ H) as T.
   repeat split;
     [exact (edge_actual _ _ _ _ _ _ U I H)
     |exact (edge_actual _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H))
     |exact (edge_actual _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H))
     |exact (edge_actual _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ T))
     |exact (edge_actual _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ T))
     |exact (edge_actual _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ (frame_cabd _ _ _ _ _ H)))]. }
 specialize (V X). clear X.
 destruct (recover _ _ _ _ _ _ (fun v=>v) U I H ltac:(split;auto)) as (KA&KB&KC&KD&_).
 change (ka (raw F R a b c d) (ps F R a b c d)=k F R a) in KA.
 change (kb (raw F R a b c d) (ps F R a b c d)=k F R b) in KB.
 change (kc (raw F R a b c d) (ps F R a b c d)=k F R c) in KC.
 change (kd (raw F R a b c d) (ps F R a b c d)=k F R d) in KD.
 unfold slots_ok,bill4 in V. rewrite KA,KB,KC,KD,!andb_true_iff in V.

 frame_split H.
 specialize (V ltac:(repeat split;apply (actual_slot _ _ _ U B I);apply inside;auto)).
 rewrite (tsum_perm _ _ _ P). cbn [tally].
 destruct (peeled_order _ _ _ _ _ H) as (R1&R2&R3&R4).
 assert (CB:bonus (raw F R a b c d) (ps F R a b c d)
    (splitb F a) (splitb F b) (splitb F c) (splitb F d)=0).
 { unfold bonus. destruct (_ && _)%bool eqn:W;auto.
   rewrite !andb_true_iff in W. destruct W as [[[[[W1 W2] W3] _] W4] W5].
   apply Nat.ltb_lt in W5. cbn [raw ps zd Profiles.k u v] in W4,W5.
   pose proof (shared_cut _ _ _ _ _ _ U I H W1 W2 W3 W4). lia. }
 rewrite CB in V.
 pose proof (peak_incidence _ _ _ _ _ _ U I H ltac:(rewrite E;exact R1)) as PA.
 pose proof (peak_incidence _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) ltac:(rewrite E;exact R2)) as PB.
 pose proof (peak_incidence _ _ _ _ _ _ U I (frame_cabd _ _ _ _ _ H) ltac:(rewrite E;exact R3)) as PC.
 pose proof (peak_incidence _ _ _ _ _ _ U I (frame_dabc _ _ _ _ _ H) ltac:(rewrite E;exact R4)) as PD.
 unfold reward4 in PA,PB,PC,PD.
 rewrite (pair_flip F R b a) in PB.
 rewrite (pair_flip F R c a),(pair_flip F R c b) in PC.
 rewrite (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c) in PD.
 cbn [raw ps za zb zc zd i j Profiles.k l u v] in V.
 lia.
Qed.
Lemma peak_whole F R : Regular 4 F -> In R F -> whole F R=true ->
 tally (pay4 mode F R) R<= -304.
Proof.
 intros U I H. unfold whole in H. rewrite forallb_forall in H.
 assert (G:tally (pay4 mode F R) R<=mass R*(-76)).
 { apply sum_below. intros x J. specialize (H _ J). apply negb_true_iff in H.
   unfold pay4. rewrite H. unfold debit. set (n:=(length (starF x F)-8)%nat). destruct mode,(8<=?n)%nat,(7<=?n)%nat,(6<=?n)%nat;lia. }
 unfold mass in G. rewrite (proj1 (member_size _ _ U _ I)) in G. lia.
Qed.
Lemma peak_total F : Regular 4 F -> in_band F ->
 tally (ext_account mode F) (points F)<= -304*mass (full_rows F).
Proof.
 intros U B. set (w:=fun x R=>if memb x R then pay4 mode F R x else 0).
 assert (A:tally (ext_account mode F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold ext_account,starF,w.
   assert (T:forall L, tally (fun R=>pay4 mode F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. unfold full_rows. rewrite <-sum_mark. apply sum_lte.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (pay4 mode F R)) by auto.
 destruct (whole F R) eqn:E;[apply peak_whole|apply peak_row];auto.
Qed.
End Charges.
Print Assumptions peak_total.
