Require Export SharedCut FacePrice.
Import ListNotations. Local Open Scope Z_scope.
Theorem cut_row F R : Regular 4 F -> in_band F -> In R F -> (tally (pay4 F R) R<=0)%Z.
Proof.
 intros U B I. destruct (sort_four F R (splitb F) U I) as (a&b&c&d&m&H&P&E&Len&A&J&C&D).
 pose proof (exterior_raw (raw F R a b c d) _ m (all_counts _ _ _ _ _ _ U I H)) as V.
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
 unfold pay4. rewrite E,R1,R2,R3,R4,Z.add_0_r.
 unfold reward4. rewrite (pair_flip F R b a),(pair_flip F R c a),(pair_flip F R c b),
    (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c).

 cbn [raw ps za zb zc zd i j Profiles.k l u v] in V.
 lia.
Qed.
Print Assumptions cut_row.
Lemma cut_whole F R : Regular 4 F -> In R F -> whole F R=true ->
 tally (pay4 F R) R<= -144.
Proof.
 intros U I H. unfold whole in H. rewrite forallb_forall in H.
 assert (G:tally (pay4 F R) R<=mass R*(-36)).
 { apply sum_below. intros x J. specialize (H _ J). apply negb_true_iff in H.
   unfold pay4. rewrite H. unfold debit. destruct (Nat.leb_spec 6 (k F R x));lia. }
 unfold mass in G. rewrite (proj1 (member_size _ _ U _ I)) in G. lia.
Qed.
Lemma cut_total F : Regular 4 F -> in_band F ->
 tally (ext_account F) (points F)<= -144*mass (full_rows F).
Proof.
 intros U B. set (w:=fun x R=>if memb x R then pay4 F R x else 0).
 assert (A:tally (ext_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold ext_account,starF,w.
   assert (T:forall L, tally (fun R=>pay4 F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. unfold full_rows. rewrite <-sum_mark. apply sum_lte.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (pay4 F R)) by auto.
 destruct (whole F R) eqn:E;[apply cut_whole|apply cut_row];auto.
Qed.
Print Assumptions cut_total.
