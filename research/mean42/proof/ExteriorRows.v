(** The row certificate pays a bonus only for a tight incidence in
    the last position. Charging every qualifying exception is safe. *)
Require Export TightRows.
Import ListNotations. Local Open Scope Z_scope.
Definition discount F R x :=
 if splitb F x then 0 else if qualifies F R x then 60 else 0.
Definition net F R x := pay4 F R x-discount F R x.
Lemma discount_ok F R x : 0<=discount F R x.
Proof. unfold discount;destruct (splitb F x),(qualifies F R x);lia. Qed.
Lemma covers_bonus F R a b c d : Frame R a b c d ->
 sorted_by (splitb F) R=[a;b;c;d] ->
 bonus (raw F R a b c d) (ps F R a b c d)
   (splitb F a) (splitb F b) (splitb F c) (splitb F d)<=discount F R d.
Proof.
 intros H E. destruct (peeled_order _ _ _ _ _ H) as (_&_&_&R4).
 unfold discount,qualifies,bonus. rewrite E,R4.
 change (special (raw F R a b c d) (ps F R a b c d)) with (shape4 F R d a b c).
 destruct (splitb F a),(splitb F b),(splitb F c),(splitb F d),(shape4 F R d a b c);cbn;lia.
Qed.
Theorem net_row F R : Regular 4 F -> in_band F -> In R F -> (tally (net F R) R<=0)%Z.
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
 pose proof (covers_bonus _ _ _ _ _ _ H E) as CB.
 pose proof (discount_ok F R a). pose proof (discount_ok F R b). pose proof (discount_ok F R c).
 unfold net,pay4. rewrite E,R1,R2,R3,R4,Z.add_0_r.
 unfold reward4. rewrite (pair_flip F R b a),(pair_flip F R c a),(pair_flip F R c b),
    (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c).

 cbn [raw ps za zb zc zd i j Profiles.k l u v] in V.
 lia.
Qed.
Print Assumptions net_row.
