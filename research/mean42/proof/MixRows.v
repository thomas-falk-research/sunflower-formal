Require Export MixBook.
Import ListNotations. Local Open Scope nat_scope.
Lemma access_table zs ps : table_ok zs ps=true ->
 forall z p,In z zs -> In p ps -> exterior_masks z p=true.
Proof.
 unfold table_ok. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.

Lemma nonneg_est low last n a b c w x y z i j r :
 (0<=estimate low last n a b c w x y z i j r)%Z.
Proof.
 unfold estimate. destruct low;[unfold debit;repeat destruct (_<=?_);lia|destruct (_<=?_);lia].
Qed.
Lemma exterior_table z p m low : In z labels -> In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (bill4 low z p a b c d<=bonus z p a b c d low)%Z.
Proof.
 intros I J. cbv zeta. intros E G.
 pose proof (access_table _ _ MixCheck.cert_rows _ _ I J) as Q.
 unfold exterior_masks in Q. rewrite !andb_true_iff in Q.
 destruct m as [|m].
 - unfold bill4,bonus. cbn [andb orb Nat.ltb Nat.leb].
   repeat match goal with |- context [estimate ?q ?f ?n ?a ?b ?c ?w ?x ?y ?z ?i ?j ?r] =>
     let H:=fresh in pose proof (nonneg_est q f n a b c w x y z i j r) as H;
     generalize dependent (estimate q f n a b c w x y z i j r); intros
   end. lia.
 - assert (T:exterior_cut z p (0<?S m) (1<?S m) (2<?S m) (3<?S m)=true).
   { destruct m as [|[|[|m]]];cbn [Nat.ltb Nat.leb];tauto. }
   unfold exterior_cut in T. rewrite E,G in T. apply andb_true_iff in T. apply Z.leb_le. destruct low;tauto.
Qed.
Lemma exterior_raw z p m low : In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (bill4 low z p a b c d<=bonus z p a b c d low)%Z.
Proof.
 intro J. cbv zeta. destruct (canon z) as (g&N&I).
 pose proof (exterior_table _ _ m low I J) as T. cbv zeta in T.
 destruct low;unfold edges_ok,slots_ok,bill4,estimate,ceiling,MixDefs.twins,consistent,edge_ok,distinct_forces,offer,fresh_label,bonus,
   ka,kb,kc,kd in T;cbn [ordinaryRate novelRate] in T;
   try unfold plainRate,plainFreshRate in T;try unfold mixedRate,mixedFreshRate in T;unfold pattern in T;
 rewrite (paint_tr _ N) in T; unfold occupied,recolor in T;
 cbn [za zb zc zd] in T; rewrite !(paint_ne g N),!(paint_eq g N) in T;exact T.
Qed.


Local Open Scope Z_scope.
Lemma mix_incidence F R a b c d last : Regular 4 F -> in_band F -> In R F -> Frame R a b c d ->
 strip a (MixOrder.ordered F R)=[b;c;d] -> (last=true -> cheap F R=low_at F a) ->
 pay4 F R a <=
 if splitb F a then reward4 F R a b c d else
 -estimate (cheap F R) last (k F R a) (splitb F b) (splitb F c) (splitb F d)
   (pigment F R a) (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R a b) (pair F R a c) (pair F R a d).
Proof.
 intros U B I H X Y. unfold pay4. rewrite X. destruct (splitb F a) eqn:E;[reflexivity|].

 apply Z.opp_le_mono. rewrite !Z.opp_involutive. exact (actual_estimate _ _ _ _ _ _ _ U B I H E Y).
Qed.
Theorem mix_row F R : Regular 4 F -> in_band F -> In R F -> (tally (pay4 F R) R<=0)%Z.
Proof.
 intros U B I. destruct (order_four F R U I) as (a&b&c&d&m&H&P&E&A&J&C&D&L).
 pose proof (exterior_raw (raw F R a b c d) _ m (cheap F R) (all_counts _ _ _ _ _ _ U I H)) as V.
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
    (splitb F a) (splitb F b) (splitb F c) (splitb F d) (cheap F R)=0).
 { unfold bonus.
   assert (W0:splitb F d && cheap F R=false).
   { rewrite L. unfold low_at. destruct (splitb F d);auto. }
   rewrite W0,orb_false_l. match goal with |- (if ?b then _ else _)=_ => destruct b eqn:W;auto end.
   rewrite !andb_true_iff in W. destruct W as [[[[[W1 W2] W3] _] W4] W5].
   apply Nat.ltb_lt in W5. cbn [raw ps zd Profiles.k u v] in W4,W5.
   pose proof (shared_cut _ _ _ _ _ _ U I H W1 W2 W3 W4). lia. }
 rewrite CB in V.
 pose proof (mix_incidence _ _ _ _ _ _ false U B I H ltac:(rewrite E;exact R1) ltac:(discriminate)) as PA.
 pose proof (mix_incidence _ _ _ _ _ _ false U B I (frame_bacd _ _ _ _ _ H) ltac:(rewrite E;exact R2) ltac:(discriminate)) as PB.
 pose proof (mix_incidence _ _ _ _ _ _ false U B I (frame_cabd _ _ _ _ _ H) ltac:(rewrite E;exact R3) ltac:(discriminate)) as PC.
 pose proof (mix_incidence _ _ _ _ _ _ true U B I (frame_dabc _ _ _ _ _ H) ltac:(rewrite E;exact R4) ltac:(auto)) as PD.
 unfold reward4 in PA,PB,PC,PD.
 rewrite (pair_flip F R b a) in PB.
 rewrite (pair_flip F R c a),(pair_flip F R c b) in PC.
 rewrite (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c) in PD.
 cbn [raw ps za zb zc zd i j Profiles.k l u v] in V.
 lia.
Qed.
Lemma mix_whole F R : Regular 4 F -> In R F -> whole F R=true ->
 tally (pay4 F R) R<= -440.
Proof.
 intros U I H. unfold whole in H. rewrite forallb_forall in H.
 assert (G:tally (pay4 F R) R<=mass R*(-110)).
 { apply sum_below. intros x J. specialize (H _ J). apply negb_true_iff in H.
   unfold pay4. rewrite H. unfold debit. set (n:=(length (starF x F)-8)%nat). destruct (8<=?n)%nat,(7<=?n)%nat,(6<=?n)%nat;lia. }
 unfold mass in G. rewrite (proj1 (member_size _ _ U _ I)) in G. lia.
Qed.
Lemma mix_total F : Regular 4 F -> in_band F ->
 tally (ext_account F) (points F)<= -440*mass (full_rows F).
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
 destruct (whole F R) eqn:E;[apply mix_whole|apply mix_row];auto.
Qed.
