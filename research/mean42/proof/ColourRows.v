Require Export ColourPay.
Import ListNotations. Local Open Scope nat_scope.
Lemma colour_raw z p m : In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (four_cost z p a b c d<=0)%Z.
Proof.
 intro J. cbv zeta. destruct (canon z) as (g&N&I).
 pose proof (colour_table _ _ m I J) as T. cbv zeta in T.
 unfold edges_ok,edge_ok,distinct_forces,slots_ok,four_cost,rate,pattern,ka,kb,kc,kd in T.
 rewrite (paint_tr _ N) in T. unfold occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne g N),!(paint_eq g N) in T. exact T.
Qed.
Lemma edge_actual F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 (if splitb F a && splitb F b then
 edge_ok (pigment F R a) (pigment F R b) (pair F R a b) else true)=true.
Proof.
 intros U I H. frame_split H.
 destruct (splitb F a) eqn:A,(splitb F b) eqn:B;try reflexivity.
 apply (local_edge _ _ _ _ _ _ U I H);apply valid_split;auto;apply inside;auto.
Qed.
Lemma cost_floor F R x : Regular 4 F -> In R F -> In x R -> splitb F x=false ->
 length (starF x F)<=k F R x+8.
Proof.
 intros U I J H. pose proof (split_peak _ _ U H).
 pose proof (proj1 (local_link _ _ _ U I J)).
 pose proof (dec_sum (strip x R) (Lx x F)) as K.
 change (s F R x+k F R x=length (Lx x F)) in K. rewrite Lx_eq,map_length in K. lia.
Qed.
Lemma actual_slot F R x : Regular 4 F -> in_band F -> In R F -> In x R ->
 slot_ok (splitb F x) (k F R x)=true.
Proof.
 intros U B I J. unfold slot_ok. destruct (splitb F x) eqn:E;apply Nat.leb_le.
 - apply slot_min;auto.
 - pose proof (cost_floor _ _ _ U I J E).
   specialize (B x ltac:(apply in_points;exists R;auto)). unfold Energy.deg,mass in B. lia.
Qed.
Theorem colour_row F R : Regular 4 F -> in_band F -> In R F -> (tally (pay F R) R<=0)%Z.
Proof.
 intros U B I. destruct (sort_four F R (splitb F) U I) as (a&b&c&d&m&H&P&E&Len&A&J&C&D).
 pose proof (colour_raw (raw F R a b c d) _ m (all_counts _ _ _ _ _ _ U I H)) as V.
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
 unfold slots_ok,four_cost in V. rewrite KA,KB,KC,KD,!andb_true_iff in V.
 frame_split H. rewrite (tsum_perm _ _ _ P). cbn [tally].
 destruct (peeled_order _ _ _ _ _ H) as (R1&R2&R3&R4).
 unfold pay. rewrite E,R1,R2,R3,R4,Z.add_0_r.
 unfold reward. rewrite (pair_flip F R b a),(pair_flip F R c a),(pair_flip F R c b),
    (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c).
 apply V. repeat split;apply (actual_slot _ _ _ U B I);apply inside;auto.
Qed.
Print Assumptions colour_row.
