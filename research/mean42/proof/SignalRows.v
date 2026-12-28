Require Export SignalBook.
Import ListNotations.
Local Open Scope nat_scope.
Lemma access_table zs ps : all_rows zs ps=true ->
 forall z p,In z zs -> In p ps -> masks z p=true.
Proof.
 unfold all_rows. intros Q z p I J.
 rewrite forallb_forall in Q. specialize (Q _ I). rewrite forallb_forall in Q.
 exact (Q _ J).
Qed.
Lemma penalty_pos n a b c w x y z i j r :
 (0<=penalty n a b c w x y z i j r)%Z.
Proof. unfold penalty. destruct (8<=?(if consistent a b c w x y z i j r then n else Nat.pred n));lia. Qed.
Lemma exterior_table z p m : In z labels -> In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (combined z p a b c d<=excuse z p a b c d)%Z.
Proof.
 intros I J. cbv zeta. intros E G.
 pose proof (access_table _ _ cert_rows _ _ I J) as Q.
 unfold masks in Q. rewrite !andb_true_iff in Q.
 destruct m as [|m].
 - unfold combined,excuse. cbn [andb Nat.ltb Nat.leb].
   change (worst 0 0 0 0) with 0%Z.
   repeat match goal with |- context [penalty ?n ?a ?b ?c ?w ?x ?y ?z ?i ?j ?r] =>
     let H:=fresh in pose proof (penalty_pos n a b c w x y z i j r) as H;
     generalize dependent (penalty n a b c w x y z i j r); intros
   end. lia.
 - assert (T:row_test z p (0<?S m) (1<?S m) (2<?S m) (3<?S m)=true).
   { destruct m as [|[|[|m]]];cbn [Nat.ltb Nat.leb];tauto. }
   unfold row_test in T. rewrite E,G in T. apply Z.leb_le,T.
Qed.
Lemma exterior_raw z p m : In p tuples ->
 let a:=0<?m in let b:=1<?m in let c:=2<?m in let d:=3<?m in
 edges_ok z p a b c d=true -> slots_ok z p a b c d=true ->
 (combined z p a b c d<=excuse z p a b c d)%Z.
Proof.
 intro J. cbv zeta. destruct (canon z) as (g&N&I).
 pose proof (exterior_table _ _ m I J) as T. cbv zeta in T.
 unfold edges_ok,slots_ok,combined,penalty,consistent,edge_ok,distinct_forces,offer,fresh_label,excuse,
   baseRate,otherRate,changeRate,pattern,ka,kb,kc,kd in T.
 rewrite (paint_tr _ N) in T. unfold occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne g N),!(paint_eq g N) in T. exact T.
Qed.


Local Open Scope Z_scope.
Lemma worst_ok (a b c d:Z) (i j k l:bool) :
 add_if (j||k||l) a+add_if (i||k||l) b+add_if (i||j||l) c+add_if (i||j||k) d
 <=worst a b c d.
Proof.
 unfold worst,add_if. destruct i,j,k,l;cbn [orb];lia.
Qed.

Definition saturated F := forall x,In x (exceptions F) -> Energy.deg F x=16.

Lemma signal_incidence F R a b c d : Regular 4 F -> saturated F -> In R F -> Frame R a b c d ->
 strip a (sorted_by (splitb F) R)=[b;c;d] ->
 pay4 F R a =
 (if splitb F a then
   offer (pigment F R a) (splitb F b) (splitb F c) (splitb F d)
    (pigment F R b) (pigment F R c) (pigment F R d)
    (pair F R a b) (pair F R a c) (pair F R a d)
 else -penalty (k F R a) (splitb F b) (splitb F c) (splitb F d)
   (pigment F R a) (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R a b) (pair F R a c) (pair F R a d))+
 add_if (sig F R b||sig F R c||sig F R d)
  (if splitb F a then changeRate (splitb F b) (splitb F c) (splitb F d)
   (pigment F R b) (pigment F R c) (pigment F R d)
   (pair F R a b) (pair F R a c) (pair F R a d) else 0).
Proof.
 intros U B I H X. unfold pay4. rewrite X. destruct (splitb F a) eqn:E;[reflexivity|].
 frame_split H. assert (A:In a R) by (apply inside;auto).
 assert (J:In a (exceptions F)) by (apply exceptional_points;split;auto;apply in_points;exists R;auto).
 specialize (B _ J). unfold Energy.deg,mass in B.
 pose proof (cost_floor _ _ _ U I A E) as G.
 pose proof (dec_sum (strip a R) (Lx a F)) as L.
 change (s F R a+k F R a=length (Lx a F))%nat in L. rewrite Lx_eq,map_length in L.
 unfold penalty,add_if. destruct (sig F R b||sig F R c||sig F R d)%bool;
 destruct (consistent _ _ _ _ _ _ _ _ _ _) eqn:T;
 try (destruct (Nat.leb_spec 8 (k F R a));lia);
 assert (~(8<=s F R a)%nat) by (intro J0;rewrite (local_consistent _ _ _ _ _ _ U I H J0) in T;discriminate);
 destruct (Nat.leb_spec 8 (Nat.pred (k F R a)));lia.
Qed.
Theorem signal_row F R : Regular 4 F -> in_band F -> saturated F -> In R F -> (tally (pay4 F R) R<=0)%Z.
Proof.
 intros U B S I. destruct (sort_four F R (splitb F) U I) as (a&b&c&d&m&H&P&E&Len&A&J&C&D).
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
 unfold slots_ok,combined in V. rewrite KA,KB,KC,KD,!andb_true_iff in V.

 frame_split H.
 specialize (V ltac:(repeat split;apply (actual_slot _ _ _ U B I);apply inside;auto)).
 rewrite (tsum_perm _ _ _ P). cbn [tally].
 destruct (peeled_order _ _ _ _ _ H) as (R1&R2&R3&R4).
 assert (CB:excuse (raw F R a b c d) (ps F R a b c d)
    (splitb F a) (splitb F b) (splitb F c) (splitb F d)=0).
 { unfold excuse. destruct (_ && _)%bool eqn:W;auto.
   rewrite !andb_true_iff in W. destruct W as [[[[[W1 W2] W3] _] W4] W5].
   apply Nat.ltb_lt in W5. cbn [raw ps zd Profiles.k u v] in W4,W5.
   pose proof (shared_cut _ _ _ _ _ _ U I H W1 W2 W3 W4). lia. }
 rewrite CB in V.
 pose proof (signal_incidence _ _ _ _ _ _ U S I H ltac:(rewrite E;exact R1)) as PA.
 pose proof (signal_incidence _ _ _ _ _ _ U S I (frame_bacd _ _ _ _ _ H) ltac:(rewrite E;exact R2)) as PB.
 pose proof (signal_incidence _ _ _ _ _ _ U S I (frame_cabd _ _ _ _ _ H) ltac:(rewrite E;exact R3)) as PC.
 pose proof (signal_incidence _ _ _ _ _ _ U S I (frame_dabc _ _ _ _ _ H) ltac:(rewrite E;exact R4)) as PD.

 rewrite (pair_flip F R b a) in PB.
 rewrite (pair_flip F R c a),(pair_flip F R c b) in PC.
 rewrite (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c) in PD.
 cbn [raw ps za zb zc zd i j Profiles.k l u v] in V.
 rewrite PA,PB,PC,PD.
 match type of V with context [worst ?a1 ?a2 ?a3 ?a4] =>
   pose proof (worst_ok a1 a2 a3 a4 (sig F R a) (sig F R b) (sig F R c) (sig F R d)) end.
 lia.
Qed.
Lemma signal_total F : Regular 4 F -> in_band F -> saturated F ->
 tally (ext_account F) (points F)<= 0.
Proof.
 intros U B S. set (w:=fun x R=>if memb x R then pay4 F R x else 0).
 assert (A:tally (ext_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold ext_account,starF,w.
   assert (T:forall L, tally (fun R=>pay4 F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. transitivity (tally (fun _=>0) F).
 - apply sum_lte. intros R I. unfold w. rewrite (incidence_tally 4 F R (pay4 F R)) by auto.
   apply signal_row;auto.
 - rewrite (tally_const _ _ 0) by auto. lia.
Qed.
Print Assumptions signal_total.
