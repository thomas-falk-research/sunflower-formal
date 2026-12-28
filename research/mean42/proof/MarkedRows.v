Require Export Balance MarkedTable.
Import ListNotations. Local Open Scope nat_scope.
Definition large_bad F := forall x,In x (exceptions F) -> (15<=Energy.deg F x)%Z.
Lemma seven_floor F R x : Regular 4 F -> large_bad F -> In R F -> In x R ->
 splitb F x=false -> 7<=k F R x.
Proof.
 intros U D I J H. assert (A:In x (exceptions F)) by
 (apply exceptional_points;split;[apply in_points;exists R;auto|auto]).
 specialize (D _ A). pose proof (split_peak _ _ U H).
 pose proof (proj1 (local_link _ _ _ U I J)).
 pose proof (dec_sum (strip x R) (Lx x F)) as K.
 change (s F R x+k F R x=length (Lx x F)) in K. rewrite Lx_eq,map_length in K.
 unfold Energy.deg,mass in D. lia.
Qed.
Lemma adjusted_prices F R a b c d : Regular 4 F -> in_band F -> In R F ->
 Frame R a b c d -> large_bad F -> splitb F a=true -> splitb F b=true -> splitb F c=true ->
 splitb F d=false ->
 let z:=raw F R a b c d in let p:=ps F R a b c d in
 (three_price z p+raise3 z p<=149)%Z.
Proof.
 intros U B I H L A B1 C D. cbv zeta. frame_split H.
 pose proof (valid_split F) as V.
 destruct (canon (raw F R a b c d)) as (g&N&W).
 pose proof (adjust_three _ _ W (all_counts _ _ _ _ _ _ U I H)) as T.
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&_).
 assert (K:floor_ok (recolor g (raw F R a b c d)) (ps F R a b c d)=true).
 { unfold floor_ok. rewrite KA,KB,KC,KD,!andb_true_iff,!Nat.leb_le.
   repeat split;apply (slot_min _ _ _ U B I);apply inside;auto. }
 rewrite KD in T.
 pose proof (fun X=>T X K (seven_floor F R d U L I ltac:(apply inside;auto) D)) as S.
 unfold triangle_ok,edge_ok,distinct_forces,three_price,raise3,fee3,fix3,pattern,recolor in S.
 cbn [za zb zc zd] in S. rewrite !(paint_ne g N),!(paint_eq g N) in S.
 apply S. change (triangle_ok (raw F R a b c d) (ps F R a b c d)=true).
 pose proof (frame_bacd _ _ _ _ _ H) as G.
 unfold triangle_ok. rewrite !andb_true_iff. repeat split;
 [apply (local_edge _ _ _ _ _ _ U I H)|apply (local_edge _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H))|
  apply (local_edge _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ G))];apply V;auto;apply inside;auto.
Qed.
Local Open Scope Z_scope.
Lemma any_cost F R x : Regular 4 F -> In R F -> improved F R x<=176.
Proof.
 intros U I. unfold improved. destruct (splitb F x);[|lia].
 pose proof (fee_bound F (splitb F) R x).
 assert (T:extra_fee F R x<=mass R*14).
 { apply sum_below. intros y J. destruct (splitb F y);[lia|apply bonus_cap]. }
 unfold mass in T. rewrite (proj1 (member_size _ _ U _ I)) in T. lia.
Qed.
Theorem improved_row F R : Regular 4 F -> in_band F -> large_bad F -> In R F ->
 tally (improved F R) R<=0.
Proof.
 intros U B L I. destruct (sort_four F R (splitb F) U I) as (a&b&c&d&m&H&P&E&Len&A&J&C&D).
 rewrite (tsum_perm _ _ _ P). cbn [tally].
 assert (X:forall x,extra_fee F R x=
   (if splitb F a then 0 else bonus F R x a)+
   ((if splitb F b then 0 else bonus F R x b)+
   ((if splitb F c then 0 else bonus F R x c)+
   ((if splitb F d then 0 else bonus F R x d)+0)))).
 { intro x. unfold extra_fee. rewrite (tsum_perm _ _ _ P). reflexivity. }
 destruct (le_dec 2 m) as [M|M].
 2:{ assert (Y:forall x,splitb F x=false -> improved F R x= -149) by
      (intros x G;unfold improved;rewrite G;auto).
     rewrite (Y b),(Y c),(Y d);[pose proof (any_cost F R a U I);lia|rewrite <-D|rewrite <-C|rewrite <-J];
       apply Nat.ltb_ge;lia. }
 symmetry in A,J,C,D.
 rewrite (proj2 (Nat.ltb_lt 0 m) ltac:(lia)) in A.
 rewrite (proj2 (Nat.ltb_lt 1 m) ltac:(lia)) in J.
 destruct (le_dec 3 m) as [W|W].
 2:{ rewrite (proj2 (Nat.ltb_ge 2 m) ltac:(lia)) in C.
     rewrite (proj2 (Nat.ltb_ge 3 m) ltac:(lia)) in D.
     pose proof (fee_bound F (splitb F) R a). pose proof (fee_bound F (splitb F) R b).
     pose proof (bonus_cap F R a c). pose proof (bonus_cap F R a d).
     pose proof (bonus_cap F R b c). pose proof (bonus_cap F R b d).
     unfold improved. rewrite !X,A,J,C,D. lia. }
 rewrite (proj2 (Nat.ltb_lt 2 m) ltac:(lia)) in C.
 destruct (splitb F d) eqn:Z.
 - pose proof (joint_row F (splitb F) R U B I (valid_split F)) as G.
   rewrite (tsum_perm _ _ _ P) in G. cbn [tally] in G.
   unfold improved. rewrite !X,A,J,C,Z. destruct (double_hit (splitb F) R);lia.
 - pose proof (adjusted_prices _ _ _ _ _ _ U B I H L A J C Z) as Q.
   destruct (peeled_order _ _ _ _ _ H) as (R1&R2&R3&R4).
   unfold improved. rewrite !X,A,J,C,Z.
   unfold Ledger.fee,bonus. rewrite A,J,C,E,R1,R2,R3.
   unfold bump,at_slot,quote. rewrite Nat.eqb_refl.
   rewrite (pair_flip F R b a),(pair_flip F R c a),(pair_flip F R c b).
   unfold three_price,raise3,ps,raw in Q. cbn [za zb zc zd i j Profiles.k l u v] in Q. lia.
Qed.
Print Assumptions improved_row.
