(** Compatibility of the incidence costs on a common four-set. *)
Require Export Ledger JointTable.
Import ListNotations. Local Open Scope nat_scope.
Lemma local_edge F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 Intersecting (view F R a) -> Intersecting (view F R b) ->
 edge_ok (pigment F R a) (pigment F R b) (pair F R a b)=true.
Proof.
 intros U I H M N. unfold edge_ok,distinct_forces.
 destruct (ne0 _ && _ && _) eqn:E;[|reflexivity]. apply Nat.leb_le.
 rewrite !andb_true_iff,negb_true_iff in E. destruct E as [[X Y] Z]. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 destruct (alive _ _ _ U I B X) as (q&Q&Q0).
 destruct (alive _ _ _ U I A Y) as (r&T&T0).
 assert (W:q<>r) by exact (diff_tone _ _ _ _ _ _ Q T Z).
 assert (J:forall S,In S (cell F R [a;b]) -> In S F /\ Subset [a;b;q;r] S).
 { intros S L. destruct (double _ _ _ _ _ L) as (L1&L2&L3&_).
   assert (L4:=edge_force _ _ _ _ _ _ _ U I H M Q S L).
   assert (L5:In r S).
   { apply (edge_force _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) N T S).
     apply cell_in in L as [L G]. apply cell_in. split;auto.
     eapply SetEq_trans;[exact G|split;unfold Subset;simpl;intuition]. }
   split;auto. intros v [<-|[<-|[<-|[<-|[]]]]];auto. }
 assert (NN:NoDup [a;b;q;r]) by (repeat constructor;simpl;intuition congruence).
 assert (D:NoDup (cell F R [a;b])) by (apply NoDup_filter,SetNoDup_NoDup,U).
 unfold pair,ct. destruct (cell F R [a;b]) as [|S [|P L]];simpl;try lia.
 destruct (J S (in_eq _ _)) as [A1 A2]. destruct (J P (in_cons _ _ _ (in_eq _ _))) as [B1 B2].
 assert (S=P) by exact (uniq_four F S P [a;b;q;r] U A1 B1 eq_refl NN A2 B2).
 subst P. inversion D;subst. exfalso;auto using in_eq.
Qed.
Lemma sort_four F R f : Regular 4 F -> In R F ->
 exists a b c d m, Frame R a b c d /\ Permutation R [a;b;c;d] /\
 sorted_by f R=[a;b;c;d] /\ length (filter f R)=m /\ (0 <? m)=f a /\ (1 <? m)=f b /\ (2 <? m)=f c /\ (3 <? m)=f d.
Proof.
 intros U I. destruct (member_size _ _ U R I) as [L D].
 pose proof (part_perm f R) as P. pose proof (Permutation_length P) as K. rewrite L in K.
 pose proof (rank_at f R) as E. unfold sorted_by.
 destruct (filter f R ++ filter (fun x=>negb (f x)) R)
   as [|a [|b [|c [|d [|e T]]]]];try discriminate.
 exists a,b,c,d,(length (filter f R)). split.
 - split;[exact (Permutation_NoDup P D)|]. split;intros z J;
   [exact (Permutation_in z P J)|exact (Permutation_in z (Permutation_sym P) J)].
 - split;[exact P|]. split;[auto|repeat split;apply E;reflexivity].
Qed.
Lemma slot_min F R x : Regular 4 F -> in_band F -> In R F -> In x R -> 3<=k F R x.
Proof.
 intros U B I J. specialize (B x ltac:(apply in_points;exists R;auto)).
 pose proof (at_most _ _ (Lx_reg x F U) (link_in _ _ _ I J)) as A.
 pose proof (dec_sum (strip x R) (Lx x F)) as K.
 change (s F R x+k F R x=length (Lx x F)) in K. rewrite Lx_eq,map_length in K.
 unfold Energy.deg,mass in B. unfold s in K. lia.
Qed.
Definition valid_flags F f := forall R x, In R F -> In x R -> f x=true -> Intersecting (view F R x).
Lemma row_prices F R a b c d f : Regular 4 F -> in_band F -> In R F ->
 Frame R a b c d -> valid_flags F f -> f a=true -> f b=true -> f c=true ->
 let z:=raw F R a b c d in let p:=ps F R a b c d in
 (three_price z p<=174 /\ (f d=true -> three_price z p+last_price z p<=0))%Z.
Proof.
 intros U B I H V A B1 C. cbv zeta. frame_split H.
 destruct (canon (raw F R a b c d)) as (g&N&W).
 pose proof (table_row _ _ W (all_counts _ _ _ _ _ _ U I H)) as T.
 assert (K:floor_ok (recolor g (raw F R a b c d)) (ps F R a b c d)=true).
 { destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&_).
   unfold floor_ok. rewrite KA,KB,KC,KD,!andb_true_iff,!Nat.leb_le.
   repeat split;apply (slot_min _ _ _ U B I);apply inside;auto. }
 pose proof (fun L=>T L K) as S. clear T K.
 unfold triangle_ok,fourth_ok,edge_ok,distinct_forces,three_price,last_price,fee3,pattern,recolor in S.
 cbn [za zb zc zd] in S. rewrite !(paint_ne g N),!(paint_eq g N) in S.
 change (triangle_ok (raw F R a b c d) (ps F R a b c d)=true ->
    (three_price (raw F R a b c d) (ps F R a b c d)<=174 /\
    (fourth_ok (raw F R a b c d) (ps F R a b c d)=true ->
     three_price (raw F R a b c d) (ps F R a b c d)+last_price (raw F R a b c d) (ps F R a b c d)<=0))%Z) in S.
 pose proof (frame_bacd _ _ _ _ _ H) as G. pose proof (frame_cabd _ _ _ _ _ H) as J.
 assert (X:triangle_ok (raw F R a b c d) (ps F R a b c d)=true).
 { unfold triangle_ok. rewrite !andb_true_iff. repeat split;
   [apply (local_edge _ _ _ _ _ _ U I H)|apply (local_edge _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H))|
    apply (local_edge _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ G))];apply V;auto;apply inside;auto. }
 destruct (S X) as [S1 S2]. split;[auto|]. intro D. apply S2.
 unfold fourth_ok. rewrite !andb_true_iff. repeat split;
 [apply (local_edge _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H))|
  apply (local_edge _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ G))|
  apply (local_edge _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ J))];apply V;auto;apply inside;auto.
Qed.
Lemma peeled_order R a b c d : Frame R a b c d ->
 strip a [a;b;c;d]=[b;c;d] /\ strip b [a;b;c;d]=[a;c;d] /\
 strip c [a;b;c;d]=[a;b;d] /\ strip d [a;b;c;d]=[a;b;c].
Proof.
 intro H. frame_split H. unfold strip,setminus. cbn [filter].
 assert (D:forall i j,memb i [j]=Nat.eqb i j).
 { intros i j. apply boolProp. rewrite memb_true_iff,Nat.eqb_eq. simpl;intuition congruence. }
 rewrite !D.
 repeat match goal with
 | |- context [Nat.eqb ?x ?x] => rewrite (Nat.eqb_refl x)
 | |- context [Nat.eqb ?x ?y] => let E:=fresh in assert (E:Nat.eqb x y=false) by (apply Nat.eqb_neq;congruence);rewrite E;clear E
 end. repeat split.
Qed.
Definition double_hit (f:nat->bool) R := (length (filter f R)<=?2).
Theorem joint_row F f R : Regular 4 F -> in_band F -> In R F -> valid_flags F f ->
 (tally (Ledger.fee F f R) R <= if double_hit f R then -108 else 0)%Z.
Proof.
 intros U B I V. destruct (sort_four F R f U I) as (a&b&c&d&m&H&P&E&Len&A&J&C&D).
 rewrite (tsum_perm _ _ _ P). cbn [tally].
 assert (M:double_hit f R=(m<=?2)).
 { unfold double_hit. rewrite Len. reflexivity. }
 rewrite M. destruct (m<=?2) eqn:L.
 - apply Nat.leb_le in L. pose proof (fee_bound F f R a). pose proof (fee_bound F f R b).
   assert (Y:f c=false) by (rewrite <-C;apply Nat.ltb_ge;lia).
   assert (Z:f d=false) by (rewrite <-D;apply Nat.ltb_ge;lia).
   unfold Ledger.fee in *. rewrite Y,Z. lia.
 - apply Nat.leb_gt in L. symmetry in A,J,C. rewrite (proj2 (Nat.ltb_lt 0 m) ltac:(lia)) in A.
   rewrite (proj2 (Nat.ltb_lt 1 m) ltac:(lia)) in J.
   rewrite (proj2 (Nat.ltb_lt 2 m) ltac:(lia)) in C.
   destruct (row_prices _ _ _ _ _ _ _ U B I H V A J C) as [Q G].
   destruct (peeled_order _ _ _ _ _ H) as (R1&R2&R3&R4).
   unfold Ledger.fee. rewrite A,J,C,E,R1,R2,R3,R4.
   unfold three_price,last_price,ps,raw in Q,G. cbn [za zb zc zd i j Profiles.k l u v] in Q,G.
   unfold quote. rewrite (pair_flip F R b a),(pair_flip F R c a),(pair_flip F R c b),
    (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c).
   destruct (f d);[specialize (G eq_refl)|];lia.
Qed.
Print Assumptions joint_row.
