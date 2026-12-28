Require Export Blocks.
Import ListNotations. Local Open Scope Z_scope.
Lemma add_tally {X} (f g:X->Z) L :
 tally (fun x=>f x+g x) L=tally f L+tally g L.
Proof. induction L;cbn [tally];lia. Qed.
Lemma cross_cost K L :
 tally (fun A=>tally (kernel token A) L) K <= mass K * (mass L * 18).
Proof.
 apply sum_below. intros A I. apply sum_below. intros B J.
 unfold kernel. destruct (length (inter A B)) as [|[|[|n]]];try (vm_compute;discriminate || reflexivity).
 unfold token,sign,lift. rewrite Nat.sub_1_r. cbn [Nat.pred]. lia.
Qed.
Lemma union_cost K L :
 pairsum token (K++L) <= pairsum token K+pairsum token L+36*mass K*mass L.
Proof.
 unfold pairsum. rewrite tsum_app.
 assert (E:forall X, tally (fun A=>tally (kernel token A) (K++L)) X =
   tally (fun A=>tally (kernel token A) K) X + tally (fun A=>tally (kernel token A) L) X).
 { intro X. rewrite <-add_tally. apply sum_same. intros A I. apply tsum_app. }
 rewrite !E. pose proof (cross_cost K L). pose proof (cross_cost L K). nia.
Qed.
Lemma split_cost L Y y : Regular 3 L -> In Y L -> (8<=num Y L)%nat ->
 pairsum token L + toll (deg L y) <=
 block (length (miss Y L)) + block (length (touch Y L)) + 36*mass (miss Y L)*mass (touch Y L).
Proof.
 intros U I M. pose proof (part_perm (disjointb Y) L) as P.
 change (Permutation L (miss Y L ++ touch Y L)) in P.
 assert (V:PB 3 (touch Y L)).
 { destruct (reg_filter _ _ (fun A=>negb (disjointb Y A)) U) as (G&D&Q).
   split;[exact G|]. split;[exact D|]. split;[apply cross_inter;auto|exact Q]. }
 pose proof (block_cost _ y V) as H.
 pose proof (block_cost _ y (apart_PB 2 L Y U I)) as G.
 pose proof (union_cost (miss Y L) (touch Y L)) as W.
 rewrite (token_perm _ _ P).
 assert (D:deg L y=deg (miss Y L) y + deg (touch Y L) y).
 { pose proof (tsum_perm (fun A=>if memb y A then 1 else 0) _ _ P) as E.
   rewrite tsum_app,!sum_mark in E. unfold deg,starF. lia. }
 rewrite D.
 assert (K:0<=deg (miss Y L) y) by (unfold deg,mass;lia).
 assert (Q:0<=deg (touch Y L) y) by (unfold deg,mass;lia).
 unfold toll in *. nia.
Qed.
Definition value F x := pairsum token (Lx x F).
Lemma value_sq F x : Regular 4 F -> value F x <= 13*deg F x*deg F x.
Proof.
 intro U. pose proof (token_upper F x U). unfold value,credit,budget,singles in *.
 pose proof (Z.le_min_r (2*(deg F x*peakZ F x/2)) (2*peakZ F x*(deg F x-peakZ F x))).
 pose proof (Z.square_nonneg (deg F x-2*peakZ F x)). nia.
Qed.
Lemma value15 F x y : Regular 4 F -> deg F x=15 ->
 value F x + toll (deg (Lx x F) y)<=2883.
Proof.
 intros U D. pose proof (Lx_reg x _ U) as H.
 assert (L:length (Lx x F)=15%nat) by (rewrite Lx_eq,map_length;unfold deg,mass in D;lia).
 destruct (choose_win (Lx x F) ltac:(intro E;rewrite E in L;discriminate)) as [Y W].
 pose proof (at_most _ _ H (proj1 W)) as M.
 destruct (le_lt_dec 8 (num Y (Lx x F))) as [I|I].
 - pose proof (split_cost _ _ y H (proj1 W) I) as G.
   pose proof (dec_sum Y (Lx x F)) as T. unfold num in *. unfold mass in G. unfold value.
   assert (Q:length (miss Y (Lx x F))=8%nat \/ length (miss Y (Lx x F))=9%nat \/
     length (miss Y (Lx x F))=10%nat) by lia.
   destruct Q as [Q|[Q|Q]];
     rewrite Q in G;
     replace (length (touch Y (Lx x F))) with (15-length (miss Y (Lx x F)))%nat in G by lia;
     rewrite Q in G;cbn [block Nat.sub] in G;lia.
 - pose proof (token_upper F x U) as G. pose proof (toll_ub (deg (Lx x F) y)).
   unfold credit,budget,singles,peakZ,mx in G. rewrite D,(peak_eq _ _ W) in G.
   unfold value. set (m:=Z.of_nat (num Y (Lx x F))) in G.
   assert (J:m<=7) by (unfold m;lia).
   assert (B:15*m/2 <= 53) by (apply Z.div_le_upper_bound;lia).
   pose proof (Z.le_min_l (2*(15*m/2)) (2*m*(15-m))). lia.
Qed.
Lemma zero_deg F x : ~In x (points F) -> deg F x=0.
Proof.
 intro H. unfold deg,mass. destruct (starF x F) as [|A L] eqn:E;[reflexivity|].
 assert (I:In A (starF x F)) by (rewrite E;left;auto).
 apply filter_In in I as [I J]. exfalso. apply H,in_points. exists A;split;[auto|apply memb_true_iff,J].
Qed.
Lemma value15_plain F x : Regular 4 F -> deg F x=15 -> value F x<=2883.
Proof.
 intros U D. pose proof (value15 F x x U D) as E.
 assert (H:~In x (points (Lx x F))).
 { intro I. apply in_points in I as (A&J&K). rewrite Lx_eq in J.
   apply in_map_iff in J as (B&<-&G). apply in_strip in K;tauto. }
 rewrite (zero_deg _ _ H) in E. unfold toll in E. lia.
Qed.
Print Assumptions value15. Print Assumptions value15_plain.
