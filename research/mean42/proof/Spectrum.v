(** Every degree, including high nonsplit links. *)
Require Export Mean15.
Import ListNotations. Local Open Scope nat_scope.
Lemma small_k F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 k F R a<=13.
Proof.
 intros U I H. rewrite (k_count _ _ _ _ _ _ U I H).
 destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 assert (C:In c R) by (apply P;auto). assert (D:In d R) by (apply P;auto).
 pose proof (pair_cap _ _ _ _ U I A B AB). pose proof (pair_cap _ _ _ _ U I A C AC).
 pose proof (pair_cap _ _ _ _ U I A D AD). pose proof (ht_cap _ _ _ U I B).
 pose proof (ht_cap _ _ _ U I C). pose proof (ht_cap _ _ _ U I D). lia.
Qed.
Lemma point_limit F R x : Regular 4 F -> In R F -> In x R -> k F R x<=13.
Proof.
 intros U I J. destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&_).
 destruct (frame_facts _ _ _ _ _ H) as (_&_&_&_&_&_&P).
 apply P in J. destruct J as [<-|[<-|[<-|<-]]].
 - exact (small_k _ _ _ _ _ _ U I H).
 - exact (small_k _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H)).
 - exact (small_k _ _ _ _ _ _ U I (frame_cabd _ _ _ _ _ H)).
 - exact (small_k _ _ _ _ _ _ U I (frame_dabc _ _ _ _ _ H)).
Qed.
Lemma high_cut L Y : Regular 3 L -> In Y L -> 8<=num Y L ->
 length (touch Y L)<=10.
Proof.
 intros U I M. destruct (reg_filter _ _ (fun A=>negb (disjointb Y A)) U) as (G&D&Q).
 exact (triple_max _ G D (cross_inter _ _ U I M) Q).
Qed.
Theorem all_degrees F : Regular 4 F -> capped F 20.
Proof.
 intros U x I. apply in_points in I as (A&I&J).
 pose proof (Lx_reg x F U) as V. pose proof (link_in x F A I J) as K.
 destruct (choose_win (Lx x F) ltac:(intro E;rewrite E in K;contradiction)) as [Y W].
 unfold deg,mass. rewrite <- (map_length (strip x)),<-Lx_eq.
 destruct (le_lt_dec 8 (num Y (Lx x F))) as [H|H].
 - pose proof (at_most _ _ V (proj1 W)). pose proof (high_cut _ _ V (proj1 W) H).
   pose proof (dec_sum Y (Lx x F)). lia.
 - pose proof (point_limit _ _ x U I J). unfold k in *. pose proof (proj2 W _ K).
   pose proof (dec_sum (strip x A) (Lx x F)). lia.
Qed.
Definition ceiling (d:nat) : Z := match d with
 | 1%nat=>5 | 15%nat=>2883 | 16%nat=>3284 | 17%nat=>3703 | 18%nat=>4158 | 19%nat=>4631 | 20%nat=>5140
 | _=>13*Z.of_nat d*Z.of_nat d end%Z.
Lemma high_table d m :
 16<=d<=20 -> 8<=m<=10 -> m<=d -> d-m<=10 ->
 (block m + block (d-m) + 36*Z.of_nat m*Z.of_nat (d-m)<=ceiling d)%Z.
Proof.
 intros D M G H.
 assert (T:forallb (fun i=>forallb (fun j=>
   (10 <? i-j) || (block j + block (i-j)+36*Z.of_nat j*Z.of_nat (i-j)<=?ceiling i)%Z)
    [8;9;10]) [16;17;18;19;20]=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in T. specialize (T d ltac:(cbn;lia)). rewrite forallb_forall in T.
 specialize (T m ltac:(cbn;lia)). apply orb_true_iff in T as [T|T];[apply Nat.ltb_lt in T;lia|apply Z.leb_le,T].
Qed.
Lemma high_either d : 16<=d<=20 ->
 (8*Z.of_nat d*Z.of_nat d+10*Z.of_nat d*7+6<=ceiling d)%Z.
Proof.
 intros D. assert (T:forallb (fun i=>(8*Z.of_nat i*Z.of_nat i+10*Z.of_nat i*7+6<=?ceiling i)%Z)
   [16;17;18;19;20]=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in T. apply Z.leb_le,T;cbn;lia.
Qed.
Lemma high_value F x y : Regular 4 F -> In x (points F) -> 16<=length (starF x F) ->
 (adjusted F y x<=ceiling (length (starF x F)))%Z.
Proof.
 intros U I H. pose proof (all_degrees F U x I) as G. unfold deg,mass in G.
 apply in_points in I as (A&I&J). pose proof (link_in _ _ _ I J) as K.
 pose proof (Lx_reg x F U) as V.
 destruct (choose_win (Lx x F) ltac:(intro E;rewrite E in K;contradiction)) as [Y W].
 pose proof (at_most _ _ V (proj1 W)) as R.
 destruct (le_lt_dec 8 (num Y (Lx x F))) as [M|M].
 - pose proof (high_cut _ _ V (proj1 W) M).
   pose proof (dec_sum Y (Lx x F)) as T. assert (T0:length (Lx x F)=length (starF x F)) by (rewrite Lx_eq,map_length;auto).
   pose proof (split_cost _ _ y V (proj1 W) M) as B. unfold adjusted,value.
   eapply Z.le_trans;[exact B|].
   replace (length (touch Y (Lx x F))) with (length (starF x F)-num Y (Lx x F)) by lia.
   unfold mass. replace (length (touch Y (Lx x F))) with (length (starF x F)-num Y (Lx x F)) by lia.
   apply high_table;unfold num in *;lia.
 - pose proof (token_upper F x U) as A1. pose proof (toll_ub (deg (Lx x F) y)).
   pose proof (high_either (length (starF x F)) ltac:(lia)) as B.
   unfold credit,budget,singles,peakZ,mx,deg,mass in A1. rewrite (peak_eq _ _ W) in A1.
   set (n:=Z.of_nat (length (starF x F))) in *.
   set (m:=Z.of_nat (num Y (Lx x F))) in *.
   assert (E:(m<=7)%Z) by (unfold m;lia).
   assert (E1:(0<=n)%Z) by (unfold n;lia).
   pose proof (Z.div_mod (n*m) 2 ltac:(lia)).
   pose proof (Z.mod_pos_bound (n*m) 2 ltac:(lia)).
   pose proof (Z.le_min_l (2*(n*m/2)) (2*m*(n-m))).
   unfold adjusted,value. nia.
Qed.
Lemma value_bound F x : Regular 4 F -> In x (points F) ->
 (value F x<=ceiling (length (starF x F)))%Z.
Proof.
 intros U I. destruct (le_lt_dec 16 (length (starF x F))) as [M|M].
 - pose proof (high_value F x x U I M) as H. unfold adjusted in H.
   assert (J:deg (Lx x F) x=0%Z) by (unfold deg,mass;rewrite Lx_eq,through_map,Nat.eqb_refl;auto).
   rewrite J in H. unfold toll in H. lia.
 - destruct (Nat.eq_dec (length (starF x F)) 15) as [K|K].
   + rewrite K. apply value15_plain;[assumption|unfold deg,mass;rewrite K;auto].
   + destruct (Nat.eq_dec (length (starF x F)) 1) as [N|N].
     * rewrite N. unfold value. pose proof (Lx_reg x F U) as T.
       assert (G:length (Lx x F)=1) by (rewrite Lx_eq,map_length;exact N).
       destruct (Lx x F) as [|A [|B Q]];try discriminate.
       destruct (member_size _ _ T A (in_eq _ _)) as [S D].
       assert (V:length (inter A A)=3).
       { rewrite <- S. apply length_seteq_NoDup;[apply inter_NoDup,D|exact D|].
         split;intros z J;[apply in_inter_iff in J|apply in_inter_iff];tauto. }
       unfold pairsum,kernel. cbn [tally]. rewrite V. reflexivity.
     * pose proof (value_sq F x U) as B. unfold deg,mass in B.
       assert (E:forall d,d<16 -> d<>15 -> d<>1 -> ceiling d=(13*Z.of_nat d*Z.of_nat d)%Z).
       { intros d. destruct d as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|t]]]]]]]]]]]]]]]];try reflexivity;lia. }
       rewrite E by auto. exact B.
Qed.
Lemma positive_degree F x : In x (points F) -> 1<=length (starF x F).
Proof.
 intro I. apply in_points in I as (A&I&J).
 assert (G:In A (starF x F)) by (apply filter_In;split;[auto|apply memb_true_iff;auto]).
 destruct (starF x F);[contradiction|cbn;lia].
Qed.
Check all_degrees. Print Assumptions all_degrees.
Check value_bound. Print Assumptions value_bound.
