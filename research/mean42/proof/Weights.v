From Coq Require Export ZArith.
Require Export Links WeightedRoot Bridge Profiles.
Import ListNotations.
Local Open Scope nat_scope.
Definition strip x A := setminus A [x].
Definition starF x F := filter (memb x) F.
Definition Lx x F := link [x] F.
Definition s F R x := num (strip x R) (Lx x F).
Definition k F R x := length (touch (strip x R) (Lx x F)).
Definition peak L := fold_right Nat.max 0 (map (fun Y=>num Y L) L).
Definition mx F x := peak (Lx x F).
Definition marked F R x := (9 <=? mx F x)||(8 <=? s F R x).
Definition wx F x R :=
 if memb x R then contribution (s F R x) (mx F x) (k F R x) else 0%Z.
Definition weights F := map (wx F) (points F).
Lemma Lx_eq x F : Lx x F=map (strip x) (starF x F).
Proof.
 unfold Lx,link,strip,starF. f_equal. apply filter_ext. intro B.
 cbn [containsb forallb]. apply andb_true_r.
Qed.
Lemma link_in x F A : In A F -> In x A -> In (strip x A) (Lx x F).
Proof. intros I J. rewrite Lx_eq. apply in_map,filter_In. split;auto. apply memb_true_iff,J. Qed.
Lemma Lx_reg x F : Regular 4 F -> Regular 3 (Lx x F).
Proof. intro H. exact (reg_link _ _ [x] H ltac:(repeat constructor;auto)). Qed.
Lemma peak_eq L Y : win L Y -> peak L=num Y L.
Proof.
 intros [I W]. unfold peak.
 assert (Q:forall P, incl P L -> fold_right Nat.max 0 (map (fun A=>num A L) P)<=num Y L).
 { induction P;intros K;simpl;[lia|]. apply Nat.max_lub;[apply W,K,in_eq|].
   apply IHP. intros x H. apply K. right;auto. }
 assert (G:forall P, In Y P -> num Y L<=fold_right Nat.max 0 (map (fun A=>num A L) P)).
 { induction P;intros J;[contradiction|]. simpl. destruct J as [->|J].
   - apply Nat.le_max_l.
   - eapply Nat.le_trans;[apply IHP,J|apply Nat.le_max_r]. }
 apply Nat.le_antisymm;[apply Q,incl_refl|apply G,I].
Qed.
Lemma local_link F R x : Regular 4 F -> In R F -> In x R ->
 s F R x <= mx F x /\
 (7<=mx F x<=8 -> s F R x + k F R x <= 16) /\
 (marked F R x = true -> PB 3 (touch (strip x R) (Lx x F))).
Proof.
 intros U I J. pose proof (link_in x F R I J) as K. pose proof (Lx_reg x F U) as T.
 destruct (choose_win (Lx x F) ltac:(intro E;rewrite E in K;contradiction)) as [Y W].
 pose proof (peak_eq _ _ W) as E. unfold marked,s,k,mx. rewrite E.
 split;[apply W,K|]. split.
 - intro Z. rewrite dec_sum. exact (cap16 _ _ T W Z).
 - intro Z. assert (Reg:Regular 3 (touch (strip x R) (Lx x F))) by (apply reg_filter,T).
   destruct Reg as (A&B&C). split;[assumption|split;[assumption|split;[|assumption]]].
   apply orb_true_iff in Z. destruct Z as [Z|Z];apply Nat.leb_le in Z.
   + destruct (opposite _ _ T (proj1 W) Z _ K) as [(_&_&V)|(_&_&V)]; rewrite V.
     * exact (apart_inter 2 _ _ T (proj1 W)).
     * exact (cross_inter _ _ T (proj1 W) ltac:(lia)).
   + apply cross_inter;assumption.
Qed.
Lemma part_perm {X:Type} (p:X->bool) L :
 Permutation L (filter p L ++ filter (fun a=>negb (p a)) L).
Proof.
 induction L as [|a L IH];simpl;[constructor|]. destruct (p a);simpl.
 - apply perm_skip,IH.
 - eapply Permutation_trans;[apply perm_skip,IH|apply Permutation_middle].
Qed.
Lemma split_zero F (w:weight) : (forall R, In R F -> w R = 0%Z) -> Split F w.
Proof. intro H. exists [],[],F. repeat split; first [apply Permutation_refl|intros R I;contradiction|assumption]. Qed.
Lemma pulled (p:row->bool) x F :
 length (filter (fun A=>p (strip x A)) (starF x F))=length (filter p (Lx x F)).
Proof.
 rewrite Lx_eq. generalize (starF x F). intro Q. induction Q as [|a Q IH];[reflexivity|].
 simpl. destruct (p (strip x a));simpl;auto.
Qed.
Lemma split_point F x : Regular 4 F -> In x (points F) -> Split F (wx F x).
Proof.
 intros U I. apply in_points in I as (A&I&J).
 pose proof (link_in x F A I J) as K. pose proof (Lx_reg x F U) as T.
 destruct (choose_win (Lx x F) ltac:(intro E;rewrite E in K;contradiction)) as [Y W].
 pose proof (peak_eq _ _ W) as E.
 destruct (9 <=? mx F x) eqn:H.
 2:{ apply split_zero. intros R _. unfold wx,contribution. rewrite H. destruct (memb x R);reflexivity. }
 assert (Z:9<=num Y (Lx x F)) by (apply Nat.leb_le in H;unfold mx in H;lia).
 set (p:= fun R=>disjointb Y (strip x R)).
 exists (filter p (starF x F)),(filter (fun a=>negb (p a)) (starF x F)),(filter (fun a=>negb (memb x a)) F).
 split.
 - eapply Permutation_trans;[apply (part_perm (memb x))|].
   rewrite app_assoc. apply Permutation_app_tail,part_perm.
 - assert (M:length (filter p (starF x F))=num Y (Lx x F)) by (exact (pulled (disjointb Y) x F)).
   assert (N:length (filter (fun a=>negb (p a)) (starF x F))=length (touch Y (Lx x F))) by
      (exact (pulled (fun a=>negb (disjointb Y a)) x F)).
   split;[|split];intros R V;apply filter_In in V as [V B].
   + apply filter_In in V as [V C]. assert (L:=link_in x F R V (proj1 (memb_true_iff _ _) C)).
     unfold wx,contribution,s,k,delta,mass,num. rewrite C,H,M,N.
     destruct (opposite _ _ T (proj1 W) Z _ L) as [(_&D&G)|(D&_)].
     *
       rewrite D,G. reflexivity.
     * apply filter_In in D as [_ D]. unfold p in B. rewrite B in D. discriminate.
   + apply filter_In in V as [V C]. assert (L:=link_in x F R V (proj1 (memb_true_iff _ _) C)).
     unfold wx,contribution,s,k,delta,mass. rewrite C,H,M,N.
     destruct (opposite _ _ T (proj1 W) Z _ L) as [(D&_)|(_&D&G)].
     * apply filter_In in D as [_ D]. unfold p in B. rewrite D in B. discriminate.
     * unfold num. rewrite D,G. reflexivity.
   + apply negb_true_iff in B. unfold wx. rewrite B. reflexivity.
Qed.
Lemma weights_valid F : Regular 4 F -> Forall (Split F) (weights F).
Proof. intro H. apply Forall_forall. intros w Hw. apply in_map_iff in Hw as (x&<-&I). apply split_point;auto. Qed.
Lemma gain_eq F R : Regular 4 F -> In R F ->
 gain (weights F) R = tally (fun x=>contribution (s F R x) (mx F x) (k F R x)) R.
Proof.
 intros H I. unfold weights,gain.
 assert (T:forall P, tally (fun g=>g R) (map (wx F) P)=
      tally (fun x=>contribution (s F R x) (mx F x) (k F R x)) (filter (fun x=>memb x R) P)).
 { induction P as [|x P IH];[reflexivity|]. cbn [map tally filter]. rewrite IH.
   unfold wx at 1. destruct (memb x R);reflexivity. }
 rewrite T. apply tsum_perm. apply NoDup_Permutation.
 - apply NoDup_filter,points_NoDup.
 - exact (proj2 (member_size _ _ H _ I)).
 - intro x. rewrite filter_In,memb_true_iff. split;[tauto|intro Q;split;auto;apply in_points;exists R;auto].
Qed.
Print Assumptions split_point.
Print Assumptions local_link.
