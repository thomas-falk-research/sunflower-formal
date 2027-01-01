(** No member meets 50 sets, counting the member itself. *)
Require Export RootWalk49.
Import ListNotations. Local Open Scope nat_scope.

Definition missing49 F R := filter (fun i=>0<?ht F R i) root4.
Lemma chosen49 F R : In (missing49 F R) (subs_le 4 root4).
Proof.
 unfold missing49;apply filter_in_subs_le.
 change (length (filter (fun i=>0<?ht F R i) root4)<=length root4). rewrite <-(filter_length (fun i=>0<?ht F R i) root4);lia.
Qed.
Lemma missing_count49 F R : Regular 4 F -> In R F -> SetEq R root4 ->
 length (missing49 F R)=ht F R 0+ht F R 1+ht F R 2+ht F R 3.
Proof.
 intros U I E.
 assert (K:forall L,incl L root4 ->
   length (filter (fun i=>0<?ht F R i) L)=fold_right Nat.add 0 (map (ht F R) L)).
 { induction L as [|i L IH];[reflexivity|]. intro H;cbn [filter map fold_right].
   assert (J:In i R) by (apply E,H;left;auto).
   specialize (IH (fun x X=>H x (in_cons _ _ _ X))).
   pose proof (ht_cap _ _ _ U I J).
   destruct (Nat.ltb_spec 0 (ht F R i));cbn [length];lia. }
 unfold missing49;rewrite K by apply incl_refl;unfold root4;cbn [map fold_right];lia.
Qed.

Lemma plan_counts49 F R : Regular 4 F -> In R F -> SetEq R root4 ->
 forall t m,In (t,m) (plan49 (ps F R 0 1 2 3) (missing49 F R)) -> ct F R t=m.
Proof.
 intros U I E t m H;apply in_app_iff in H as [H|H].
 - apply in_map_iff in H as (x&V&J);injection V as V1 V2;subst t m.
   apply filter_In in J as [J K];apply Nat.ltb_lt in K.
   pose proof (ht_cap F R x U I (proj2 E _ J)) as G.
   assert (Z:SetEq (setminus root4 [x]) (strip x R)).
   { unfold strip;apply equiv;intro z;rewrite !in_setminus_iff;rewrite (proj1 (equiv _ _) E);tauto. }
   change (ct F R (setminus root4 [x])=1). rewrite (equal_ct49 F R _ _ Z). change (ht F R x=1);lia.
 - cbn [In] in H;repeat destruct H as [H|H];try contradiction;inversion H;reflexivity.
Qed.

Lemma root_total49 F R a b c d :
 marked49 F R [a;b;c;d] -> length (Meeting R F)=50 ->
 1+Profiles.pairs (ps F R 0 1 2 3)+fold_right Nat.add 0 [a;b;c;d]+length (missing49 F R)=50.
Proof.
 intros (U&I&E&K) T.
 assert (V:Frame R 0 1 2 3) by (split;[repeat constructor;cbn;lia|exact E]).
 pose proof (proj1 (expand _ _ _ _ _ V F)) as Z.
 rewrite T,(full_ct _ _ U I),!single_length in Z by (apply E;unfold root4;cbn;auto).
 rewrite (missing_count49 _ _ U I E).
 specialize (K 0 ltac:(lia)) as A;specialize (K 1 ltac:(lia)) as B;
 specialize (K 2 ltac:(lia)) as C;specialize (K 3 ltac:(lia)) as D.
 cbn [nth] in A,B,C,D. unfold Profiles.pairs,ps.
 cbn [fold_right i j Profiles.k Profiles.l Profiles.u v];lia.
Qed.

(** State the same check as all_cases49 with the forallb explicit.
    This lets the kernel specialize it without first reducing the whole
    search by ordinary conversion. Both proofs use checked VM reduction. *)
Lemma direct49 : forallb (fun q=>try49 (fst q) (snd q)) shapes49=true.
Proof. vm_compute;reflexivity. Qed.
Lemma choose_step49 S p H :
 In (S,p) shapes49 -> In H (subs_le 4 root4) ->
 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=50 ->
 valid49 (plan49 p H)=true /\ walk49 S (plan49 p H) 4 [root4]=true.
Proof.
 intros V I L.
 assert (from_list:forall (Y:Type) (l:list Y) (f:Y->bool) x,
    forallb f l=true -> In x l -> f x=true).
 { intros Y l f x M;apply forallb_forall;exact M. }
 split.
 - exact (from_list _ _ _ _ (from_list _ _ _ _ valid_all49 V) I).
 - pose proof (from_list _ _ _ _ (from_list _ _ _ _ direct49 V) I) as A.
   change ((if 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=?50
      then walk49 S (plan49 p H) 4 [root4] else true)=true) in A.
   rewrite L in A;exact A.
Qed.

Lemma run_root49 F R a b c d :
 marked49 F R [a;b;c;d] -> length (Meeting R F)=50 ->
 In ([a;b;c;d],ps F R 0 1 2 3) shapes49 -> False.
Proof.
 intros U T V. pose proof (root_total49 _ _ _ _ _ _ U T) as L.
 destruct (choose_step49 _ _ _ V (chosen49 F R) L) as [Q H].
 destruct U as (A&B&C&D).
 assert (J:based49 F 4 [root4]).
 { intros r [<-|[]];split;[exists R;split;auto;apply SetEq_sym,C|].
   split;[exists 0,1;unfold root4;cbn;lia|intros i P;apply (root_mem49 _ _ C),C,P]. }
 apply (walk_sound49 _ F R _ _ _ (conj A (conj B (conj C D))) eq_refl J ltac:(lia) Q);[|exact H].
 intros t m Z;split;[apply (plan_counts49 _ _ A B C),Z|].
 intros x [<-|[]] W. apply (proj1 (proj2 (proj2 (valid_task49 _ _ (tasks49 _ _ Q Z))))).
 eapply SetEq_trans;[|exact W];apply equiv;intro i;rewrite in_inter_iff;tauto.
Qed.

Theorem exclude50 F R : Regular 4 F -> In R F -> length (Meeting R F)<>50.
Proof.
 intros U I H. destruct (shape_coverage49 _ _ U I H) as (a&b&c&d&E&V).
 destruct (move_root49 _ _ _ _ _ _ U I E) as (L&Y&M&P&Q).
 unfold root49 in V;rewrite P in V.
 exact (run_root49 _ _ _ _ _ _ M (eq_trans Q H) V).
Qed.

Theorem meeting49 : MeetingBound 4 49.
Proof.
 intros F R U D N I. pose proof (meeting50 F R U D N I).
 pose proof (exclude50 F R (conj U (conj D N)) I);lia.
Qed.

Corollary floor49 F n : Regular 4 F -> length F=n -> forall R,In R F -> n-49<=num R F.
Proof.
 intros (U&D&V) L R I. pose proof (meeting49 F R U D V I).
 pose proof (meeting_disjoint_partition R F);unfold num,miss;lia.
Qed.
