Require Export ScreenSix.
Import ListNotations. Local Open Scope nat_scope.
Section Indexed.
Context {avoid : Family}.
Inductive fee6 := Pass6 (p:row) | Meet6 (p:row) | Cell6 (p t:row).
Definition worth6 z := match z with
 | Pass6 p=>match length p with 1=>20|3=>2|_=>1 end
 | Meet6 p=>50
 | Cell6 p t=>if length t=?1 then 10 else 3 end.
Definition valid6 W L z := match z with
 | Pass6 p => cg_nodupb p && containsb p W && memb (length p) [1;3;4]
 | Meet6 p => seedb L p
 | Cell6 p t => seedb L p && containsb t p && cg_nodupb t && memb (length t) [1;2]
 end.
Definition pay6 z q := match z with
 | Pass6 p => containsb p q
 | Meet6 p => negb (disjointb p q)
 | Cell6 p t => face p t q end.
Definition earns6 F g W z := filter (fun r=>pay6 z (pull g r W)) F.
Lemma contains_pull g W p r : incl p W -> (containsb p (pull g r W)=true <-> Subset (rmap g p) r).
Proof.
 intro I;rewrite containsb_true_iff;split.
 - intros H y Y;apply in_rmap_iff in Y as (i&A&->);specialize (H _ A);apply ipull in H;tauto.
 - intros H i A;apply ipull;split;auto;apply H,in_map,A.
Qed.
Lemma through_four F p : Regular 4 F -> NoDup p -> length p=4 ->
 length (filter (containsb p) F)<=1.
Proof.
 intros U N D. assert (H:forall r,In r (filter (containsb p) F) -> In r F /\ SetEq p r).
 { intros r R;apply filter_In in R as [R K];split;auto.
   apply Subset_eq_length_SetEq;auto;[apply containsb_true_iff,K|].
   rewrite D,(proj1 (member_size _ _ U _ R));auto. }
 pose proof (NoDup_filter (containsb p) (simple _ U)) as T.
 destruct (filter (containsb p) F) as [|a [|b l]];simpl;try lia.
 destruct (H a ltac:(left;auto)) as (A&I),(H b ltac:(right;left;auto)) as (B&J).
 assert (E:a=b) by (apply (@SetNoDup_setEq_eq F a b);[apply U|auto|auto|eapply SetEq_trans;[apply SetEq_sym,I|exact J]]).
 subst;inversion T;subst;exfalso;intuition.
Qed.
Lemma pass_bound F g W L p : numbered_for avoid F g W L -> valid6 W L (Pass6 p)=true ->
 length (earns6 F g W (Pass6 p))<=worth6 (Pass6 p).
Proof.
 intros (U&N&NW&(h&J)&S) Y. cbn [valid6] in Y.
 rewrite !andb_true_iff,containsb_true_iff,memb_true_iff in Y. destruct Y as [[Q I] T].
 apply nodupb_NoDup in Q.
 assert (K:earns6 F g W (Pass6 p)=filter (containsb (rmap g p)) F).
 { apply filter_ext;intro r;apply boolProp. cbn [pay6];rewrite (contains_pull _ _ _ _ I),containsb_true_iff;tauto. }
 rewrite K. pose proof (rmap_NoDup _ _ J _ Q) as G.
 cbn [worth6];destruct T as [E|[E|[E|[]]]];rewrite <-E.
 - destruct p as [|x [|y l]];try discriminate.
   change (length (filter (fun u=>memb (g x) u && true) F)<=20).
   assert (A:length (starF (g x) F)<=20).
   { destruct (in_dec Nat.eq_dec (g x) (points F)) as [R|R].
     - pose proof (all_degrees F U _ R);unfold Energy.deg,mass in *;lia.
     - destruct (starF (g x) F) as [|a l] eqn:H;[simpl;lia|].
       assert (V:In a (starF (g x) F)) by (rewrite H;left;auto).
       apply filter_In in V as (V&B);apply memb_true_iff in B;exfalso;apply R,in_points;exists a;auto. }
   erewrite filter_ext;[exact A|intros;rewrite andb_true_r;auto].
 - apply three_limit;auto;unfold rmap;rewrite map_length;auto.
 - apply through_four;auto;unfold rmap;rewrite map_length;auto.
Qed.
Lemma meet_bound F g W L p : numbered_for avoid F g W L -> In p L ->
 length (earns6 F g W (Meet6 p))<=50.
Proof.
 intros (U&N&NW&(h&J)&S) Y;destruct (S _ Y) as (Q&I&a&A&E).
 eapply Nat.le_trans;[|exact (meeting50 F a (proj1 U) (proj1 (proj2 U)) (proj2 (proj2 U)) A)].
 apply NoDup_incl_length;[apply NoDup_filter,simple,U|].
 intros r K;apply filter_In in K as [K H];apply filter_In;split;auto.
 cbn [pay6] in H. rewrite negb_true_iff,<- Bool.not_true_iff_false,disjointb_correct,<-width_zero,
  (vis_width _ _ _ _ _ _ J Q I (proj2 (member_size _ _ U _ A)) E),width_zero,
  <-disjointb_correct,Bool.not_true_iff_false,<-negb_true_iff in H;auto.
Qed.
End Indexed.
