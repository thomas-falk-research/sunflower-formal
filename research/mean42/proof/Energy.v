(** The global objective and its two per-star inequalities. *)
Require Export Pressure.
Import ListNotations. Local Open Scope Z_scope.
Lemma tally_exchange {X Y} (f:X->Y->Z) U V :
 tally (fun x=>tally (f x) V) U = tally (fun y=>tally (fun x=>f x y) U) V.
Proof.
 induction U as [|a U IH].
 - induction V;cbn [tally] in *;lia.
 - cbn [tally]. rewrite IH. clear IH. induction V;cbn [tally];try ring;rewrite <-IHV;ring.
Qed.
Lemma sum_same {X} (f g:X->Z) L : (forall x,In x L -> f x=g x) -> tally f L=tally g L.
Proof.
 induction L as [|a L IH];intros T;[reflexivity|]. cbn [tally].
 rewrite (T a (or_introl eq_refl)),IH;[reflexivity|intros;apply T;right;auto].
Qed.
Lemma sum_sub {X} (f g:X->Z) L :
 tally (fun x=>f x-g x) L=tally f L-tally g L.
Proof. induction L;cbn [tally];lia. Qed.
Lemma sum_mark {X} (p:X->bool) (L:list X) v :
 tally (fun a=>if p a then v else 0) L = v*mass (filter p L).
Proof.
 unfold mass. induction L as [|a L IH];cbn [tally filter];[simpl;ring|].
 destruct (p a);cbn [length];[rewrite Nat2Z.inj_succ|];rewrite IH;ring.
Qed.
Lemma sum_lte {X} (f g:X->Z) L : (forall a,In a L -> f a<=g a) -> tally f L<=tally g L.
Proof.
 induction L as [|a L IH];intro H;[reflexivity|].
 specialize (IH (fun x J=>H x (or_intror J))). specialize (H a (or_introl eq_refl)).
 cbn [tally];lia.
Qed.
Definition deg F x := mass (starF x F).
Definition peakZ F x := Z.of_nat (mx F x).
Definition price d m := Z.min (2*d*(d+m)) (3*d*d-(d-2*m)^2).
Definition bill F x A := if memb x A
  then 2*(deg F x + Z.of_nat (s F A x)) else 0.
Definition cost F x := price (deg F x) (peakZ F x).
Definition energy F := tally (cost F) (points F).
Definition square_sum F := tally (fun x=>deg F x * deg F x) (points F).
Definition triples F A := tally (fun x=>Z.of_nat (ht F A x)) A.
Definition T F := tally (triples F) F.
Lemma star_bill F x : Regular 4 F -> In x (points F) ->
  tally (bill F x) F <= cost F x.
Proof.
 intros U J. unfold cost,price. apply Z.min_glb.
 - transitivity (tally (fun A=>if memb x A then 2*(deg F x+peakZ F x) else 0) F).
   + apply sum_lte. intros A I. unfold bill,peakZ. destruct (memb x A) eqn:H;[|lia].
     apply memb_true_iff in H. pose proof (proj1 (local_link _ _ _ U I H)). lia.
   + rewrite sum_mark. unfold deg,starF. nia.
 - assert (E:forall L, tally (bill F x) L =
       3*deg F x*mass (starF x L) + tally (pressure F x) L).
   { unfold bill,pressure,deg,starF,mass. induction L as [|A L IH];[cbn;ring|].
     cbn [tally filter]. rewrite IH. destruct (memb x A);cbn [length];[rewrite Nat2Z.inj_succ|];ring. }
   rewrite E. pose proof (sum_pressure F x U J). unfold deg,peakZ. lia.
Qed.
Lemma incidence_tally n F A (f:nat->Z) : Regular n F -> In A F ->
 tally (fun x=>if memb x A then f x else 0) (points F) = tally f A.
Proof.
 intros U I.
 assert (G:Permutation (filter (fun x=>memb x A) (points F)) A).
 { apply NoDup_Permutation;[apply NoDup_filter,points_NoDup|apply (member_size _ _ U _ I)|].
   intro x. rewrite filter_In,memb_true_iff. split;[tauto|intro J;split;auto;apply in_points;exists A;auto]. }
 rewrite <- (tsum_perm f _ _ G). generalize (points F). intros P.
 induction P as [|x L IH];[reflexivity|]. cbn [tally filter].
 destruct (memb x A);cbn [tally];lia.
Qed.
Lemma row_bill F R : Regular 4 F -> In R F ->
 tally (fun x=>bill F x R) (points F) =
  4*mass (Meeting R F) + 4 + 2*triples F R.
Proof.
 intros U I. unfold bill. rewrite (incidence_tally 4) by assumption.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&_).
 destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&G).
 assert (A:In a R) by (apply G;auto). assert (B:In b R) by (apply G;auto).
 assert (C:In c R) by (apply G;auto). assert (D':In d R) by (apply G;auto).
 destruct (expand R a b c d H F) as [Q Z].
 pose proof (proj2 (expand _ _ _ _ _ (frame_bacd _ _ _ _ _ H) F)) as X.
 pose proof (proj2 (expand _ _ _ _ _ (frame_cabd _ _ _ _ _ H) F)) as Y1.
 pose proof (proj2 (expand _ _ _ _ _ (frame_dabc _ _ _ _ _ H) F)) as W.
 rewrite (pair_flip F R b a) in X.
 rewrite (pair_flip F R c a),(pair_flip F R c b) in Y1.
 rewrite (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c) in W.
 pose proof (full_ct _ _ U I).
 unfold triples. rewrite !(tsum_perm _ _ _ P). cbn [tally]. unfold deg,mass.
 rewrite <- (single_length _ _ _ A),<- (single_length _ _ _ B),
   <- (single_length _ _ _ C),<- (single_length _ _ _ D'). lia.
Qed.
Theorem energy_bound F : Regular 4 F ->
  4*total_meetings F + 4*mass F + 2*T F <= energy F.
Proof.
 intro U. unfold energy. transitivity (tally (fun x=>tally (bill F x) F) (points F)).
 2:{ apply sum_lte. intros x J. apply star_bill;auto. }
 rewrite tally_exchange. unfold total_meetings,T.
 generalize (incl_refl F). generalize F at 1 4 5 7 10. intros L.
 induction L as [|A L IH];intro J;[unfold mass;cbn;lia|].
 specialize (IH (fun x K=>J x (or_intror K))).
 cbn [tally]. rewrite (row_bill _ _ U (J _ (in_eq _ _))). unfold mass in *. cbn [length]. lia.
Qed.
Print Assumptions energy_bound.
