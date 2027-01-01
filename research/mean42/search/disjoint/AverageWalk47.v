(** Apply the cell search to a weighted equality profile. *)
Require Export AverageTable47 AverageMove47.
Import ListNotations. Local Open Scope nat_scope.

Lemma read_cert47 z m p : compatible z m p -> score z m p=47 ->
 complete47 (limits47 z m p) (tr z) (rev47 p)=true.
Proof.
 intros (A&B&C&D) E. pose proof cert47 as K. rewrite forallb_forall in K.
 specialize (K _ A);rewrite forallb_forall in K;specialize (K m ltac:(apply in_seq;lia)).
 rewrite forallb_forall in K;specialize (K _ C);unfold edge_test47 in K;rewrite D,E in K;exact K.
Qed.

Theorem walk_sound47 T ts F R S n B :
 marked49 F R T -> flags47 F R S -> (nth 0 S 0<8 -> nth 0 S 0=nth 0 T 0) ->
 (forall i, nth i S 0<=8) -> length S=4 -> based49 F n B -> 4<=n -> valid49 ts=true ->
 remaining49 F R B ts -> walk47 S ts n B=true -> False.
Proof.
 revert F R n B. induction ts as [|[t m] ts IH];intros F R n B U Flags Z0 Bounds W J N V D Run.
 - cbn [walk47] in Run.
   destruct (Nat.leb_spec 8 (nth 0 S 0)) as [|Small];[discriminate|].
   unfold end49 in Run. assert (Q:supports49 S B=false).
   { unfold supports49. rewrite (proj2 (Nat.leb_gt 9 (nth 1 S 0)) ltac:(specialize (Bounds 1);lia));reflexivity. }
   rewrite Q,(Z0 Small) in Run;exact (small_stop49 _ _ _ _ _ U J Run).
 - cbn [valid49] in V. rewrite !andb_true_iff in V;destruct V as ((A&M)&Y).
   destruct (valid_task49 _ _ A) as (D1&D2&D3&D4).
   destruct (D t m (in_eq _ _)) as [L E].
   destruct (cell_shape49 _ _ _ _ (proj1 U) (proj1 (proj2 U)) (proj1 (proj2 (proj2 U))) D1 D4 L)
     as (P&Q&Z&H&X).
   destruct (compress49 _ _ _ N Q Z H) as (f&g&u&G&K&I&Perm).
   destruct (extend49 _ _ _ _ _ _ _ U J N G K) as (U1&J1&C).
   pose proof (map_bundle49 f _ _ _ _ X) as Map.
   assert (F1:map f t=t).
   { apply map_same49. intros i O;apply K. specialize (D2 i O);unfold root4 in D2;cbn in D2;lia. }
   rewrite F1 in Map.
   destruct (perm_bundle49 _ _ _ _ _ Perm Map) as (rows&R1&R2).
   destruct (base_bundle49 _ _ _ _ _ _ N D1 D2 D4 I R1) as (ND&BQ).
   set (n':=n+(points_needed49 t m-length u)).
   assert (J2:based49 (rmapF f F) n' B).
   { intros b b1;destruct (J1 _ b1) as (b2&b3&b4);split;[auto|split;auto].
     intros i O;unfold n';specialize (b4 _ O);lia. }
   pose proof (carry47 _ _ _ _ _ _ (proj1 (proj2 U)) (proj1 (proj2 (proj2 U))) Flags N G K) as Next.
   destruct (add_ok47 _ _ _ _ _ _ _ U1 Next W J2 ND) as (B'&Y1&Y2&Y3).
   + intros b O;split;[apply R2,O|]. destruct (BQ _ O) as [P1 [P2 _]];split;auto.
   + intros x y O O1;apply (trace_diff49 t);[apply (BQ _ O)|apply E,O1].
   + apply (IH _ _ _ _ U1 Next Z0 Bounds W Y2 ltac:(unfold n';lia) Y).
     * intros a b O. destruct (D a b (in_cons _ _ _ O)) as [P1 P2].
       pose proof (valid_task49 _ _ (tasks49 _ _ Y O)) as (_&H1&_).
       split;[rewrite C;auto|]. intros w P3. apply Y3,in_app_iff in P3 as [P3|P3];[|apply P2,P3].
       rewrite forallb_forall in M;specialize (M _ O);cbn [fst] in M.
       rewrite negb_true_iff in M. intro H2.
       assert (Z1:SetEq t a) by (eapply SetEq_trans;[apply SetEq_sym;exact (proj2 (proj2 (BQ _ P3)))|exact H2]).
       apply seteqf_correct in Z1;congruence.
     * cbn [walk47] in Run. unfold step49 in Run. rewrite forallb_forall in Run;specialize (Run _ I).
       rewrite forallb_forall in Run;specialize (Run _ R1). rewrite Y1 in Run;exact Run.
Qed.

Lemma root_total47 F R a b c d :
 marked49 F R [a;b;c;d] ->
 1+Profiles.pairs (ps F R 0 1 2 3)+fold_right Nat.add 0 [a;b;c;d]+length (missing49 F R)=length (Meeting R F).
Proof.
 intros (U&I&E&K).
 assert (V:Frame R 0 1 2 3) by (split;[repeat constructor;cbn;lia|exact E]).
 pose proof (proj1 (expand _ _ _ _ _ V F)) as Z.
 rewrite (full_ct _ _ U I),!single_length in Z by (apply E;unfold root4;cbn;auto).
 rewrite (missing_count49 _ _ U I E).
 specialize (K 0 ltac:(lia)) as A;specialize (K 1 ltac:(lia)) as B;
 specialize (K 2 ltac:(lia)) as C;specialize (K 3 ltac:(lia)) as D.
 cbn [nth] in A,B,C,D. unfold Profiles.pairs,ps.
 cbn [fold_right i j Profiles.k Profiles.l Profiles.u v];lia.
Qed.

Lemma run47 F R a b c d S h :
 marked49 F R [a;b;c;d] -> flags47 F R S ->
 (nth 0 S 0<8 -> nth 0 S 0=a) ->
 (forall i,nth i S 0<=8) -> length S=4 ->
 length (Meeting R F)=1+Profiles.pairs (ps F R 0 1 2 3)+h+a+b+c+d ->
 complete47 S h (ps F R 0 1 2 3)=true -> False.
Proof.
 intros U Flags Z0 Bounds W T K.
 pose proof (root_total47 _ _ _ _ _ _ U) as L. cbn [fold_right] in L.
 assert (I:length (missing49 F R)=h) by lia.
 unfold complete47 in K;rewrite forallb_forall in K;specialize (K _ (chosen49 F R)).
 rewrite I,Nat.eqb_refl in K;apply andb_true_iff in K as [Q H].
 destruct U as (A&B&C&D).
 assert (J:based49 F 4 [root4]).
 { intros r [<-|[]];split;[exists R;split;auto;apply SetEq_sym,C|].
   split;[exists 0,1;unfold root4;cbn;lia|intros i P;apply (root_mem49 _ _ C),C,P]. }
 apply (walk_sound47 _ _ F R _ _ _ (conj A (conj B (conj C D))) Flags Z0 Bounds W J ltac:(lia) Q);[|exact H].
 intros t m Z;split;[apply (plan_counts49 _ _ A B C),Z|].
 intros x [<-|[]] Z1. apply (proj1 (proj2 (proj2 (valid_task49 _ _ (tasks49 _ _ Q Z))))).
 eapply SetEq_trans;[|exact Z1];apply equiv;intro i;rewrite in_inter_iff;tauto.
Qed.
