Require Export ThreeTips.
Import ListNotations. Local Open Scope nat_scope.
Lemma tips_in F a b c d e x : thin5 F a b c d e -> large F b x ->
 (~In x a \/ 10<=s F b x) -> incl (tips b c d) (supp F b x).
Proof.
 intros H G K. destruct (tips_nd _ _ _ _ _ _ (proj1 H)) as [N L].
 set (S:=inter (tips b c d) (supp F b x)).
 assert (NS:NoDup S) by (apply inter_NoDup,N).
 assert (I:incl S (supp F b x)) by (intros y Y;apply in_inter_iff in Y;tauto).
 destruct (le_dec 3 (length S)) as [J|J].
 { apply (incl_tran (m:=S));auto. apply NoDup_length_incl;[auto|lia|].
   intros z Z;apply in_inter_iff in Z;tauto. }
 exfalso.
 assert (A:forall l,present (singletons F b x) l -> length (inter S l)<=0 -> In x a /\ incl l a).
 { intros l P M;apply (avoidance _ _ _ _ _ _ _ _ H G P).
   intros z W Z. assert (Z1:In z (inter S l)).
   { apply in_inter_iff;split;auto. apply in_inter_iff;split;auto;apply (support_in _ _ _ _ P);auto. }
   destruct (inter S l);[contradiction|simpl in M;lia]. }
 destruct (few_hit _ _ _ [] [] S G (NoDup_nil _) ltac:(intros z []) ltac:(auto)
   (NoDup_nil _) ltac:(intros z []) NS I ltac:(intros z Z [])) as (l&P&_&M).
 assert (V:In x a).
 { apply (proj1 (A _ P ltac:(destruct (length S) as [|[|[|k]]];auto;lia))). }
 assert (B:10<=s F b x) by tauto.
 pose proof (proj1 H) as (U&O&_). destruct (circuit_members _ _ _ _ _ _ O) as (R&_).
 destruct (member_size _ _ U _ R) as (L1&N1).
 pose proof G as (_&_&X&_).
 assert (Y:exists z,In z (supp F b x) /\ ~In z a /\ ~In z S).
 { destruct (split_list (supp F b x) (fun z=>~In z a /\ ~In z S)) as [(z&Z&W)|T].
   - intros z Z;destruct (in_dec Nat.eq_dec z a),(in_dec Nat.eq_dec z S);tauto.
   - exists z;tauto.
   - assert (P1:incl (x::supp F b x) (a++S)).
     { intros z [<-|Z];apply in_app_iff;auto. specialize (T z Z);destruct (in_dec Nat.eq_dec z a),(in_dec Nat.eq_dec z S);tauto. }
     assert (P2:NoDup (x::supp F b x)) by (constructor;[exact (support_away F b x _ X)|apply points_NoDup]).
     pose proof (NoDup_incl_length P2 P1);rewrite app_length in H0;cbn [length] in H0.
     pose proof (six_points _ _ _ G);lia. }
 destruct Y as (z&Z&ZA&ZS).
 assert (D:NoDup [z]) by (repeat constructor;simpl;tauto).
 destruct (few_hit _ _ _ [z] [z] S G D ltac:(intros y [<-|[]];auto)
   ltac:(simpl;lia) D (incl_refl _) NS I ltac:(intros y Y1 [E|[]];subst;contradiction))
    as (q&Q&[_ T]&W).
 assert (ZQ:In z q) by (specialize (T z (in_eq _ _));apply in_inter_iff in T;tauto).
 apply ZA. assert (M1:length (inter S q)<=0).
  {
 cbn [length] in W. unfold few in W. rewrite (proj2 (Nat.leb_le _ _) B) in W.
 destruct (length S) as [|[|[|k]]];auto;lia. }
 apply (proj2 (A _ Q M1)),ZQ.
Qed.
