Require Export Tip.
Import ListNotations. Local Open Scope nat_scope.
Lemma bound_ab F a b c d e : corner5 F a b c d e -> length (common F a b)<=6.
Proof.
 intro H. destruct (tip _ _ _ _ _ _ H) as (t&T&Y&G).
 pose proof H as (U&P&(_&BC&_)&_).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&_&_&ce&_).
 destruct (member_size _ _ U _ C) as (L&M).
 assert (K:length (setminus c b)=3).
 { rewrite (width_sym _ _ _ U B C) in BC. pose proof (split_len c b);unfold width in BC;lia. }
 assert (Z:~In t (setminus c b)).
 { intro J;apply in_setminus_iff in J;apply (ce _ (proj1 J) Y). }
 assert (N:NoDup (setminus c b)) by nd.
 destruct (setminus c b) as [|u [|v [|w [|q l]]]] eqn:J;try discriminate.
 set (S:=fun x y=>filter (containsb [t;x;y]) F).
 assert (I:incl (common F a b) (S u v++S u w++S v w)).
 { intros r K1;apply in_DisjointFrom in K1 as [K1 X];apply in_DisjointFrom in K1 as [K1 Y1].
   destruct (miss_ab _ _ _ _ _ _ _ H K1 X Y1) as (Q&V).
   destruct (G _ X Q) as (O&_).
   assert (D1:NoDup (firstn 2 (inter c r))).
   { pose proof (@inter_NoDup c r M) as Z1.
     destruct (inter c r) as [|i [|j l]];simpl;auto.
     inversion Z1;subst;repeat constructor;simpl in *;intuition. }
   assert (D2:length (firstn 2 (inter c r))=2) by (rewrite firstn_length;unfold width in V;lia).
   assert (D3:incl (firstn 2 (inter c r)) (inter c r)).
   { intros z W;rewrite <-(firstn_skipn 2 (inter c r));apply in_or_app;auto. }
   assert (D4:incl (firstn 2 (inter c r)) [u;v;w]).
   { rewrite <-J;intros z W;apply D3,in_inter_iff in W;apply in_setminus_iff;split;[tauto|].
     intro J1;apply (Y1 _ J1);tauto. }
   assert (D5:forall x y,SetEq (firstn 2 (inter c r)) [x;y] -> In r (S x y)).
   { intros x y [_ AA];apply filter_In;split;auto. apply containsb_true_iff.
     intros z [<-|W];auto;apply AA,D3,in_inter_iff in W;tauto. }
   rewrite !in_app_iff;destruct (two_in_three _ _ _ _ D1 D2 D4) as [O1|[O1|O1]];auto. }
 assert (J1:NoDup (common F a b)) by (apply NoDup_filter,NoDup_filter,simple,U).
 pose proof (NoDup_incl_length J1 I) as HN. rewrite !app_length in HN;unfold S in HN.
 inversion N;subst;match goal with J2:NoDup [v;w] |- _=>inversion J2;subst end.
 assert (U1:NoDup [t;u;v]) by (repeat constructor;simpl in *;intuition congruence).
 assert (U2:NoDup [t;u;w]) by (repeat constructor;simpl in *;intuition congruence).
 assert (U3:NoDup [t;v;w]) by (repeat constructor;simpl in *;intuition congruence).
 pose proof (three_limit _ _ U U1 eq_refl).
 pose proof (three_limit _ _ U U2 eq_refl).
 pose proof (three_limit _ _ U U3 eq_refl);lia.
Qed.
