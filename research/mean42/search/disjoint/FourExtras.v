Require Export Pentagon.
Import ListNotations.
Local Open Scope Z_scope.
Definition same_row (a b:row) := if list_eq_dec Nat.eq_dec a b then true else false.
Definition common_extra a b c d e r :=
 negb (same_row a r || same_row d r || same_row e r) &&
 ((disjointb a r && disjointb b r) || (disjointb b r && disjointb c r) ||
   (disjointb c r && disjointb d r)).
Lemma count_copy F a : NoDup F -> mass (filter (same_row a) F)<=1.
Proof.
 intro N. assert (I:incl (filter (same_row a) F) [a]).
 { intros r R;apply filter_In in R as [_ E];unfold same_row in E.
   destruct list_eq_dec;[left;auto|discriminate]. }
 pose proof (NoDup_incl_length (NoDup_filter _ N) I). unfold mass;cbn [length] in *;lia.
Qed.
Lemma extra_misses F a b c d e r : Regular 4 F -> circuit F a b c d e -> In r F ->
 common_extra a b c d e r=true ->
 ~In r [a;b;c;d;e] /\ ((Disjoint a r /\ Disjoint b r) \/
 (Disjoint b r /\ Disjoint c r) \/ (Disjoint c r /\ Disjoint d r)).
Proof.
 intros U P R. unfold common_extra.
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!disjointb_correct,
  negb_true_iff,!orb_false_iff.
 destruct (induced _ _ _ _ _ _ U P) as (_&ab&bc&cd&_).
 intros (((X&Y)&Z)&Q). split;[|tauto].
 intros [<-|[<-|[<-|[<-|[<-|[]]]]]].
 - unfold same_row in X;destruct list_eq_dec;congruence.
 - destruct Q as [[I|J]|K];[apply (nonloop _ U _ R);tauto|apply (nonloop _ U _ R);tauto|apply bc,Disjoint_sym;tauto].
 - destruct Q as [[I|J]|K];[apply bc;tauto|apply (nonloop _ U _ R);tauto|apply (nonloop _ U _ R);tauto].
 - unfold same_row in Y;destruct list_eq_dec;congruence.
 - unfold same_row in Z;destruct list_eq_dec;congruence.
Qed.
Lemma extras_sum u v w x l r s t p :
 u+v+w+x<=1*l+r+s+t+p -> 19<=u -> 19<=v -> 19<=w -> 19<=x ->
 r<=1 -> s<=1 -> t<=1 -> l=69 -> 4<=p.
Proof. lia. Qed.
Theorem four_extras F a b c d e :
 Regular 4 F -> length F=69%nat -> circuit F a b c d e ->
 (forall r,In r F -> (19<=num r F)%nat) ->
 (4<=length (filter (common_extra a b c d e) F))%nat.
Proof.
 intros U M P Q.
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (J:tally (fun r=>adj a r+adj b r+adj c r+adj d r) F<=
  tally (fun r=>1+bit (same_row a r)+bit (same_row d r)+bit (same_row e r)+
     bit (common_extra a b c d e r)) F).
 { apply sum_lte;intros r V.
   pose proof (adj_edge F r a c U V A C ac);pose proof (adj_edge F r b d U V B D bd).
   pose proof (adj_edge F r d a U V D A da).
   assert (K:adj a r+adj b r+adj c r+adj d r<=2) by lia.
   unfold common_extra,adj in *.
   destruct (same_row a r),(same_row d r),(same_row e r);
     cbn [andb orb negb];try (unfold bit in K |- *;lia).
   all: destruct (disjointb a r),(disjointb b r),(disjointb c r),
     (disjointb d r);cbn [andb orb bit] in *;lia. }
 rewrite !linear_add,linear_const,!count_adj,!counted in J.
 pose proof (Q _ A);pose proof (Q _ B);pose proof (Q _ C);pose proof (Q _ D).
 pose proof (count_copy F a (simple F U));pose proof (count_copy F d (simple F U)).
 pose proof (count_copy F e (simple F U)).
 apply Nat2Z.inj_le in H,H0,H1,H2. apply Nat2Z.inj_le.
 refine (extras_sum _ _ _ _ _ _ _ _ _ J H H0 H1 H2 H3 H4 H5 _).
 exact (f_equal Z.of_nat M).
Qed.
