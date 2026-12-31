(** Five simultaneous lower bounds, using the rule that no row misses
    two disjoint seeds. The five classes below omit all the seed rows. *)
Require Export FourExtras Graph50.
Import ListNotations. Local Open Scope Z_scope.
Definition both4 S a b r := negb (seedb S r) && disjointb a r && disjointb b r.
Definition load4 F S a b := mass (filter (both4 S a b) F).
Definition through5 a b c d e r := negb (disjointb a r || disjointb b r ||
  disjointb c r || disjointb d r || disjointb e r).

Lemma local_load4 F a b c d e r : Regular 4 F -> circuit F a b c d e -> In r F ->
 let S:=[a;b;c;d;e] in
 adj a r+adj b r+adj c r+adj d r+adj e r + Pentagon.bit (through5 a b c d e r) <=
 1+Pentagon.bit (seedb S r)+Pentagon.bit (both4 S a b r)+Pentagon.bit (both4 S b c r)+
 Pentagon.bit (both4 S c d r)+Pentagon.bit (both4 S d e r)+Pentagon.bit (both4 S e a r).
Proof.
 intros U Q I S. destruct (circuit_members _ _ _ _ _ _ Q) as (A&B&C&D&E).
 destruct Q as (_&ac&bd&ce&da&eb).
 pose proof (adj_edge _ _ _ _ U I A C ac);pose proof (adj_edge _ _ _ _ U I B D bd).
 pose proof (adj_edge _ _ _ _ U I C E ce);pose proof (adj_edge _ _ _ _ U I D A da).
 pose proof (adj_edge _ _ _ _ U I E B eb).
 unfold through5,both4,adj in *.
 destruct (disjointb a r),(disjointb b r),(disjointb c r),(disjointb d r),
   (disjointb e r),(seedb S r);cbn [andb orb negb Pentagon.bit] in *;lia.
Qed.
Theorem sum_load4 F a b c d e : Regular 4 F -> length F=69%nat ->
 circuit F a b c d e -> let S:=[a;b;c;d;e] in
 Z.of_nat (num a F)+Z.of_nat (num b F)+Z.of_nat (num c F)+Z.of_nat (num d F)+
 Z.of_nat (num e F)+mass (filter (through5 a b c d e) F) - 74 <=
 load4 F S a b+load4 F S b c+load4 F S c d+load4 F S d e+load4 F S e a.
Proof.
 intros U M Q S.
 assert (T:tally (fun r=>adj a r+adj b r+adj c r+adj d r+adj e r +
    Pentagon.bit (through5 a b c d e r)) F <=
   tally (fun r=>1+Pentagon.bit (seedb S r)+Pentagon.bit (both4 S a b r)+
    Pentagon.bit (both4 S b c r)+Pentagon.bit (both4 S c d r)+
    Pentagon.bit (both4 S d e r)+Pentagon.bit (both4 S e a r)) F).
 { apply sum_lte;intros r I;apply (local_load4 _ _ _ _ _ _ _ U Q I). }
 rewrite !linear_add,linear_const,!count_adj,!counted in T.
 assert (H:incl (filter (seedb S) F) S).
 { intros r R;apply filter_In in R as [_ J];apply seedb_spec,J. }
 pose proof (NoDup_incl_length (NoDup_filter _ (simple _ U)) H).
 change (length S) with 5%nat in H0.
 unfold load4,num,mass,Family,row in *. rewrite M in T. lia.
Qed.
Theorem heavy_pair F a b c d e : Regular 4 F -> length F=69%nat ->
 circuit F a b c d e -> let S:=[a;b;c;d;e] in
 21<=load4 F S a b+load4 F S b c+load4 F S c d+load4 F S d e+load4 F S e a /\
 (5<=load4 F S a b \/ 5<=load4 F S b c \/ 5<=load4 F S c d \/
  5<=load4 F S d e \/ 5<=load4 F S e a).
Proof.
 intros U M Q S. pose proof (sum_load4 _ _ _ _ _ _ U M Q) as W;fold S in W.
 destruct (circuit_members _ _ _ _ _ _ Q) as (A&B&C&D&E).
 pose proof (floor19 _ U M _ A);pose proof (floor19 _ U M _ B);pose proof (floor19 _ U M _ C).
 pose proof (floor19 _ U M _ D);pose proof (floor19 _ U M _ E).
 unfold mass in W;unfold Family,row in *;lia.
Qed.
