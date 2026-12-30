Require Export Wedge.
Import ListNotations. Local Open Scope nat_scope.

Definition policy:=nat->nat->nat->nat->Counts->bool.
Definition safe (q:policy):=forall F R a b c d, Regular 4 F -> In R F -> Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=false.
Definition fork (a b c d:nat) p:=
 (a=?10)&&(b=?10)&&(9<=?c)&&(0<?Profiles.u p)&&(0<?Profiles.k p).
Lemma safe_fork : safe fork.
Proof.
 intros F R a b c d U I H. apply Bool.not_true_iff_false.
 unfold fork,ps;cbn [Profiles.u Profiles.k]. rewrite !andb_true_iff,!Nat.eqb_eq,Nat.leb_le,!Nat.ltb_lt.
 intros ((((A&B)&C)&P)&Q). frame_split H.
 apply (wedge F _ _ _ _ _ H);unfold full,large;repeat first [assumption|split|apply inside;solve [auto]|lia].
Qed.
Definition left_swap (q:policy) : policy :=fun a b c d p=>
 q b a c d (cnt (i p) (Profiles.l p) (Profiles.u p) (j p) (Profiles.k p) (v p)).
Definition mid_swap (q:policy) : policy :=fun a b c d p=>
 q a c b d (cnt (j p) (i p) (Profiles.k p) (Profiles.l p) (v p) (Profiles.u p)).
Definition right_swap (q:policy) : policy :=fun a b c d p=>
 q a b d c (cnt (i p) (Profiles.k p) (j p) (Profiles.u p) (Profiles.l p) (v p)).
Lemma safe_left q : safe q -> safe (left_swap q).
Proof.
 intros T F R a b c d U I H. specialize (T _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma safe_mid q : safe q -> safe (mid_swap q).
Proof.
 intros T F R a b c d U I H. specialize (T _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma safe_right q : safe q -> safe (right_swap q).
Proof.
 intros T F R a b c d U I H. specialize (T _ _ _ _ _ _ U I (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Definition either (q r:policy):policy:=fun a b c d p=>q a b c d p || r a b c d p.
Lemma safe_either q r : safe q -> safe r -> safe (either q r).
Proof.
 intros T S F R a b c d U I H;unfold either.
 rewrite (T _ _ _ _ _ _ U I H),(S _ _ _ _ _ _ U I H);auto.
Qed.
Definition any_order (q:policy) :=
 let t:=either q (right_swap q) in
 let u:=either t (either (mid_swap t) (right_swap (mid_swap t))) in
 either u (either (left_swap u)
  (either (mid_swap (left_swap u)) (right_swap (mid_swap (left_swap u))))).
Lemma safe_orders q : safe q -> safe (any_order q).
Proof.
 intro H.
 pose proof (safe_either _ _ H (safe_right _ H)) as T.
 pose proof (safe_either _ _ T (safe_either _ _ (safe_mid _ T) (safe_right _ (safe_mid _ T)))) as U.
 pose proof (safe_left _ U) as A.
 exact (safe_either _ _ U (safe_either _ _ A (safe_either _ _ (safe_mid _ A) (safe_right _ (safe_mid _ A))))).
Qed.
