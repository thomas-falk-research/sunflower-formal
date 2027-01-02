(** The surplus test from the external review of b9f34b80.
    Only centers of allowance at most one are used. *)
Require Export FrameWings.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition eligibleH h a b c g :=
 (9<=?size_atH h a b) && (a<=?1) && ((c=?0) || (g=?0)).
Definition strongH (a b c d e f g h:Z) :=
 eligibleH h a b c g && eligibleH b c d e a &&
 (19<=?size_atH h a b+size_atH b c d).
Definition badH a b c d e f g h :=
 strongH a b c d e f g h &&
 ((21<=?size_atH h a b+size_atH b c d) || strongH g h a b c d e f).

Lemma separateH k A B C : limited78 k (B++C) A -> k=0 -> sep77 A C.
Proof.
 intros L E x I J. apply (zero_sep9 _ _ _ L E x);auto.
 apply in_points in J as (v&V&X);apply in_points;exists v;split;auto;apply in_app_iff;auto.
Qed.

Ltac openH V :=
 unfold bandsH,wingH,size_atH in V;
 destruct V as ((na&sa&acf&abe&aeh)&(nb&sb&bdg&bcf&bfa)&
 (nc&sc&ceh&cdg&cgb)&(nd&sd&dfa&deh&dhc)&
 (ne&se&egb&efa&ead)&(nf&sf&fhc&fgb&fbe)&
 (ng&sg&gad&ghc&gcf)&(nh&sh&hbe&had&hdg)).

Lemma bothH A B C D E F G H : bandsH A B C D E F G H ->
 eligibleH (costH H) (costH A) (costH B) (costH C) (costH G)=true ->
 locked77 A C /\ locked77 A G /\ sep77 C G.
Proof.
 intros R L;openH R. unfold eligibleH,size_atH in L.
 rewrite !andb_true_iff,!Z.leb_le,orb_true_iff,!Z.eqb_eq in L.
 assert (S:sep77 C G).
 { destruct L as [_ [L|L]];[exact (separateH _ _ _ _ cdg L)|apply sep_rev77;exact (separateH _ _ _ _ ghc L)]. }
 assert (J:joined80 A C) by (apply (part_join77 _ _ _ acf)).
 assert (K:joined80 A G) by (apply rev80,(part_join77 _ _ _ gad)).
 assert (P:small_trace77 C A).
 { apply (traceH (costH A) _ _ _ ltac:(lia) aeh ceh). unfold mass,row in *;rewrite app_length;lia. }
 assert (Q:small_trace77 G A).
 { apply (traceH (costH A) _ _ _ ltac:(lia) abe (circle_join77 _ _ _ egb)).
   unfold mass,row in *;rewrite app_length;lia. }
 assert (N:(9<=length A)%nat) by (unfold mass,row in *;lia).
 assert (NC:rowsH C<>[]) by (intro T;unfold mass in sc;rewrite T in sc;cbn [length] in sc;lia).
 assert (NG:rowsH G<>[]) by (intro T;unfold mass in sg;rewrite T in sg;cbn [length] in sg;lia).
 split;[|split;[|exact S]];unfold locked77;repeat (split;[assumption|]).
 - exists (rowsH G);auto.
 - exists (rowsH C);auto using Disjoint_sym.
Qed.

Lemma forceH A B C D E F G H : bandsH A B C D E F G H ->
 strongH (costH A) (costH B) (costH C) (costH D) (costH E) (costH F) (costH G) (costH H)=true ->
 ~ ~bond77 A C.
Proof.
 intros R L. unfold strongH in L. rewrite !andb_true_iff,Z.leb_le in L.
 destruct L as [[X Y] L]. pose proof (turnH _ _ _ _ _ _ _ _ (turnH _ _ _ _ _ _ _ _ R)) as T.
 apply force_bond77.
 - exact (proj1 (bothH _ _ _ _ _ _ _ _ R X)).
 - exact (proj1 (proj2 (bothH _ _ _ _ _ _ _ _ T Y))).
 - openH R;unfold size_atH in L;unfold mass,row in *;lia.
Qed.

Lemma cannotH A B C D E F G H : bandsH A B C D E F G H ->
 badH (costH A) (costH B) (costH C) (costH D) (costH E) (costH F) (costH G) (costH H)=false.
Proof.
 intro R. apply not_true_is_false. unfold badH. rewrite andb_true_iff,orb_true_iff,Z.leb_le.
 intros [L W]. apply (forceH _ _ _ _ _ _ _ _ R L). destruct W as [W|W].
 - openH R;apply (no_big_bond77 _ _ (part_join77 _ _ _ acf));unfold size_atH in W;unfold mass,row in *;lia.
 - intro P. pose proof R as T. do 6 apply turnH in T. apply (forceH _ _ _ _ _ _ _ _ T W).
   unfold strongH in L;rewrite !andb_true_iff in L. destruct L as [[X _] _].
   destruct (bothH _ _ _ _ _ _ _ _ R X) as (I&J&S).
   pose proof (proj1 I) as N.
   openH R.
   refine (no_double_bond77 _ _ _ (left80 _ _ acf) ltac:(lia) _ _ S P).
   + intro Z;unfold mass in sc;rewrite Z in sc;cbn [length] in sc;lia.
   + intro Z;unfold mass in sg;rewrite Z in sg;cbn [length] in sg;lia.
Qed.

Definition someH a b c d e f g h :=
 badH a b c d e f g h || badH b c d e f g h a ||
 badH c d e f g h a b || badH d e f g h a b c ||
 badH e f g h a b c d || badH f g h a b c d e ||
 badH g h a b c d e f || badH h a b c d e f g.

Definition rangeH := [0;1;2;3].
Lemma tableH :
 forallb (fun a=>forallb (fun b=>forallb (fun c=>forallb (fun d=>
 forallb (fun e=>forallb (fun f=>forallb (fun g=>
  let h:=3-(a+b+c+d+e+f+g) in if h<?0 then true else someH a b c d e f g h)
  rangeH) rangeH) rangeH) rangeH) rangeH) rangeH) rangeH=true.
Proof. vm_compute. reflexivity. Qed.

Lemma surplusH a b c d e f g h :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=e -> 0<=f -> 0<=g -> 0<=h ->
 a+b+c+d+e+f+g+h=3 -> someH a b c d e f g h=true.
Proof.
 intros. pose proof tableH as K.
 apply forallb_forall with (x:=a) in K;[|unfold rangeH;simpl;lia].
 apply forallb_forall with (x:=b) in K;[|unfold rangeH;simpl;lia].
 apply forallb_forall with (x:=c) in K;[|unfold rangeH;simpl;lia].
 apply forallb_forall with (x:=d) in K;[|unfold rangeH;simpl;lia].
 apply forallb_forall with (x:=e) in K;[|unfold rangeH;simpl;lia].
 apply forallb_forall with (x:=f) in K;[|unfold rangeH;simpl;lia].
 apply forallb_forall with (x:=g) in K;[|unfold rangeH;simpl;lia].
 cbv zeta in K.
 replace (3-(a+b+c+d+e+f+g)) with h in K by lia.
 rewrite (proj2 (Z.ltb_ge h 0) ltac:(lia)) in K;exact K.
Qed.

Lemma no_bandsH A B C D E F G H : bandsH A B C D E F G H ->
 costH A+costH B+costH C+costH D+costH E+costH F+costH G+costH H=3 -> False.
Proof.
 intros R L. pose proof R as T;openH T.
 pose proof (surplusH _ _ _ _ _ _ _ _ na nb nc nd ne nf ng nh L) as K.
 unfold someH in K. do 8 (rewrite (cannotH _ _ _ _ _ _ _ _ R) in K;apply turnH in R).
 discriminate.
Qed.

Theorem no_fullH F k a b c d x y z t : dense_frame F k -> mass F=73 -> k=27 ->
 full8 F a b c d x y z t -> False.
Proof.
 intros U N K P. apply (no_bandsH _ _ _ _ _ _ _ _ (get_bandsH _ _ _ _ _ _ _ _ _ _ U ltac:(lia) P)).
 cbn [atH costH]. pose proof (totalH _ _ _ _ _ _ _ _ _ _ U P);lia.
Qed.
