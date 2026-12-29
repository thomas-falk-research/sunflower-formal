(** Five degree-16 patterns, with the three other points unordered.
    x,y,z are the masks of their replacements, i,j,k the pair cells. *)
Require Export Project3 Colors.
Import ListNotations. Local Open Scope nat_scope.
Definition solo x y z i j k :=
 ne0 x && negb (ne0 y) && negb (ne0 z) && (i<=?1) && (j=?3) && (k=?3).
Definition paired x y z i j k :=
 ne0 x && N.eqb x y && ne0 z && negb (N.eqb x z) &&
 (i=?1) && (j=?1) && (2<=?k) && (k<=?3).
Definition uniform3 x y z i j k :=
 ne0 x && N.eqb x y && N.eqb x z && (i=?3) && (j=?3) && (k=?3).
Definition five x y z i j k :=
 solo x y z i j k || solo y x z j i k || solo z x y k i j ||
 paired x y z i j k || paired x z y i k j || paired y z x j k i ||
 uniform3 x y z i j k.

Definition same3 p q :=
 (ra p=?ra q) && (rb p=?rb q) && (rc p=?rc q) &&
 (pa p=?pa q) && (pb p=?pb q) && (pc p=?pc q).
Definition hit W x y z i j k := existsb (same3 (record3 x y z i j k)) W.
Definition available W x y z i j k :=
 (seen_size (record3 x y z i j k) <? 8) || five x y z i j k ||
 hit W x y z i j k || hit W x z y i k j ||
 hit W y x z j i k || hit W y z x j k i ||
 hit W z x y k i j || hit W z y x k j i.
Definition coverage W := forallb (fun t=>forallb (fun i=>forallb (fun j=>forallb
 (fun k=>available W (za t) (zb t) (zc t) i j k) choices) choices) choices) labels.

Lemma universal W x y z i j k : coverage W=true ->
 i<=3 -> j<=3 -> k<=3 -> available W x y z i j k=true.
Proof.
 intros T A B C. destruct (canon (lab x y z 0%N)) as (f&N&I).
 assert (E:forall v,v<=3 -> In v choices) by (unfold choices;cbn;intuition lia).
 unfold coverage in T. rewrite forallb_forall in T. specialize (T _ I).
 rewrite forallb_forall in T. specialize (T _ (E i A)).
 rewrite forallb_forall in T. specialize (T _ (E j B)).
 rewrite forallb_forall in T. specialize (T _ (E k C)).
 unfold available,hit,record3,five,solo,paired,uniform3,tag3,tag2,tag1,occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne f N),!(paint_eq f N) in T. exact T.
Qed.

Section Certificate.
Variable W:list task.
Hypothesis rejected:forallb inspect_root W=true.
Variable F:Family.
Variable R:list nat.
Variable x:nat.
Hypothesis G:Regular 4 F.
Hypothesis I:In R F.
Hypothesis B:length (starF x F)=16.
Hypothesis E:splitb F x=false.

Lemma no_hit a b c : Frame R x a b c ->
 hit W (pigment F R a) (pigment F R b) (pigment F R c)
       (pair F R x a) (pair F R x b) (pair F R x c)=false.
Proof.
 intro H. apply Bool.not_true_iff_false. unfold hit;rewrite existsb_exists.
 intros (q&J&A). change (same3 (read3 F R x a b c) q=true) in A.
 assert (S:forall p r,same3 p r=true -> p=r).
 { intros [p1 p2 p3 p4 p5 p6] [q1 q2 q3 q4 q5 q6]. unfold same3.
   rewrite !andb_true_iff,!Nat.eqb_eq. cbn. intuition congruence. }
 apply S in A. subst q. pose proof rejected as U. rewrite forallb_forall in U.
 specialize (U _ J). rewrite (wrong_task _ _ _ _ _ _ G I H B E) in U. discriminate.
Qed.

Lemma classify_with a b c : coverage W=true -> Frame R x a b c ->
 five (pigment F R a) (pigment F R b) (pigment F R c)
      (pair F R x a) (pair F R x b) (pair F R x c)=true.
Proof.
 intros T H. frame_split H.
 assert (X:In x R) by (apply inside;auto).
 assert (J:forall v, In v R -> x<>v -> pair F R x v<=3)
   by (intros v V L;apply pair_cap;auto).
 pose proof (universal _ (pigment F R a) (pigment F R b) (pigment F R c) _ _ _ T
   (J a ltac:(apply inside;auto) ltac:(congruence))
   (J b ltac:(apply inside;auto) ltac:(congruence))
   (J c ltac:(apply inside;auto) ltac:(congruence))) as U.
 assert (S:(seen_size (read3 F R x a b c) <? 8)=false).
 { rewrite (read_size _ _ _ _ _ _ G I H),Nat.ltb_ge.
   pose proof (cost_floor _ _ _ G I X E);lia. }
 pose proof (frame_acbd _ _ _ _ _ H) as First.
 pose proof (frame_adbc _ _ _ _ _ H) as Second.
 unfold available in U. unfold read3 in S.
 rewrite S,(no_hit _ _ _ H),(no_hit _ _ _ (frame_abdc _ _ _ _ _ H)),
   (no_hit _ _ _ First),(no_hit _ _ _ (frame_abdc _ _ _ _ _ First)),
   (no_hit _ _ _ Second),(no_hit _ _ _ (frame_abdc _ _ _ _ _ Second)),!orb_false_r in U.
 exact U.
Qed.
End Certificate.
