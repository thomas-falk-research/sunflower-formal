(** Coverage of actual degree-15 exceptional links. We only need to
    transfer decidable inequalities from the catalogue. No classical
    double-negation elimination is assumed. *)
Require Export Census15.
Import ListNotations. Local Open Scope nat_scope.
Lemma bad15 book F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 length (starF x F)=15 -> splitb F x=false ->
 ~covers15 (Lx x F) book -> inspect15 book (read3 F R x a b c)=false.
Proof.
 intros G I H B E Bad. destruct (seeds3 _ _ _ _ _ _ G I H) as (V&N&W&K).
 destruct (root_cells _ _ _ _ _ _ V G H) as (_&_&P1&P2&P3&P4).
 pose proof (Lx_reg x F G) as U.
 assert (L:length (Lx x F)=15) by (rewrite Lx_eq,map_length;auto).
 apply obstruction in E.
 pose proof (qtake _ _ _ _ _ U P1 (qtake _ _ _ _ _ U P2 (qtake _ _ _ _ _ U P3
   (qtake _ _ _ _ _ U P4 (at_end15 _ _ _ U L E Bad))))) as Check.
 specialize (Check _ _ (more _) N K).
 pose proof (dec_sum (strip x R) (Lx x F)) as T.
 change (s F R x+k F R x=length (Lx x F)) in T.
 unfold inspect15. rewrite <-W,(read_size _ _ _ _ _ _ G I H).
 replace (15-k F R x) with (s F R x) by lia. exact Check.
Qed.
Definition allowed15 W x y z i j k :=
 (seen_size (record3 x y z i j k) <? 7) ||
 hit W x y z i j k || hit W x z y i k j ||
 hit W y x z j i k || hit W y z x j k i ||
 hit W z x y k i j || hit W z y x k j i.
Definition coverage15 W := forallb (fun t=>forallb (fun i=>forallb (fun j=>forallb
 (fun k=>allowed15 W (za t) (zb t) (zc t) i j k) choices) choices) choices) labels.

Lemma universal15 W x y z i j k : coverage15 W=true ->
 i<=3 -> j<=3 -> k<=3 -> allowed15 W x y z i j k=true.
Proof.
 intros T A B C. destruct (canon (lab x y z 0%N)) as (f&N&I).
 assert (E:forall v,v<=3 -> In v choices) by (unfold choices;cbn;intuition lia).
 unfold coverage15 in T. rewrite forallb_forall in T. specialize (T _ I).
 rewrite forallb_forall in T. specialize (T _ (E i A)).
 rewrite forallb_forall in T. specialize (T _ (E j B)).
 rewrite forallb_forall in T. specialize (T _ (E k C)).
 unfold allowed15,hit,record3,tag3,tag2,tag1,occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne f N),!(paint_eq f N) in T. exact T.
Qed.

Section Certificate15.
Variable W:list task.
Variable book:list (list N).
Hypothesis rejected:forallb (inspect15 book) W=true.
Variable F:Family.
Variable R:list nat.
Variable x:nat.
Hypothesis G:Regular 4 F.
Hypothesis I:In R F.
Hypothesis B:length (starF x F)=15.
Hypothesis E:splitb F x=false.
Hypothesis Bad:~covers15 (Lx x F) book.

Lemma missing15 a b c : Frame R x a b c ->
 hit W (pigment F R a) (pigment F R b) (pigment F R c)
       (pair F R x a) (pair F R x b) (pair F R x c)=false.
Proof.
 intro H. apply Bool.not_true_iff_false. unfold hit;rewrite existsb_exists.
 intros (q&J&A). change (same3 (read3 F R x a b c) q=true) in A.
 assert (S:forall p r,same3 p r=true -> p=r).
 { intros [p1 p2 p3 p4 p5 p6] [q1 q2 q3 q4 q5 q6]. unfold same3.
   rewrite !andb_true_iff,!Nat.eqb_eq. cbn. intuition congruence. }
 apply S in A. subst q. pose proof rejected as U. rewrite forallb_forall in U.
 specialize (U _ J). rewrite (bad15 _ _ _ _ _ _ _ G I H B E Bad) in U. discriminate.
Qed.

Lemma cover15_with a b c : coverage15 W=true -> Frame R x a b c ->
 False.
Proof.
 intros T H. frame_split H.
 assert (X:In x R) by (apply inside;auto).
 assert (J:forall v, In v R -> x<>v -> pair F R x v<=3)
   by (intros v V L;apply pair_cap;auto).
 pose proof (universal15 _ (pigment F R a) (pigment F R b) (pigment F R c) _ _ _ T
   (J a ltac:(apply inside;auto) ltac:(congruence))
   (J b ltac:(apply inside;auto) ltac:(congruence))
   (J c ltac:(apply inside;auto) ltac:(congruence))) as U.
 assert (S:(seen_size (read3 F R x a b c) <? 7)=false).
 { rewrite (read_size _ _ _ _ _ _ G I H),Nat.ltb_ge.
   pose proof (cost_floor _ _ _ G I X E);lia. }
 pose proof (frame_acbd _ _ _ _ _ H) as First.
 pose proof (frame_adbc _ _ _ _ _ H) as Second.
 unfold allowed15 in U. unfold read3 in S.
 rewrite S,(missing15 _ _ _ H),(missing15 _ _ _ (frame_abdc _ _ _ _ _ H)),
   (missing15 _ _ _ First),(missing15 _ _ _ (frame_abdc _ _ _ _ _ First)),
   (missing15 _ _ _ Second),(missing15 _ _ _ (frame_abdc _ _ _ _ _ Second)),!orb_false_r in U.
 discriminate.
Qed.
End Certificate15.
