Require Export Leaves16.
Import ListNotations. Local Open Scope nat_scope.
Lemma bad16 book F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 length (starF x F)=16 -> splitb F x=false ->
 ~covers15 (Lx x F) book -> inspect16 book (read3 F R x a b c)=false.
Proof.
 intros G I H B E Bad. destruct (seeds3 _ _ _ _ _ _ G I H) as (V&N&W&K).
 destruct (root_cells _ _ _ _ _ _ V G H) as (_&_&P1&P2&P3&P4).
 pose proof (Lx_reg x F G) as U.
 assert (L:length (Lx x F)=16) by (rewrite Lx_eq,map_length;auto).
 apply obstruction in E.
 pose proof (qtake _ _ _ _ _ U P1 (qtake _ _ _ _ _ U P2 (qtake _ _ _ _ _ U P3
   (qtake _ _ _ _ _ U P4 (at_end16 _ _ _ U L E Bad))))) as Check.
 specialize (Check _ _ (more _) N K).
 pose proof (dec_sum (strip x R) (Lx x F)) as T.
 change (s F R x+k F R x=length (Lx x F)) in T.
 unfold inspect16. rewrite <-W,(read_size _ _ _ _ _ _ G I H).
 replace (16-k F R x) with (s F R x) by lia. exact Check.
Qed.
Definition allowed16 W x y z i j k :=
 negb (five x y z i j k) ||
 hit W x y z i j k || hit W x z y i k j ||
 hit W y x z j i k || hit W y z x j k i ||
 hit W z x y k i j || hit W z y x k j i.
Definition coverage16 W := forallb (fun t=>forallb (fun i=>forallb (fun j=>forallb
 (fun k=>allowed16 W (za t) (zb t) (zc t) i j k) choices) choices) choices) labels.

Lemma universal16 W x y z i j k : coverage16 W=true ->
 i<=3 -> j<=3 -> k<=3 -> allowed16 W x y z i j k=true.
Proof.
 intros T A B C. destruct (canon (lab x y z 0%N)) as (f&N&I).
 assert (E:forall v,v<=3 -> In v choices) by (unfold choices;cbn;intuition lia).
 unfold coverage16 in T. rewrite forallb_forall in T. specialize (T _ I).
 rewrite forallb_forall in T. specialize (T _ (E i A)).
 rewrite forallb_forall in T. specialize (T _ (E j B)).
 rewrite forallb_forall in T. specialize (T _ (E k C)).
 unfold allowed16,hit,record3,five,solo,paired,uniform3,tag3,tag2,tag1,occupied,recolor in T.
 cbn [za zb zc zd] in T. rewrite !(paint_ne f N),!(paint_eq f N) in T. exact T.
Qed.

Section Certificate16.
Variable W:list task.
Variable book:list (list N).
Hypothesis rejected:forallb (inspect16 book) W=true.
Variable F:Family.
Variable R:list nat.
Variable x:nat.
Hypothesis G:Regular 4 F.
Hypothesis I:In R F.
Hypothesis B:length (starF x F)=16.
Hypothesis E:splitb F x=false.
Hypothesis Bad:~covers15 (Lx x F) book.

Lemma missing16 a b c : Frame R x a b c ->
 hit W (pigment F R a) (pigment F R b) (pigment F R c)
       (pair F R x a) (pair F R x b) (pair F R x c)=false.
Proof.
 intro H. apply Bool.not_true_iff_false. unfold hit;rewrite existsb_exists.
 intros (q&J&A). change (same3 (read3 F R x a b c) q=true) in A.
 assert (S:forall p r,same3 p r=true -> p=r).
 { intros [p1 p2 p3 p4 p5 p6] [q1 q2 q3 q4 q5 q6]. unfold same3.
   rewrite !andb_true_iff,!Nat.eqb_eq. cbn. intuition congruence. }
 apply S in A. subst q. pose proof rejected as U. rewrite forallb_forall in U.
 specialize (U _ J). rewrite (bad16 _ _ _ _ _ _ _ G I H B E Bad) in U. discriminate.
Qed.

Lemma cover16_with a b c : coverage16 W=true -> Frame R x a b c ->
 False.
Proof.
 intros T H. frame_split H.
 assert (X:In x R) by (apply inside;auto).
 assert (J:forall v, In v R -> x<>v -> pair F R x v<=3)
   by (intros v V L;apply pair_cap;auto).
 pose proof (universal16 _ (pigment F R a) (pigment F R b) (pigment F R c) _ _ _ T
   (J a ltac:(apply inside;auto) ltac:(congruence))
   (J b ltac:(apply inside;auto) ltac:(congruence))
   (J c ltac:(apply inside;auto) ltac:(congruence))) as U.
 pose proof (roots16 _ _ _ _ _ _ G I H E ltac:(unfold Energy.deg,mass;rewrite B;reflexivity)) as S.
 pose proof (frame_acbd _ _ _ _ _ H) as First.
 pose proof (frame_adbc _ _ _ _ _ H) as Second.
 unfold allowed16 in U.
 rewrite S,(missing16 _ _ _ H),(missing16 _ _ _ (frame_abdc _ _ _ _ _ H)),
   (missing16 _ _ _ First),(missing16 _ _ _ (frame_abdc _ _ _ _ _ First)),
   (missing16 _ _ _ Second),(missing16 _ _ _ (frame_abdc _ _ _ _ _ Second)),!orb_false_r in U.
 discriminate.
Qed.
End Certificate16.

Lemma covered16 : coverage16 all16=true.
Proof. exact (eq_refl true <: coverage16 all16=true). Qed.
Theorem catalogue16 F x : Regular 4 F -> In x (points F) -> length (starF x F)=16 ->
 splitb F x=false -> ~ ~ covers15 (Lx x F) leaves16.
Proof.
 intros U I L E Bad. apply in_points in I as (R&M&X).
 destruct (member_size _ _ U R M) as [T N].
 destruct (strip_info _ _ N X) as [A B].
 destruct (strip x R) as [|b [|c [|d [|w W]]]] eqn:S;try (cbn [length] in B;lia).
 assert (H:Frame R x b c d).
 { split.
   - constructor;auto. rewrite <-S,in_strip;tauto.
   - rewrite <-S. split;intros y J.
     + destruct (Nat.eq_dec x y);[left;auto|right;apply in_strip;split;congruence].
     + destruct J as [<-|J];[auto|apply in_strip in J;tauto]. }
 exact (cover16_with all16 leaves16 searched16 F R x U M L E Bad b c d covered16 H).
Qed.
Print Assumptions catalogue16.
