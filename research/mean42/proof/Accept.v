Require Export Special.
Import ListNotations. Local Open Scope nat_scope.
Lemma sigok F R a b c d :
 Regular 4 F -> In R F -> Frame R a b c d ->
 negb (marked F R a) ||
 matches (Profiles.lookup codes (pigment F R b) (pigment F R c) (pigment F R d))
 (pair F R a b) (pair F R a c) (pair F R a d) = true.
Proof.
 intros U I H. destruct (marked F R a) eqn:E;[exact (marked_signature _ _ _ _ _ _ U I H E)|reflexivity].
Qed.
Lemma accepted F R a b c d m :
 Regular 4 F -> In R F -> Frame R a b c d -> ordered F R a b c d m ->
 allowed_counts codes (raw F R a b c d) m (ps F R a b c d)=true.
Proof.
 intros U I H (A&B&C&D).
 pose proof (frame_bacd _ _ _ _ _ H) as B1.
 pose proof (frame_cabd _ _ _ _ _ H) as C1.
 pose proof (frame_dabc _ _ _ _ _ H) as D1.
 unfold allowed_counts,raw,ps. cbn [za zb zc zd i j Profiles.k l u v].
 rewrite A,B,C,D.
 pose proof (sigok _ _ _ _ _ _ U I B1) as SB. rewrite (pair_flip F R b a) in SB.
 pose proof (sigok _ _ _ _ _ _ U I C1) as SC. rewrite (pair_flip F R c a),(pair_flip F R c b) in SC.
 pose proof (sigok _ _ _ _ _ _ U I D1) as SD. rewrite (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c) in SD.
 rewrite (proj2 (Nat.leb_le _ _) (cap_all _ _ _ _ _ _ U I H)),
  (proj2 (Nat.leb_le _ _) (cap_all _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H))),
  (proj2 (Nat.leb_le _ _) (cap_all _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H))),
  (proj2 (Nat.leb_le _ _) (cap_all _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ B1))),
  (proj2 (Nat.leb_le _ _) (cap_all _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ B1))),
  (proj2 (Nat.leb_le _ _) (cap_all _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ C1))).
 rewrite (sigok _ _ _ _ _ _ U I H),SB,SC,SD. reflexivity.
Qed.
Lemma all_counts F R a b c d :
 Regular 4 F -> In R F -> Frame R a b c d -> In (ps F R a b c d) tuples.
Proof.
 intros U I H. frame_split H.
 assert (P:forall x y, In x R -> In y R -> x<>y -> In (pair F R x y) choices).
 { intros x y J K N. pose proof (pair_cap _ _ _ _ U I J K N). unfold choices; simpl;lia. }
 unfold tuples,ps. apply in_flat_map. exists (pair F R a b). split;[apply P;try apply inside;auto|].
 apply in_flat_map. exists (pair F R a c). split;[apply P;try apply inside;auto|].
 apply in_flat_map. exists (pair F R a d). split;[apply P;try apply inside;auto|].
 apply in_flat_map. exists (pair F R b c). split;[apply P;try apply inside;auto|].
 apply in_flat_map. exists (pair F R b d). split;[apply P;try apply inside;auto|].
 apply in_map. apply P;try apply inside;auto.
Qed.
Lemma get_compatible F R a b c d m f :
 Regular 4 F -> In R F -> Frame R a b c d -> ordered F R a b c d m -> m<=4 ->
 Inj f -> In (recolor f (raw F R a b c d)) labels ->
 compatible (recolor f (raw F R a b c d)) m (ps F R a b c d).
Proof.
 intros U I H O L N K. split;auto. split;auto. split;[apply all_counts;auto|].
 rewrite (paint_accept f N). apply accepted;auto.
Qed.
Print Assumptions get_compatible.
