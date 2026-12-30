Require Export Multiplicity.
Import ListNotations. Local Open Scope nat_scope.
Lemma fan_arithmetic a b c h x y z :
 3<=a -> 3<=b -> 3<=c -> h<=3 -> (h=3 -> 3<c) ->
 x+a+b=6+h -> y+a+c=6+h -> z+b+c=6+h ->
 enough a x y -> enough b x z -> False.
Proof. unfold enough;lia. Qed.
Theorem no_fan F R a b c d : Frame R a b c d -> full F R a -> large F R b ->
 large F R c -> 2<=pair F R c d -> 2<=pair F R b d -> 0<pair F R a d -> False.
Proof.
 intros H A B C P Q J.
 pose proof (frame_acbd _ _ _ _ _ H) as H1.
 pose proof (frame_acbd _ _ _ _ _ (frame_bacd _ _ _ _ _ H)) as H2.
 pose proof (proj1 (overlap F _ _ _ _ _ H (proj1 A) B ltac:(lia))) as L.
 pose proof (proj1 (overlap F _ _ _ _ _ H1 (proj1 A) C ltac:(lia))) as M.
 pose proof (proj1 (overlap F _ _ _ _ _ H2 B C J)) as N.
 destruct (one_full _ _ _ _ _ _ H A B C) as [U V].
 pose proof (multiple _ _ _ _ _ _ H A B C P) as G.
 pose proof (multiple _ _ _ _ _ _ H1 A C B Q) as K.
 set (X:=supp F R a) in *. set (Y:=supp F R b) in *. set (Z:=supp F R c) in *.
 assert (E:own X Z Y=own X Y Z).
 { unfold own,setminus;rewrite !filter_filter. apply filter_ext;intro u;apply andb_comm. }
 cbv zeta in K. rewrite E in K.
 apply (fan_arithmetic _ _ _ _ (length (own X Y Z)) (length (own Y X Z)) (length (own Z X Y)) L M N U V);auto.
 - rewrite accounting by nd. assert (length X=6) by (apply six_points,A);lia.
 - pose proof (accounting Y X Z ltac:(nd)) as W.
   rewrite (ov_swap Y X),(tri_flip Y X Z),(tri_rot Y Z X),(tri_rot Z X Y) in W by nd.
   assert (length Y=6) by (apply six_points,B);lia.
 - pose proof (accounting Z X Y ltac:(nd)) as W.
   rewrite (ov_swap Z X),(ov_swap Z Y),(tri_rot Z X Y) in W by nd.
   assert (length Z=6) by (apply six_points,C);lia.
Qed.
Lemma inside_corner F R a b c d : Frame R a b c d -> full F R a -> full F R b ->
 large F R c -> large F R d -> 0<pair F R c d -> 2<=pair F R b d ->
 incl (inter (supp F R c) (supp F R d)) (supp F R a).
Proof.
 intros H A B C D P Q.
 pose proof (two_full _ _ _ _ _ _ H A B C) as T.
 pose proof (proj2 (overlap _ _ _ _ _ _ H (proj1 A) (proj1 B) P) (proj2 A) (proj2 B)) as J.
 pose proof (frame_acbd _ _ _ _ _ H) as H1.
 pose proof (proj1 (overlap F _ _ _ _ _ H1 (proj1 A) C ltac:(lia))) as L.
 pose proof (frame_abdc _ _ _ _ _ H1) as H2.
 rewrite pair_flip in Q.
 destruct (multiple _ _ _ _ _ _ H2 A C D Q) as [M _].
 set (X:=supp F R a) in *. set (Y:=supp F R b) in *. set (Z:=supp F R c) in *. set (W:=supp F R d) in *.
 pose proof (accounting X Y Z ltac:(nd)) as R1.
 assert (length X=6) by (apply six_points,A).
 specialize (M ltac:(lia)).
 assert (S:incl (setminus Z X) (own Z X W)).
 { apply NoDup_length_incl;[unfold own;nd| |unfold own;intros u I;sets_in;tauto].
   pose proof (split_len Z X) as R2. change (ov Z X+length (setminus Z X)=length Z) in R2.
   rewrite ov_swap in R2 by nd. assert (length Z=6) by (apply six_points,C);lia. }
 intros u U;destruct (in_dec Nat.eq_dec u X);auto.
 specialize (S u). unfold own in S;sets_in;tauto.
Qed.
Theorem no_square F R a b c d : Frame R a b c d -> full F R a -> full F R b ->
 large F R c -> large F R d -> 0<pair F R c d -> 0<pair F R a b ->
 2<=pair F R b d -> 2<=pair F R a c -> False.
Proof.
 intros H A B C D P Q J K.
 pose proof (inside_corner _ _ _ _ _ _ H A B C D P J) as U.
 pose proof (frame_abdc _ _ _ _ _ (frame_bacd _ _ _ _ _ H)) as H1.
 rewrite pair_flip in P.
 pose proof (inside_corner _ _ _ _ _ _ H1 B A D C P K) as V.
 assert (H2:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H). exact (Permutation_app_comm [a;b] [c;d]). }
 pose proof (proj1 (overlap _ _ _ _ _ _ H2 C D Q)) as W.
 pose proof (two_full _ _ _ _ _ _ H A B C) as L.
 assert (ov (supp F R c) (supp F R d)<=tri (supp F R a) (supp F R b) (supp F R c)).
 { apply NoDup_incl_length;[nd|]. intros u I;specialize (U u);specialize (V u);sets_in;tauto. }
 lia.
Qed.
