Require Export Three.
Import ListNotations. Local Open Scope nat_scope.
Definition raw F R a b c d :=
 lab (pigment F R a) (pigment F R b) (pigment F R c) (pigment F R d).
Definition ps F R a b c d :=
 cnt (pair F R a b) (pair F R a c) (pair F R a d)
     (pair F R b c) (pair F R b d) (pair F R c d).
Definition ordered F R a b c d m :=
 (0 <? m)=marked F R a /\ (1 <? m)=marked F R b /\
 (2 <? m)=marked F R c /\ (3 <? m)=marked F R d.
Lemma two_caps F R a b c d q r t :
 Regular 4 F -> In R F -> Frame R a b c d ->
 marked F R a=true -> marked F R b=true ->
 pair F R a b=2 -> pair F R a c=2 -> pair F R a d=2 ->
 pair F R b c=2 -> pair F R b d=2 ->
 tone F R b=[q] -> tone F R c=[r] -> tone F R d=[t] -> q<>r -> q<>t -> r<>t ->
 s F R c<=3 /\ s F R d<=3.
Proof.
 intros U I H M N E G J K L B C D QR QT RT.
 split;[exact (cap_c _ _ _ _ _ _ _ _ _ U I H M N E G J K L B C D QR QT RT)|].
 exact (cap_c _ _ _ _ _ _ _ _ _ U I (frame_abdc _ _ _ _ _ H) M N E J G L K B D C
    ltac:(congruence) ltac:(congruence) ltac:(congruence)).
Qed.
Lemma exception_ok F R a b c d m :
 Regular 4 F -> In R F -> Frame R a b c d -> ordered F R a b c d m ->
 special (raw F R a b c d) m (ps F R a b c d)=true ->
 m=2 /\ s F R c<=3 /\ s F R d<=3.
Proof.
 intros U I H [M [N _]] E.
 unfold special,raw,ps in E. cbn [za zb zc zd i j Profiles.k l u] in E.
 rewrite !andb_true_iff,!Nat.eqb_eq,!negb_true_iff,!orb_false_iff in E.
 destruct E as [[[[[[[[[[[A C] D] CD] AB] _] [[[AC AD] BC] BD]] X] Y] Z] V] W].
 subst m. split;auto. symmetry in M,N. cbn in M,N. frame_split H.
 destruct (alive F R c U I ltac:(apply inside;auto) C) as (r&P&_).
 destruct (alive F R d U I ltac:(apply inside;auto) D) as (t&Q&_).
 pose proof (diff_tone _ _ _ _ _ _ P Q CD) as RT.
 apply orb_true_iff in AB as [A|B].
 - destruct (alive F R a U I ltac:(apply inside;auto) A) as (q&L&_).
   rewrite pair_flip in X.
   exact (two_caps _ _ _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) N M X V W Y Z L P Q
    (diff_tone _ _ _ _ _ _ L P AC) (diff_tone _ _ _ _ _ _ L Q AD) RT).
 - destruct (alive F R b U I ltac:(apply inside;auto) B) as (q&L&_).
   exact (two_caps _ _ _ _ _ _ _ _ _ U I H M N X Y Z V W L P Q
    (diff_tone _ _ _ _ _ _ L P BC) (diff_tone _ _ _ _ _ _ L Q BD) RT).
Qed.
Print Assumptions exception_ok.
