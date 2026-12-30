Require Export Triangle.
Import ListNotations. Local Open Scope nat_scope.
Lemma get_tail F R a b : 0<pair F R a b -> exists D,edge_tail F R a b D.
Proof.
 unfold pair,ct,edge_tail;destruct (cell F R [a;b]) as [|E L];simpl;[lia|].
 intros;exists (setminus E R),E;auto.
Qed.
Lemma overlap F R a b c d : Frame R a b c d -> large F R a -> large F R b ->
 0<pair F R c d -> 3<=ov (supp F R a) (supp F R b) /\
 (s F R a=10 -> s F R b=10 -> 4<=ov (supp F R a) (supp F R b)).
Proof.
 intros H X Y P. destruct (get_tail _ _ _ _ P) as [D Q].
 destruct (join_rule _ _ _ _ _ _ _ H X Y Q) as [M N]. split;auto.
 intro A;apply (proj1 (N A)).
Qed.
Lemma tail_three F R a b c d D : Frame R a b c d -> full F R a -> large F R b ->
 large F R c -> edge_tail F R c d D -> ov (supp F R a) (supp F R b)=3 ->
 incl D (own (supp F R b) (supp F R a) (supp F R c)).
Proof.
 intros H [A G] B C W J. frame_split H.
 destruct (tail_size _ _ _ _ _ (proj1 A) H5 W) as [N L].
 pose proof (avoids_third _ _ _ _ _ C ltac:(apply inside;auto) H5 W) as V.
 destruct (proj1 (proj2 (proj2 (join_rule _ _ _ _ _ _ _ H A B W) G)) J) as [Y X].
 unfold ov in Y,X.
 assert (P:incl D (inter D (supp F R b))).
 { apply NoDup_length_incl;[nd|lia|intros u U;sets_in;tauto]. }
 intros u U;specialize (P _ U);specialize (V _ U);unfold own;sets_in.
 assert (Q:~In u (inter D (supp F R a))) by (apply length_zero_iff_nil in X;rewrite X;auto).
 rewrite in_inter_iff in Q;tauto.
Qed.
Lemma private_three F R a b c d : Frame R a b c d -> full F R a -> large F R b ->
 large F R c -> 0<pair F R c d -> ov (supp F R a) (supp F R b)=3 ->
 2<=length (own (supp F R b) (supp F R a) (supp F R c)).
Proof.
 intros H A B C P J. destruct (get_tail _ _ _ _ P) as [D Q]. frame_split H.
 destruct (tail_size _ _ _ _ _ (proj1 (proj1 A)) H5 Q) as [N L].
 rewrite <-L;apply NoDup_incl_length;[auto|apply (tail_three _ _ _ _ _ _ _ H A B C Q J)].
Qed.
Theorem wedge F R a b c d : Frame R a b c d -> full F R a -> full F R b ->
 large F R c -> 0<pair F R b d -> 0<pair F R a d -> False.
Proof.
 intros H A B C P Q. pose proof (two_full _ _ _ _ _ _ H A B C) as T.
 pose proof (frame_acbd _ _ _ _ _ H) as U.
 pose proof (frame_acbd _ _ _ _ _ (frame_bacd _ _ _ _ _ H)) as V.
 pose proof (proj1 (overlap _ _ _ _ _ _ U (proj1 A) C P)) as M.
 pose proof (proj1 (overlap _ _ _ _ _ _ V (proj1 B) C Q)) as N.
 pose proof (private_three _ _ _ _ _ _ U A C (proj1 B) P) as X.
 pose proof (private_three _ _ _ _ _ _ V B C (proj1 A) Q) as Y.
 set (I:=supp F R a) in *. set (J:=supp F R b) in *. set (K:=supp F R c) in *.
 pose proof (accounting K I J ltac:(nd)) as D.
 pose proof (accounting K J I ltac:(nd)) as E.
 rewrite (ov_swap K I),(ov_swap K J),(tri_rot K I J) in D by nd.
 rewrite (ov_swap K I),(ov_swap K J),(tri_flip K J I),(tri_rot K I J) in E by nd.
 assert (length K=6) by (apply six_points,C). lia.
Qed.
