Require Export Graph51.
Import ListNotations. Local Open Scope nat_scope.
Lemma many_tails F R c d V : Regular 4 F -> c<>d -> 2<=pair F R c d ->
 (forall D,edge_tail F R c d D -> incl D V) -> 3<=length V.
Proof.
 intros U N L W. destruct (le_dec 3 (length V)) as [|M];auto.
 assert (K:forall E, In E (cell F R [c;d]) -> SetEq (setminus E R) V).
 { intros E J. assert (P:edge_tail F R c d (setminus E R)) by (exists E;auto).
   destruct (tail_size _ _ _ _ _ U N P) as [A B]. specialize (W _ P).
   split;[exact W|apply NoDup_length_incl;[auto|lia|exact W]]. }
 assert (Q:forall E B,In E (cell F R [c;d]) -> In B (cell F R [c;d]) -> E=B).
 { intros E B I J. pose proof (K _ I) as S. pose proof (K _ J) as T.
   apply cell_in in I as [I X];apply cell_in in J as [J Y].
   apply (@SetNoDup_setEq_eq F E B (proj1 (proj2 U)) I J).
   rewrite equiv in X,Y,S,T|-*. intro z;specialize (X z);specialize (Y z);specialize (S z);specialize (T z).
   sets_in. destruct (in_dec Nat.eq_dec z R);tauto. }
 assert (A:NoDup (cell F R [c;d])) by (apply NoDup_filter,SetNoDup_NoDup,U).
 unfold pair,ct in L;destruct (cell F R [c;d]) as [|a [|b l]];simpl in L;try lia.
 inversion A as [|? ? T _];subst. exfalso;apply T;rewrite (Q a b ltac:(simpl;auto) ltac:(simpl;auto));auto using in_eq.
Qed.
Definition room X Y Z:=own X Y Z ++ own Y X Z.
Lemma one_private X Y Z D : NoDup D -> Disjoint D Z ->
 2*tri D X Y<ov D X+ov D Y -> 1<=length (room X Y Z).
Proof.
 intros N B G. destruct (room X Y Z) eqn:W;[|simpl;lia].
 assert (A:forall u,~In u (room X Y Z)) by (rewrite W;auto).
 unfold room,own in A.
 assert (P:ov D X<=tri D X Y).
 { apply NoDup_incl_length;[nd|intros u H;specialize (A u);specialize (B u);sets_in;destruct (in_dec Nat.eq_dec u Y);tauto]. }
 assert (Q:ov D Y<=tri D X Y).
 { apply NoDup_incl_length;[nd|intros u H;specialize (A u);specialize (B u);sets_in;destruct (in_dec Nat.eq_dec u X);tauto]. }
 lia.
Qed.
Definition enough j x y :=
 (j=3 -> 3<=y) /\ (j=4 -> 3<=x+y) /\ (j=5 -> 1<=x+y).
Theorem multiple F R a b c d : Frame R a b c d -> full F R a -> large F R b ->
 large F R c -> 2<=pair F R c d ->
 let X:=supp F R a in let Y:=supp F R b in let Z:=supp F R c in
 enough (ov X Y) (length (own X Y Z)) (length (own Y X Z)).
Proof.
 intros H [A E] B C P X Y Z. frame_split H. pose proof (proj1 A) as U.
 unfold enough. split.
 - intro J. apply (many_tails _ _ _ _ _ U H5 P).
   intros D T;exact (tail_three _ _ _ _ _ _ _ H (conj A E) B C T J).
 - rewrite <-app_length. split;intro J.
   + apply (many_tails _ _ _ _ _ U H5 P). intros D T.
     destruct (tail_size _ _ _ _ _ U H5 T) as [N L].
     pose proof (avoids_third _ _ _ _ _ C ltac:(apply inside;auto) H5 T) as W.
     destruct (proj1 (proj2 (proj2 (proj2 (join_rule _ _ _ _ _ _ _ H A B T) E))) J) as [I G].
     pose proof (accounting D X Y N) as V. fold X Y in I,G.
     assert (O:length (own D X Y)=0) by lia.
     apply length_zero_iff_nil in O. unfold tri in G;apply length_zero_iff_nil in G.
     intros u M. specialize (W u M).
     assert (P1:~In u (own D X Y)) by (rewrite O;auto).
     assert (P2:~In u (inter (inter D X) Y)) by (rewrite G;auto).
     unfold own in *;unfold Z. sets_in.
     destruct (in_dec Nat.eq_dec u X),(in_dec Nat.eq_dec u Y);tauto.
   + destruct (get_tail F R c d ltac:(lia)) as [D T].
     destruct (tail_size _ _ _ _ _ U H5 T) as [N L].
     pose proof (avoids_third _ _ _ _ _ C ltac:(apply inside;auto) H5 T) as W.
     apply (one_private X Y Z D N W).
     exact (proj2 (proj2 (proj2 (proj2 (join_rule _ _ _ _ _ _ _ H A B T) E))) J).
Qed.
