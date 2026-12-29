(** Embed the task seeds in the given triple link, keeping the exterior
    dictionary common to every cell. *)
Require Export Names3 ColourRows.
Import ListNotations. Local Open Scope nat_scope.

Lemma value_size V t : length (at_label V t)=occ t.
Proof. destruct t;auto. Qed.
Lemma read_size F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 seen_size (read3 F R x a b c)=k F R x.
Proof.
 intros G I H. frame_split H. destruct (chart3 _ _ _ _ _ _ G I H) as (V&_&_&A&B&C).
 rewrite (k_count _ _ _ _ _ _ G I H),<- !tone_size by (auto;apply inside;auto).
 rewrite A,B,C,!value_size;reflexivity.
Qed.

Lemma add_seed F R x y b c a1 a2 a3 V i j t :
 let D:=a1::a2::a3::V in
 Regular 4 F -> In R F -> Frame R x y b c ->
 tone F R y=at_label V t -> NoDup D -> t<=length V ->
 i<3 -> j<3 -> nth i D 0=b -> nth j D 0=c ->
 stored (Lx x F) D (seed i j t).
Proof.
 intros D G I H Vt N T Bi Cj Ei Ej. destruct t as [|t];[intros z []|].
 set (v:=nth t V 0) in *. change (tone F R y=[v]) in Vt.
 frame_split H. assert (X:In x R) by (apply inside;auto).
 assert (A:In y R) by (apply inside;auto).
 destruct (tone_row _ _ _ _ G I A Vt) as (O&Q&J&M).
 destruct (raised _ _ _ _ J) as [J1 J2].
 assert (W:In x Q) by (apply J2;auto).
 assert (Y:SetEq (strip x Q) [b;c;v]).
 { assert (D1:NoDup [b;c;v]).
   { assert (b<>v) by (intro Z;apply O;apply inside;auto).
     assert (c<>v) by (intro Z;apply O;apply inside;auto).
     repeat constructor;cbn;intuition congruence. }
   apply SetEq_sym,Subset_eq_length_SetEq;auto.
   - intros z [<-|[<-|[<-|[]]]];apply in_strip;split;auto;
     try (apply J2;[apply inside;auto|congruence]);intro L;apply O;apply inside;auto.
   - rewrite (proj1 (member_size _ _ (Lx_reg x _ G) _ (link_in _ _ _ J1 W)));auto. }
 assert (get:forall i n, i<length D -> nth i D 0=n ->
      In n D /\ index_of n D=i).
 { intros r n L <-. split;auto using nth_In,index_of_nth. }
 assert (Len:length D=3+length V) by reflexivity.
 destruct (get i b ltac:(rewrite Len;lia) Ei) as [Ib Eb].
 destruct (get j c ltac:(rewrite Len;lia) Ej) as [Ic Ec].
 destruct (get (2+S t) v ltac:(rewrite Len;lia) eq_refl) as [Iv Ev].
 intros z [<-|[]]. exists (strip x Q). split;[apply link_in;auto|]. split.
 - intros r L. apply (proj1 Y) in L. destruct L as [<-|[<-|[<-|[]]]];auto.
 - rewrite (code_same D _ _ Y). unfold Packing.code,indices.
   cbn [map];rewrite Eb,Ec,Ev;reflexivity.
Qed.

Lemma seeds3 F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 let q:=read3 F R x a b c in
 exists V, NoDup (a::b::c::V) /\ 3+length V=width q /\
   stored (Lx x F) (a::b::c::V) (start q).
Proof.
 intros G I H q. destruct (chart3 _ _ _ _ _ _ G I H) as (V&N&Len&A&B&C).
 exists V. split;auto. split;auto. fold q in Len,A,B,C. unfold width in Len.
 set (D:=a::b::c::V) in *.
 assert (get:forall i n, i<3 -> nth i D 0=n ->
      In n D /\ index_of n D=i).
 { intros r n L <-. assert (r<length D) by (unfold D;cbn;lia).
   split;auto using nth_In,index_of_nth. }
 intros z [<-|U].
 - frame_split H. destruct (get 0 a ltac:(lia) eq_refl) as [Ia Ea].
   destruct (get 1 b ltac:(lia) eq_refl) as [Ib Eb].
   destruct (get 2 c ltac:(lia) eq_refl) as [Ic Ec].
   exists (strip x R). split;[apply link_in;auto;apply inside;auto|]. split.
   + intros r L. apply (proj1 (frame_peel _ _ _ _ _ H)) in L. destruct L as [<-|[<-|[<-|[]]]];auto.
   + rewrite (code_same D _ _ (frame_peel _ _ _ _ _ H)). unfold Packing.code,indices.
     cbn [map];rewrite Ea,Eb,Ec;reflexivity.
 - rewrite !in_app_iff in U. destruct U as [U|[U|U]].
   + exact (add_seed _ _ _ _ _ _ a b c V 1 2 _ G I H A N ltac:(lia)
        ltac:(lia) ltac:(lia) eq_refl eq_refl z U).
   + exact (add_seed _ _ _ _ _ _ a b c V 0 2 _ G I (frame_acbd _ _ _ _ _ H) B N ltac:(lia)
        ltac:(lia) ltac:(lia) eq_refl eq_refl z U).
   + exact (add_seed _ _ _ _ _ _ a b c V 0 1 _ G I (frame_adbc _ _ _ _ _ H) C N ltac:(lia)
        ltac:(lia) ltac:(lia) eq_refl eq_refl z U).
Qed.

Lemma qtake L D P n f : Regular 3 L -> demand L D P n ->
 continues L D f -> continues L D (quick P n f).
Proof. intros U [S [A B]];apply (quick_complete _ _ _ _ _ _ U A B). Qed.

Lemma wrong_task F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 length (starF x F)=16 -> splitb F x=false ->
 inspect_root (read3 F R x a b c)=false.
Proof.
 intros G I H B E. destruct (seeds3 _ _ _ _ _ _ G I H) as (V&N&W&K).
 destruct (root_cells _ _ _ _ _ _ V G H) as (_&_&P1&P2&P3&P4).
 pose proof (Lx_reg x F G) as U.
 assert (L:length (Lx x F)=16) by (rewrite Lx_eq,map_length;auto).
 apply obstruction in E.
 pose proof (qtake _ _ _ _ _ U P1 (qtake _ _ _ _ _ U P2 (qtake _ _ _ _ _ U P3
   (qtake _ _ _ _ _ U P4 (at_end _ _ U L E))))) as Check.
 specialize (Check _ _ (more _) N K).
 pose proof (dec_sum (strip x R) (Lx x F)) as T.
 change (s F R x+k F R x=length (Lx x F)) in T.
 unfold inspect_root. rewrite <-W,(read_size _ _ _ _ _ _ G I H).
 replace (16-k F R x) with (s F R x) by lia. exact Check.
Qed.
