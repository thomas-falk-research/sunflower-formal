(** Read the rooted search directly from the named cells of a real row. *)
Require Export SearchSound ExtCert TwinCert PeakRows.
Import ListNotations. Local Open Scope nat_scope.

Definition demand L D P n := exists S,ready L D P S /\ length S=n.
Lemma take_slot L D P n f : Regular 3 L -> demand L D P n ->
 continues L D f -> continues L D (run_slot P n f).
Proof. intros U [S [A B]];apply (run_complete _ _ _ _ _ _ U A B). Qed.

Lemma trace_demand F R x T D P : Regular 4 F -> In x T ->
 (forall A,In A (cell F R T) -> Packing.matches D P (strip x A)) ->
 demand (Lx x F) D P (ct F R T).
Proof.
 intros U I M. exists (map (strip x) (cell F R T)).
 split;[|rewrite map_length;auto].
 assert (Q:forall A,In A (cell F R T) -> In A F /\ In x A).
 { intros A H. apply cell_in in H as [H [B C]]. specialize (C x I);apply in_inter_iff in C;tauto. }
 split.
 - assert (V:Regular 4 (cell F R T)) by (apply reg_filter;auto).
   assert (H:starF x (cell F R T)=cell F R T).
   { unfold starF. generalize (cell F R T) Q. intros L. induction L as [|A L IH];auto.
     intro J. cbn [filter]. rewrite (proj2 (memb_true_iff _ _) (proj2 (J A (in_eq _ _)))).
     rewrite IH;auto. intros B K;apply J;right;auto. }
   pose proof (Lx_reg x _ V) as W. rewrite Lx_eq,H in W. apply SetNoDup_NoDup,W.
 - split;intros A H;apply in_map_iff in H as (B&<-&J);auto.
   apply link_in;apply Q;auto.
Qed.

Lemma cell3 F R x a b c T V U : Regular 4 F -> Frame R x a b c -> In x T ->
 NoDup U -> (forall i,In i U -> i<3) ->
 (forall i,i<3 -> (In i U <-> In (nth i [a;b;c] 0) T)) ->
 demand (Lx x F) (a::b::c::V) (3,U) (ct F R T).
Proof.
 intros G H X N B J. apply trace_demand;auto.
 intros A I. apply cell_in in I as [I E]. apply face_parts in E as (_&_&Q).
 frame_split H. unfold Packing.matches. split;[cbn;lia|]. split;auto. split;auto.
 intros i L. rewrite J by assumption. rewrite in_strip.
 destruct i as [|[|[|i]]];try lia;cbn [nth];rewrite Q by (apply inside;auto);intuition.
Qed.

Lemma root_cells F R x a b c V : Regular 4 F -> Frame R x a b c ->
 let L:=Lx x F in let D:=a::b::c::V in
 demand L D (3,[0;2]) (ht F R b) /\
 demand L D (3,[0;1]) (ht F R c) /\
 demand L D (3,[0]) (pair F R x a) /\
 demand L D (3,[1]) (pair F R x b) /\
 demand L D (3,[2]) (pair F R x c) /\
 demand L D (3,[]) (s F R x).
Proof.
 intros G H. cbv zeta. frame_split H.
 rewrite <- single_length by (apply inside;auto).
 unfold pair,ht,high. fold (ct F R (strip b R)). fold (ct F R (strip c R)).
 assert (Ax:In x R) by (apply inside;auto).
 assert (Aa:In a R) by (apply inside;auto).
 assert (Ab:In b R) by (apply inside;auto).
 assert (Ac:In c R) by (apply inside;auto).
 repeat split; (apply cell3;[exact G|exact H|
   first [left;reflexivity|apply in_strip;split;[assumption|congruence]]|
   repeat constructor;cbn;intuition congruence|
   intros i Z;cbn in Z;intuition lia|
   intros i Z; destruct i as [|[|[|i]]];try lia;
   cbn [nth];try rewrite in_strip;cbn [In];intuition congruence]).
Qed.

Lemma forced_slot F R x a b c w v : Regular 4 F -> In R F -> Frame R x a b c ->
 splitb F a=true -> tone F R x=[w] ->
 demand (Lx x F) [a;b;c;w;v] (4,[0;3]) (pair F R x a).
Proof.
 intros G I H E W. frame_split H.
 pose proof (proj1 (tone_row F R x w G I ltac:(apply inside;auto) W)) as O.
 unfold pair.
 apply trace_demand;[auto|left;auto|]. intros A J.
 destruct (double _ _ _ _ _ J) as (_&X&B&K).
 assert (P:In w A).
 { apply (edge_force _ _ _ _ _ _ _ G I (frame_bacd _ _ _ _ _ H)
     (valid_split F R a I ltac:(apply inside;auto) E) W).
   apply cell_in in J as [J T]. apply cell_in. split;auto.
   eapply SetEq_trans;[exact T|split;unfold Subset;cbn;intuition]. }
 unfold Packing.matches. split;[cbn;lia|]. split;[repeat constructor;cbn;intuition congruence|].
 split;[intros t [<-|[<-|[]]];lia|].
 assert (Nb:~In b A) by (intro Z;destruct (K b ltac:(apply inside;auto) Z);congruence).
 assert (Nc:~In c A) by (intro Z;destruct (K c ltac:(apply inside;auto) Z);congruence).
 assert (w<>x) by (intro Z;apply O;apply inside;auto).
 intros i L. destruct i as [|[|[|[|i]]]];try lia;cbn [nth];rewrite in_strip;cbn [In];intuition congruence.
Qed.

(** The two seed masks are the root and the replacement at a. *)
Lemma seeds F R x a b c v D h : Regular 4 F -> In R F -> Frame R x a b c ->
 tone F R a=[v] -> NoDup D ->
 (forall i n, In (i,n) [(0,a);(1,b);(2,c);(h,v)] -> i<length D /\ nth i D 0=n) ->
 stored (Lx x F) D [7%N;rowmask [1;2;h]].
Proof.
 intros G I H V N B. frame_split H.
 assert (X:In x R) by (apply inside;auto).
 assert (A:In a R) by (apply inside;auto).
 destruct (tone_row _ _ _ _ G I A V) as (O&Q&J&M).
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
 assert (get:forall i n, In (i,n) [(0,a);(1,b);(2,c);(h,v)] ->
      In n D /\ index_of n D=i).
 { intros i n L. destruct (B _ _ L) as [S <-]. split;auto using nth_In,index_of_nth. }
 destruct (get 0 a ltac:(cbn;auto)) as [Ia Ea].
 destruct (get 1 b ltac:(cbn;auto)) as [Ib Eb].
 destruct (get 2 c ltac:(cbn;auto)) as [Ic Ec].
 destruct (get h v ltac:(cbn;auto)) as [Iv Ev].
 intros z [<-|[<-|[]]].
 - exists (strip x R). split;[apply link_in;auto|]. split.
   + intros t L. apply (proj1 (frame_peel _ _ _ _ _ H)) in L. destruct L as [<-|[<-|[<-|[]]]];auto.
   + rewrite (code_same D _ _ (frame_peel _ _ _ _ _ H)). unfold Packing.code,indices.
     cbn [map];rewrite Ea,Eb,Ec;reflexivity.
 - exists (strip x Q). split;[apply link_in;auto|]. split.
   + intros t L. apply (proj1 Y) in L. destruct L as [<-|[<-|[<-|[]]]];auto.
   + rewrite (code_same D _ _ Y). unfold Packing.code,indices.
     cbn [map];rewrite Eb,Ec,Ev;reflexivity.
Qed.
