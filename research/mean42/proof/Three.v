Require Export Block.
Import ListNotations. Local Open Scope nat_scope.
Lemma degree_six F c t : Regular 4 F -> c<>t -> deg [c;t] F<=6.
Proof.
 intros U J. assert (N:NoDup [c;t]) by (repeat constructor;simpl;intuition).
 destruct (reg_link _ _ _ U N) as [X [Y Z]]. rewrite <-length_link.
 destruct (le_dec (length (link [c;t] F)) 6);auto.
 exfalso;apply Z,f_2_3_upper;auto;lia.
Qed.
Lemma count_three F R a b c d r t :
 Regular 4 F -> In R F -> Frame R a b c d ->
 tone F R c=[r] -> tone F R d=[t] ->
 petal F R a c r t -> petal F R b c r t ->
 (forall S,In S (cell F R [c]) -> In t S) -> s F R c<=3.
Proof.
 intros U I H C D X Y T. frame_split H.
 assert (J:In c R) by (apply inside;auto).
 pose proof (proj1 (tone_row F R c r U I J C)) as R0.
 pose proof (proj1 (tone_row F R d t U I ltac:(apply inside;auto) D)) as T0.
 rewrite inside in R0,T0.
 destruct (pairrow _ _ _ _ _ _ X) as (P&IP&EP).
 destruct (pairrow _ _ _ _ _ _ Y) as (Q&IQ&EQ).
 destruct (trirow _ _ _ _ _ _ _ U I (frame_dabc _ _ _ _ _ H) D) as (V&IV&EV).
 unfold four in EP,EQ,EV.
 assert (AP:In a P) by (rewrite EP;auto). assert (BQ:In b Q) by (rewrite EQ;auto).
 assert (BP:~In b P) by (rewrite EP;intuition congruence).
 assert (AQ:~In a Q) by (rewrite EQ;intuition congruence).
 assert (AV:In a V) by (rewrite EV;auto). assert (BV:In b V) by (rewrite EV;auto).
 assert (E:forall S, In S (cell F R [c])-> ~In a S /\ ~In b S).
 { intros S W. destruct (singles _ _ _ _ _ _ _ H W) as (_&_&A&B&_);tauto. }
 assert (N:NoDup (V::P::Q::cell F R [c])).
 { constructor.
   - intros [L|[L|L]];[congruence|congruence|exact (proj1 (E V L) AV)].
   - constructor;[intros [L|L];[congruence|exact (proj1 (E P L) AP)]|].
     constructor;[intro L;exact (proj2 (E Q L) BQ)|apply NoDup_filter,SetNoDup_NoDup,U]. }
 assert (Z:incl (V::P::Q::cell F R [c]) (filter (containsb [c;t]) F)).
 { assert (G:forall A, In A F -> In c A -> In t A -> In A (filter (containsb [c;t]) F)).
   { intros A L M K. apply filter_In. split;auto. apply containsb_true_iff. intros z [<-|[<-|[]]];auto. }
   intros A [<-|[<-|[<-|L]]].
   - apply G;try rewrite EV;auto.
   - apply G;try rewrite EP;auto.
   - apply G;try rewrite EQ;auto.
   - destruct (singles _ _ _ _ _ _ _ H L) as [K [M _]]. auto. }
 pose proof (Nat.le_trans _ _ _ (NoDup_incl_length N Z) (degree_six F c t U ltac:(intuition congruence))) as L.
 rewrite <- (single_length _ _ _ J). unfold ct. cbn [length] in L. lia.
Qed.
Lemma cap_c F R a b c d q r t :
 Regular 4 F -> In R F -> Frame R a b c d ->
 marked F R a=true -> marked F R b=true ->
 pair F R a b=2 -> pair F R a c=2 -> pair F R a d=2 ->
 pair F R b c=2 -> pair F R b d=2 ->
 tone F R b=[q] -> tone F R c=[r] -> tone F R d=[t] -> q<>r -> q<>t -> r<>t ->
 s F R c<=3.
Proof.
 intros U I H M N E G J K L B C D QR QT RT.
 destruct (make_six _ _ _ _ _ _ _ _ U I H M E G J C D) as (x&AB&_&AC&AC'&_).
 rewrite pair_flip in E.
 destruct (make_six _ _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) N E K L C D) as (y&BA&_&BC&BC'&_).
 pose proof (unique_tip _ _ _ _ _ _ _ _ _ U I H M B QR AB).
 pose proof (unique_tip _ _ _ _ _ _ _ _ _ U I H M B QR (petal_flip _ _ _ _ _ _ BA)).
 subst x y.
 eapply (count_three _ _ _ _ _ _ _ _ U I H C D AC' BC').
 exact (blocked_singles _ _ _ _ _ _ _ _ _ U I H B C D QR QT RT AC BC BC').
Qed.
Print Assumptions cap_c.
