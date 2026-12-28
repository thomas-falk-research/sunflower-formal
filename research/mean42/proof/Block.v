Require Export Tips.
From Sunflower Require Import LowerBound.
Import ListNotations. Local Open Scope nat_scope.
Lemma diffrow X Y a : In a X -> ~In a Y -> seteqb X Y=false.
Proof.
 intros I J. destruct (seteqb X Y) eqn:E;auto. apply seteqb_correct in E as [L _]. exfalso;auto.
Qed.
Lemma block_by F X Y S a b : Regular 4 F -> In X F -> In Y F -> In S F ->
 In a X -> ~In a Y -> ~In a S -> In b Y -> ~In b S ->
 (forall z, In z X -> (In z Y <-> In z S)) ->
 (forall z, In z Y -> (In z X <-> In z S)) -> False.
Proof.
 intros [_ [_ H]] A B C D E G K L M N. apply H,sunflower3b_complete.
 unfold sunflower3b. apply existsb_exists. exists X. split;auto. apply existsb_exists. exists Y. split;auto.
 apply existsb_exists. exists S. split;auto.
 unfold sunflower_tripleb. rewrite (diffrow _ _ _ D E),(diffrow _ _ _ D G),(diffrow _ _ _ K L).
 cbn [negb andb]. rewrite andb_true_iff,!seteqb_correct.
 split;split;intros z T;apply in_inter_iff in T;apply in_inter_iff;specialize (M z);specialize (N z);tauto.
Qed.
Definition four (A:row) a b c d := forall z, In z A <-> a=z \/ b=z \/ c=z \/ d=z.
Lemma assemble R A P Q :
 SetEq (inter R A) P -> SetEq (setminus A R) Q ->
 forall z,In z A <-> In z P \/ In z Q.
Proof.
 intros [W X] [Y Z] z; split.
 - intro H. destruct (in_dec Nat.eq_dec z R);[left;apply W,in_inter_iff|right;apply Y,in_setminus_iff];auto.
 - intros [I|I];[apply X,in_inter_iff in I|apply Z,in_setminus_iff in I];tauto.
Qed.
Lemma pairrow F R a c q r : petal F R a c q r -> exists X,In X F /\ four X a c q r.
Proof.
 intros (X&I&G). apply cell_in in I as [J E]. exists X. split;auto. intro z.
 rewrite (assemble _ _ _ _ E G);simpl;tauto.
Qed.
Lemma trirow F R a b c d q : Regular 4 F -> In R F -> Frame R a b c d -> tone F R a=[q] ->
 exists X,In X F /\ four X b c d q.
Proof.
 intros U I H T. frame_split H. assert (J:In a R) by (apply inside;auto).
 destruct (tone_row _ _ _ _ U I J T) as [_ [X [K _]]].
 rewrite (high_tone _ _ _ _ U I J K) in T. apply cell_in in K as [K E].
 exists X. split;auto. intro z.
 rewrite (assemble _ _ _ _ (SetEq_trans E (frame_peel _ _ _ _ _ H)) (ltac:(rewrite T;split;intros z0 k0;exact k0):SetEq (setminus X R) [q]) z).
 simpl;tauto.
Qed.
Lemma singles F R a b c d S : Frame R a b c d -> In S (cell F R [c]) ->
 In S F /\ In c S /\ ~In a S /\ ~In b S /\ ~In d S.
Proof.
 intros H K. apply cell_in in K as [J G]. frame_split H. destruct (face_parts _ _ _ G) as [_ [L T]].
 split;auto. split;[apply L;left;auto|].
 rewrite (T a ltac:(apply inside;auto)),(T b ltac:(apply inside;auto)),(T d ltac:(apply inside;auto)).
 simpl;intuition congruence.
Qed.
Lemma blocked_singles F R a b c d q r t :
 Regular 4 F -> In R F -> Frame R a b c d ->
 tone F R b=[q] -> tone F R c=[r] -> tone F R d=[t] -> q<>r -> q<>t -> r<>t ->
 petal F R a c q r -> petal F R b c q r -> petal F R b c r t ->
 forall S,In S (cell F R [c]) -> In t S.
Proof.
 intros U I H B C D QR QT RT X Y Z S J. destruct (in_dec Nat.eq_dec t S) as [|T];auto. exfalso.
 destruct (singles _ _ _ _ _ _ _ H J) as (K&L&NA&NB&ND).
 destruct (pairrow _ _ _ _ _ _ X) as (P&IP&EP).
 destruct (pairrow _ _ _ _ _ _ Y) as (Q&IQ&EQ).
 destruct (pairrow _ _ _ _ _ _ Z) as (V&IV&EV).
 destruct (trirow _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) B) as (W&IW&EW).
 frame_split H.
 pose proof (proj1 (tone_row F R b q U I ltac:(apply inside;auto) B)) as Q0.
 pose proof (proj1 (tone_row F R c r U I ltac:(apply inside;auto) C)) as R0.
 pose proof (proj1 (tone_row _ _ _ _ U I ltac:(apply inside;auto) D)) as T0.
 rewrite inside in Q0,R0,T0.
 clear H I B C D X Y Z J inside.
 unfold four in EP,EQ,EW,EV.
 destruct (in_dec Nat.eq_dec r S);destruct (in_dec Nat.eq_dec q S).
 - eapply (block_by F P Q S a b U IP IQ K);try assumption;
   [rewrite EP|rewrite EQ|rewrite EQ|intros z E;apply EP in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EQ
    |intros z E;apply EQ in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EP];intuition congruence.
 - eapply (block_by F P V S a b U IP IV K);try assumption;
   [rewrite EP|rewrite EV|rewrite EV|intros z E;apply EP in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EV
    |intros z E;apply EV in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EP];intuition congruence.
 - eapply (block_by F W Q S a b U IW IQ K);try assumption;
   [rewrite EW|rewrite EQ|rewrite EQ|intros z E;apply EW in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EQ
    |intros z E;apply EQ in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EW];intuition congruence.
 - eapply (block_by F W V S a b U IW IV K);try assumption;
   [rewrite EW|rewrite EV|rewrite EV|intros z E;apply EW in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EV
    |intros z E;apply EV in E;destruct E as [<-|[<-|[<-|<-]]];rewrite EW];intuition congruence.
Qed.
