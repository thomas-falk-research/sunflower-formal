Require Export NewLabels TableSix.
Import ListNotations. Local Open Scope nat_scope.
Local Opaque check6.
Lemma lift_hit H X g f r p : length H=12 -> label6 H g -> label6 (H++X) f ->
 SetEq (inter target12 (pull f r (seq 0 (12+length X)))) p ->
 SetEq (pull g r target12) p.
Proof.
 intros L G J E. eapply SetEq_trans;[|exact E];apply equiv;intro i.
 rewrite in_inter_iff,!ipull. destruct (in_dec Nat.eq_dec i target12) as [A|A];[|tauto].
 pose proof (sub_numbers6 _ _ _ _ G J i ltac:(rewrite L;auto)) as V.
 rewrite V. unfold target12 in A;apply in_seq in A.
 assert (Z:In i (seq 0 (12+length X))) by (apply in_seq;lia);tauto.
Qed.
Lemma stop2 F H g r p : length H=12 -> label6 H g ->
 numbered F g target12 anchors -> length F=69 -> In r F -> In p cross2 ->
 SetEq (pull g r target12) p -> False.
Proof.
 intros L G N D R I E.
 pose proof check_two as P;rewrite forallb_forall in P;specialize (P p I).
 assert (A:NoDup p /\ length p=2).
 { clear -I;destruct I as [<-|[<-|[<-|[<-|[]]]]];split;auto;repeat constructor;simpl;intuition discriminate. }
 assert (Q:numbered F g (seq 0 (length H)) anchors) by (rewrite L;exact N).
 destruct (add_numbers6 _ _ _ _ _ p Q G R ltac:(rewrite L;exact E) (proj1 A)) as (X&f&M&J&K).
 rewrite (proj2 A) in M;rewrite L,M in K.
 unfold local2 in P. destruct (force6 F f (seq 0 14) ((p++[12;13])::anchors) _ _ _ _ _ K D P) as (u&U&T);discriminate.
Qed.
Lemma unblock6 blocks q : hits6 blocks q=true -> exists p, In p blocks /\ SetEq (inter target12 q) p.
Proof. intro T. apply existsb_exists in T as (p&I&T);exists p;split;auto;apply seteqf_correct,T. Qed.
Lemma stop3 F H g r p : length H=12 -> label6 H g ->
 numbered F g target12 anchors -> length F=69 -> In r F -> In p cross3 ->
 SetEq (pull g r target12) p -> False.
Proof.
 intros L G N D R I E.
 pose proof (proj1 (forallb_forall local3 cross3) check_three p I) as P.
 assert (A:NoDup p /\ length p=3).
 { clear -I;destruct I as [<-|[<-|[<-|[<-|[]]]]];split;auto;repeat constructor;simpl;intuition discriminate. }
 assert (Q:numbered F g (seq 0 (length H)) anchors) by (rewrite L;exact N).
 destruct (add_numbers6 _ _ _ _ _ p Q G R ltac:(rewrite L;exact E) (proj1 A)) as (X&f&M&J&K).
 rewrite (proj2 A) in M;rewrite L,M in K.
 unfold local3 in P. destruct (force6 F f (seq 0 13) ((p++[12])::anchors) _ _ _ _ _ K D P) as (u&U&T).
 destruct (unblock6 _ _ T) as (q&Z&T1).
 apply (stop2 _ _ _ _ _ L G N D U Z),(lift_hit _ _ _ _ _ _ L G J).
 rewrite M;exact T1.
Qed.
Theorem labeled_six F H g : length H=12 -> label6 H g ->
 numbered F g target12 anchors -> length F=69 -> False.
Proof.
 intros L G N D. destruct (force6 _ _ _ _ _ _ _ _ _ N D check_enter) as (r&R&T).
 destruct (unblock6 _ _ T) as (p&I&T2);clear T;rename T2 into T.
 assert (E:SetEq (pull g r target12) p).
 { eapply SetEq_trans;[|exact T]. apply equiv;intro i;rewrite in_inter_iff,ipull;tauto. }
 apply in_app_iff in I as [I|I];[apply (stop2 _ _ _ _ _ L G N D R I E)|apply (stop3 _ _ _ _ _ L G N D R I E)].
Qed.
