(** One hint per four-subset. The hint is only a choice of a proof step.
    References to a previous denial are checked on the entire planted family. *)
Require Export QuadRows.
Import ListNotations. Local Open Scope nat_scope.

Definition low4 (v:N) := N.to_nat (N.land v 15).
Definition tail4 (v:N) := N.shiftr v 4.
Definition slot4 (L:Family) v := nth (low4 v) L [].
Definition replay4 avoid db (perms:Family) (L:Family) (v:N) :=
 let tag:=low4 v in let x:=tail4 v in
 let a:=slot4 L x in let x:=tail4 x in
 let b:=slot4 L x in let x:=tail4 x in
 let c:=slot4 L x in let x:=tail4 x in
 let d:=slot4 L x in let e:=slot4 L (tail4 x) in
 match tag with
 | 0 => seedb L a && seedb L b && seedb L c && negb (two6 a b c)
 | 1 => seedb L a && seedb L b && seedb L c && seedb L d && seedb L e &&
        negb (@screened_path avoid a b c d e)
 | _ => let v':=tail4 v in
        lookup_move db L (nth (N.to_nat (N.shiftr v' 10)) perms []) (N.land v' 1023)
 end.

Lemma literal_screen F g W L avoid q : numbered_for avoid F g W L ->
 In q L -> exists r, In r F /\ SetEq (pull g r W) q.
Proof.
 intros (U&N&D&(h&J)&P) I. destruct (P _ I) as (_&K&r&R&E).
 exists r;split;auto. exact (vis_pull _ _ _ _ _ J K E).
Qed.
Lemma same_inter4 t a b : SetEq a b -> SetEq (inter t a) (inter t b).
Proof. intro E;apply equiv;intro x;rewrite !in_inter_iff,(proj1 (equiv _ _) E);tauto. Qed.
Lemma no_two4 avoid L a b c : In a L -> In b L -> In c L ->
 two6 a b c=false -> denied avoid L.
Proof.
 intros A B C V F g W M K. destruct (literal_screen _ _ _ _ _ _ K C) as (r&R&E).
 pose proof (two_ok _ _ _ _ _ _ _ K A B R) as H.
 unfold two6 in V,H. rewrite orb_false_iff,negb_false_iff,andb_true_iff,!seteqf_correct in V.
 destruct V as (I&J&Y). rewrite I,orb_false_l,negb_true_iff,<-Bool.not_true_iff_false in H.
 apply H. rewrite andb_true_iff,!seteqf_correct. split;
 eapply SetEq_trans;[exact J|apply same_inter4,SetEq_sym,E|exact Y|apply same_inter4,SetEq_sym,E].
Qed.
Lemma width4 t a b : NoDup t -> SetEq a b -> width t a=width t b.
Proof.
 intros N E. unfold width;apply same_len;[nd|nd|apply equiv,same_inter4,E].
Qed.
Lemma no_chain4 avoid L a b c d e : In a L -> In b L -> In c L -> In d L -> In e L ->
 @screened_path avoid a b c d e=false -> denied avoid L.
Proof.
 intros A B C D E V F g W M K. destruct (literal_screen _ _ _ _ _ _ K E) as (r&R&Y).
 pose proof (chain_ok _ _ _ _ _ _ _ _ _ K A B C D R) as H.
 destruct K as (_&_&_&_&S).
 assert (X:forall t, In t L -> disjointb t (pull g r W)=disjointb t e).
 { intros t I;apply boolProp;rewrite !disjointb_correct,<- !width_zero,(width4 _ _ _ (proj1 (S _ I)) Y);tauto. }
 unfold screened_path in V,H. rewrite X,X,(width4 _ _ _ (proj1 (S _ D)) Y),
    (width4 _ _ _ (proj1 (S _ A)) Y) in H;auto;congruence.
Qed.

Lemma replay4_sound avoid db perms L v : denials avoid db ->
 replay4 avoid db perms L v=true -> denied avoid L.
Proof.
 intro H. unfold replay4. destruct (low4 v) as [|[|i]].
 - rewrite !andb_true_iff,negb_true_iff,!seedb_spec.
   intros (((A&B)&C)&V);exact (no_two4 _ _ _ _ _ A B C V).
 - rewrite !andb_true_iff,negb_true_iff,!seedb_spec.
   intros (((((A&B)&C)&D)&E)&V);exact (no_chain4 _ _ _ _ _ _ _ A B C D E V).
 - apply lookup_denied,H.
Qed.

(** Eight 24-bit suggestions per word. Packing affects only the proof search.
    A short or corrupt stream cannot discharge an unverified quartet. *)
Fixpoint unpack4 (k:nat) (z:N) : list N := match k with
 | O=>[] | S i=>N.land z 16777215 :: unpack4 i (N.shiftr z 24) end.
Fixpoint sweep4 (test:Family->N->bool) (groups:list Family) (hints:list N) :=
 match groups,hints with
 | [],_=>true
 | _::_,[]=>false
 | g::l,h::u=>if test g h then sweep4 test l u else false
 end.
Lemma sweep4_spec test groups hints : sweep4 test groups hints=true ->
 forall T,In T groups -> exists h,test T h=true.
Proof.
 revert hints. induction groups as [|g t IH];intros hints H T I;[contradiction|].
 destruct hints as [|h u];[discriminate|].
 cbn [sweep4] in H. destruct (test g h) eqn:E;[|discriminate].
 destruct I as [<-|I];[exists h;auto|apply (IH _ H _ I)].
Qed.
Definition complete4 c db perms groups words :=
 sweep4 (fun g=>replay4 (excluded c) db perms (planted c++g)) groups (flat_map (unpack4 8) words).

Theorem complete4_sound c db perms groups words :
 complete4 c db perms groups words=true ->
 denials (excluded c) db ->
 forall T, In T groups -> denied (excluded c) (planted c++T).
Proof.
 intros P D T I. destruct (sweep4_spec _ _ _ P T I) as (h&J).
 apply (replay4_sound _ _ _ _ _ D J).
Qed.
Theorem finish4 c db perms words :
 ready c -> square4 (planted c)=true ->
 forallb (fun q=>3<=?length q) (narrow c)=true ->
 complete4 c db perms (quartet_cases c) words=true ->
 denials (excluded c) db -> denied (excluded c) (planted c).
Proof. intros A B D P J;apply (four_coverage c A B D), (complete4_sound _ _ _ _ _ P J). Qed.
