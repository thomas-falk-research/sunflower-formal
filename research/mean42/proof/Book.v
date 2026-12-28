Require Export Frame.
Import ListNotations.
Local Open Scope nat_scope.
Definition bit p := if p:bool then 1 else 0.
Lemma cnt_cons F R T A : ct (A::F) R T = bit (face R T A)+ct F R T.
Proof. unfold ct,cell. simpl. destruct (face R T A);reflexivity. Qed.
Lemma face4 R a b c d T A : Frame R a b c d -> Subset T R ->
 face R T A = (Bool.eqb (memb a A) (memb a T) && Bool.eqb (memb b A) (memb b T)
   && Bool.eqb (memb c A) (memb c T) && Bool.eqb (memb d A) (memb d T)).
Proof.
 intros H J. destruct (frame_facts _ _ _ _ _ H) as (_&_&_&_&_&_&P).
 apply boolProp. rewrite face_spec,!andb_true_iff,!Bool.eqb_true_iff.
 assert (B:forall x, In x R -> ((memb x A=memb x T)<-> (In x (inter R A)<->In x T))).
 { intros x I. rewrite in_inter_iff. rewrite <- !memb_true_iff. rewrite <- memb_true_iff in I.
   destruct (memb x A),(memb x T);intuition discriminate. }
 rewrite (B a),(B b),(B c),(B d) by (apply P;auto).
 split;[intros [D E];unfold Subset in D,E; repeat split;auto|].
 intros [[[U V] W] X]. split;intros z I.
 - pose proof I as Y. apply in_inter_iff in Y as [Y _].
   apply P in Y. destruct Y as [<-|[<-|[<-|<-]]];tauto.
 - pose proof (J _ I) as Y. apply P in Y. destruct Y as [<-|[<-|[<-|<-]]];tauto.
Qed.
Lemma mstrip x y R : In x R -> memb x (strip y R)=negb (Nat.eqb x y).
Proof.
 intro I. unfold strip. apply boolProp. rewrite memb_true_iff,in_setminus_iff,negb_true_iff,Nat.eqb_neq.
 simpl;intuition congruence.
Qed.
Lemma hit4 R a b c d A : Frame R a b c d ->
 negb (disjointb R A)=(memb a A||memb b A||memb c A||memb d A).
Proof.
 intro H. destruct (frame_facts _ _ _ _ _ H) as (_&_&_&_&_&_&Q).
 apply boolProp. rewrite negb_true_iff,disjointb_false_iff,!orb_true_iff,!memb_true_iff.
 split.
 - intros (z&H1&H2). apply Q in H1. destruct H1 as [<-|[<-|[<-|<-]]];auto.
 - intros [ [[A1|A1]|A1]|A1];[exists a|exists b|exists c|exists d];split;auto;apply Q;auto.
Qed.
Lemma expand R a b c d : Frame R a b c d ->
 forall F,
 length (Meeting R F)=ct F R R+ct F R [a]+ct F R [b]+ct F R [c]+ct F R [d]+
 pair F R a b+pair F R a c+pair F R a d+pair F R b c+pair F R b d+pair F R c d+
 ht F R a+ht F R b+ht F R c+ht F R d /\
 length (starF a F)=ct F R R+ct F R [a]+pair F R a b+pair F R a c+pair F R a d+
 ht F R b+ht F R c+ht F R d.
Proof.
 intro H. destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&P).
 assert (U:In a R) by (apply P;auto). assert (V:In b R) by (apply P;auto).
 assert (W:In c R) by (apply P;auto). assert (X:In d R) by (apply P;auto).
 assert (M:forall x, In x R -> memb x R=true) by (intros;apply memb_true_iff;auto).
 unfold ht,high,pair.
 induction F as [|A F [J K]];[split;reflexivity|].
 assert (S:length (Meeting R (A::F)) = bit (negb (disjointb R A))+length (Meeting R F)).
 { unfold Meeting. simpl. destruct (disjointb R A);reflexivity. }
 assert (T:length (starF a (A::F)) = bit (memb a A)+length (starF a F)).
 { unfold starF. simpl. destruct (memb a A);reflexivity. }
 rewrite S,T,J,K,(hit4 _ _ _ _ _ A H).
 repeat match goal with |- context [length (cell ?f ?r ?t)] => fold (ct f r t) end.
 repeat rewrite cnt_cons.
 rewrite !(face4 _ _ _ _ _ _ A H) by
  (first [apply Subset_refl|unfold strip;intros z I;apply in_setminus_iff in I;tauto|
   intros z I;simpl in I;intuition subst;auto]).
 rewrite !(mstrip _ _ _ U),!(mstrip _ _ _ V),!(mstrip _ _ _ W),!(mstrip _ _ _ X).
 rewrite (M a U),(M b V),(M c W),(M d X).
 assert (D:forall i j L, memb i (j::L) = (Nat.eqb i j || memb i L)).
 { intros i j L. apply boolProp;rewrite memb_true_iff,orb_true_iff,Nat.eqb_eq,memb_true_iff. simpl;intuition congruence. }
 rewrite !D.
 assert (N:forall i,memb i []=false) by (intro;apply memb_false_iff;simpl;auto). rewrite !N.
 repeat match goal with
 | |- context [Nat.eqb ?x ?x] => rewrite (Nat.eqb_refl x)
 | |- context [Nat.eqb ?x ?y] => let E:=fresh in assert (E:Nat.eqb x y=false) by (apply Nat.eqb_neq;congruence);rewrite E;clear E
 end.
 destruct (memb a A),(memb b A),(memb c A),(memb d A);
 cbv [Bool.eqb negb andb orb bit]; split; lia.
Qed.
