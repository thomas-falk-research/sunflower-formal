(** Cover a singleton cell by one pair already used twice outside it
    and one triple. The argument is independent of family order. *)
Require Export RootSound49 Transversal23.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma mixed_count46 F R i P Q A D :
 Regular 4 F -> In i R -> NoDup P -> length P=2 -> NoDup Q -> length Q=3 ->
 In A F -> In D F -> A<>D ->
 ~In A (cell F R [i]) -> ~In D (cell F R [i]) ->
 Subset P A -> Subset P D ->
 (forall X, In X (cell F R [i]) -> Subset P X \/ Subset Q X) ->
 s F R i<=6.
Proof.
 intros U I NP LP NQ LQ V W H J K A1 D1 Z.
 set (T:=filter (containsb P) (cell F R [i])).
 assert (Y:NoDup (A::D::T)).
 { constructor;[intros [E|E];[congruence|apply filter_In in E;tauto]|].
   constructor;[intro E;apply filter_In in E;tauto|apply NoDup_filter,NoDup_filter,simple,U]. }
 assert (G:incl (A::D::T) (filter (containsb P) F)).
 { intros X [<-|[<-|E]];apply filter_In.
   - split;auto;apply containsb_true_iff,A1.
   - split;auto;apply containsb_true_iff,D1.
   - apply filter_In in E as (E&L);apply cell_in in E;tauto. }
 assert (B:incl (cell F R [i]) (T++filter (containsb Q) F)).
 { intros X E. apply in_app_iff. destruct (Z X E) as [M|M].
   - left;apply filter_In;split;auto;apply containsb_true_iff,M.
   - right;apply filter_In;split;[apply cell_in in E;tauto|apply containsb_true_iff,M]. }
 pose proof (NoDup_incl_length Y G) as L.
 pose proof (NoDup_incl_length (NoDup_filter _ (simple _ U)) B) as O.
 rewrite app_length in O. cbn [length] in L.
 pose proof (budget23 _ _ U NP ltac:(lia)) as C.
 pose proof (budget23 _ _ U NQ ltac:(lia)) as E.
 unfold rate23 in C,E;rewrite LP in C;rewrite LQ in E.
 rewrite <-single_length by auto. unfold ct,cell,row in *;lia.
Qed.

Definition local_test46 n B i x y z :=
 forallb (fun t=>conflict49 (i::t) B || memb x t || (memb y t && memb z t))
    (subs_le 3 (seq 4 (n-4))).

Lemma local_lift46 F R n B i x y z :
 Regular 4 F -> SetEq R root4 -> based49 F n B -> i<4 ->
 local_test46 n B i x y z=true ->
 forall X,In X (cell F R [i]) -> Subset [i;x] X \/ Subset [i;y;z] X.
Proof.
 intros U E G I V X O. apply cell_in in O as [X1 X2].
 assert (K:forall u,u<4 -> (In u X <-> u=i)).
 { intros u Z. specialize (proj1 (equiv _ _) X2 u) as D;rewrite in_inter_iff, (root_mem49 _ _ E) in D.
   cbn [In] in D;clear - D Z;split;[intro T;destruct (proj1 D (conj Z T));[symmetry;auto|contradiction]|intro T;subst;tauto]. }
 set (t:=filter (fun v=>memb v X) (seq 4 (n-4))).
 assert (J:forall v,In v t <-> 4<=v<n /\ In v X).
 { intro v. unfold t;rewrite filter_In,in_seq,memb_true_iff;clear;intuition lia. }
 assert (D:forall u,u<n -> (In u (i::t)<->In u X)).
 { intros u Z;cbn [In];rewrite J;destruct (lt_dec u 4);[rewrite (K u l)|];intuition lia. }
 assert (N:NoDup (i::t)).
 { constructor;[rewrite J;intros [[]];lia|apply NoDup_filter,seq_NoDup]. }
 assert (Q:Subset (i::t) X).
 { intros u [<-|Z];[apply K;lia|apply J in Z;tauto]. }
 assert (Y1:length t<=3).
 { pose proof (NoDup_incl_length N Q) as H. rewrite (proj1 (member_size _ _ U _ X1)) in H.
   cbn [length] in H;lia. }
 assert (C:conflict49 (i::t) B=false).
 { apply (safe_add49 _ _ _ _ _ U G X1 D).
   intros b Z J1;apply (wide_out49 _ _ i E (proj1 (proj2 (G _ Z)))).
   apply equiv;intro u;rewrite <- (proj1 (equiv _ _) X2),!in_inter_iff,
     (proj1 (equiv _ _) J1);tauto. }
 unfold local_test46 in V;rewrite forallb_forall in V.
 specialize (V t (filter_in_subs_le _ _ _ Y1)).
 rewrite C in V. cbn [orb] in V.
 rewrite orb_true_iff,andb_true_iff,!memb_true_iff in V.
 destruct V as [M|[M L]].
 - left;intros u [<-|[<-|[]]];apply Q;cbn;auto.
 - right;intros u [<-|[<-|[<-|[]]]];apply Q;cbn;auto.
Qed.

Definition saved_pair46 B i x :=
 existsb (fun u=>containsb [i;x] u &&
    existsb (fun v=>containsb [i;x] v && negb (seteqf u v)) B) B.
Definition mixed_test46 n B i x y z :=
 (i<?4)&&(4<=?x)&&(4<=?y)&&(y<?z)&&saved_pair46 B i x&&local_test46 n B i x y z.

Lemma outside_cell46 F R n B i u A :
 SetEq R root4 -> based49 F n B -> In u B -> SetEq u A -> ~In A (cell F R [i]).
Proof.
 intros E G J K H. apply cell_in in H as [_ T].
 apply (wide_out49 R u i E (proj1 (proj2 (G _ J)))).
 apply equiv;intro a;rewrite <- (proj1 (equiv _ _) T),!in_inter_iff,
   (proj1 (equiv _ _) K);tauto.
Qed.

Theorem mixed_sound46 F R n B i x y z :
 Regular 4 F -> SetEq R root4 -> based49 F n B ->
 mixed_test46 n B i x y z=true -> s F R i<=6.
Proof.
 intros U E G T. unfold mixed_test46 in T.
 rewrite !andb_true_iff,!Nat.ltb_lt,!Nat.leb_le in T.
 destruct T as (((((I&X)&Y)&Z)&M)&K).
 unfold saved_pair46 in M. apply existsb_exists in M as (a&J&P).
 apply andb_true_iff in P as [L P];apply existsb_exists in P as (b&H&P).
 apply andb_true_iff in P as [W P];apply negb_true_iff in P.
 apply containsb_true_iff in L,W.
 destruct (G a J) as ((A&A1&A2)&_), (G b H) as ((D&D1&D2)&_).
 refine (mixed_count46 F R i [i;x] [i;y;z] A D U (proj2 (root_mem49 _ _ E) I)
    _ eq_refl _ eq_refl A1 D1 _ (outside_cell46 _ _ _ _ _ _ _ E G J A2)
    (outside_cell46 _ _ _ _ _ _ _ E G H D2) _ _ (local_lift46 _ _ _ _ _ _ _ _ U E G I K)).
 - repeat constructor;cbn;lia.
 - repeat constructor;cbn;lia.
 - intro Eq;subst D. assert (B1:seteqf a b=true).
   { apply seteqf_correct;exact (SetEq_trans A2 (SetEq_sym D2)). }
   congruence.
 - intros t R1;apply A2,L,R1.
 - intros t R1;apply D2,W,R1.
Qed.
