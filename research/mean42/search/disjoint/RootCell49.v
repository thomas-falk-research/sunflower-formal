(** Classify the lifts of a trace of size two or three. *)
Require Export RootMap49.
Import ListNotations. Local Open Scope nat_scope.

Definition fits49 F t m P :=
 exists L, In L (bundle49 t m P) /\ forall b,In b L -> present F b.

Lemma join49 F R t A P : In A (cell F R t) -> SetEq (setminus A R) P ->
 SetEq (t++P) A.
Proof.
 intros V E. apply cell_in in V as [I V]. rewrite equiv in V,E.
 apply equiv;intro z;rewrite in_app_iff,<- E,<-V,in_inter_iff,in_setminus_iff.
 destruct (in_dec Nat.eq_dec z R);tauto.
Qed.

Lemma lift49 F R t A P : In A (cell F R t) -> SetEq (setminus A R) P ->
 present F (t++P).
Proof. intros I E. exists A;split;[apply cell_in in I;tauto|eapply join49;eauto]. Qed.

Lemma tail_hit49 F R t A B :
 Regular 4 F -> In R F -> length t=2 -> NoDup t ->
 In A (cell F R t) -> In B (cell F R t) -> A<>B ->
 ~Disjoint (setminus A R) (setminus B R).
Proof.
 intros U I L N J K X D.
 assert (W:forall Y,In Y (cell F R t) -> ~SetEq R Y).
 { intros Y Q E. pose proof (ext_len _ _ _ _ U Q N) as M;rewrite L in M.
   destruct (setminus Y R) as [|x Z] eqn:T;[cbn in M;lia|].
   assert (H:In x (setminus Y R)) by (rewrite T;left;auto).
   apply in_setminus_iff in H as [H O];apply O,E,H. }
 pose proof (W A J) as H;pose proof (W B K) as G.
 apply cell_in in J as [P J];apply cell_in in K as [Q K].
 apply (Link23.three_sunflower _ (proj2 (proj2 U)) R A B t I P Q H G);
   [intro Y;apply X;eapply SetNoDup_setEq_eq;eauto;apply U|exact J|exact K|].
 rewrite equiv in J,K;apply equiv;intro z;specialize (J z);specialize (K z);specialize (D z).
 rewrite !in_inter_iff in *;rewrite !in_setminus_iff in D.
 destruct (in_dec Nat.eq_dec z R);tauto.
Qed.

Lemma tail_pair49 F R t A x : Regular 4 F -> NoDup t -> length t=2 ->
 In A (cell F R t) -> In x (setminus A R) ->
 exists y,In y (setminus A R) /\ x<>y /\ SetEq (setminus A R) [x;y].
Proof.
 intros U N L J I. pose proof (ext_len _ _ _ _ U J N) as M;rewrite L in M.
 assert (D:NoDup (setminus A R)).
 { apply setminus_NoDup. apply cell_in in J. eapply member_size;[exact U|apply J]. }
 destruct (setminus A R) as [|a [|b [|c Z]]];cbn [length] in M;try lia.
 inversion D;subst. destruct I as [<-|[<-|[]]];[exists b|exists a];
 split;[cbn;auto| |cbn;auto|];split;try (cbn in *;intuition congruence);
 apply equiv;intro z;cbn;tauto.
Qed.

Lemma meet49 a b : ~Disjoint a b -> exists x,In x a /\ In x b.
Proof. rewrite <-disjointb_correct,<-disjointb_false_iff;destruct (disjointb a b);congruence. Qed.
Lemma shared49 F R t A B :
 Regular 4 F -> In R F -> length t=2 -> NoDup t ->
 In A (cell F R t) -> In B (cell F R t) -> A<>B ->
 exists x y z, NoDup [x;y;z] /\ (forall i,In i [x;y;z] -> ~In i R) /\
 SetEq (setminus A R) [x;y] /\ SetEq (setminus B R) [x;z].
Proof.
 intros U I L N J K D.
 pose proof (tail_hit49 _ _ _ _ _ U I L N J K D) as H.
 apply meet49 in H.
 destruct H as (x&P&Q).
 destruct (tail_pair49 _ _ _ _ _ U N L J P) as (y&Y&M&E).
 destruct (tail_pair49 _ _ _ _ _ U N L K Q) as (z&Z&W&G).
 assert (V:y<>z).
 { intro V;subst z;apply D.
   apply (@SetNoDup_setEq_eq F A B (proj1 (proj2 U)));
     [apply cell_in in J;tauto|apply cell_in in K;tauto|].
   eapply SetEq_trans;[apply SetEq_sym;exact (join49 _ _ _ _ _ J E)|exact (join49 _ _ _ _ _ K G)]. }
 exists x,y,z. split;[repeat constructor;cbn;intuition congruence|].
 split;[|auto]. intros i [<-|[<-|[<-|[]]]];apply in_setminus_iff in P,Y,Z;tauto.
Qed.

Lemma last49 F R t A B C x y z :
 Regular 4 F -> In R F -> length t=2 -> NoDup t ->
 In A (cell F R t) -> In B (cell F R t) -> In C (cell F R t) ->
 NoDup [A;B;C] -> NoDup [x;y;z] -> SetEq (setminus A R) [x;y] ->
 SetEq (setminus B R) [x;z] -> SetEq (setminus C R) [y;z].
Proof.
 intros U I L N J K V D M E G.
 assert (X: ~In x (setminus C R)).
 { intro X. assert (T:NoDup (x::t)).
   { constructor;auto;intro H. apply in_setminus_iff in X as [_ X];apply X.
     apply cell_in in J as [_ O];apply (proj1 (face_parts _ _ _ O)),H. }
   pose proof (@top_link_degree_at_most_two 4 F (x::t) ltac:(lia) (proj1 U)
    (proj1 (proj2 U)) T ltac:(cbn;lia) (proj2 (proj2 U))) as Bnd.
   assert (R1:forall W,In W (cell F R t) -> In x (setminus W R) ->
     In W (filter (containsb (x::t)) F)).
   { intros W H Z. apply cell_in in H as [H O];apply in_setminus_iff in Z.
     apply filter_In;split;auto. apply containsb_true_iff. intros i [<-|P];[tauto|].
     apply (proj1 (proj2 (face_parts _ _ _ O))),P. }
   assert (R2:incl [A;B;C] (filter (containsb (x::t)) F)).
   { intros W [<-|[<-|[<-|[]]]];apply R1;auto;[apply E|apply G];left;auto. }
   pose proof (NoDup_incl_length D R2);unfold Spread.deg in Bnd;cbn [length] in *;lia. }
 assert (H:forall W w,In W (cell F R t) -> W<>C -> SetEq (setminus W R) [x;w] ->
   In w (setminus C R)).
 { intros W w Q Y Z. pose proof (tail_hit49 _ _ _ _ _ U I L N Q V Y) as hit.
   apply meet49 in hit.
   destruct hit as (p&P&O). apply (proj1 Z) in P. destruct P as [<-|[<-|[]]];tauto. }
 assert (A1:A<>C /\ B<>C) by (inversion D;subst;match goal with
   | T:NoDup [B;C] |- _=>inversion T end;cbn in *;intuition congruence).
 assert (A2:y<>z) by (inversion M;subst;match goal with
   | T:NoDup [y;z] |- _=>inversion T end;cbn in *;intuition congruence).
 apply SetEq_sym,Subset_eq_length_SetEq.
 - repeat constructor;cbn;intuition congruence.
 - intros p [<-|[<-|[]]];[apply (H A)|apply (H B)];tauto.
 - rewrite (ext_len _ _ _ _ U V N),L;cbn;auto.
Qed.

Definition size49 t m := (length (t:list nat)=2 /\ m<=3) \/ (length t=3 /\ m<=1).
Lemma cell_shape49 F R t m : Regular 4 F -> In R F -> SetEq R root4 ->
 NoDup t -> size49 t m -> ct F R t=m ->
 exists P, NoDup P /\ (forall i,In i P -> 4<=i) /\ length P=points_needed49 t m /\ fits49 F t m P.
Proof.
 intros U I E N T <-. unfold ct,size49 in *.
 assert (D:NoDup (cell F R t)) by (apply NoDup_filter,simple,U).
 assert (G:forall x,~In x R -> 4<=x) by (intro x;rewrite (root_mem49 _ _ E);lia).
 destruct (cell F R t) as [|A [|B Z]] eqn:V.
 - exists [];split;[constructor|]. split;[intros i []|]. split;[auto|].
   exists [];split;[left;auto|intros i []].
 - assert (J:In A (cell F R t)) by (rewrite V;left;auto).
   exists (setminus A R). split.
   + apply setminus_NoDup;apply cell_in in J;eapply member_size;[exact U|apply J].
   + split;[intros x X;apply G;apply in_setminus_iff in X;tauto|].
     split;[apply (ext_len _ _ _ _ U J N)|]. exists [t++setminus A R].
     split;[left;auto|]. intros b [<-|[]];eapply lift49;[exact J|apply equiv;tauto].
 - assert (J:In A (cell F R t)) by (rewrite V;left;auto).
   assert (K:In B (cell F R t)) by (rewrite V;right;left;auto).
   assert (AB:A<>B) by (inversion D;subst;cbn in *;intuition congruence).
   cbn [length] in T;assert (L:length t=2) by lia.
   destruct (shared49 _ _ _ _ _ U I L N J K AB) as (x&y&z&M&W&Y&Q).
   exists [x;y;z]. split;[exact M|]. split;[intros i P;apply G,W,P|].
   split;[auto|].
   pose proof (lift49 _ _ _ _ _ J Y) as P. pose proof (lift49 _ _ _ _ _ K Q) as H.
   destruct Z as [|C Z].
   + exists [t++[x;y];t++[x;z]];split;[left;auto|intros b [<-|[<-|[]]];auto].
   + destruct Z as [|v Z];[|cbn [length] in T;lia].
     assert (O:In C (cell F R t)) by (rewrite V;cbn;auto).
     pose proof (last49 _ _ _ _ _ _ _ _ _ U I L N J K O D M Y Q) as B1.
     exists [t++[x;y];t++[x;z];t++[y;z]];split;[left;auto|].
     intros b [<-|[<-|[<-|[]]]];auto;exact (lift49 _ _ _ _ _ O B1).
Qed.
