(** Relabel the root or the as yet unseen exterior points of one cell. *)
Require Export RootSound49.
From Sunflower Require Import CensusGen.
Import ListNotations. Local Open Scope nat_scope.

Definition pack49 (L:list nat) x :=
 if in_dec Nat.eq_dec x L then index_of x L else length L+x.
Definition unpack49 (L:list nat) i :=
 if i <? length L then nth i L 0 else i-length L.
Lemma cancel49 L x : unpack49 L (pack49 L x)=x.
Proof.
 unfold pack49,unpack49. destruct (in_dec Nat.eq_dec x L) as [H|H].
 - rewrite (proj2 (Nat.ltb_lt _ _) (index_of_lt _ _ H)). apply nth_index_of,H.
 - destruct (Nat.ltb_spec (length L+x) (length L));lia.
Qed.
Lemma pack_at49 L i : NoDup L -> i<length L -> pack49 L (nth i L 0)=i.
Proof.
 intros N M. unfold pack49;destruct in_dec;[apply index_of_nth;auto|exfalso;apply n,nth_In,M].
Qed.
Lemma pack_fixed49 n T : NoDup (seq 0 n++T) -> forall i,i<n -> pack49 (seq 0 n++T) i=i.
Proof.
 intros N i I. pose proof (pack_at49 _ i N ltac:(rewrite app_length,seq_length;lia)) as H.
 rewrite app_nth1,seq_nth in H by (rewrite ?seq_length;lia). exact H.
Qed.

Section Renaming.
Variables (f g:nat->nat) (G:forall i,g (f i)=i).
Lemma map_regular49 F : Regular 4 F -> Regular 4 (rmapF f F).
Proof.
 intros (U&D&N). destruct (relabel_preserves _ _ G 4 3 F U D N) as (A&B&_&C);repeat split;auto.
Qed.
Lemma map_face49 R T A : face (rmap f R) (rmap f T) (rmap f A)=face R T A.
Proof.
 apply boolProp;rewrite !face_spec, <- (rmap_SetEq_iff _ _ G (inter R A) T).
 pose proof (rmap_inter _ _ G R A) as H. split;intro V;
 eapply SetEq_trans;[apply SetEq_sym,H|exact V|exact H|exact V].
Qed.
Lemma map_ct49 F R T : ct (rmapF f F) (rmap f R) (rmap f T)=ct F R T.
Proof.
 unfold ct,cell,rmapF;induction F as [|A F IH];auto.
 cbn [map filter];rewrite map_face49;destruct (face R T A);cbn [length];lia.
Qed.
Lemma map_single49 F R i : In i R -> s (rmapF f F) (rmap f R) (f i)=s F R i.
Proof.
 intro I. rewrite <-!single_length by (auto;apply in_map;exact I).
 exact (map_ct49 F R [i]).
Qed.
End Renaming.

Lemma map_same49 f L : (forall x,In x L -> f x=x) -> rmap f L=L.
Proof.
 intro H. unfold rmap;rewrite (map_ext_in _ (fun x=>x) _ H);apply map_id.
Qed.
Lemma equal_ct49 F R T T' : SetEq T T' -> ct F R T=ct F R T'.
Proof.
 intro E. unfold ct,cell. f_equal;apply filter_ext;intro X;apply boolProp;rewrite !face_spec.
 split;intro H;eapply SetEq_trans;[exact H|exact E|exact H|apply SetEq_sym,E].
Qed.

Lemma move_root49 F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 exists L Y,marked49 L Y [s F R a;s F R b;s F R c;s F R d] /\
 ps F R a b c d=ps L Y 0 1 2 3 /\ length (Meeting Y L)=length (Meeting R F).
Proof.
 intros U I H. destruct H as [N E].
 set (f:=pack49 [a;b;c;d]). set (g:=unpack49 [a;b;c;d]).
 assert (J:forall i,g (f i)=i) by (apply cancel49).
 assert (A:f a=0) by (apply (pack_at49 _ 0 N);cbn;lia).
 assert (B:f b=1) by (apply (pack_at49 _ 1 N);cbn;lia).
 assert (C:f c=2) by (apply (pack_at49 _ 2 N);cbn;lia).
 assert (D:f d=3) by (apply (pack_at49 _ 3 N);cbn;lia).
 exists (rmapF f F),(rmap f R). split.
 - unfold marked49. split;[apply (map_regular49 _ _ J),U|]. split;[apply in_map,I|]. split.
   + pose proof (SetEq_map f _ _ E) as Z. change (SetEq (rmap f R) [f a;f b;f c;f d]) in Z.
     rewrite A,B,C,D in Z;exact Z.
   + intros [|[|[|[|i]]]] V;try (cbn in V;lia);cbn [nth];
       [rewrite <-A|rewrite <-B|rewrite <-C|rewrite <-D];symmetry;apply (map_single49 _ _ J);
       apply E;cbn [In];auto.
 - split.
   + unfold ps,pair;rewrite <-D,<-C,<-B,<-A. f_equal; symmetry;
       [exact (map_ct49 _ _ J F R [a;b])|exact (map_ct49 _ _ J F R [a;c])|
        exact (map_ct49 _ _ J F R [a;d])|exact (map_ct49 _ _ J F R [b;c])|
        exact (map_ct49 _ _ J F R [b;d])|exact (map_ct49 _ _ J F R [c;d])].
   + unfold Meeting,rmapF. clear U I;induction F as [|x F IH];[reflexivity|].
     unfold rmap in *;cbn [map filter].
     assert (V:disjointb (map f R) (map f x)=disjointb R x).
     { apply boolProp;rewrite !disjointb_correct;apply (rel_dis _ _ J). }
     rewrite V;destruct (negb (disjointb R x));cbn [length];lia.
Qed.

Lemma pack_suffix49 n T : NoDup (seq 0 n++T) ->
 map (pack49 (seq 0 n++T)) T=seq n (length T).
Proof.
 intro D. apply (nth_ext _ _ (pack49 (seq 0 n++T) 0) 0).
 - rewrite map_length,seq_length;auto.
 - intros i H;rewrite map_length in H. rewrite map_nth,seq_nth by lia.
   pose proof (pack_at49 _ (n+i) D ltac:(rewrite app_length,seq_length;lia)) as V.
   rewrite app_nth2,seq_length,Nat.add_sub_swap in V by (rewrite ?seq_length;lia).
   replace (n-n+i) with i in V by lia;exact V.
Qed.
Lemma compress49 n P k :
 4<=n -> NoDup P -> (forall x,In x P -> 4<=x) -> length P=k ->
 exists f g u, (forall i,g (f i)=i) /\ (forall i,i<n -> f i=i) /\
 In u (subs_le k (seq 4 (n-4))) /\
 Permutation (map f P) (u++seq n (k-length u)).
Proof.
 intros N D H <-. set (A:=filter (fun x=>x<?n) P).
 set (T:=filter (fun x=>negb (x<?n)) P).
 set (u:=filter (fun x=>memb x P) (seq 4 (n-4))).
 assert (Q:NoDup (seq 0 n++T)).
 { apply nodup_app;[apply seq_NoDup|apply NoDup_filter,D|].
   intros x I J;apply in_seq in I;apply filter_In in J as [_ J].
   rewrite Bool.negb_true_iff,Nat.ltb_ge in J;lia. }
 set (f:=pack49 (seq 0 n++T)). pose proof (pack_fixed49 _ _ Q) as K.
 assert (E:Permutation A u).
 { apply NoDup_Permutation;[apply NoDup_filter,D|apply NoDup_filter,seq_NoDup|].
   intro x. unfold A,u. rewrite !filter_In,memb_true_iff,in_seq,Nat.ltb_lt.
   specialize (H x);intuition lia. }
 assert (B:Permutation P (A++T)) by apply part_perm.
 pose proof (Permutation_length B) as L;rewrite app_length,(Permutation_length E) in L.
 exists f,(unpack49 (seq 0 n++T)),u;split;[apply cancel49|].
 split;[exact K|]. split;[assert (Z:length u<=length P) by lia;apply filter_in_subs_le;exact Z|].
 eapply Permutation_trans;[apply Permutation_map,B|]. rewrite map_app.
 assert (G:map f A=A) by (apply map_same49;intros x X;apply filter_In in X;apply K,Nat.ltb_lt,X).
 rewrite G;unfold f;rewrite (pack_suffix49 _ _ Q),L,Nat.add_sub_swap by lia.
 replace (length u-length u+length T) with (length T) by lia. apply Permutation_app_tail,E.
Qed.
