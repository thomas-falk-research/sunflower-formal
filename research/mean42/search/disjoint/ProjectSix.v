Require Export SeventhChoice.
Import ListNotations. Local Open Scope nat_scope.

Definition sixrep := [ [1;2;1;2;2]; [1;1;1;1;3]; [1;1;1;2;2];
 [1;1;2;1;2]; [1;1;1;1;2]; [1;1;1;1;1] ].
Definition cycle_in shapes F := exists a b c d e,circuit F a b c d e /\
 exists r,In r shapes /\ In (sides a b c d e) (orbit r).
Definition six_choice := cycle_in sixrep.
Definition numbered_for shapes F g W L :=
 Regular 4 F /\ ~cycle_in shapes F /\ NoDup W /\
 (exists h,forall i,h (g i)=i) /\
 (forall p, In p L -> NoDup p /\ incl p W /\ present F (rmap g p)).
Definition numbered := numbered_for sixrep.
Lemma vis_width g h W p r u :
 (forall i,h (g i)=i) -> NoDup p -> incl p W -> NoDup u -> SetEq (rmap g p) u ->
 width p (pull g r W)=width u r.
Proof.
 intros J N I M H. unfold width. rewrite <- (map_length g).
 apply same_len;[apply (rmap_NoDup _ _ J);nd|nd|].
 intro z;change (In z (rmap g (inter p (pull g r W))) <-> In z (inter u r)).
 rewrite in_rmap_iff,in_inter_iff,<- (proj1 (equiv _ _) H),in_rmap_iff.
 split.
 - intros (i&A&->);rewrite in_inter_iff,ipull in A;split;[exists i;tauto|tauto].
 - intros [(i&A&->) B];exists i;rewrite in_inter_iff,ipull;auto.
Qed.
Lemma vis_pair g h p q u v : (forall i,h (g i)=i) ->
 NoDup p -> NoDup u -> SetEq (rmap g p) u -> SetEq (rmap g q) v ->
 width p q=width u v.
Proof.
 intros J N M K E. unfold width;rewrite <-(map_length g);apply same_len;
 [apply (rmap_NoDup _ _ J);nd|nd|].
 intro z;change (In z (rmap g (inter p q)) <-> In z (inter u v)).
 rewrite in_rmap_iff,in_inter_iff,<- (proj1 (equiv _ _) K),<- (proj1 (equiv _ _) E).
 split.
 - intros (i&A&->);rewrite in_inter_iff in A;split;apply in_map;tauto.
 - intros [A B];apply in_rmap_iff in A as (i&A&->);rewrite (image g h _ _ J) in B.
   exists i;rewrite in_inter_iff;auto.
Qed.
Lemma vis_pull g h W p u : (forall i,h (g i)=i) -> incl p W -> SetEq (rmap g p) u ->
 SetEq (pull g u W) p.
Proof.
 intros J I E;apply equiv;intro x;rewrite ipull,<- (proj1 (equiv _ _) E),(image g h _ _ J).
 split;[tauto|auto].
Qed.
Lemma width_zero p q : width p q=0 <-> Disjoint p q.
Proof.
 unfold width;rewrite length_zero_iff_nil. split.
 - intros E x X Y. assert (I:In x (inter p q)) by (apply in_inter_iff;auto).
   rewrite E in I;contradiction.
 - intro D. destruct (inter p q) as [|x t] eqn:J;auto;exfalso.
   assert (I:In x (inter p q)) by (rewrite J;left;auto).
   apply in_inter_iff in I;apply (D x);tauto.
Qed.
Definition avoids_table shapes x y z u v :=
 negb (existsb (fun l=>seedb (orbit l) [x;y;z;u;v]) shapes).
Definition avoid_six := avoids_table sixrep.
Lemma avoid_six_ok {shapes} F a b c d e : circuit F a b c d e -> ~cycle_in shapes F ->
 avoids_table shapes (width a b) (width b c) (width c d) (width d e) (width e a)=true.
Proof.
 intros P N. unfold avoids_table;apply negb_true_iff,Bool.not_true_iff_false.
 rewrite existsb_exists. intros (r&J&K). apply N;exists a,b,c,d,e;split;auto.
 exists r;split;auto;apply seedb_spec,K.
Qed.
