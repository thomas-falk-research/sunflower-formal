(** Marked links may satisfy the intersection property even when their
    singleton count at the chosen root is small. Keep this flag across
    all changes of labels, separately from the four actual counts. *)
Require Export Meeting49.
Import ListNotations. Local Open Scope nat_scope.

Definition flags47 F R S := forall i,i<4 -> 8<=nth i S 0 -> marked F R i=true.
Lemma map_mark47 f g F R i : (forall x,g (f x)=x) -> In R F -> In i R ->
 marked F R i=true -> marked (rmapF f F) (rmap f R) (f i)=true.
Proof.
 intros G I J. unfold marked. rewrite (map_single49 _ _ G F R i J),!orb_true_iff.
 intros [H|H];[left|auto]. apply Nat.leb_le in H;apply Nat.leb_le.
 assert (K:In (strip i R) (Lx i F)) by (apply link_in;auto).
 destruct (choose_win _ ltac:(intro E;rewrite E in K;contradiction)) as (Y&W).
 unfold mx in *;rewrite (peak_eq _ _ W) in H. destruct W as [W _].
 rewrite Lx_eq in W. apply in_map_iff in W as (B&<-&W).
 apply filter_In in W as [V T];apply memb_true_iff in T.
 assert (A:In (strip (f i) (rmap f B)) (Lx (f i) (rmapF f F))) by (apply link_in;apply in_map;auto).
 destruct (choose_win _ ltac:(intro E;rewrite E in A;contradiction)) as (Z&P).
 rewrite (peak_eq _ _ P). eapply Nat.le_trans;[|exact (proj2 P _ A)].
 change (9<=s (rmapF f F) (rmap f B) (f i)). rewrite (map_single49 _ _ G F B i T);exact H.
Qed.
Lemma carry47 F R S n f g : In R F -> SetEq R root4 -> flags47 F R S ->
 4<=n -> (forall i,g (f i)=i) -> (forall i,i<n -> f i=i) ->
 flags47 (rmapF f F) (rmap f R) S.
Proof.
 intros I E V N G H i T L.
 pose proof (map_mark47 _ _ _ _ i G I (proj2 (root_mem49 _ _ E) T) (V _ T L)) as K.
 rewrite H in K by lia;exact K.
Qed.

Lemma align47 F R a b c d S : Regular 4 F -> In R F -> Frame R a b c d ->
 (8<=nth 0 S 0 -> marked F R a=true) -> (8<=nth 1 S 0 -> marked F R b=true) ->
 (8<=nth 2 S 0 -> marked F R c=true) -> (8<=nth 3 S 0 -> marked F R d=true) ->
 exists L Y,marked49 L Y [s F R a;s F R b;s F R c;s F R d] /\ flags47 L Y S /\
 ps F R a b c d=ps L Y 0 1 2 3 /\ length (Meeting Y L)=length (Meeting R F).
Proof.
 intros U I H P0 P1 P2 P3. destruct H as [N E].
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
   + intros [|[|[|[|i]]]] T W;try (cbn in T;lia);
       [rewrite <-A;apply (map_mark47 _ _ _ _ _ J I);[|apply P0,W]|
        rewrite <-B;apply (map_mark47 _ _ _ _ _ J I);[|apply P1,W]|
        rewrite <-C;apply (map_mark47 _ _ _ _ _ J I);[|apply P2,W]|
        rewrite <-D;apply (map_mark47 _ _ _ _ _ J I);[|apply P3,W]];apply E;cbn [In];auto.
   + split.
     * unfold ps,pair;rewrite <-D,<-C,<-B,<-A. f_equal; symmetry;
       [exact (map_ct49 _ _ J F R [a;b])|exact (map_ct49 _ _ J F R [a;c])|
        exact (map_ct49 _ _ J F R [a;d])|exact (map_ct49 _ _ J F R [b;c])|
        exact (map_ct49 _ _ J F R [b;d])|exact (map_ct49 _ _ J F R [c;d])].
     * unfold Meeting,rmapF. clear U I P0 P1 P2 P3;induction F as [|x F IH];[reflexivity|].
     unfold rmap in *;cbn [map filter].
     assert (V:disjointb (map f R) (map f x)=disjointb R x).
     { apply boolProp;rewrite !disjointb_correct;apply (rel_dis _ _ J). }
     rewrite V;destruct (negb (disjointb R x));cbn [length];lia.
Qed.

Lemma no_block47 F R S A0 x y : marked49 F R A0 -> flags47 F R S -> length S=4 ->
 present F x -> wide_row49 x -> present F y -> wide_row49 y ->
 blocked49 S x y=false.
Proof.
 intros (U&I&E&K) Flag L (X&J&M) A (Y&Q&N) B.
 unfold blocked49. destruct (inter x y) as [|i [|j Z]] eqn:W;auto.
 apply Bool.not_true_iff_false;rewrite Nat.leb_le;intro H.
 assert (T:i<4) by (destruct (lt_dec i 4);auto;rewrite nth_overflow in H by lia;lia).
 pose proof (proj2 (proj2 (local_link _ _ _ U I (proj2 (root_mem49 _ _ E) T))) (Flag _ T H)) as P0.
 destruct P0 as (_&_&Cross&_).
 assert (P:In i (inter x y)) by (rewrite W;left;auto).
 apply in_inter_iff in P as [P O].
 apply (Cross
  _ _ (through49 _ _ _ _ _ E A M J P) (through49 _ _ _ _ _ E B N Q O)).
 intros t V Z. apply in_strip in V as [V C];apply in_strip in Z as [Z _].
 assert (G:In t (inter x y)) by (apply in_inter_iff;split;[apply M,V|apply N,Z]).
 rewrite W in G;destruct G as [<-|[]];auto.
Qed.

Lemma add_ok47 F R S A0 n L B : marked49 F R A0 -> flags47 F R S -> length S=4 -> based49 F n B ->
 SetNoDup L -> (forall b,In b L -> present F b /\ wide_row49 b /\ inside49 n b) ->
 (forall x y,In x L -> In y B -> ~SetEq x y) ->
 exists G,add49 S L B=Some G /\ based49 F n G /\ incl G (L++B).
Proof.
 intros U Flag V J D. revert B J. induction D as [|x L M D IH];intros B J P Z.
 - exists B;split;[auto|split;[auto|apply incl_refl]].
 - destruct (P x (in_eq _ _)) as (W&A&K). destruct W as (X&I&E).
   assert (Y:existsb (blocked49 S x) B=false).
   { apply Bool.not_true_iff_false;rewrite existsb_exists;intros (y&Q&H).
     destruct (J y Q) as (Q1&Q2&_).
     rewrite (no_block47 _ _ _ _ _ _ U Flag V (proj1 (P x (in_eq _ _))) A Q1 Q2) in H;discriminate. }
   assert (C:conflict49 x B=false).
   { apply (safe_add49 _ _ _ _ _ (proj1 U) J I).
     - intros t _;apply equiv,E.
     - intros b O H;apply (Z x b (in_eq _ _) O);eapply SetEq_trans;eauto. }
   assert (J1:based49 F n (x::B)) by (intros b [<-|Q];[apply P;left;auto|apply J,Q]).
   destruct (IH _ J1) as (G&T&R1&R2).
   + intros b Q;apply P;right;auto.
   + intros b y Q [<-|H];[intro O;apply (M b Q),SetEq_sym,O|apply Z;auto;right;auto].
   + exists G. cbn [add49];rewrite Y,C,T;split;[auto|]. split;auto.
     intros b Q;apply R2 in Q;rewrite in_app_iff in *;cbn in *;tauto.
Qed.
