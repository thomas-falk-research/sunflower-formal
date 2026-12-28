(** Each pruning step is a statement about actual members of L. *)
Require Export Packing.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
Lemma code_bit D A x : incl A D ->
 N.testbit (code D A) (N.of_nat (index_of x D)) = true <-> In x A.
Proof.
 intro I. unfold code,indices. rewrite rowmask_bit,Nat2N.id,inb_iff,in_map_iff.
 split;[|intro X;exists x;auto].
 intros (y&E&Y). pose proof (index_of_lt _ _ (I y Y)).
 assert (Z:In x D).
 { destruct (in_dec Nat.eq_dec x D) as [J|J];auto.
   assert (K:index_of x D=length D).
   { clear -J. induction D;auto. cbn in J |- *. destruct (Nat.eqb_spec a x);intuition. }
   lia. }
 rewrite <- (nth_index_of x D Z),<-E,nth_index_of;auto.
Qed.
Lemma code_same D A B : SetEq A B -> code D A=code D B.
Proof.
 intros [I J]. apply mask_ext;intro i. unfold indices. rewrite !in_map_iff.
 split;intros (x&E&X);exists x;auto.
Qed.
Lemma code_inj L D A B : Regular 3 L -> In A L -> In B L -> incl A D -> incl B D ->
 code D A=code D B -> A=B.
Proof.
 intros U I J X Y E. apply (@SetNoDup_setEq_eq L A B (proj1 (proj2 U)) I J).
 split;intro t;rewrite <- (code_bit _ _ t X),<- (code_bit _ _ t Y),E;auto.
Qed.
Lemma genuine L D A B Y : Regular 3 L ->
 In A L -> In B L -> In Y L -> incl A D -> incl B D -> incl Y D ->
 conflict (code D Y) (code D A) (code D B)=false.
Proof.
 intros U I J K X W V. unfold conflict.
 destruct (N.eqb (N.land (code D Y) (N.lor (code D A) (code D B))) (N.land (code D A) (code D B))) eqn:H;[|reflexivity].
 apply N.eqb_eq in H. rewrite negb_false_iff. destruct (N.eqb_spec (code D A) (code D B));[reflexivity|].
 destruct (N.eqb_spec (code D Y) (code D A));[reflexivity|].
 destruct (N.eqb_spec (code D Y) (code D B));[reflexivity|]. exfalso.
 assert (P:forall x, In x Y /\ (In x A \/ In x B) <-> In x A /\ In x B).
 { intro x. rewrite <- (code_bit _ _ x V),<- (code_bit _ _ x X),<- (code_bit _ _ x W).
   rewrite <- orb_true_iff,<- !andb_true_iff,<- N.lor_spec,<- !N.land_spec,H;tauto. }
 apply (proj2 (proj2 U)). apply (@ContainsKSunflower_of_incl 3 [Y;A;B] L (inter A B)).
 - intros Z [<-|[<-|[<-|[]]]];assumption.
 - reflexivity.
 - split.
   + constructor;[intros Z [<-|[<-|[]]] Q;apply code_same with (D:=D) in Q;congruence|].
     constructor;[intros Z [<-|[]] Q;apply code_same with (D:=D) in Q;congruence|].
     constructor;[intros Z []|constructor].
   + intros S T [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]] F;try contradiction;
       split;intro x;rewrite !in_inter_iff;specialize (P x);tauto.
Qed.

Definition stored L D (K:list N) :=
 forall x, In x K -> exists A, In A L /\ incl A D /\ x=code D A.
Lemma stored_more L D K E : stored L D K -> longer D E -> NoDup E -> stored L E K.
Proof.
 intros H J N x X. destruct (H x X) as (A&I&S&->).
 exists A;split;auto;split;[eapply incl_tran;[exact S|apply longer_in,J]|].
 rewrite (oldcode _ _ _ J N S);auto.
Qed.
Lemma unblocked L D K Y : Regular 3 L -> stored L D K -> In Y L -> incl Y D ->
 blocked (code D Y) K=false.
Proof.
 intros U G I V. induction K as [|a K IH];auto. cbn [blocked].
 rewrite IH by (intros x J;apply G;right;auto). rewrite orb_false_r.
 destruct (G a (in_eq _ _)) as (A&J&X&E). apply Bool.not_true_iff_false.
 rewrite existsb_exists. intros (b&B&C). destruct (G b (or_intror B)) as (T&O&W&Z).
 rewrite E,Z,(genuine L _ _ _ _ U J O I X W V) in C;discriminate.
Qed.

Definition ready L D P S := NoDup S /\ incl S L /\ forall A, In A S -> matches D P A.
Definition continues L D (f:finish) :=
 forall E K, longer D E -> NoDup E -> stored L E K -> f K (length E)=false.

Lemma choose_min D S : S<>[] -> exists A, In A S /\ forall B, In B S -> (pack D A<=pack D B)%N.
Proof.
 destruct S as [|a S];[contradiction|]. intro _H.
 destruct (minN_spec (map (pack D) S) (pack D a)) as [I J].
 change (In (minN (pack D a) (map (pack D) S)) (map (pack D) (a::S))) in I.
 apply in_map_iff in I as (A&E&I). exists A;split;auto. intros B G.
 rewrite E;apply J. exact (in_map (pack D) _ _ G).
Qed.

Lemma expand_complete L P S D lo K next : Regular 3 L -> NoDup D -> stored L D K ->
 ready L D P S -> (forall A,In A S -> (lo<pack D A)%N) ->
 continues L D next -> expand_slot P (length S) next lo K (length D)=false.
Proof.
 remember (length S) as r. revert S D lo K Heqr.
 induction r as [|r IH];intros S D lo K Z U N G (NS&I&T) Low C.
 - apply C;auto using more.
 - destruct (choose_min D S ltac:(intro H;subst S;discriminate)) as (A&J&Min).
   pose proof (I _ J) as M. destruct (member_size _ _ U _ M) as [L3 NA].
   set (E:=grow D A).
   pose proof (grow_nd D A N NA) as ND. pose proof (longer_grow D A) as H.
   pose proof (stored_more _ _ _ _ G H ND) as GE.
   cbn [expand_slot]. apply Bool.not_true_iff_false. rewrite forallb_forall;intro X.
   specialize (X _ (pack_offered D P A N NA L3 (T _ J))). cbv beta iota zeta in X.
   rewrite (proj2 (N.ltb_lt _ _) (Low A J)) in X.
   unfold pack in X. fold E in X.
   rewrite (unblocked L E K A U GE M (grow_in D A)) in X.
   apply in_split in J as (Y&W&Eq). subst S. set (V:=Y++W).
   assert (IV:forall B,In B V -> In B (Y++A::W)).
   { intros B BG;apply in_app_iff in BG;apply in_app_iff;cbn;tauto. }
   assert (P1:stored L E (code E A::K)).
   { intros t [<-|BG];[exists A;split;[exact M|split;[apply grow_in|reflexivity]]|apply GE;auto]. }
   assert (P2:ready L E P V).
   { split;[exact (proj1 (NoDup_remove _ _ _ NS))|]. split.
     - intros B BG;apply I,IV,BG.
     - intros B BG;eapply matches_more;[exact H|apply T,IV,BG]. }
   assert (P3:forall B,In B V -> (code E A < pack E B)%N).
   { intros B BG. specialize (Min B (IV _ BG)).
     assert (BB:In B L) by (apply I,IV,BG).
     pose proof (pack_mono D E B H N ND (proj2 (member_size _ _ U _ BB))).
     change (code E A<=pack D B)%N in Min.
     assert (code E A<>pack E B).
     { intro Q. apply (proj2 (NoDup_remove _ _ _ NS)).
       assert (AB:A=B).
       { apply (code_inj L (grow E B) A B U M BB).
         - eapply incl_tran;[exact (grow_in D A)|exact (longer_in _ _ (longer_grow E B))].
         - apply grow_in.
         - rewrite (oldcode _ _ _ (longer_grow E B)
            (grow_nd E B ND (proj2 (member_size _ _ U _ BB))) (grow_in D A)). exact Q. }
       rewrite AB;exact BG. }
     lia. }
   assert (P4:continues L E next).
   { intros E' K' F;apply C;eapply further;eauto. }
   assert (R:r=length V) by (unfold V;rewrite app_length in *;cbn in Z;lia).
   rewrite (IH V E (code E A) _ R U ND P1 P2 P3 P4) in X;discriminate.
Qed.

Lemma run_complete L P S D r next : Regular 3 L -> ready L D P S -> length S=r ->
 continues L D next -> continues L D (run_slot P r next).
Proof.
 intros U (N&I&T) <- C E K H NE G. apply (expand_complete L);auto.
 - split;auto. split;auto. intros A J;eapply matches_more;eauto.
 - intros A J. assert (Q:pack E A<>0%N).
   { unfold pack,code. change (rowmask (indices (grow E A) A)<>rowmask []).
     rewrite <- SetEq_mask. intro B. destruct (positive_row _ _ _ U (I A J)) as [x X].
     exact (proj1 B (index_of x (grow E A)) (in_map (fun z=>index_of z (grow E A)) _ _ X)). }
   lia.
 - intros V M W;apply C;eapply further;eauto.
Qed.
