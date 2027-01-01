(** Transport a whole trace cell, allowing an arbitrary order of
    the new names, including all three possible centres for a fork. *)
Require Export RootCell49.
Import ListNotations. Local Open Scope nat_scope.

Lemma fit_two49 F t a b c : fits49 F t 2 [a;b;c] <->
 (present F (t++[a;b]) /\ present F (t++[a;c])) \/
 (present F (t++[b;a]) /\ present F (t++[b;c])) \/
 (present F (t++[c;a]) /\ present F (t++[c;b])).
Proof.
 split.
 - intros (L&[<-|[<-|[<-|[]]]]&H);[left|right;left|right;right];split;apply H;cbn;auto.
 - intros [[H J]|[[H J]|[H J]]];
   [exists [t++[a;b];t++[a;c]]|exists [t++[b;a];t++[b;c]]|exists [t++[c;a];t++[c;b]]];
   split;[cbn;auto|intros v [<-|[<-|[]]];auto|cbn;auto|intros v [<-|[<-|[]]];auto|
          cbn;auto|intros v [<-|[<-|[]]];auto].
Qed.
Lemma fit_three49 F t a b c : fits49 F t 3 [a;b;c] <->
 present F (t++[a;b]) /\ present F (t++[a;c]) /\ present F (t++[b;c]).
Proof.
 split.
 - intros (L&[<-|[]]&H);repeat split;apply H;cbn;auto.
 - intros (H&J&K);exists [t++[a;b];t++[a;c];t++[b;c]];split;[left;auto|].
   intros v [<-|[<-|[<-|[]]]];auto.
Qed.
Lemma present_rev49 F t a b : present F (t++[a;b]) <-> present F (t++[b;a]).
Proof.
 split;intros (A&I&E);exists A;split;auto;eapply SetEq_trans;[|exact E| |exact E];
   apply equiv;intro z;rewrite !in_app_iff;cbn;tauto.
Qed.

Lemma swap_bundle49 F t m W P a b :
 fits49 F t m (W++b::a::P) -> fits49 F t m (W++a::b::P).
Proof.
 destruct m as [|[|[|[|m]]]].
 - destruct W as [|x W];intros (L&[]&_).
 - intros (L&[<-|[]]&H);exists [t++(W++a::b::P)];split;[left;auto|].
   intros v [<-|[]]. destruct (H _ (in_eq _ _)) as (X&I&E).
   exists X;split;auto;eapply SetEq_trans;[|exact E].
   apply equiv;intro z;rewrite !in_app_iff;cbn;tauto.
 - destruct W as [|x [|y [|z [|w W]]]];destruct P as [|p [|q P]];cbn [app];
     try solve [intros (L&[]&_)];rewrite !fit_two49;tauto.
 - destruct W as [|x [|y [|z [|w W]]]];destruct P as [|p [|q P]];cbn [app];
     try solve [intros (L&[]&_)];rewrite !fit_three49,(present_rev49 _ _ b a);tauto.
 - intros (L&[]&_).
Qed.
Lemma perm_bundle49 F t m P Q :
 Permutation P Q -> fits49 F t m P -> fits49 F t m Q.
Proof.
 intro H;enough (forall W,fits49 F t m (W++P) -> fits49 F t m (W++Q)) as G by apply (G []).
 induction H;intros W Z;auto.
 - specialize (IHPermutation (W++[x]));rewrite <- !app_assoc in IHPermutation;apply IHPermutation,Z.
 - apply swap_bundle49,Z.
Qed.

Lemma map_present49 f F b : present F b -> present (rmapF f F) (map f b).
Proof.
 intros (X&I&E);exists (map f X);split;[apply in_map,I|apply SetEq_map,E].
Qed.
Lemma map_bundle49 f F t m P :
 fits49 F t m P -> fits49 (rmapF f F) (map f t) m (map f P).
Proof.
 intros (L&I&H);exists (map (map f) L). split.
 - destruct m as [|[|[|[|m]]]].
   + destruct P;[destruct I as [<-|[]];left;auto|contradiction].
   + destruct I as [<-|[]];cbn [map];rewrite map_app;left;auto.
   + destruct P as [|a [|b [|c [|d P]]]];try contradiction.
     destruct I as [<-|[<-|[<-|[]]]];cbn [map];rewrite !map_app;cbn [map bundle49 In];auto.
   + destruct P as [|a [|b [|c [|d P]]]];try contradiction.
     destruct I as [<-|[]];cbn [map];rewrite !map_app;left;auto.
   + contradiction.
 - intros b J;apply in_map_iff in J as (x&<-&J);apply map_present49,H,J.
Qed.

Lemma extend49 F R S n B f g :
 marked49 F R S -> based49 F n B -> 4<=n ->
 (forall i,g (f i)=i) -> (forall i,i<n -> f i=i) ->
 marked49 (rmapF f F) (rmap f R) S /\ based49 (rmapF f F) n B /\
 (forall t,incl t root4 -> ct (rmapF f F) (rmap f R) t=ct F R t).
Proof.
 intros (U&I&E&K) J W G H.
 assert (V:forall t,incl t root4 -> map f t=t).
 { intros t D;apply map_same49;intros x X;apply H.
   assert (x<4) by (apply (root_mem49 _ _ E),E,D,X). lia. }
 split.
 - split;[apply (map_regular49 _ _ G),U|]. split;[apply in_map,I|]. split.
   + pose proof (SetEq_map f _ _ E) as M;rewrite (V root4 (incl_refl _)) in M;exact M.
   + intros i T;rewrite K by auto.
     pose proof (map_single49 _ _ G F R i (proj2 (root_mem49 _ _ E) T)) as A.
     rewrite H in A by lia;auto.
 - split.
   + intros b Y;destruct (J b Y) as (P&Q&O);split;[|auto].
     pose proof (map_present49 f F b P) as Z.
     assert (M:map f b=b) by (apply map_same49;intros x X;apply H,O,X).
     rewrite M in Z;exact Z.
   + intros t A;pose proof (map_ct49 _ _ G F R t) as Z.
     unfold rmap in Z;rewrite (V t A) in Z;exact Z.
Qed.

Lemma separate49 t a b c : ~In a t -> a<>b -> a<>c ->
 ~SetEq (t++[b;a]) (t++[b;c]).
Proof.
 intros A H K E. pose proof (proj1 E a) as V.
 rewrite !in_app_iff in V;cbn in V;intuition congruence.
Qed.
Lemma triple_dist49 t a b c : ~In a t -> ~In b t -> NoDup [a;b;c] ->
 SetNoDup [t++[a;b];t++[a;c];t++[b;c]].
Proof.
 intros A B D. inversion D as [|? ? X N];subst;inversion N;subst.
 constructor.
 - intros x [<-|[<-|[]]] E.
   + apply (separate49 t b a c B);cbn in *;intuition congruence.
   + pose proof (proj1 E a) as V;rewrite !in_app_iff in V;cbn in *;intuition congruence.
 - constructor.
   + intros x [<-|[]] E.
     pose proof (proj1 E a) as V;rewrite !in_app_iff in V;cbn in *;intuition congruence.
   + constructor;[intros x []|constructor].
Qed.
Lemma bundle_rows49 t m P L : NoDup P -> (forall x,In x P -> ~In x t) ->
 In L (bundle49 t m P) ->
 SetNoDup L /\ forall b,In b L -> exists q,b=t++q /\ incl q P.
Proof.
 intros D H I;destruct m as [|[|[|[|m]]]];try contradiction.
 - destruct P;try contradiction. destruct I as [<-|[]];split;[constructor|intros b []].
 - destruct I as [<-|[]];split;[constructor;[intros b []|constructor]|].
   intros b [<-|[]];exists P;split;[auto|apply incl_refl].
 - destruct P as [|a [|b [|c [|d P]]]];try contradiction.
   inversion D as [|? ? X N];subst;inversion N;subst.
   destruct I as [<-|[<-|[<-|[]]]];split;
     try (intros w [<-|[<-|[]]];eexists;split;[reflexivity|unfold incl;cbn;intuition congruence|
       reflexivity|unfold incl;cbn;intuition congruence]).
   all:constructor;[intros w [<-|[]];apply separate49;[apply H;cbn;auto|cbn in *;intuition congruence|
       cbn in *;intuition congruence]|constructor;[intros w []|constructor]].
 - destruct P as [|a [|b [|c [|d P]]]];try contradiction.
   destruct I as [<-|[]];split.
   + apply triple_dist49;auto;apply H;cbn;auto.
   + intros w [<-|[<-|[<-|[]]]];eexists;split;try reflexivity;unfold incl;cbn;tauto.
Qed.
