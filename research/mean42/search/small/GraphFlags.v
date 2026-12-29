(** Read the two extra degrees on the original named completion graph.
    The resulting data determine the full anchored graph up to renaming. *)
Require Export RootPairs.
Import ListNotations. Local Open Scope nat_scope.

Definition canonical_row f R := bits (rowmask (rmap f R)).
Definition image f G := fam (key (rmapF f G)).
Definition common G a b := existsb (fun z=>memb z (others G b a)) (others G a b).
Definition report G a b :=
 (length G,extra_degree G a b,extra_degree G b a,common G a b).

Lemma graph_image f g G : (forall x:nat,g (f x)=x) -> Distinct G ->
 Permutation (map (canonical_row f) G) (image f G).
Proof.
 intros L D.
 assert (U:NoDup (map rowmask (rmapF f G))) by
   (apply NoDup_mask_of_Distinct,(rmapF_Distinct f g L),D).
 assert (P:Permutation (map rowmask (rmapF f G)) (key (rmapF f G))).
 { unfold key. apply NoDup_Permutation;auto.
   - eapply NoDup_incl_NoDup;[exact U|rewrite length_sortN;lia|].
     intros z J. apply in_sortN,J.
   - intro z. symmetry. apply in_sortN. }
 pose proof (Permutation_map bits P) as Q.
 unfold rmapF at 1 in Q. rewrite !map_map in Q. exact Q.
Qed.
Lemma named_row f g R v : (forall x:nat,g (f x)=x) ->
 (In (f v) (canonical_row f R) <-> In v R).
Proof.
 intro L. unfold canonical_row,rmap. rewrite bits_mask_seteq. split.
 - intro I. apply in_map_iff in I as (t&E&J). assert (t=v) by congruence;congruence.
 - apply in_map.
Qed.
Lemma filter_length {A} (p:A->bool) X Y : Permutation X Y ->
 length (filter p X)=length (filter p Y).
Proof.
 intro P. induction P;auto.
 - cbn [filter]. destruct (p x);cbn [length];congruence.
 - cbn [filter]. destruct (p x),(p y);reflexivity.
 - congruence.
Qed.

Section Labels.
Variables (f g:nat->nat) (G:Family).
Hypotheses (L:forall x,g (f x)=x) (M:forall x,f (g x)=x) (D:Distinct G).
Let P:=graph_image _ _ _ L D.
Lemma degree_image z : length (starF (f z) (image f G))=length (starF z G).
Proof.
 unfold starF. rewrite <-(filter_length (memb (f z)) _ _ P).
 clear P D. induction G as [|R tail IH];auto. cbn [map filter].
 assert (E:memb (f z) (canonical_row f R)=memb z R).
 { apply boolProp. rewrite !memb_true_iff. apply (named_row _ _ _ _ L). }
 rewrite E. destruct (memb z R);cbn [length];congruence.
Qed.
Lemma other_vertex H a b z : In z (others H a b) <->
 z<>b /\ z<>a /\ exists R,In R H /\ In a R /\ In z R.
Proof.
 unfold others. rewrite in_strip,in_points,Lx_eq. split.
 - intros [(X&I&J) T]. apply in_map_iff in I as (R&<-&I).
   apply filter_In in I as [I A]. apply memb_true_iff in A.
   apply in_strip in J. split;[auto|]. split;[tauto|exists R;tauto].
 - intros (T&W&R&I&A&J). split;[|auto].
   exists (strip a R). split;[apply in_map,filter_In;split;auto;apply memb_true_iff,A|].
   apply in_strip;auto.
Qed.
Lemma other_image a b z : In (f z) (others (image f G) (f a) (f b)) <-> In z (others G a b).
Proof.
 rewrite !other_vertex. split.
 - intros (T&W&X&I&A&J). apply (Permutation_in _ (Permutation_sym P)) in I.
   apply in_map_iff in I as (R&<-&I). apply (proj1 (named_row _ _ _ _ L)) in A. apply (proj1 (named_row _ _ _ _ L)) in J.
   split;[congruence|]. split;[congruence|exists R;auto].
 - intros (T&W&R&I&A&J). split;[congruence|]. split;[congruence|].
   exists (canonical_row f R). rewrite (named_row f g R a L),(named_row f g R z L).
   split;[apply (Permutation_in _ P),in_map,I|auto].
Qed.
Lemma replacement_image a b : length (others (image f G) (f a) (f b))<=1 ->
 extra_degree (image f G) (f a) (f b)=extra_degree G a b.
Proof.
 intros B. unfold extra_degree.
 destruct (others G a b) as [|z tail] eqn:Z.
 - destruct (others (image f G) (f a) (f b)) as [|u U] eqn:E;auto.
   pose proof (other_image a b (g u)) as Q. rewrite M,E,Z in Q. cbn in Q;tauto.
 - pose proof (other_image a b z) as Q. rewrite Z in Q.
   destruct (others (image f G) (f a) (f b)) as [|u [|v S]];cbn [length] in B;try lia.
   + cbn in Q;tauto.
   + assert (u=f z) by (cbn in Q;tauto). subst u. apply degree_image.
Qed.
Lemma common_image a b : common (image f G) (f a) (f b)=common G a b.
Proof.
 apply boolProp. unfold common. rewrite !existsb_exists. split.
 - intros (u&I&J). apply memb_true_iff in J. exists (g u).
   rewrite memb_true_iff, <-(other_image a b), <-(other_image b a),M;auto.
 - intros (u&I&J). apply memb_true_iff in J. exists (f u).
   rewrite memb_true_iff,!other_image;auto.
Qed.
End Labels.

Definition short_others K :=
 let H:=fam K in (length (others H 0 1)<=?1)&&(length (others H 1 0)<=?1).
Lemma single_other : forallb short_others pair_types=true.
Proof. vm_compute. reflexivity. Qed.

Theorem read_pair F x y R a b : Regular 4 F -> In R (completions F x y) ->
 In a R -> In b R -> a<>b ->
 let G:=completions F x y in
 exists K, In K pair_types /\ description K=report G a b /\
 (exists f g:nat->nat, (forall v,g (f v)=v) /\ (forall v,f (g v)=v) /\
   f a=0 /\ f b=1 /\ key (rmapF f G)=K) /\
 (forall T,In T pair_types -> description T=report G a b -> T=K).
Proof.
 intros U I A B N G.
 destruct (pair_type _ _ _ _ _ _ U I A B N) as (f&g&L&M&X&Y&C).
 assert (D:Distinct G) by exact (proj1 (proj2 (regular_pair F x y U))).
 set (K:=key (rmapF f G)) in *.
 assert (E:description K=report G a b).
 { change (report (image f G) 0 1=report G a b).
   pose proof single_other as S. rewrite forallb_forall in S.
   specialize (S _ C). unfold short_others in S. cbv zeta in S.
   rewrite andb_true_iff,!Nat.leb_le in S.
   rewrite <-Y,<-X.
   unfold report. rewrite (common_image _ _ _ L M D).
   rewrite (replacement_image _ _ _ L M D a b),(replacement_image _ _ _ L M D b a).
   - rewrite <-(Permutation_length (graph_image _ _ _ L D)),map_length;auto.
   - rewrite X,Y. exact (proj2 S).
   - rewrite X,Y. exact (proj1 S). }
 exists K. split;[exact C|]. split;[exact E|]. split.
 - exists f,g;auto.
 - intros T J H. apply unique_type;[exact J|exact C|rewrite E;exact H].
Qed.
Print Assumptions read_pair.
