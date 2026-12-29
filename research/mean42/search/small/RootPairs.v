(** Apply the anchored graph checker to the actual star at y inside
    the triple link at x. Neither endpoint needs a degree hypothesis. *)
Require Export Anchored.
Import ListNotations. Local Open Scope nat_scope.

Lemma key_transfer G H f g :
 (forall x:nat,g (f x)=x) -> Distinct G -> length H=length G ->
 (forall R, In R G -> exists A, In A H /\ SetEq (rmap f R) A) ->
 key (rmapF f G)=key H.
Proof.
 intros Z D L E.
 assert (U:NoDup (map rowmask (rmapF f G))).
 { apply NoDup_mask_of_Distinct,(rmapF_Distinct f g Z),D. }
 assert (B:length (map rowmask H)<=length (map rowmask (rmapF f G))).
 { unfold rmapF. rewrite !map_length,L. lia. }
 assert (I:incl (map rowmask (rmapF f G)) (map rowmask H)).
 { intros m J. apply in_map_iff in J as (A&<-&J). apply in_map_iff in J as (R&<-&J).
   destruct (E R J) as (S&V&N). rewrite (proj1 (SetEq_mask _ _) N). apply in_map,V. }
 apply key_ext;[auto|exact (NoDup_incl_NoDup U B I)|].
 intro m. split;[apply I|apply (NoDup_length_incl U B I)].
Qed.

Lemma transfer_strip f g y A B : (forall x:nat,g (f x)=x) ->
 SetEq (rmap f A) B -> SetEq (rmap f (strip y A)) (strip (f y) B).
Proof.
 intros Z [I J]. unfold rmap in *. split;intros t H.
 - apply in_map_iff in H as (v&<-&H). apply in_strip in H as [H D].
   apply in_strip. split;[apply I,in_map,H|congruence].
 - apply in_strip in H as [H D]. apply J in H. apply in_map_iff in H as (v&<-&H).
   apply in_map,in_strip. split;congruence.
Qed.

Lemma actual_place K u R a b : In K catalogue ->
 (forall A,In A (fam K) -> In u A) -> In R (map (strip u) (fam K)) ->
 In a R -> In b R -> a<>b ->
 exists p, is_permb p=true /\ pinv p a=0 /\ pinv p b=1 /\
 In (key (rmapF (pinv p) (map (strip u) (fam K)))) pair_types.
Proof.
 intros I E J A B D. pose proof pair_cover as T.
 rewrite forallb_forall in T. specialize (T _ I).
 assert (P:In u (points (fam K))).
 { apply in_points. apply in_map_iff in J as (Y&_&YI). exists Y;auto. }
 assert (Q:forallb (memb u) (fam K)=true).
 { apply forallb_forall. intros Y YI. apply memb_true_iff,E,YI. }
 unfold audit_pair in T. cbv zeta in T. rewrite forallb_forall in T. specialize (T _ P).
 unfold anchors in T. rewrite Q in T. cbv zeta in T.
 rewrite forallb_forall in T. specialize (T _ J).
 rewrite forallb_forall in T. specialize (T _ A).
 rewrite forallb_forall in T. specialize (T _ B).
 rewrite (proj2 (Nat.eqb_neq _ _) D) in T. cbn [orb] in T.
 unfold place in T. apply existsb_exists in T as (t&_&V). exists (a::b::t).
 unfold fits in V. rewrite !andb_true_iff,!Nat.eqb_eq in V.
 destruct V as [[[V W] X] Y]. unfold listed in Y.
 destruct (in_dec _ _ _) in Y;[auto|discriminate].
Qed.

Theorem pair_type F x y R a b : Regular 4 F -> In R (completions F x y) ->
 In a R -> In b R -> a<>b ->
 exists f g:nat->nat, (forall v,g (f v)=v) /\ (forall v,f (g v)=v) /\
 f a=0 /\ f b=1 /\ In (key (rmapF f (completions F x y))) pair_types.
Proof.
 intros U I A B D. set (C:=starF y (Lx x F)).
 assert (T:forall Y,In Y C -> In y Y).
 { intros Y YI. apply filter_In in YI as [_ YI]. apply memb_true_iff,YI. }
 assert (P:PB 3 C).
 { pose proof (reg_filter 3 _ (memb y) (Lx_reg x F U)) as [M [N W]].
   split;[exact M|]. split;[exact N|]. split;[|exact W].
   intros Y Z HI HJ L. exact (L y (T Y HI) (T Z HJ)). }
 destruct (census_complete _ P) as (K&V&(g&h&L&M&J&Q)&E).
 destruct (inverse_cover _ _ _ _ L M J Q) as [J1 J2].
 assert (W:forall Y,In Y (fam K) -> In (h y) Y).
 { intros Y YI. destruct (J2 _ YI) as (Z&ZI&ZQ).
   apply in_map_iff in ZI as (X&<-&XI). apply (proj2 ZQ),in_map,T,XI. }
 set (G:=completions F x y) in *.
 assert (GE:G=map (strip y) C) by (unfold G,completions;rewrite Lx_eq;reflexivity).
 set (H:=map (strip (h y)) (fam K)).
 assert (S:forall X,In X G -> exists Y,In Y H /\ SetEq (rmap h X) Y).
 { intros X XI. rewrite GE in XI. apply in_map_iff in XI as (Z&<-&ZI).
   destruct (J1 _ (in_map _ _ _ ZI)) as (Y&YI&YS).
   exists (strip (h y) Y). split;[apply in_map,YI|exact (transfer_strip h g y _ _ M YS)]. }
 destruct (S _ I) as (Y&YI&YS).
 destruct (actual_place K _ Y (h a) (h b) V W YI
   (proj1 YS _ (in_map _ _ _ A)) (proj1 YS _ (in_map _ _ _ B)) ltac:(congruence))
    as (p&PP&PA&PB0&PC).
 exists (fun v=>pinv p (h v)),(fun v=>g (pf p v)).
 split;[intro v;rewrite (pf_pinv _ PP);apply M|].
 split;[intro v;rewrite L;apply pinv_pf,PP|].
 split;[exact PA|]. split;[exact PB0|].
 replace (key (rmapF (fun v=>pinv p (h v)) G)) with (key (rmapF (pinv p) H));[exact PC|]. symmetry.
 apply (key_transfer _ _ _ (fun v=>g (pf p v))).
 - intro v;rewrite (pf_pinv _ PP);apply M.
 - exact (proj1 (proj2 (regular_pair F x y U))).
 - unfold H,rmapF,fam. rewrite GE,!map_length. exact E.
 - intros X XI. destruct (S _ XI) as (Z&ZI&ZS).
   exists (rmap (pinv p) Z). split;[apply in_map,ZI|].
   unfold rmap in *. rewrite <- map_map. apply SetEq_map,ZS.
Qed.
Print Assumptions pair_type.
Print Assumptions unique_type.
