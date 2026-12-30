Require Export Tolls.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma cat_nodup X Y : NoDup X -> NoDup Y -> Disjoint X Y -> NoDup (X++Y).
Proof.
 intros U V;induction U;[auto|]. intro D;constructor.
 - rewrite in_app_iff;intros [B|B];[contradiction|apply (D _ (in_eq _ _) B)].
 - apply IHU;intros z Z;apply D;right;auto.
Qed.
Lemma encode_bound {T:Type} H (f:row->T) L :
 SetNoDup H -> (forall a,In a H -> In (f a) L) ->
 (forall a b,In a H -> In b H -> f a=f b -> SetEq a b) -> length H<=length L.
Proof.
 intros D I E. unfold row in *. rewrite <- (map_length f H). apply NoDup_incl_length.
 - assert (N:NoDup H) by (apply SetNoDup_NoDup,D).
   assert (A:forall a b,In a H -> In b H -> f a=f b -> a=b).
   { intros a b X Y K;apply (@SetNoDup_setEq_eq _ _ _ D X Y),E;auto. }
   clear I E D. induction N as [|x X T1 T2 IH];simpl;constructor.
   + intro B;apply in_map_iff in B as (b&B&J). assert (b=x) by (apply A;simpl;auto). subst;auto.
   + apply IH;intros;apply A;simpl;auto.
 - intros t Q;apply in_map_iff in Q as (a&<-&A);auto.
Qed.

Lemma residual_pairs H A B K L g h u v p q :
 Regular 4 H -> Disjoint (points A) (points B) ->
 names A K g h -> names B L u v ->
 qualified (fam K) p (rate K)=true -> qualified (fam L) q (rate L)=true ->
 4<=rate K+rate L ->
 (forall R,In R H -> meets A R /\ meets B R /\ Disjoint (rmap g p) R /\ Disjoint (rmap u q) R) ->
 length H<=if rate K+rate L=?4 then length (covers_in (fam K) p (rate K))*length (covers_in (fam L) q (rate L)) else 0.
Proof.
 intros U S A0 B0 P Q E V.
 set (code:=fun R=>(cut K h R,cut L v R)).
 set (image:=fun t:row*row=>rmap g (fst t)++rmap u (snd t)).
 set (table:=list_prod (covers_in (fam K) p (rate K)) (covers_in (fam L) q (rate L))).
 assert (T:forall R, In R H -> rate K+rate L=4 /\ In (code R) table /\ SetEq (image (code R)) R).
 { intros R I. destruct (V _ I) as (A1&B1&J&M).
   destruct (named_cut _ _ _ _ _ A0 A1) as (N&X&Y&_).
   destruct (named_cut _ _ _ _ _ B0 B1) as (N'&X'&Y'&_).
   destruct (cut_limit _ _ _ _ _ _ A0 A1 P J) as (C&D).
   destruct (cut_limit _ _ _ _ _ _ B0 B1 Q M) as (C'&D').
   assert (W:NoDup (image (code R))) by (apply cat_nodup;auto;intros x Z G;apply (S x);auto).
   assert (G:incl (image (code R)) R) by (apply incl_app;auto).
   pose proof (NoDup_incl_length W G) as F. pose proof (proj1 (member_size _ _ U _ I)) as R4.
   assert (O:length (image (code R))=length (cut K h R)+length (cut L v R)).
   { unfold image,code,rmap;cbn [fst snd];rewrite app_length,!map_length;auto. }
   split;[lia|]. split;[apply in_prod;[apply D|apply D'];lia|].
   apply Subset_eq_length_SetEq;auto;lia. }
 destruct (Nat.eqb_spec (rate K+rate L) 4).
 - rewrite <-prod_length. apply (encode_bound H code);[apply U|intros a I;apply (T _ I)|].
   intros a b X Y Z. pose proof (proj2 (proj2 (T _ X))) as W. rewrite Z in W.
   eapply SetEq_trans;[apply SetEq_sym,W|apply (T _ Y)].
 - destruct H;[auto|]. specialize (T _ (in_eq _ _));tauto.
Qed.
Lemma all_outside F x R : Intersecting F -> In R (outside x F) -> meets (Lx x F) R.
Proof.
 intros J A. apply filter_In in A as (V&N);apply negb_true_iff,memb_false_iff in N.
 intros T Q O. rewrite Lx_eq in Q;apply in_map_iff in Q as (B&<-&P);apply filter_In in P as (P&_).
 apply (J _ _ P V). intros y W Z. apply (O y);auto. apply in_strip;split;congruence.
Qed.
Definition maximal F x := forall y,length (starF y F)<=length (starF x F).
Lemma two_blocks F x A B : Regular 4 F -> Intersecting F -> maximal F x ->
 11<=length (starF x F) -> PB 3 A -> PB 3 B ->
 Disjoint (points A) (points B) -> Permutation (Lx x F) (A++B) -> length F<30.
Proof.
 intros U J M D V W S P.
 destruct (census_complete _ V) as (K&I&(g&h&N)&E).
 destruct (census_complete _ W) as (L&I'&(u&v&N')&E').
 assert (X:names A K g h) by exact N. assert (Y:names B L u v) by exact N'.
 pose proof (Permutation_length P) as Q;rewrite app_length,Lx_eq,map_length in Q.
 destruct (rules K L (length (starF x F)) I I' (ltac:(lia)) D) as (p&q&A1&B1&C&R).
 destruct (subperm _ _ _ P) as (AA&BB&_).
 set (G:=outside x F). set (G1:=miss (rmap g p) G). set (H:=miss (rmap u q) G1).
 assert (UG:Regular 4 G) by (apply reg_filter,U).
 assert (U1:Regular 4 G1) by (apply reg_filter,UG).
 assert (UH:Regular 4 H) by (apply reg_filter,U1).
 assert (JI:incl G1 G) by (intros t T;apply in_DisjointFrom in T;tauto).
 pose proof (toll F x _ _ _ _ _ p _ (proj1 (proj2 V)) AA I X M (simple _ UG) (incl_refl _)) as PA.
 pose proof (toll F x _ _ _ _ _ q _ (proj1 (proj2 W)) BB I' Y M (simple _ U1) JI) as PB'.
 assert (bound:length H<=if rate K+rate L=?4 then length (covers_in (fam K) p (rate K))*length (covers_in (fam L) q (rate L)) else 0).
 { apply (residual_pairs _ _ _ _ _ _ _ _ _ _ _ UH S X Y A1 B1 C).
   intros T T1;apply in_DisjointFrom in T1 as [T1 B2];apply in_DisjointFrom in T1 as [T1 A2].
   pose proof (all_outside _ _ _ J T1) as Z. split;[intros a a1;apply Z,AA,a1|].
   split;[intros a a1;apply Z,BB,a1|auto]. }
 pose proof (filter_length (memb x) F) as O. change (length (starF x F)+length G=length F) in O.
 fold G G1 in PA. fold H in PB'. lia.
Qed.

Theorem maximum_exception F x : Regular 4 F -> Intersecting F -> 30<=length F ->
 maximal F x -> 11<=length (starF x F) -> splitb F x=false.
Proof.
 intros U J L M D. apply Bool.not_true_iff_false;rewrite split_spec. intro S.
 set (G:=Lx x F) in *. assert (V:Regular 3 G) by (apply Lx_reg,U).
 assert (E:length G=length (starF x F)) by (unfold G;rewrite Lx_eq,map_length;auto).
 destruct (choose_win G ltac:(intros H;rewrite H in E;simpl in E;lia)) as (Y&W).
 set (A:=miss Y G). set (B:=touch Y G).
 assert (I:PB 3 A) by (apply (apart_PB 2 _ _ V (proj1 W))).
 assert (K:PB 3 B).
 { assert (Q:Regular 3 B) by (apply reg_filter,V). destruct Q as (Q&R&T).
   split;auto;split;auto;split;auto;apply S,W. }
 assert (Z:Disjoint (points A) (points B)).
 { intros z Z X;apply in_points in Z as (a&A1&H);apply in_points in X as (b&B1&T).
   assert (Q:In a G) by (apply in_DisjointFrom in A1;tauto).
   destruct (separate_blocks _ _ V (proj1 W) S a Q) as [(_&O&_)|(O&_)].
   - unfold B in B1;rewrite <- O in B1;apply in_DisjointFrom in B1 as [_ O'];apply (O' _ H T).
   - apply in_DisjointFrom in A1;apply in_Meeting in O;tauto. }
 pose proof (two_blocks _ _ _ _ U J M D I K Z (part_perm _ _));lia.
Qed.

Lemma maximum_in F (P:list nat) :
 P<>[] -> exists x,In x P /\ forall y,In y P -> length (starF y F)<=length (starF x F).
Proof.
 induction P as [|a P IH];intros J;[contradiction|].
 destruct P as [|b P];[exists a;split;[left;auto|intros y [<-|[]];auto]|].
 destruct (IH (ltac:(discriminate))) as (x&X&Y).
 destruct (le_lt_dec (length (starF a F)) (length (starF x F))).
 - exists x;split;[right;auto|intros y [<-|I];auto].
 - exists a;split;[left;auto|intros y [<-|I];[auto|specialize (Y _ I);lia]].
Qed.
Theorem focus30 F : Regular 4 F -> Intersecting F -> 30<=length F ->
 exists x, In x (points F) /\ maximal F x /\ 11<=length (starF x F)<=18 /\
 splitb F x=false /\ mx F x<=8 /\
 (17<=length (starF x F) -> mx F x<=6) /\
 (35<=length F -> 13<=length (starF x F)).
Proof.
 intros U J L. destruct (large_point F 10 U J ltac:(unfold mass;nia)) as (a&A&D).
 destruct (maximum_in F (points F) (ltac:(intros E;rewrite E in A;contradiction))) as (x&X&C).
 assert (B:maximal F x).
 { intros y;destruct (in_dec Nat.eq_dec y (points F));[apply C;auto|].
   pose proof (zero_deg _ _ n);unfold deg,mass in *;lia. }
 pose proof (C a A). unfold deg,mass in D.
 pose proof (star_dichotomy F x U J ltac:(lia) X) as W.
 pose proof (maximum_exception _ _ U J L B ltac:(lia)) as K.
 pose proof (split_peak _ _ U K). exists x;split;auto;split;auto.
 split;[lia|]. split;auto. split;auto. split;[lia|].
 intro T. destruct (large_point F 12 U J ltac:(unfold mass;nia)) as (b&I&G).
 unfold deg,mass in G;specialize (C _ I);lia.
Qed.
Lemma short_link F x : Regular 4 F -> mx F x<=6 ->
 forall y, In y (points (Lx x F)) ->
 (deg F x-13<=deg (Lx x F) y<=6)%Z.
Proof.
 intros U E y J. apply in_points in J as (A&J&Y). rewrite Lx_eq in J.
 apply in_map_iff in J as (R&<-&I). apply filter_In in I as [I X]. apply memb_true_iff in X.
 apply in_strip in Y as [Y H].
 destruct (pick_frame _ _ _ _ U I X Y ltac:(congruence)) as (c&d&P).
 pose proof (k_count _ _ _ _ _ _ U I P) as K. pose proof (proj1 (local_link _ _ _ U I X)) as S.
 pose proof (dec_sum (strip x R) (Lx x F)) as W.
 change (s F R x + k F R x =length (Lx x F)) in W. rewrite Lx_eq,map_length in W.
 unfold deg,mass. rewrite Lx_eq,through_map,(proj2 (Nat.eqb_neq x y) ltac:(congruence)).
 rewrite (codegree _ _ _ _ _ _ P),(full_ct _ _ U I). frame_split P.
 assert (C:In c R) by (apply inside;auto). assert (G:In d R) by (apply inside;auto).
 pose proof (pair_cap _ _ _ _ U I X Y ltac:(congruence)).
 pose proof (pair_cap _ _ _ _ U I X C ltac:(congruence)).
 pose proof (pair_cap _ _ _ _ U I X G ltac:(congruence)).
 pose proof (ht_cap _ _ _ U I Y). pose proof (ht_cap _ _ _ U I C). pose proof (ht_cap _ _ _ U I G).
 lia.
Qed.
Local Open Scope Z_scope.
Theorem short_support F x : Regular 4 F -> (mx F x<=6)%nat ->
 let n:=mass (points (Lx x F)) in n*(deg F x-13)<=3*deg F x<=6*n.
Proof.
 intros U H n. pose proof (short_link _ _ U H) as P. set (G:=Lx x F) in *.
 assert (A:tally (fun _=>deg F x-13) (points G)<=tally (deg G) (points G))
 by (apply sum_lte;intros;apply P;auto).
 assert (B:tally (deg G) (points G)<=mass (points G)*6)
 by (apply sum_below;intros;apply P;auto).
 pose proof (incidence_budget _ _ (Lx_reg x F U)) as Q. fold G in Q.
 assert (E:mass G=deg F x) by (unfold mass,deg,G;rewrite Lx_eq,map_length;auto).
 rewrite E in Q. rewrite linear_const in A. unfold n;fold G;nia.
Qed.
