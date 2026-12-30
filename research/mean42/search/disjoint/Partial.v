(** Pricing two separated subfamilies, allowing unused link rows. *)
Require Export Graph50.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Definition window a b d:=
 (6<=?a)&&(a<=?8)&&((d<=?8+b)||((7<=?a)&&(d<=?10+b))).
Definition price35 i j d (a b:slip) :=
 let '(v,x,n):=a in let '(w,y,m):=b in
 v && w && (4<=?i+j) && (d+fee_for d x+fee_for d y+(if i+j=?4 then n*m else 0) <? 35).
Definition bid35 (k l:nat*nat*list slip) d :=
 let '(a,i,X):=k in let '(b,j,Y):=l in
 if window a b d then existsb (fun x=>existsb (price35 i j d x) Y) X else true.
Definition book35 :=
 let D:=map docket catalogue in
 forallb (fun K=>forallb (fun L=>forallb (bid35 K L) (seq 13 4)) D) D.
Lemma check35 : book35=true.
Proof. exact (eq_refl true <: book35=true). Qed.
Lemma rules35 K L d : In K catalogue -> In L catalogue ->
 window (length K) (length L) d=true -> 13<=d<=16 ->
 exists p q, qualified (fam K) p (rate K)=true /\
 qualified (fam L) q (rate L)=true /\ 4<=rate K+rate L /\
 d+tax (fam K) d p+tax (fam L) d q+
 (if rate K+rate L=?4 then length (covers_in (fam K) p (rate K))*length (covers_in (fam L) q (rate L)) else 0)<35.
Proof.
 intros I J E B. pose proof check35 as C. unfold book35 in C.
 rewrite forallb_forall in C;specialize (C (docket K) (in_map _ _ _ I)).
 rewrite forallb_forall in C;specialize (C (docket L) (in_map _ _ _ J)).
 rewrite forallb_forall in C;specialize (C d ltac:(apply in_seq;lia)).
 cbn [bid35 docket] in C. rewrite E in C.
 apply existsb_exists in C as (a&A&Q). apply existsb_exists in Q as (b&D&Q).
 apply in_map_iff in A as (p&<-&_). apply in_map_iff in D as (q&<-&_).
 exists p,q. cbn [price35 offer] in Q. rewrite !andb_true_iff,Nat.leb_le,Nat.ltb_lt in Q.
 unfold fee_for in Q. rewrite !map_map in Q. unfold tax;tauto.
Qed.
Lemma partial_blocks F x A B : Regular 4 F -> Intersecting F -> maximal F x ->
 13<=length (starF x F)<=16 -> PB 3 A -> PB 3 B ->
 Disjoint (points A) (points B) -> incl A (Lx x F) -> incl B (Lx x F) ->
 window (length A) (length B) (length (starF x F))=true -> length F<35.
Proof.
 intros U J M D V W S AA BB P.
 destruct (census_complete _ V) as (K&I&(g&h&N)&E).
 destruct (census_complete _ W) as (L&I'&(u&v&N')&E').
 assert (X:Tolls.names A K g h) by exact N. assert (Y:Tolls.names B L u v) by exact N'.
 rewrite <-E,<-E' in P.
 destruct (rules35 K L _ I I' P D) as (p&q&A1&B1&C&R).
 set (G:=outside x F). set (G1:=miss (rmap g p) G). set (H:=miss (rmap u q) G1).
 assert (UG:Regular 4 G) by (apply reg_filter,U).
 assert (U1:Regular 4 G1) by (apply reg_filter,UG).
 assert (UH:Regular 4 H) by (apply reg_filter,U1).
 assert (JI:incl G1 G) by (intros t T;apply in_DisjointFrom in T;tauto).
 pose proof (Tolls.toll F x _ _ _ _ _ p _ (proj1 (proj2 V)) AA I X M (simple _ UG) (incl_refl _)) as PA.
 pose proof (Tolls.toll F x _ _ _ _ _ q _ (proj1 (proj2 W)) BB I' Y M (simple _ U1) JI) as PB'.
 assert (bound:length H<=if rate K+rate L=?4 then length (covers_in (fam K) p (rate K))*length (covers_in (fam L) q (rate L)) else 0).
 { apply (residual_pairs _ _ _ _ _ _ _ _ _ _ _ UH S X Y A1 B1 C).
   intros T T1;apply in_DisjointFrom in T1 as [T1 B2];apply in_DisjointFrom in T1 as [T1 A2].
   pose proof (all_outside _ _ _ J T1) as Z. split;[intros a a1;apply Z,AA,a1|].
   split;[intros a a1;apply Z,BB,a1|auto]. }
 pose proof (filter_length (memb x) F) as O. change (length (starF x F)+length G=length F) in O.
 fold G G1 in PA. fold H in PB'. lia.
Qed.
