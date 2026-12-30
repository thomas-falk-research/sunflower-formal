Require Export Transversals.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

(** An offer removes the outside rows using any of a short list of
    points. The rest must pay for a transversal on this side. *)
Definition tax (G:Family) d p:=fold_right Nat.add 0 (map (fun y=>d-length (starF y G)) p).
Definition covers_in G p k :=
 filter (fun t=>disjf p t && forallb (fun a=>negb (disjf a t)) G)
   (subs_le k (points G)).
Definition rate (K:list N) := if 9<=?length K then 3 else if 3<=?length K then 2 else 1.
Definition tickets:list row:=[[];[0];[1];[0;1]].
Definition qualified G p k :=
 forallb (fun t=>k<=?length t) (covers_in G p k).
Definition slip:= (bool*list nat*nat)%type.
Definition offer K p:slip :=
 (qualified (fam K) p (rate K),map (fun y=>length (starF y (fam K))) p,
 length (covers_in (fam K) p (rate K))).
Definition docket K:=(length K,rate K,map (offer K) tickets).
Definition fee_for d D := fold_right Nat.add 0 (map (Nat.sub d) D).
Definition expense i j d (a b:slip) :=
 let '(v,x,n):=a in let '(w,y,m):=b in
 v && w && (4<=?i+j) && (d+fee_for d x+fee_for d y+(if i+j=?4 then n*m else 0) <? 30).
Definition proposal (k l:nat*nat*list slip) :=
 let '(a,i,X):=k in let '(b,j,Y):=l in
 (a+b <? 11) || existsb (fun x=>existsb (expense i j (a+b) x) Y) X.
Definition offer_book :=
 let D:=map docket catalogue in
 forallb (fun K=>setnodupb (fam K)) catalogue &&
 forallb (fun K=>forallb (proposal K) D) D.
Lemma checked : offer_book=true.
Proof. exact (eq_refl true <: offer_book=true). Qed.
Lemma rules K L d : In K catalogue -> In L catalogue -> length K+length L=d -> 11<=d ->
 exists p q, qualified (fam K) p (rate K)=true /\
 qualified (fam L) q (rate L)=true /\ 4<=rate K+rate L /\
 d+tax (fam K) d p+tax (fam L) d q+
 (if rate K+rate L=?4 then length (covers_in (fam K) p (rate K))*length (covers_in (fam L) q (rate L)) else 0)<30.
Proof.
 intros I J E B. pose proof checked as C. unfold offer_book in C.
 apply andb_true_iff in C as [_ C]. rewrite forallb_forall in C.
 specialize (C (docket K) (in_map _ _ _ I)). rewrite forallb_forall in C.
 specialize (C (docket L) (in_map _ _ _ J)).
 cbn [proposal docket] in C. apply orb_true_iff in C as [Q|Q];[apply Nat.ltb_lt in Q;lia|].
 apply existsb_exists in Q as (a&A&Q). apply existsb_exists in Q as (b&D&Q).
 apply in_map_iff in A as (p&<-&_). apply in_map_iff in D as (q&<-&_).
 exists p,q. cbn [expense offer] in Q. rewrite !andb_true_iff,Nat.leb_le,Nat.ltb_lt,E in Q.
 unfold fee_for in Q. rewrite !map_map in Q. unfold tax;tauto.
Qed.
