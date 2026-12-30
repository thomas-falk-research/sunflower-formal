(** A two-point cover of the smaller block can miss a deleted triple.
    If its only additional point is 5, the other cover must then use 5. *)
Require Export Thin.
Import ListNotations. Local Open Scope nat_scope.

Definition small K:=filter (fun t=>disjf (CensusGen.bits t) [5;6]) K.
Definition base K:=points (fam (small K)).
Definition loss7 K:=length (paid (fam K) (base K)).
Definition need5 K t:=existsb (fun a=>subsetf a (5::base K) && disjf a t) (fam K).
Definition coversA K:=covers_in (fam (small K)) [] 2.
Definition saved K:=filter (fun t=>negb (need5 K t)) (coversA K).
Definition extra5 K:=filter (need5 K) (coversA K).
Definition small_ok K:=
 (1<=?length (small K)) && Trace.price (fam K) (base K) (loss7 K) &&
 qualified (fam (small K)) [] 2.
Lemma small_all : forallb small_ok left7=true.
Proof. exact (eq_refl true <: forallb small_ok left7=true). Qed.
Lemma small_good K : In K left7 -> 1<=length (small K) /\
 Trace.price (fam K) (base K) (loss7 K)=true /\ qualified (fam (small K)) [] 2=true.
Proof.
 intro I. pose proof small_all as W;rewrite forallb_forall in W.
 specialize (W _ I). unfold small_ok in W. rewrite !andb_true_iff,Nat.leb_le in W;tauto.
Qed.
Definition width1 G := fold_right Nat.max 0 (map (fun x=>length (starF x G)) (points G)).
Lemma width1_bound G x : length (starF x G)<=width1 G.
Proof.
 assert (U:forall l y,In y l -> y<=fold_right Nat.max 0 l).
 { induction l;intros y J;[contradiction|simpl;destruct J as [<-|J];[lia|specialize (IHl _ J);lia]]. }
 destruct (starF x G) as [|A T] eqn:W;[simpl;lia|].
 rewrite <-W. apply U. apply (in_map (fun y=>length (starF y G)) _ x). apply in_points;exists A.
 assert (In A (starF x G)) by (rewrite W;left;auto).
 apply filter_In in H as [H M];apply memb_true_iff in M;auto.
Qed.
Definition bstats L p :=
 let G:=fam L in let C:=covers_in G p (rate L) in
 (offer L p,width1 C).
Definition bill7 d a b r (v:slip*nat) :=
 let '((yes,x,n),m):=v in
 yes && (2<=?r) && (d+fee_for d x+(if r=?2 then a*n+b*m else 0) <? 35).
Definition bform L:=(length L,rate L,map (bstats L) tickets).
Definition aform K:=(loss7 K,length (saved K),length (extra5 K)).
Definition check_offer7 d (A:nat*nat*nat) (B:nat*nat*list (slip*nat)) :=
 let '(j,a,b):=A in let '(k,r,T):=B in
 if (d<=?7+k+j)&&(7+k<=?d) then existsb (bill7 d a b r) T else true.
Definition prices7 :=
 let forms:=map bform catalogue in
 forallb (fun A=>forallb (fun B=>forallb (fun d=>check_offer7 d A B) (seq 13 4)) forms)
   (map aform left7).
Lemma table7 : prices7=true.
Proof. exact (eq_refl true <: prices7=true). Qed.
Definition coversB L p:=covers_in (fam L) p (rate L).
Definition residual7 K L p:=
 if rate L=?2 then length (saved K)*length (coversB L p)+length (extra5 K)*width1 (coversB L p) else 0.
Lemma prices_ok K L d : In K left7 -> In L catalogue -> 13<=d<=16 ->
 d<=7+length L+loss7 K -> 7+length L<=d ->
 exists p,qualified (fam L) p (rate L)=true /\ 2<=rate L /\
 d+tax (fam L) d p+residual7 K L p<35.
Proof.
 intros A B C D E. pose proof table7 as W;unfold prices7 in W;cbv zeta in W.
 rewrite forallb_forall in W;specialize (W _ (in_map _ _ _ A)).
 rewrite forallb_forall in W;specialize (W _ (in_map _ _ _ B)).
 rewrite forallb_forall in W;specialize (W d ltac:(apply in_seq;lia)).
 cbn [check_offer7 aform bform] in W.
 apply Nat.leb_le in D,E. rewrite D,E in W;apply existsb_exists in W as (q&Q&V).
 apply in_map_iff in Q as (p&<-&_);exists p.
 cbn [bill7 bstats offer] in V. rewrite !andb_true_iff,Nat.leb_le,Nat.ltb_lt in V.
 unfold fee_for in V;rewrite map_map in V. unfold tax,residual7,coversB;tauto.
Qed.
