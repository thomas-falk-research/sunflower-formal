(** For a width-two trace inside a seed, three distinct occurrences
    force all pairs on three exterior points. *)
Require Export TriangleCover SharedLabels.
Import ListNotations. Local Open Scope nat_scope.
Definition triple_cell F V t :=
 exists a b c, In a F /\ In b F /\ In c F /\ a<>b /\ a<>c /\ b<>c /\
 SetEq (inter a V) t /\ SetEq (inter b V) t /\ SetEq (inter c V) t.

Lemma triangle_edge F V t s a b : Regular 4 F -> length t=2 ->
 In s F -> incl s V -> incl t s -> In a F -> In b F -> a<>b ->
 SetEq (inter a V) t -> SetEq (inter b V) t ->
 exists x, ~In x V /\ In x a /\ In x b.
Proof.
 intros U L S I J A B D X Y.
 assert (K:forall r,SetEq (inter r V) t -> s<>r /\ SetEq (inter s r) t).
 { intros r P;split.
   - intro Z;subst r. assert (W:incl s t).
     { intros x R;apply (proj1 P),in_inter_iff;auto. }
     destruct (member_size _ _ U _ S) as (M&N).
     pose proof (NoDup_incl_length N W);lia.
   - apply equiv;intro x;rewrite in_inter_iff,<- (proj1 (equiv _ _) P),in_inter_iff.
     specialize (I x);specialize (J x);rewrite <- (proj1 (equiv _ _) P),in_inter_iff in J;tauto. }
 assert (O:SetEq t (inter (inter a b) V)).
 { apply equiv;intro x;rewrite !in_inter_iff.
   pose proof (proj1 (equiv _ _) X x) as R;pose proof (proj1 (equiv _ _) Y x) as T.
   rewrite in_inter_iff in R,T;tauto. }
 apply (edge_overlap _ _ _ _ U);split;auto;split;auto;split;auto;exists s.
 destruct (K _ X) as [C E],(K _ Y) as [Q R].
 repeat (split;[assumption|]);split;eapply SetEq_trans;eauto.
Qed.

Theorem triple_forces_triangle F V t s : Regular 4 F -> NoDup t -> length t=2 ->
 In s F -> incl s V -> incl t s -> triple_cell F V t -> tri_at F V t.
Proof.
 intros U N L S I J (a&b&c&A&B&C&D&E&G&P&Q&R).
 pose proof (triangle_edge _ _ _ _ a b U L S I J A B D P Q) as (x&X&Xa&Xb).
 pose proof (triangle_edge _ _ _ _ b c U L S I J B C G Q R) as (y&Y&Yb&Yc).
 pose proof (triangle_edge _ _ _ _ a c U L S I J A C E P R) as (z&Z&Za&Zc).
 assert (T:incl t V) by (apply incl_tran with s;auto).
 assert (K:forall r,SetEq (inter r V) t -> incl t r).
 { intros r M i W;apply (proj2 M),in_inter_iff in W;tauto. }
 assert (H:forall i,~In i V -> In i a -> In i b -> In i c -> False).
 { intros i W Ia Ib Ic.
   assert (Ni:NoDup (i::t)) by (constructor;auto;intro O;apply W,T,O).
   assert (Li:length (i::t)=3) by (cbn;lia).
   destruct (shared _ _ _ _ _ U A B C D Ni Li);try congruence;
    intros u [<-|O];auto;[apply (K _ P)|apply (K _ Q)|apply (K _ R)];auto. }
 assert (XY:x<>y) by (intro O;subst y;apply (H x);auto).
 assert (XZ:x<>z) by (intro O;subst z;apply (H x);auto).
 assert (YZ:y<>z) by (intro O;subst z;apply (H y);auto).
 assert (M:forall r i j,In r F -> SetEq (inter r V) t -> ~In i V -> ~In j V ->
   i<>j -> In i r -> In j r -> present F (t++[i;j])).
 { intros r i j W O Ui Uj D1 Ai Aj;exists r;split;auto.
   apply Subset_eq_length_SetEq.
   - apply cat_nodup;auto;[clear -D1;repeat constructor;cbn [In];intuition congruence|].
     intros u W1 W2;apply T in W1;destruct W2 as [<-|[<-|[]]];tauto.
   - apply incl_app;[apply K,O|intros u [<-|[<-|[]]];auto].
   - rewrite app_length,L,(proj1 (member_size _ _ U _ W));cbn;lia. }
 exists [x;y;z];split;[clear -XY XZ YZ;repeat constructor;cbn [In];intuition congruence|].
 split;auto;split;[intros u W [<-|[<-|[<-|[]]]];tauto|].
 intros u v [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]] D1;try contradiction;
 [apply (M b)|apply (M a)|apply (M b)|apply (M c)|apply (M a)|apply (M c)];auto.
Qed.

Definition triple_limit c k :=
 forall F g, length F=69 ->
 numbered_for (QuadBase.excluded c) F g (seq 0 (QuadBase.prefix c)) (QuadBase.planted c) ->
 forall P, NoDup P -> incl P (two_cells c) ->
 (forall t, In t P ->
   triple_cell F (rmap g (seq 0 (QuadBase.prefix c))) (rmap g t)) -> length P<k.
Definition cells_inside c :=
 forallb (fun t=>cg_nodupb t &&
              existsb (fun p=>containsb t p) (QuadBase.planted c)) (two_cells c).

Theorem inside_limit c k : cells_inside c=true -> triangle_limit c k -> triple_limit c k.
Proof.
 intros I H F g M K P N T A. apply (H _ _ M K _ N T).
 intros t Y. pose proof (T t Y) as D.
 unfold cells_inside in I;rewrite forallb_forall in I.
 specialize (I _ D);apply andb_true_iff in I as (J&R).
 apply existsb_exists in R as (p&Q&B). apply containsb_true_iff in B.
 apply filter_In in D as (_&L);apply Nat.eqb_eq in L.
 destruct K as (U&_&_&(h&G)&K).
 destruct (K _ Q) as (_&O&s&S&E).
 apply (triple_forces_triangle _ _ _ s U);[apply (rmap_NoDup _ _ G),nodupb_NoDup,J|
  unfold rmap;rewrite map_length;auto|auto| | |apply A,Y].
 - intros x X;apply (proj2 E),in_rmap_iff in X as (i&R&->);apply in_map,O,R.
 - intros x X;apply (proj1 E);apply in_rmap_iff in X as (i&R&->);apply in_map,B,R.
Qed.
