(** An exterior triangle in a cell with visible part t consists of all
    three rows t+xy, t+xz, t+yz. Supports of different triangles may
    intersect arbitrarily. *)
Require Export QuadMatch.
Import ListNotations. Local Open Scope nat_scope.

Definition tri_at F V t :=
 exists S:row, NoDup S /\ length S=3 /\ Disjoint V S /\
 forall x y, In x S -> In y S -> x<>y -> present F (t++[x;y]).
Definition two_cells c := filter (fun t=>length t=?2) (QuadBase.traces c).
Definition hits_tri F g n t := tri_at F (rmap g (seq 0 n)) (rmap g t).
Definition tri_rows (t p:row) := match p with
 | [i;j;k] => [t++[i;j];t++[i;k];t++[j;k]]
 | _ => [] end.
Fixpoint glue_tri n m (T:Family) : list Family :=
 match T with
 | []=>[[]]
 | t::l=>flat_map (fun p=>let z:=3-length p in
       map (app (tri_rows t (p++seq m z))) (glue_tri n (m+z) l))
       (subs_le 3 (seq n (m-n)))
 end.
Definition tri_cases c k :=
 flat_map (glue_tri (prefix c) (prefix c)) (choose_rows k (two_cells c)).

Lemma tri_extend H g n S : label6 H g -> n<=length H -> NoDup S -> length S=3 ->
 Disjoint (rmap g (seq 0 n)) S ->
 exists X f p, label6 (H++X) f /\ In p (subs_le 3 (seq n (length H-n))) /\
 length X=3-length p /\
 let q:=p++seq (length H) (length X) in
 NoDup q /\ length q=3 /\ incl q (seq n (length (H++X)-n)) /\
 incl (rmap f q) S.
Proof.
 intros G N D L B. destruct (proj1 G) as (h&J).
 pose proof (numbers6 _ _ G) as E.
 assert (A:NoDup H) by (rewrite <- E;apply (rmap_NoDup _ _ J),seq_NoDup).
 set (X:=setminus S H).
 assert (I:NoDup (H++X)).
 { apply cat_nodup;auto;[apply NoDup_filter,D|].
   intros x Y Z;apply in_setminus_iff in Z;tauto. }
 destruct (number6 _ I) as (f&C). destruct (proj1 C) as (u&K).
 pose proof (sub_numbers6 _ _ _ _ G C) as Z.
 assert (O:rmap f (seq (length H) (length X))=X).
 { pose proof (numbers6 _ _ C) as O;rewrite app_length,seq_app in O.
   unfold rmap in O;rewrite map_app in O.
   replace (map f (seq 0 (length H))) with H in O.
   - apply app_inv_head in O;exact O.
   - transitivity (rmap g (seq 0 (length H)));[symmetry;auto|].
     symmetry;apply map_ext_in,Z. }
 set (p:=pull g S (seq n (length H-n))).
 set (q:=p++seq (length H) (length X)).
 assert (Q:NoDup q).
 { apply cat_nodup;[apply NoDup_filter,seq_NoDup|apply seq_NoDup|].
   intros i P W;apply ipull in P as (P&_);apply in_seq in P,W;lia. }
 assert (T:SetEq (rmap f q) S).
 { unfold q,rmap;rewrite map_app;fold (rmap f (seq (length H) (length X)));rewrite O.
   apply equiv;intro x;rewrite in_app_iff;unfold X;rewrite in_setminus_iff.
   fold (rmap f p). rewrite in_rmap_iff;split.
   - intros [(i&P&->)|R];[|tauto]. apply ipull in P as (P&R).
     rewrite Z;[auto|apply in_seq in P;apply in_seq;lia].
   - intro R;destruct (in_dec_nat x H) as [Y|Y];[left|tauto].
     rewrite <- E in Y;apply in_rmap_iff in Y as (i&Y&->).
     exists i;split;[|symmetry;apply Z,Y]. apply ipull;split;auto.
     assert (~In i (seq 0 n)) by (intro W;apply (B (g i));[apply in_map,W|auto]).
     apply in_seq in Y;rewrite in_seq in H0;apply in_seq;lia. }
 assert (M:length q=3).
 { pose proof (same_len _ _ (rmap_NoDup _ _ K _ Q) D (proj1 (equiv _ _) T)) as R.
   unfold rmap in R;rewrite map_length in R;lia. }
 exists X,f,p;split;auto. pose proof M as R;unfold q in R;rewrite app_length,seq_length in R.
 split;[apply filter_in_subs_le;change (length p<=3);lia|split;[lia|]].
 fold q;split;auto;split;auto;split;[|apply T].
 intros i W;apply in_app_iff in W;apply in_seq;rewrite app_length.
 destruct W as [W|W];[apply ipull in W as (W&_)|];apply in_seq in W;lia.
Qed.

Lemma tri_plant F f S t n m q : NoDup t -> incl t (seq 0 n) ->
 NoDup q -> length q=3 -> incl q (seq n (m-n)) -> incl (rmap f q) S ->
 (exists h,forall i,h (f i)=i) -> n<=m ->
 (forall x y, In x S -> In y S -> x<>y -> present F (rmap f t++[x;y])) ->
 forall r, In r (tri_rows t q) -> NoDup r /\ incl r (seq 0 m) /\ present F (rmap f r).
Proof.
 intros D T N L I J (h&G) B P.
 assert (R:forall i j, In i q -> In j q -> i<>j ->
     NoDup (t++[i;j]) /\ incl (t++[i;j]) (seq 0 m) /\ present F (rmap f (t++[i;j]))).
 { intros i j A C X. pose proof (I i A) as Y;pose proof (I j C) as Z.
   apply in_seq in Y,Z. split.
   - apply cat_nodup;auto;[repeat constructor;simpl;intuition congruence|].
     intros k K U;apply T,in_seq in K;destruct U as [<-|[<-|[]]];lia.
   - split.
     + intros k K;apply in_seq;apply in_app_iff in K as [K|K].
       * apply T,in_seq in K;lia.
       * destruct K as [<-|[<-|[]]];lia.
     + unfold rmap;rewrite map_app;apply P;[apply J,in_map,A|apply J,in_map,C|].
       intro E;apply X;exact (relabel_inj _ _ G _ _ E). }
 destruct q as [|i [|j [|k [|x l]]]];try discriminate.
 inversion N as [|? ? A M];subst. inversion M as [|? ? C Y];subst.
 intros r [<-|[<-|[<-|[]]]];apply R;clear -A C;cbn in A,C |- *;intuition congruence.
Qed.

Lemma glue_sound avoid n T :
 forall F g H L, label6 H g -> n<=length H ->
 numbered_for avoid F g (seq 0 (length H)) L ->
 (forall t, In t T -> NoDup t /\ incl t (seq 0 n) /\ hits_tri F g n t) ->
 length F=69 ->
 (forall group, In group (glue_tri n (length H) T) -> denied avoid (L++group)) -> False.
Proof.
 induction T as [|t T IH];intros F g H L G B K A M R.
 - specialize (R [] (or_introl eq_refl));rewrite app_nil_r in R;eapply R;eauto.
 - destruct (A _ (or_introl eq_refl)) as (D&I&S&NS&LS&DS&P).
   destruct (tri_extend _ _ _ _ G B NS LS DS) as (X&f&p&C&Y&Z&U).
   cbn zeta in U. set (q:=p++seq (length H) (length X)) in *.
   destruct U as (N&Q&J&E).
   assert (W:forall r,incl r (seq 0 (length H)) -> rmap f r=rmap g r).
   { intros r V;apply map_ext_in;intros i O;apply (sub_numbers6 _ _ _ _ G C),V,O. }
   assert (W':forall r,incl r (seq 0 n) -> rmap f r=rmap g r).
   { intros r V;apply W;intros i O;apply V,in_seq in O;apply in_seq;lia. }
   apply (IH F f (H++X) (L++tri_rows t q) C);[rewrite app_length;lia| | |auto|].
   + destruct K as (U&O&_&_&K);split;auto;split;auto;split;[apply seq_NoDup|split;[apply C|]].
     intros r V;apply in_app_iff in V as [V|V].
     * destruct (K _ V) as (H1&H2&H3);rewrite W by auto;split;auto;split;auto.
       rewrite app_length,seq_app;apply incl_appl,H2.
     * apply (tri_plant F f S t n _ q D I N Q J E (proj1 C));auto.
       -- rewrite app_length;lia.
       -- rewrite W' by auto;exact P.
   + intros r V;destruct (A r (or_intror V)) as (Dr&Ir&H1).
     split;auto;split;auto;unfold hits_tri;rewrite W',W' by auto using incl_refl;auto.
   + intros group V;rewrite <- app_assoc;apply R;cbn [glue_tri].
     apply in_flat_map;exists p;split;auto;rewrite <- Z. apply in_map.
     rewrite app_length in V;exact V.
Qed.

Definition triangle_limit c k :=
 forall F g, length F=69 ->
 numbered_for (excluded c) F g (seq 0 (prefix c)) (planted c) ->
 forall P, NoDup P -> incl P (two_cells c) ->
 (forall t, In t P -> hits_tri F g (prefix c) t) -> length P<k.

Lemma tri_choose A P k : NoDup P -> incl P A -> k<=length P ->
 exists T, In T (choose_rows k A) /\ incl T P.
Proof.
 intros N I H. set (p:=seedb P).
 assert (K:incl P (filter p A)).
 { intros x X;apply filter_In;split;auto;apply seedb_spec,X. }
 assert (V:k<=length (filter p A)) by (eapply Nat.le_trans;[exact H|apply NoDup_incl_length;auto]).
 clear H N I K;revert k V;induction A as [|x l IH];intros k V.
 - cbn in V;assert (k=0) by lia;subst;exists [];split;[left;auto|intros r []].
 - destruct k as [|k];[exists [];split;[left;auto|intros r []]|].
   cbn [filter] in V;cbn [choose_rows]. destruct (p x) eqn:J.
   + cbn [length] in V. destruct (IH k ltac:(lia)) as (T&Y&W).
     exists (x::T);split;[apply in_or_app;left;apply in_map,Y|].
     intros r [<-|R];[apply seedb_spec,J|apply W,R].
   + destruct (IH _ V) as (T&Y&W);exists T;split;[apply in_or_app;right;auto|auto].
Qed.

Definition tri_inputs c :=
 forallb (fun t=>cg_nodupb t && containsb t (seq 0 (prefix c))) (two_cells c).

Definition check_tri c k db perms words :=
 sweep4 (fun g=>replay4 (excluded c) db perms (planted c++g)) (tri_cases c k) words.

Theorem finish_tri c k db perms words :
 tri_inputs c=true ->
 check_tri c k db perms words=true ->
 denials (excluded c) db -> triangle_limit c k.
Proof.
 intros B J D F g M K P N I A. apply Nat.lt_nge;intro H.
 destruct (tri_choose _ _ _ N I H) as (T&Y&O).
 destruct (as_label g (prefix c) (proj1 (proj2 (proj2 (proj2 K))))) as (V&E&G).
 apply (glue_sound (excluded c) (prefix c) T F g V (planted c) G);try rewrite E;auto.
 - intros t W. apply O in W;specialize (A _ W);apply I in W.
   unfold tri_inputs in B;rewrite forallb_forall in B;specialize (B _ W).
   apply andb_true_iff in B as (Q&R);split;[apply nodupb_NoDup,Q|].
   split;[apply containsb_true_iff,R|auto].
 - intros group R. assert (X:In group (tri_cases c k)).
   { apply in_flat_map;exists T;auto. }
   destruct (sweep4_spec _ _ _ J _ X) as (z&Z);exact (replay4_sound _ _ _ _ _ D Z).
Qed.
