Require Export QuadBase FourExtras.
Import ListNotations. Local Open Scope nat_scope.

Definition side4 L q := match L with
 | [a;b;c;d;e] =>
   negb (seedb L q) &&
   ((disjointb a q && disjointb b q) || (disjointb b q && disjointb c q) ||
    (disjointb c q && disjointb d q))
 | _=>false end.
Definition square4 L := match L with
 | [a;b;c;d;e] => disjointb a c && disjointb b d && disjointb c e &&
    disjointb d a && disjointb e b
 | _=>false end.
Definition narrow c := filter (side4 (planted c)) (QuadBase.traces c).
Definition full4 c := filter (fun q=>length q=?4) (widen (prefix c) 4 (narrow c)).

Lemma plant_disjoint g h p q a b : (forall i,h (g i)=i) ->
 SetEq (rmap g p) a -> SetEq (rmap g q) b -> disjointb p q=true -> Disjoint a b.
Proof.
 intros J E K T x A B. apply disjointb_correct in T.
 apply (proj2 E),in_rmap_iff in A as (i&I&->).
 apply (proj2 K),(proj1 (image g h q i J)) in B. exact (T i I B).
Qed.
Lemma miss_project g p W r a : SetEq (rmap g p) a ->
 Disjoint a r -> disjointb p (pull g r W)=true.
Proof.
 intros E T. apply disjointb_correct;intros i I Q;apply ipull in Q.
 apply (T (g i));[apply (proj1 E),in_map,I|tauto].
Qed.
Lemma pull_inside g r W : Subset (rmap g (pull g r W)) r.
Proof. intros z X;apply in_rmap_iff in X as (i&I&->);apply ipull in I;tauto. Qed.

Lemma no_seed_hit F g r W p a : Regular 4 F -> In r F -> In a F ->
 SetEq (rmap g p) a -> pull g r W=p -> r=a.
Proof.
 intros U R A E D. apply (@SetNoDup_setEq_eq F);[apply U|auto|auto|apply SetEq_sym].
 apply Subset_eq_length_SetEq;[apply (member_size _ _ U _ A)| |].
 - intros z I;apply (proj2 E) in I;subst p;apply (pull_inside g _ W);auto.
 - rewrite (proj1 (member_size _ _ U _ A)),(proj1 (member_size _ _ U _ R));auto.
Qed.

Lemma pick_rows c F g : ready c -> length F=69 ->
 numbered_for (excluded c) F g (seq 0 (prefix c)) (planted c) ->
 square4 (planted c)=true ->
 exists R, NoDup R /\ length R=4 /\ incl R F /\
 forall r, In r R -> In (pull g r (seq 0 (prefix c))) (narrow c).
Proof.
 intros V M K P.
 assert (Y:forall r, In r F -> In (pull g r (seq 0 (prefix c))) (QuadBase.traces c)).
 { intros r R;apply (traces_in c F g (seq 0 (prefix c)) [] _ V M);[rewrite app_nil_r;auto|auto]. }
 unfold narrow. destruct K as (U&_&_&(h&J)&K).
 destruct (planted c) as [|p [|q [|s [|t [|u [|v l]]]]]];try discriminate.
 cbn [square4] in P. rewrite !andb_true_iff in P. destruct P as ((((P1&P2)&P3)&P4)&P5).
 destruct (K p ltac:(simpl;tauto)) as (_&_&a&A&EA).
 destruct (K q ltac:(simpl;tauto)) as (_&_&b&B&EB).
 destruct (K s ltac:(simpl;tauto)) as (_&_&d&C&EC).
 destruct (K t ltac:(simpl;tauto)) as (_&_&e&D&ED).
 destruct (K u ltac:(simpl;tauto)) as (_&_&f&E&EE).
 assert (Q:circuit F a b d e f).
 { split;[intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];auto|].
   repeat split; eapply plant_disjoint; eauto. }
 set (T:=filter (common_extra a b d e f) F).
 assert (N:NoDup T) by (apply NoDup_filter,simple,U).
 pose proof (four_extras _ _ _ _ _ _ U M Q (floor19 _ U M)) as Z;fold T in Z.
 exists (firstn 4 T). split;[apply (NoDup_app_remove_r _ (skipn 4 T));rewrite firstn_skipn;auto|split;[rewrite firstn_length;lia|]].
 assert (X:incl (firstn 4 T) T).
 { intros z I;rewrite <- (firstn_skipn 4 T);apply in_or_app;auto. }
 split;[intros r I;apply X,filter_In in I;tauto|].
 intros r I;apply X,filter_In in I as (R&I). apply filter_In;split;auto.
 destruct (extra_misses _ _ _ _ _ _ _ U Q R I) as (O&H).
 cbn [side4];apply andb_true_iff;split.
 - apply negb_true_iff,Bool.not_true_iff_false;rewrite seedb_spec;intro L.
   destruct L as [L|[L|[L|[L|[L|[]]]]]];symmetry in L;exfalso;apply O;
     [left|right;left|right;right;left|right;right;right;left|right;right;right;right;left];
     symmetry;eapply no_seed_hit; eauto.
 - rewrite !orb_true_iff,!andb_true_iff. destruct H as [[X1 X2]|[[X1 X2]|[X1 X2]]].
   + left;left;split;[apply (miss_project _ _ _ _ _ EA)|apply (miss_project _ _ _ _ _ EB)];auto.
   + left;right;split;[apply (miss_project _ _ _ _ _ EB)|apply (miss_project _ _ _ _ _ EC)];auto.
   + right;split;[apply (miss_project _ _ _ _ _ EC)|apply (miss_project _ _ _ _ _ ED)];auto.
Qed.

Lemma private_one F g H r : Regular 4 F -> In r F -> label6 H g ->
 3<=length (pull g r (seq 0 (length H))) -> length (setminus r H)<=1.
Proof.
 intros U I G D. pose proof (numbers6 _ _ G) as E.
 destruct G as [(h&J) _].
 set (q:=pull g r (seq 0 (length H))) in *.
 assert (S:incl (rmap g q) (inter r H)).
 { intros x X;apply in_inter_iff;split;[eapply pull_inside;exact X|].
   rewrite <- E. apply in_rmap_iff in X as (i&P&->);apply ipull in P;apply in_map;tauto. }
 assert (N:NoDup (rmap g q)) by (apply (rmap_NoDup _ _ J),NoDup_filter,seq_NoDup).
 pose proof (NoDup_incl_length N S).
 unfold rmap in H0;rewrite map_length in H0.
 pose proof (split_len r H);pose proof (proj1 (member_size _ _ U _ I));lia.
Qed.

Lemma private_list H R : (forall r,In r R -> length (setminus r H)<=1) ->
 exists X, NoDup X /\ Disjoint H X /\ length X<=length R /\
 forall r, In r R -> incl r (H++X).
Proof.
 intro P. set (A:=flat_map (fun r=>setminus r H) R).
 exists (nodup Nat.eq_dec A).
 assert (Y:forall i, In i (nodup Nat.eq_dec A) <->
                 exists r, In r R /\ In i r /\ ~In i H).
 { intro i;rewrite nodup_In. unfold A;rewrite in_flat_map.
   split;intros (r&I&J);exists r;rewrite in_setminus_iff in *;tauto. }
 split;[apply NoDup_nodup|]. split.
 - intros i I J;apply Y in J as (r&T&B&L);auto.
 - split.
   + apply Nat.le_trans with (length A).
     * apply NoDup_incl_length;[apply NoDup_nodup|intros i I;rewrite nodup_In in I;auto].
     * unfold A;clear Y A. induction R as [|r R IH];[simpl;lia|].
       cbn [flat_map length]. rewrite app_length. pose proof (P r (or_introl eq_refl)).
       specialize (IH (fun a Q=>P a (or_intror Q)));lia.
   + intros r I i J;apply in_or_app. destruct (in_dec_nat i H);auto.
     right;apply Y;exists r;auto.
Qed.

Lemma four_labels c F g R : ready c -> numbered_for (excluded c) F g (seq 0 (prefix c)) (planted c) ->
 incl R F -> length R=4 ->
 (forall r, In r R -> In (pull g r (seq 0 (prefix c))) (narrow c)) ->
 forallb (fun q=>3<=?length q) (narrow c)=true ->
 exists f, numbered_for (excluded c) F f (seq 0 (prefix c+4)) (planted c) /\
 forall r, In r R ->
 let q:=pull f r (seq 0 (prefix c+4)) in In q (full4 c) /\ SetEq (rmap f q) r.
Proof.
 intros A (U&N&NW&(h&G)&S) I D T P. rewrite forallb_forall in P.
 destruct (as_label g (prefix c) (ex_intro _ h G)) as (H&E&B).
 assert (Y:forall r,In r R -> length (setminus r H)<=1).
 { intros r J;apply (private_one _ _ _ _ U (I _ J) B);rewrite E;apply Nat.leb_le,P,T,J. }
 destruct (private_list _ _ Y) as (X&NX&DX&LX&V).
 assert (NH:NoDup H) by (rewrite <- (numbers6 _ _ B);apply (rmap_NoDup _ _ G),seq_NoDup).
 destruct (number6 _ (cat_nodup _ _ NH NX DX)) as (f&C).
 pose proof (sub_numbers6 _ _ _ _ B C) as O;rewrite E in O.
 exists f;split.
 - split;auto;split;auto;split;[apply seq_NoDup|split;[apply C|]].
   intros p Q;destruct (S _ Q) as (M&W&K). split;auto;split.
   + rewrite seq_app;apply incl_appl,W.
   + assert (rmap f p=rmap g p) by (apply map_ext_in;intros i J;apply O,W,J).
     rewrite H0;auto.
 - intros r J q.
   assert (K:incl r (rmap f (seq 0 (prefix c+4)))).
   { intros x Z;pose proof (V _ J _ Z) as B1. rewrite <- (numbers6 _ _ C) in B1.
     apply in_rmap_iff in B1 as (i&L&->);apply in_map. apply in_seq in L.
     rewrite app_length in L;apply in_seq;lia. }
   destruct (member_size _ _ U _ (I _ J)) as (L&W).
   destruct (proj1 C) as (k&M).
   assert (Q:length q=4) by (unfold q;rewrite (pull_size _ _ _ _ M (seq_NoDup _ _) W K);auto).
   split.
   + apply filter_In;split;[|apply Nat.eqb_eq,Q].
     assert (Z:pull f r (seq 0 (prefix c))=pull g r (seq 0 (prefix c))).
     { unfold pull;apply filter_ext_in;intros i II;rewrite O;auto. }
     unfold q,pull in Q |- *;rewrite seq_app,filter_app in Q |- *.
     apply in_flat_map. exists (pull f r (seq 0 (prefix c)));split;[rewrite Z;auto|].
     apply in_map,filter_in_subs_le. rewrite app_length in Q;unfold pull;cbn [Nat.add] in *;lia.
   + apply Subset_eq_length_SetEq.
     * apply (rmap_NoDup _ _ M),NoDup_filter,seq_NoDup.
     * apply pull_inside.
     * unfold rmap;rewrite map_length;lia.
Qed.

(** Take four different indices of the explicit domain. Ordering by that
    domain avoids any quotient of families by permutations of rows. *)
Fixpoint choose_rows k (A:Family) : list Family :=
 match k,A with
 | 0,_=>[[]] | S _,[]=>[]
 | S j,x::l=>map (cons x) (choose_rows j l) ++ choose_rows k l end.
Lemma select_four (P A:Family) : NoDup P -> length P=4 -> incl P A ->
 exists T, In T (choose_rows 4 A) /\ incl T P.
Proof.
 intros N E I.
 set (p:=seedb P). assert (K:incl P (filter p A)).
 { intros x X;apply filter_In;split;auto;apply seedb_spec,X. }
 assert (V:4<=length (filter p A)) by (rewrite <- E;apply NoDup_incl_length;auto).
 assert (Z:forall k l,length (filter p l)>=k -> exists T, In T (choose_rows k l) /\ incl T P).
 { intros k l;revert k;induction l as [|x l IH];intros k D.
   - cbn in D;assert (k=0) by lia;subst;exists [];split;[left;auto|intros r []].
   - destruct k as [|k];[exists [];split;[left;auto|intros r []]|].
     cbn [filter] in D;cbn [choose_rows]. destruct (p x) eqn:J.
     + cbn [length] in D;destruct (IH k ltac:(lia)) as (T&Y&W).
       exists (x::T);split;[apply in_or_app;left;apply in_map,Y|].
       intros r [<-|R];[apply seedb_spec,J|apply W,R].
     + destruct (IH _ D) as (T&Y&W);exists T;split;[apply in_or_app;right;auto|auto]. }
 apply Z,V.
Qed.

Definition quartet_cases c := choose_rows 4 (full4 c).
Theorem four_coverage c :
 ready c -> square4 (planted c)=true ->
 forallb (fun q=>3<=?length q) (narrow c)=true ->
 (forall T, In T (quartet_cases c) -> denied (excluded c) (planted c++T)) ->
 denied (excluded c) (planted c).
Proof.
 intros A V J D F g W M K.
 pose proof (set_range _ _ _ _ _ _ K (proj1 A)) as B.
 destruct (pick_rows _ _ _ A M B V) as (R&N&L&I&H).
 destruct (four_labels _ _ _ _ A B I L H J) as (f&G&Y).
 set (q:=fun r=>pull f r (seq 0 (prefix c+4))).
 assert (P:NoDup (map q R)).
 { assert (Z:forall r s,In r R -> In s R -> q r=q s -> r=s).
   { intros r s X T E;apply (@SetNoDup_setEq_eq F);[apply K|auto|auto|].
     change (pull f r (seq 0 (prefix c+4))=pull f s (seq 0 (prefix c+4))) in E.
     pose proof (proj2 (Y _ X)) as C;rewrite E in C.
     eapply SetEq_trans;[apply SetEq_sym,C|apply (proj2 (Y _ T))]. }
   clear -N Z. induction N;[constructor|cbn;constructor].
   - intro U;apply in_map_iff in U as (a&E&O);apply H;rewrite <- (Z a x);simpl;auto.
   - apply IHN;intros;apply Z;simpl;auto. }
 assert (O:incl (map q R) (full4 c)).
 { intros x X;apply in_map_iff in X as (r&<-&O);apply (proj1 (Y _ O)). }
 destruct (select_four _ _ P ltac:(rewrite map_length;auto) O) as (T&T1&T2).
 apply (D _ T1 F f (seq 0 (prefix c+4)) M).
 destruct G as (U&C&S&Z&Q);split;auto;split;auto;split;auto;split;auto.
 intros t X;apply in_app_iff in X as [X|X];auto.
 apply T2,in_map_iff in X as (r&<-&R1). split;[apply NoDup_filter,S|].
 split;[intros z Z1;apply ipull in Z1;tauto|].
 exists r;split;[apply I,R1|apply (proj2 (Y _ R1))].
Qed.
