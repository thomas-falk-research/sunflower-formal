Require Export Band.
Import ListNotations. Local Open Scope nat_scope.
Lemma codegree F R a b c d : Frame R a b c d ->
  length (starF b (starF a F))=ct F R R+pair F R a b+ht F R c+ht F R d.
Proof.
 intro H. destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&P).
 assert (U:In a R) by (apply P;auto). assert (V:In b R) by (apply P;auto).
 assert (W:In c R) by (apply P;auto). assert (X:In d R) by (apply P;auto).
 assert (M:forall x, In x R -> memb x R=true) by (intros;apply memb_true_iff;auto).
 unfold ht,high,pair.
 induction F as [|A F IH];[auto|].
 assert (S:length (starF b (starF a (A::F)))=bit (memb a A && memb b A)+length (starF b (starF a F))).
 { unfold starF. cbn [filter]. destruct (memb a A);cbn [filter length bit andb];
   destruct (memb b A) eqn:G;auto. }
 rewrite S,IH.
 repeat match goal with |- context [length (cell ?f ?r ?t)] => fold (ct f r t) end.
 repeat rewrite cnt_cons.
 rewrite !(face4 _ _ _ _ _ _ A H) by
  (first [apply Subset_refl|unfold strip;intros z I;apply in_setminus_iff in I;tauto|
   intros z I;simpl in I;intuition subst;auto]).
 rewrite !(mstrip _ _ _ U),!(mstrip _ _ _ V),!(mstrip _ _ _ W),!(mstrip _ _ _ X).
 rewrite (M a U),(M b V),(M c W),(M d X).
 assert (D:forall i j L, memb i (j::L) = (Nat.eqb i j || memb i L)).
 { intros i j L. apply boolProp;rewrite memb_true_iff,orb_true_iff,Nat.eqb_eq,memb_true_iff. simpl;intuition congruence. }
 rewrite !D.
 assert (N:forall i,memb i []=false) by (intro;apply memb_false_iff;simpl;auto). rewrite !N.
 repeat match goal with
 | |- context [Nat.eqb ?x ?x] => rewrite (Nat.eqb_refl x)
 | |- context [Nat.eqb ?x ?y] => let E:=fresh in assert (E:Nat.eqb x y=false) by (apply Nat.eqb_neq;congruence);rewrite E;clear E
 end.
 destruct (memb a A),(memb b A),(memb c A),(memb d A);
 cbv [Bool.eqb negb andb orb bit]; lia.
Qed.
Lemma pick_frame F R a b : Regular 4 F -> In R F -> In a R -> In b R -> a<>b ->
 exists c d,Frame R a b c d.
Proof.
 intros U I A B D. destruct (member_size _ _ U _ I) as (L&N).
 destruct (in_split _ _ A) as (G&H&E). assert (P:Permutation R (a::(G++H))) by (rewrite E;apply Permutation_sym,Permutation_middle).
 apply (Permutation_in _ P) in B. destruct B as [T|T];[contradiction|].
 destruct (in_split _ _ T) as (J&K&Q).
 assert (V:Permutation R (a::b::(J++K))).
 { eapply Permutation_trans;[exact P|]. apply perm_skip. rewrite Q. apply Permutation_sym,Permutation_middle. }
 pose proof (Permutation_length V) as C. destruct (J++K) as [|c [|d [|z P0]]];try (cbn in C;lia).
 exists c,d. split;[exact (Permutation_NoDup V N)|].
 split;intros z M;[eapply Permutation_in;[exact V|auto]|eapply Permutation_in;[apply Permutation_sym;exact V|auto]].
Qed.
Lemma low_peak_six F x : Regular 4 F -> 19<=length (starF x F) -> mx F x<=6 ->
 forall y, In y (points (Lx x F)) -> deg (Lx x F) y=6%Z.
Proof.
 intros U D E y J. apply in_points in J as (A&J&Y). rewrite Lx_eq in J.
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
Theorem peak19 F R x : Regular 4 F -> In R F -> In x R -> 19<=length (starF x F) ->
 marked F R x=true /\ 9<=k F R x.
Proof.
 intros U I X H. pose proof (local_link _ _ _ U I X) as (S&M&_).
 pose proof (at_most _ _ (Lx_reg _ _ U) (link_in _ _ _ I X)) as B.
 change (s F R x<=10) in B. pose proof (dec_sum (strip x R) (Lx x F)) as W.
 change (s F R x + k F R x =length (Lx x F)) in W. rewrite Lx_eq,map_length in W.
 split;[|lia]. unfold marked. apply orb_true_iff;left. apply Nat.leb_le.
 destruct (le_lt_dec 7 (mx F x));[lia|]. exfalso.
 pose proof (point_limit _ _ _ U I X).
 pose proof (tally_const _ _ _ (low_peak_six _ _ U H ltac:(lia))) as T.
 rewrite (incidence_budget _ _ (Lx_reg x F U)) in T. unfold mass in T. rewrite Lx_eq,map_length in T at 1. lia.
Qed.
Print Assumptions peak19.
