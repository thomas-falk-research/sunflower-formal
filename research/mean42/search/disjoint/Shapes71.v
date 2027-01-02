(** Transfer the 86 shapes to order 71 at score 46. *)
Require Export Groups71 SeventyOne Cap46.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem paired_at71 F R a b c d : Regular 4 F -> In R F -> 71<=length F ->
 length (Meeting R F)=46 -> Frame R a b c d -> 9<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 need47 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 False.
Proof.
 intros U I L M H X Y Z O.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 assert (Da:large F R a) by (unfold large;auto).
 assert (Db:large F R b) by (unfold large;split;[exact U|];split;[auto|];split;[auto|lia]).
 destruct (named_large49 _ _ _ Da) as (g&h&G&Xa).
 destruct (named_large49 _ _ _ Db) as (u&v&W&Xb).
 set (i:=10<=?s F R a) in *. set (j:=10<=?s F R b) in *.
 assert (D:i=true -> j=true) by (unfold i,j;rewrite !Nat.leb_le;lia).
 assert (S:matching49 (overlap49 h u)).
 { apply overlap_matching49.
   - intros x y J. apply (f_equal g) in J;rewrite !(proj1 (proj2 G)) in J;exact J.
   - intros x y J. apply (f_equal v) in J;rewrite !(proj1 W) in J;exact J. }
 destruct (ready_all47 i j D _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2&C3).
 pose proof (assembled49 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G W P1 Q1 E C1) as J.

 assert (N:34+overhead49 i j <= length (rest49 F a b)).
 { pose proof (rest_partition49 _ _ _ _ _ H F).
   pose proof (meeting_disjoint_partition R F).
   unfold miss in *. rewrite Xa,Xb in O.
   assert (Q:need47 (nine_ten49 i) (nine_ten49 j)=11+2*overhead49 i j)
    by (destruct i,j;reflexivity).
   rewrite Q in O;lia. }
 exact (reject47 _ _ _ _ _ _ _ _ _ _ _ _ U I ltac:(lia) H X O N J Xa Xb C2 C3).
Qed.

Theorem two_groups71 F R a b c d : Regular 4 F -> length F=71 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 7<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 ((s F R a+s F R b=17 /\ 15<=s F R c+s F R d+pair F R c d /\ 1<=pair F R c d) \/
  (s F R a+s F R b=18 /\ 14<=s F R c+s F R d+pair F R c d)) -> False.
Proof.
 intros U N I M H X Y Z V.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg a F U) (link_in _ _ _ I A)))
   as (K&CK&(g&h&G)&Ea).
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg b F U) (link_in _ _ _ I B)))
   as (L&CL&(u&v&W)&Eb).
 change (length K=s F R a) in Ea. change (length L=s F R b) in Eb.
 destruct (identify73 _ _ CK CL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (i&j&J&->&->).
 destruct (indices73 _ _ J) as (VI&VJ&WJ).
 assert (S:matching73 i (overlap73 i h u)).
 { apply overlap_matching73.
   - intros x y D. apply (f_equal g) in D;rewrite !(proj1 (proj2 G)) in D;exact D.
   - intros x y D. apply (f_equal v) in D;rewrite !(proj1 W) in D;exact D. }
 destruct (all_at72 i j J _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2&C3).
 pose proof (assembled73 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VI VJ WJ G W P1 Q1 E C1) as T.
 pose proof (rest_partition49 _ _ _ _ _ H F).
 pose proof (meeting_disjoint_partition R F). unfold miss in *.
 refine (reject_at72 _ _ _ _ _ _ _ _ _ _ _ _ U I H X _ _ _ T C2 C3).
 all:unfold target73,total_at72,slim73;destruct (Nat.eqb_spec (length (pick73 i)+length (pick73 j)) 17);lia.
Qed.


Section Fixed.
Variables (F:Family) (R:list nat).
Hypotheses (Reg:Regular 4 F) (I0:In R F) (Order:length F=71) (Score:length (Meeting R F)=46).
Lemma find_here71 : finds_pair46 F R (either two_big47
 (either (fun a b c d p=>demands47 c d a b (Profiles.v p)) match46)).
Proof.
 intros a b c d H E. unfold either in E. rewrite !orb_true_iff in E.
 destruct E as [E|[E|E]].
 - unfold two_big47 in E. rewrite !andb_true_iff,!Nat.leb_le in E.
   cbn [ps Profiles.v] in E. exfalso.
   apply (paired_at71 _ _ _ _ _ _ Reg I0 ltac:(lia) Score H);tauto.
 - unfold demands47 in E.
   rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Nat.eqb_eq,!Nat.leb_le in E.
   cbn [ps Profiles.v] in E. exfalso.
   apply (two_groups71 _ _ _ _ _ _ Reg Order I0 Score H);tauto.
 - exists a,b,c,d. split;auto.
   unfold match46 in E. destruct ((_<=?_) && (_<=?_) && (_<=?_)) eqn:G in E;[|discriminate].
   apply existsb_exists in E as ([L p]&I&X).
   apply andb_true_iff in X as [T Q]. apply eq6_sound49 in Q.
   cbn [fst snd] in T,Q. unfold list_eq_dec49 in T;destruct (list_eq_dec _ _ _);try discriminate.
   subst L p;exact I.
Qed.


Theorem shape_at71 : named46 F R.
Proof.
 pose proof Reg as U. pose proof I0 as I.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L N K) as (J&M&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 apply (find_pair46_orders F R _ find_here71 _ _ _ _ H).
 destruct (policy46 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)) eqn:Y;auto.
 exfalso. assert (D:length (Meeting R F)<=45).
 { rewrite E. apply (score_sound _ _ _ _ sizes_table46 _ _ _ _ _ _ _ J M W A);[| | | |exact Y].
   all: destruct O as (M1&M2&M3&M4);frame_split H;
     rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto. }
 lia.
Qed.
End Fixed.
