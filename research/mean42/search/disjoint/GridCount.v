Require Export Grid.
Import ListNotations. Local Open Scope nat_scope.
Lemma ripe_small F H G c x B E u v : box F H G c x B E -> In u E -> In v E ->
 u<>v -> ripe G E u v -> s H c x<=8.
Proof.
 intros P U V N T. destruct (le_dec (s H c x) 8);auto;exfalso.
 pose proof P as (_&J&I&X&S&_).
 set (W:=supp H c x).
 assert (D:NoDup [u;v]) by (repeat constructor;simpl;intuition).
 assert (W1: length (inter [u;v] W)<=1).
 { destruct (le_dec (length (inter [u;v] W)) 1);auto;exfalso.
   assert (K:incl [u;v] (inter [u;v] W)).
   { apply NoDup_length_incl;[nd|cbn [length];lia|intros z Z;sets_in;tauto]. }
   assert (A:large H c x) by (unfold large;auto;repeat first [assumption|split|lia]).
   destruct (proj1 (all_pairs _ _ _ _ A D eq_refl ltac:(intros z Z;apply K in Z;apply in_inter_iff in Z;tauto))) as (t&_&Q).
   exact (ripe_excludes _ _ _ _ _ _ _ _ _ P U V N T _ Q ltac:(simpl;auto) ltac:(simpl;auto)). }
 destruct (outside_witness H c x (strip x B) (inter [u;v] W) J I X ltac:(lia) S
    ltac:(intros z Z;apply in_inter_iff in Z;tauto) ltac:(nd) ltac:(lia)) as (A&b&AA&L&Q).
 pose proof (support_in _ _ _ _ AA) as K.
 destruct (column_hit _ _ _ _ _ _ _ _ _ P U V N T A b AA Q) as [R|R].
 - apply (L _ R),in_inter_iff;split;[left;auto|apply K,R].
 - apply (L _ R),in_inter_iff;split;[right;left;auto|apply K,R].
Qed.
Lemma two_in_three T u v w : NoDup T -> length T=2 -> incl T [u;v;w] ->
 SetEq T [u;v] \/ SetEq T [u;w] \/ SetEq T [v;w].
Proof.
 intros D L K;destruct T as [|a [|b [|p s]]];try discriminate.
 inversion D;subst. pose proof (K a (in_eq _ _)) as A;pose proof (K b ltac:(simpl;auto)) as B.
 rewrite !equiv;simpl in *.
 destruct A as [<-|[<-|[<-|[]]]],B as [<-|[<-|[<-|[]]]];try solve [exfalso;intuition congruence];
 first [left;intro;tauto|right;left;intro;tauto|right;right;intro;tauto].
Qed.
Theorem no_grid F H G c x B E y : box F H G c x B E -> In y E ->
 (forall R,In R G -> ~In y R) -> 7<=length G -> 17<=s H c x+length G -> False.
Proof.
 intros P Y A L K. pose proof P as (U&J&I&X&S&T&D&O&N&M&W&_).
 destruct (member_size _ _ U _ T) as [Q R].
 destruct (strip_info E y R Y) as [D1 D2].
 destruct (strip y E) as [|u [|v [|w [|z l]]]] eqn:Z;try (simpl in D2;lia).
 assert (E1:forall t, In t [u;v;w] -> In t E) by (intros t V;rewrite <-Z in V;apply in_strip in V;tauto).
 assert (Eu:In u E) by (apply E1;simpl;auto).
 assert (Ev:In v E) by (apply E1;simpl;auto).
 assert (Ew:In w E) by (apply E1;simpl;auto).
 inversion D1 as [|? ? H1 D3];subst;inversion D3 as [|? ? H2 _];subst.
 simpl in H1,H2. assert (uv:u<>v) by intuition. assert (uw:u<>w) by intuition. assert (vw:v<>w) by intuition.
 assert (Z1:incl G (cell G E [u;v]++cell G E [u;w]++cell G E [v;w])).
 { intros t V. specialize (A t V). destruct (W _ V) as (_&_&H3).
   assert (B1:incl (inter E t) [u;v;w]).
   { rewrite <-Z;intros q Iq;apply in_inter_iff in Iq;apply in_strip;intuition congruence. }
   pose proof (two_in_three _ _ _ _ (inter_NoDup _ R) H3 B1).
   rewrite !in_app_iff,!cell_in;tauto. }
 pose proof (NoDup_incl_length N Z1) as Z2. rewrite !app_length in Z2.
 change (length G<=pair G E u v+(pair G E u w+pair G E v w)) in Z2.
 pose proof (column_le _ _ _ _ _ U T N M Eu Ev uv) as B1.
 pose proof (column_le _ _ _ _ _ U T N M Eu Ew uw) as B2.
 pose proof (column_le _ _ _ _ _ U T N M Ev Ew vw) as B3.
 pose proof (ripe_small _ _ _ _ _ _ _ _ _ P Eu Ev uv) as C1.
 pose proof (ripe_small _ _ _ _ _ _ _ _ _ P Eu Ew uw) as C2.
 pose proof (ripe_small _ _ _ _ _ _ _ _ _ P Ev Ew vw) as C3.
 unfold ripe in C1,C2,C3. assert (s H c x=8) by lia.
 destruct (outside_witness H c x (strip x B) [] J I X ltac:(lia) S
    ltac:(intros q V;contradiction) ltac:(constructor) ltac:(simpl;lia)) as (F1&b&AA&_&G1).
 assert (T1:ripe G E u v) by (unfold ripe;lia).
 assert (T2:ripe G E u w) by (unfold ripe;lia).
 assert (T3:ripe G E v w) by (unfold ripe;lia).
 pose proof (column_hit _ _ _ _ _ _ _ _ _ P Eu Ev uv T1 F1 b AA G1).
 pose proof (column_hit _ _ _ _ _ _ _ _ _ P Eu Ew uw T2 F1 b AA G1).
 pose proof (column_hit _ _ _ _ _ _ _ _ _ P Ev Ew vw T3 F1 b AA G1).
 pose proof (ripe_excludes _ _ _ _ _ _ _ _ _ P Eu Ev uv T1 F1 AA).
 pose proof (ripe_excludes _ _ _ _ _ _ _ _ _ P Eu Ew uw T2 F1 AA).
 pose proof (ripe_excludes _ _ _ _ _ _ _ _ _ P Ev Ew vw T3 F1 AA). tauto.
Qed.
