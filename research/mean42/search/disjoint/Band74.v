(** A common minimum degree obstruction at every order from 69 to 74.
    The auxiliary graph has no induced pair of independent edges.
    The eight positions alone exceed the incidence budget. *)
Require Export CostPath.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition band74 F := Regular 4 F /\ (69<=length F<=74)%nat /\
 (forall v,In v F -> 28<=mass (miss v F)).
Lemma order74 F : band74 F -> 69<=mass F<=74.
Proof. intros (_&L&_);unfold mass;lia. Qed.
Lemma floor74 F v : band74 F -> In v F -> 28<=mass (miss v F).
Proof. intros (_&_&H);apply H. Qed.
Lemma link74 F a b : band74 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros [U _] A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma no_frame74 F a b c d x y z t : band74 F -> frame8 F a b c d x y z t -> False.
Proof.
 intros U P. pose proof (sum_below _ _ _ (hits8_bound _ _ _ _ _ _ _ _ _ P)) as E.
 unfold eight_hits in E;rewrite !linear_add,!count_adj in E.
 open_frame8 P. apply (floor74 _ _ U) in A,B,C,D,X,Y,Z,T.
 pose proof (order74 _ U);unfold row in *;lia.
Qed.
Lemma no3_74 F a b c : band74 F -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj in T. pose proof (order74 _ U).
 pose proof (floor74 _ _ U A);pose proof (floor74 _ _ U B);pose proof (floor74 _ _ U C);lia.
Qed.


Lemma opposite74 F a b c d : band74 F -> In a F -> In b F -> In c F -> In d F ->
 apart80 F a b -> apart80 F c d ->
 ~apart80 F a c -> ~apart80 F a d -> ~apart80 F b c -> ~apart80 F b d ->
 forall x t,In x (corners F a c) -> In t (corners F b d) -> ~Disjoint x t.
Proof.
 intros U A B C D ab cd ac ad bc bd x t H K X.
 destruct (ap_dec F a d) as [Y|(y&Y&ay&dy)];[contradiction|].
 destruct (ap_dec F b c) as [Z|(z&Z&bz&cz)];[contradiction|].
 apply corner_in in H,K. destruct H as (R&ax&cx);destruct K as (T&bt&dt).
 apply adj_one in ax,cx,ay,dy,bz,cz,bt,dt.
 assert (K:frame8 F a b c d x y z t) by (repeat apply conj;auto using link74).
 exact (no_frame74 _ _ _ _ _ _ _ _ _ U K).
Qed.
Lemma no2K2_74 F a b c d : band74 F -> In a F -> In b F -> In c F -> In d F ->
 apart80 F a b -> apart80 F c d ->
 ~apart80 F a c -> ~apart80 F a d -> ~apart80 F b c -> ~apart80 F b d -> False.
Proof.
 intros U A B C D ab cd ac ad bc bd.
 set (S:=filter (inside4 a b c d) F).
 assert (R:forall v, In v S ->
 In v (corners F a c) \/ In v (corners F a d) \/ In v (corners F b c) \/ In v (corners F b d)).
 { unfold S,inside4,corners. intros v. rewrite !filter_In,!andb_true_iff,!orb_true_iff;tauto. }
 assert (H:Intersecting S).
 { intros x t X T. specialize (R x X) as I. specialize (R t T) as J.
   pose proof (opposite74 _ _ _ _ _ U A B C D ab cd ac ad bc bd) as W.
   pose proof (opposite74 _ _ _ _ _ U A B D C ab (ap_sym _ _ _ cd) ad ac bd bc) as W'.
   apply filter_In in X as [X _];apply filter_In in T as [T _].
   destruct I as [I|[I|[I|I]]],J as [J|[J|[J|J]]];
     try solve [auto using Disjoint_sym|intro O;eapply W;eauto using Disjoint_sym|intro O;eapply W';eauto using Disjoint_sym];
     intro O;pose proof (link74 _ _ _ U X T O) as K;
     apply corner_in in I,J;rewrite !adj_one in I,J;destruct I as (_&L&M),J as (_&N&P);
     apply Disjoint_sym in L,M,N,P;rewrite <-adj_one in L,M,N,P;
     pose proof (K _ A);pose proof (K _ B);pose proof (K _ C);pose proof (K _ D);lia. }
 apply (no_independent_corners F 28 a b c d (proj1 U) (fun v V=>floor74 _ _ U V)
    ltac:(pose proof (order74 _ U);unfold row in *;lia) A B C D ab cd ac bd H).
Qed.
Lemma hconf74 F a b v : band74 F -> In a F -> In b F -> In v F -> Disjoint a b ->
 Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)<=1.
Proof.
 intros U A B V D. unfold Pentagon.bit;destruct (hb F a v) eqn:E,(hb F b v) eqn:G;try lia.
 rewrite hb_ok in E,G;exfalso;exact (no3_74 _ _ _ _ U A B V (link74 _ _ _ U A B D) G E).
Qed.
Lemma hedge74 F a b v w : band74 F -> In a F -> In b F -> In v F -> In w F ->
 Disjoint a b -> apart80 F v w ->
 1<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F a w)+Pentagon.bit (hb F b w).
Proof.
 intros U A B V W D P. unfold Pentagon.bit.
 destruct (hb F a v) eqn:E;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F b v) eqn:G;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F a w) eqn:H;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F b w) eqn:I;[lia|]. exfalso.
 eapply (no2K2_74 _ _ _ _ _ U A B V W (link74 _ _ _ U A B D) P);
   rewrite <-hb_ok;congruence.
Qed.
Lemma hpair74 F a b c d e v : band74 F -> circuit F a b c d e -> In v F ->
 Pentagon.bit (hb F a v)<=Pentagon.bit (hb F b v)+Pentagon.bit (hb F e v).
Proof.
 intros U P V;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (induced _ _ _ _ _ _ (proj1 U) P) as (_&ab&bc&cd&de&ea).
 destruct P as (_&ac&bd&ce&da&eb).
 unfold Pentagon.bit. destruct (hb F a v) eqn:L;[|repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia].
 apply hb_ok in L. pose proof (hedge74 _ _ _ _ _ U E B A V eb L) as H.
 assert (hb F e a=false).
 { apply Bool.not_true_iff_false;rewrite hb_ok;intro T;specialize (T c C).
   assert (adj e c=1) by (apply adj_one,Disjoint_sym;auto).
   assert (adj a c=1) by (apply adj_one;auto). lia. }
 assert (hb F b a=false).
 { apply Bool.not_true_iff_false;rewrite hb_ok;intro T;specialize (T d D).
   assert (adj b d=1) by (apply adj_one;auto).
   assert (adj a d=1) by (apply adj_one,Disjoint_sym;auto). lia. }
 rewrite H0,H1 in H. unfold Pentagon.bit in H;lia.
Qed.
Lemma htotal74 F a b c d e v : band74 F -> circuit F a b c d e -> In v F ->
 2<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F c v)+
    Pentagon.bit (hb F d v)+Pentagon.bit (hb F e v).
Proof.
 intros U P V. pose proof (next_circuit _ _ _ _ _ _ P) as P1.
 pose proof (next_circuit _ _ _ _ _ _ P1) as P2. pose proof (next_circuit _ _ _ _ _ _ P2) as P3.
 pose proof (next_circuit _ _ _ _ _ _ P3) as P4.
 pose proof (hpair74 _ _ _ _ _ _ _ U P V);pose proof (hpair74 _ _ _ _ _ _ _ U P1 V);
 pose proof (hpair74 _ _ _ _ _ _ _ U P2 V);pose proof (hpair74 _ _ _ _ _ _ _ U P3 V);
 pose proof (hpair74 _ _ _ _ _ _ _ U P4 V).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (K:1<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F c v)+
    Pentagon.bit (hb F d v)+Pentagon.bit (hb F e v)).
 { pose proof (floor74 _ _ U V) as L.
   destruct (miss v F) as [|w l] eqn:J;[unfold mass in L;simpl in L;lia|].
   assert (I:In w (DisjointFrom v F)) by (change (In w (miss v F));rewrite J;left;auto).
   apply in_DisjointFrom in I as [W M]. pose proof (link74 _ _ _ U V W M) as G.
   pose proof (hedge74 _ _ _ _ _ U A C V W ac G);pose proof (hedge74 _ _ _ _ _ U B D V W bd G);
   pose proof (hedge74 _ _ _ _ _ U C E V W ce G);pose proof (hedge74 _ _ _ _ _ U D A V W da G);
   pose proof (hedge74 _ _ _ _ _ U E B V W eb G).
   pose proof (hconf74 _ _ _ _ U A C W ac);pose proof (hconf74 _ _ _ _ U B D W bd);
   pose proof (hconf74 _ _ _ _ U C E W ce);pose proof (hconf74 _ _ _ _ U D A W da);
   pose proof (hconf74 _ _ _ _ U E B W eb);lia. }
 pose proof (bit01 (hb F a v));pose proof (bit01 (hb F b v));pose proof (bit01 (hb F c v));
 pose proof (bit01 (hb F d v));pose proof (bit01 (hb F e v));lia.
Qed.
Lemma partition74 F a b c d e : band74 F -> circuit F a b c d e ->
 Permutation F (group F c d++group F d e++group F e a++group F a b++group F b c).
Proof.
 intros U P. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 assert (W:forall v,In v F ->
   (if col80 F c d v then 1 else 0)+(if col80 F d e v then 1 else 0)+
   (if col80 F e a v then 1 else 0)+(if col80 F a b v then 1 else 0)+
   (if col80 F b c v then 1 else 0)=1).
 { intros v V. pose proof (htotal74 _ _ _ _ _ _ _ U P V) as L.
   destruct P as (_&ac&bd&ce&da&eb).
   pose proof (hconf74 _ _ _ _ U A C V ac);pose proof (hconf74 _ _ _ _ U B D V bd);
   pose proof (hconf74 _ _ _ _ U C E V ce);pose proof (hconf74 _ _ _ _ U D A V da);
   pose proof (hconf74 _ _ _ _ U E B V eb).
   unfold col80. unfold Pentagon.bit in *.
   destruct (hb F a v),(hb F b v),(hb F c v),(hb F d v),(hb F e v);simpl in *;lia. }
 apply (Permutation_count_occ (list_eq_dec Nat.eq_dec)). intro x.
 rewrite !count_occ_app. unfold group. generalize (incl_refl F).
 generalize F at 1 3 5 7 9 11 13. intro L.
 induction L as [|v L IH];intro I;[reflexivity|].
 specialize (IH (fun y Y=>I y (or_intror Y))). specialize (W v (I v (in_eq _ _))).
 cbn [filter count_occ]. destruct (col80 F c d v),(col80 F d e v),(col80 F e a v),
 (col80 F a b v),(col80 F b c v);try solve [exfalso;lia];
 cbn [count_occ];destruct (list_eq_dec Nat.eq_dec v x);lia.
Qed.
Lemma pair74 F a b c : band74 F -> In b F -> Intersecting (group F a b++group F b c).
Proof.
 intros U B.
 assert (J:forall x,In x (group F a b++group F b c) -> In x F /\ apart80 F b x).
 { intros x;rewrite in_app_iff,!group_in;tauto. }
 intros x y X Y D. destruct (J x X) as [I L];destruct (J y Y) as [K M].
 exact (no3_74 _ _ _ _ U B I K L (link74 _ _ _ U I K D) M).
Qed.
Lemma occupied74 F a b c d e : band74 F -> circuit F a b c d e -> group F c d<>[].
Proof.
 intros U P;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (I:In a (group F c d)) by (rewrite group_in;auto using link74,Disjoint_sym).
 intro Q;rewrite Q in I;contradiction.
Qed.
Theorem groups74 F : band74 F -> exists A B C D E,five_groups F A B C D E.
Proof.
 intros U. destruct (take_rows F 69 (proj1 U) (proj1 (proj1 (proj2 U)))) as (Y&N&I).
 destruct (proj1 (eight69 _ Y N)) as (a&b&c&d&e&[L K]&_).
 assert (P:circuit F a b c d e) by (split;[exact (incl_tran L I)|exact K]).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (next_circuit _ _ _ _ _ _ P) as Q. pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S. pose proof (next_circuit _ _ _ _ _ _ S) as T.
 do 5 eexists. split;[apply (partition74 _ _ _ _ _ _ U P)|].
 repeat apply conj;try (apply pair74;auto);eapply occupied74;eauto.
Qed.
