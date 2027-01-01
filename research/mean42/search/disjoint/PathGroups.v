Require Export PathGraph.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition hb F a v:=Nat.eqb (length (corners F a v)) 0.
Definition col80 F a b v:=hb F a v && hb F b v.
Definition group F a b := filter (col80 F a b) F.
Lemma hb_ok F a v : hb F a v=true <-> apart80 F a v.
Proof.
 unfold hb;rewrite Nat.eqb_eq. split.
 - intro E. destruct (ap_dec F a v) as [H|[x H]];auto.
   apply corner_in in H;apply length_zero_iff_nil in E;rewrite E in H;contradiction.
 - intro H;apply length_zero_iff_nil. destruct (corners F a v) as [|r L] eqn:E;auto.
   assert (J:In r (corners F a v)) by (rewrite E;left;auto).
   apply corner_in in J as [I [P Q]];specialize (H _ I);lia.
Qed.
Lemma group_in F a b v : In v (group F a b) <-> In v F /\ apart80 F a v /\ apart80 F b v.
Proof. unfold group,col80;rewrite filter_In,andb_true_iff,!hb_ok;tauto. Qed.
Lemma hconf F a b v : large80 F -> In a F -> In b F -> In v F -> Disjoint a b ->
 Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)<=1.
Proof.
 intros U A B V D. unfold Pentagon.bit;destruct (hb F a v) eqn:E,(hb F b v) eqn:G;try lia.
 rewrite hb_ok in E,G;exfalso;exact (no3 _ _ _ _ U A B V (ap_edge _ _ _ U A B D) G E).
Qed.
Lemma hedge F a b v w : large80 F -> In a F -> In b F -> In v F -> In w F ->
 Disjoint a b -> apart80 F v w ->
 1<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F a w)+Pentagon.bit (hb F b w).
Proof.
 intros U A B V W D P. unfold Pentagon.bit.
 destruct (hb F a v) eqn:E;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F b v) eqn:G;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F a w) eqn:H;[repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia|].
 destruct (hb F b w) eqn:I;[lia|]. exfalso.
 eapply (no_matching4 _ _ _ _ _ U A B V W (ap_edge _ _ _ U A B D) P);
   rewrite <-hb_ok;congruence.
Qed.
Lemma hpair F a b c d e v : large80 F -> circuit F a b c d e -> In v F ->
 Pentagon.bit (hb F a v)<=Pentagon.bit (hb F b v)+Pentagon.bit (hb F e v).
Proof.
 intros U P V;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 pose proof (induced _ _ _ _ _ _ (proj1 U) P) as (_&ab&bc&cd&de&ea).
 destruct P as (_&ac&bd&ce&da&eb).
 unfold Pentagon.bit. destruct (hb F a v) eqn:L;[|repeat match goal with |- context [if ?t then _ else _] => destruct t end;lia].
 apply hb_ok in L. pose proof (hedge _ _ _ _ _ U E B A V eb L) as H.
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
Lemma htotal F a b c d e v : large80 F -> circuit F a b c d e -> In v F ->
 2<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F c v)+
    Pentagon.bit (hb F d v)+Pentagon.bit (hb F e v).
Proof.
 intros U P V. pose proof (next_circuit _ _ _ _ _ _ P) as P1.
 pose proof (next_circuit _ _ _ _ _ _ P1) as P2. pose proof (next_circuit _ _ _ _ _ _ P2) as P3.
 pose proof (next_circuit _ _ _ _ _ _ P3) as P4.
 pose proof (hpair _ _ _ _ _ _ _ U P V);pose proof (hpair _ _ _ _ _ _ _ U P1 V);
 pose proof (hpair _ _ _ _ _ _ _ U P2 V);pose proof (hpair _ _ _ _ _ _ _ U P3 V);
 pose proof (hpair _ _ _ _ _ _ _ U P4 V).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (K:1<=Pentagon.bit (hb F a v)+Pentagon.bit (hb F b v)+Pentagon.bit (hb F c v)+
    Pentagon.bit (hb F d v)+Pentagon.bit (hb F e v)).
 { pose proof (deg30 _ _ U V) as L.
   destruct (miss v F) as [|w l] eqn:J;[unfold mass in L;simpl in L;lia|].
   assert (I:In w (DisjointFrom v F)) by (change (In w (miss v F));rewrite J;left;auto).
   apply in_DisjointFrom in I as [W M]. pose proof (ap_edge _ _ _ U V W M) as G.
   pose proof (hedge _ _ _ _ _ U A C V W ac G);pose proof (hedge _ _ _ _ _ U B D V W bd G);
   pose proof (hedge _ _ _ _ _ U C E V W ce G);pose proof (hedge _ _ _ _ _ U D A V W da G);
   pose proof (hedge _ _ _ _ _ U E B V W eb G).
   pose proof (hconf _ _ _ _ U A C W ac);pose proof (hconf _ _ _ _ U B D W bd);
   pose proof (hconf _ _ _ _ U C E W ce);pose proof (hconf _ _ _ _ U D A W da);
   pose proof (hconf _ _ _ _ U E B W eb);lia. }
 pose proof (bit01 (hb F a v));pose proof (bit01 (hb F b v));pose proof (bit01 (hb F c v));
 pose proof (bit01 (hb F d v));pose proof (bit01 (hb F e v));lia.
Qed.
