(** Every maximal independent set of the Wagner graph is a neighborhood.
    Use the H graph for counting, retaining G for the meeting allowances. *)
Require Export NearFrame.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition zoneH F a := filter (hb F a) F.
Definition insideH F b x y v := hb F b v && hb F x v && hb F y v.
Definition cellH F b x y := filter (insideH F b x y) F.
Definition extraH F k a := mass (zoneH F a)-k.
Lemma memberH F b x y v : In v (cellH F b x y) <->
 In v F /\ markH F v b=1 /\ markH F v x=1 /\ markH F v y=1.
Proof.
 unfold cellH,insideH. rewrite filter_In,!andb_true_iff,!hb_ok,!markH_one;tauto.
Qed.

Lemma maximalH a b c d x y z t :
 0<=a<=1 -> 0<=b<=1 -> 0<=c<=1 -> 0<=d<=1 ->
 0<=x<=1 -> 0<=y<=1 -> 0<=z<=1 -> 0<=t<=1 ->
 a+b<=1 -> c+d<=1 -> a+x<=1 -> a+y<=1 -> b+z<=1 -> b+t<=1 ->
 c+x<=1 -> c+z<=1 -> d+y<=1 -> d+t<=1 -> x+t<=1 -> y+z<=1 ->
 1<=a+b+x+y -> 1<=x+t+c+a -> 1<=c+d+z+x -> 1<=z+y+b+c ->
 1<=b+a+t+z -> 1<=t+x+d+b -> 1<=d+c+y+t -> 1<=y+z+a+d ->
 a+b+c+d+x+y+z+t=3.
Proof. intros;destruct (Z.eq_dec a 0),(Z.eq_dec b 0),(Z.eq_dec c 0),(Z.eq_dec d 0);lia. Qed.

Lemma exactH F k a b c d x y z t v :
 dense_frame F k -> full8 F a b c d x y z t -> In v F ->
 markH F v a+markH F v b+markH F v c+markH F v d+
 markH F v x+markH F v y+markH F v z+markH F v t=3.
Proof.
 intros U P V. pose proof P as [W yz];open_frame8 W.
 apply maximalH;try apply bit01;try (apply (clashH _ _ _ _ _ U);assumption).
 all: do 7 (try exact (dominateH _ _ _ _ _ _ _ _ _ _ _ U P V);apply rotate8 in P).
 exact (dominateH _ _ _ _ _ _ _ _ _ _ _ U P V).
Qed.

Lemma sizeH F k a b c d x y z t : dense_frame F k -> full8 F a b c d x y z t ->
 mass (cellH F b x y)=mass (zoneH F a)+mass (zoneH F x)+mass (zoneH F y)-mass F.
Proof.
 intros U W.
 assert (E:tally (fun v=>Pentagon.bit (insideH F b x y v)) F=
           tally (fun v=>markH F v a+markH F v x+markH F v y-1) F).
 { apply sum_same;intros v V. pose proof (exactH _ _ _ _ _ _ _ _ _ _ _ U W V) as H.
   destruct W as [P yz];open_frame8 P.
   pose proof (triples8 _ _ _ _ _ _ _ _ (bit01 _ ) (bit01 _) (bit01 _) (bit01 _)
    (bit01 _) (bit01 _) (bit01 _) (bit01 _)
    (clashH _ _ _ _ _ U A B V ab)     (clashH _ _ _ _ _ U C D V cd)
    (clashH _ _ _ _ _ U A X V ax)     (clashH _ _ _ _ _ U A Y V ay)
    (clashH _ _ _ _ _ U B Z V bz)     (clashH _ _ _ _ _ U B T V bt)
    (clashH _ _ _ _ _ U C X V cx)     (clashH _ _ _ _ _ U C Z V cz)
    (clashH _ _ _ _ _ U D Y V dy)     (clashH _ _ _ _ _ U D T V dt)
    (clashH _ _ _ _ _ U X T V xt)     (clashH _ _ _ _ _ U Y Z V yz)
   H) as I.
   assert (Q:Pentagon.bit (insideH F b x y v)=1 <-> markH F v b=1 /\ markH F v x=1 /\ markH F v y=1).
   { unfold insideH,markH,Pentagon.bit;destruct (hb F b v),(hb F x v),(hb F y v);cbn;lia. }
   pose proof (bit01 (insideH F b x y v)).
   unfold markH in *.
   pose proof (bit01 (hb F a v)).
   pose proof (bit01 (hb F b v)).
   pose proof (bit01 (hb F c v)).
   pose proof (bit01 (hb F d v)).
   pose proof (bit01 (hb F x v)).
   pose proof (bit01 (hb F y v)).
   pose proof (bit01 (hb F z v)).
   pose proof (bit01 (hb F t v)).
   destruct I as [I|[I|[I|[I|[I|[I|[I|I]]]]]]];lia. }
 unfold markH in E. rewrite counted,sum_sub,!linear_add,!counted,linear_const in E.
 unfold cellH,zoneH,row in *;lia.
Qed.

Lemma totalH F k a b c d x y z t : dense_frame F k -> full8 F a b c d x y z t ->
 extraH F k a+extraH F k x+extraH F k c+extraH F k z+
 extraH F k b+extraH F k t+extraH F k d+extraH F k y=3*mass F-8*k.
Proof.
 intros U W.
 assert (E:tally (fun v=>markH F v a+markH F v b+markH F v c+markH F v d+
  markH F v x+markH F v y+markH F v z+markH F v t) F=tally (fun _=>3) F).
 { apply sum_same;intros v V;exact (exactH _ _ _ _ _ _ _ _ _ _ _ U W V). }
 unfold markH in E. rewrite !linear_add,!counted,linear_const in E.
 unfold extraH,zoneH,row in *;lia.
Qed.

Lemma blockH F k a b c d x y z t : dense_frame F k -> full8 F a b c d x y z t ->
 joined80 (cellH F b x y) (cellH F d z x++cellH F x d b).
Proof.
 intros U W.
 assert (M:incl (cellH F b x y++cellH F d z x++cellH F x d b) (zoneH F x)).
 { intros r R;rewrite !in_app_iff,!memberH,!markH_one in R.
   apply filter_In;rewrite hb_ok;tauto. }
 pose proof (proj1 (proj1 U)) as G.
 assert (ND:NoDup (cellH F b x y++cellH F d z x++cellH F x d b)).
 { repeat apply NoDup_app_disjoint;try (apply NoDup_filter,simple,G).
   all: intros v V R;apply memberH in V;rewrite ?in_app_iff,!memberH in R;
    pose proof (exactH _ _ _ _ _ _ _ _ _ _ _ U W (proj1 V)) as L;unfold markH in *;
    pose proof (bit01 (hb F a v));pose proof (bit01 (hb F b v));
    pose proof (bit01 (hb F c v));pose proof (bit01 (hb F d v));
    pose proof (bit01 (hb F x v));pose proof (bit01 (hb F y v));
    pose proof (bit01 (hb F z v));pose proof (bit01 (hb F t v));lia. }
 destruct W as [P _];open_frame8 P. split.
 - apply (reg_sub 4 (zoneH F x));[apply reg_filter,G|exact ND|exact M].
 - intros v w V R D1. apply M in V,R. apply filter_In in V as [V I],R as [R J].
   apply hb_ok in I,J. exact (near_triangle _ _ _ _ _ (proj1 U) X V R I (link9 _ _ _ G V R D1) J).
Qed.

Lemma allowH F k a b c d x y z t L :
 dense_frame F k -> full8 F a b c d x y z t ->
 NoDup L -> incl L (zoneH F a) -> limited78 (extraH F k a) L (cellH F b x y).
Proof.
 intros U P N I v V. apply memberH in V. rewrite !markH_one in V.
 destruct V as (V&H&J&K).
 assert (B:placeH F b x y v) by (repeat apply conj;auto using ap_sym).
 assert (R:incl (Meeting v L++miss v F) (zoneH F a)).
 { intros w W;apply in_app_iff in W as [W|W].
   - apply in_Meeting in W;apply I;tauto.
   - apply in_DisjointFrom in W as [W Q]. apply filter_In;split;auto;apply hb_ok.
     apply (neighborH _ _ _ _ _ _ _ _ _ _ _ _ U P B W);apply link9;auto;apply U. }
 assert (T:NoDup (Meeting v L++miss v F)).
 { apply NoDup_app_disjoint;[apply NoDup_filter,N|apply NoDup_filter,simple,U|].
   intros w W Y;apply in_Meeting in W;apply in_DisjointFrom in Y;tauto. }
 pose proof (NoDup_incl_length T R) as A;rewrite app_length in A.
 pose proof (near_floor _ _ _ (proj1 U) V). unfold extraH,mass,row in *;lia.
Qed.
