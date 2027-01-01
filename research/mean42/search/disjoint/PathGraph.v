Require Export Eighty.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition large80 F := Regular 4 F /\ length F=80%nat.
Definition apart80 F a b := forall v, In v F -> adj a v+adj b v<=1.
Definition corners F a b := filter (fun v=>disjointb a v && disjointb b v) F.

Lemma corner_in F a b v : In v (corners F a b) <-> In v F /\ adj a v=1 /\ adj b v=1.
Proof. unfold corners;rewrite filter_In,andb_true_iff,!adj_one,!disjointb_correct;tauto. Qed.
Lemma adjacent_sym a b : adj a b=adj b a.
Proof. unfold adj;rewrite symmetry_dis;reflexivity. Qed.
Lemma deg30 F v : large80 F -> In v F -> 30<=mass (miss v F).
Proof.
 intros ((U&D&N)&L) V. pose proof (meeting50 F v U D N V).
 pose proof (meeting_disjoint_partition v F). unfold mass,miss;lia.
Qed.
Lemma total80 F : large80 F -> 2560<=tally (fun v=>mass (miss v F)) F.
Proof.
 intros ((U&D&N)&L). pose proof (average48 _ U D N). pose proof (partition_sum F F).
 unfold mass in *;rewrite L in *;lia.
Qed.
Lemma m80 F : large80 F -> mass F=80.
Proof. intros [_ L];unfold mass;rewrite L;reflexivity. Qed.
Lemma stable34 F X : large80 F -> incl X F -> NoDup X -> Intersecting X -> mass X<=34.
Proof.
 intros [U L] I N V. destruct (reg_sub _ _ _ U N I) as (A&B&C).
 pose proof (iota34 X A B V C). unfold mass;lia.
Qed.
Lemma ap_sym F a b : apart80 F a b -> apart80 F b a.
Proof. intros D v V;specialize (D v V);lia. Qed.
Lemma ap_edge F a b : large80 F -> In a F -> In b F -> Disjoint a b -> apart80 F a b.
Proof. intros [U _] A B D v V;apply (adj_edge _ _ _ _ U V A B D). Qed.
Lemma ap_dec F a b : apart80 F a b \/ exists v,In v F /\ adj a v=1 /\ adj b v=1.
Proof.
 destruct (corners F a b) as [|v L] eqn:E.
 - left;intros v V. pose proof (adj01 a v);pose proof (adj01 b v).
   assert (~In v (corners F a b)) by (rewrite E;auto).
   rewrite corner_in in H1. destruct (Z_le_dec (adj a v+adj b v) 1);auto. exfalso;apply H1;split;[exact V|lia].
 - right;exists v;apply corner_in;rewrite E;left;auto.
Qed.
Lemma corner10 F a b : large80 F -> In a F -> In b F -> ~apart80 F a b ->
 10<=mass (corners F a b).
Proof.
 intros U A B N. destruct (ap_dec F a b) as [K|(v&V&P&Q)];[contradiction|].
 apply adj_one in P,Q. apply (ap_edge F _ _ U A V) in P. apply (ap_edge F _ _ U B V) in Q.
 assert (T: tally (fun x=>adj a x+adj b x+adj v x) F<=
    tally (fun x=>1+Pentagon.bit (disjointb a x && disjointb b x)) F).
 { apply sum_lte. intros x X. specialize (P x X);specialize (Q x X).
   unfold adj,Pentagon.bit in *. destruct (disjointb a x),(disjointb b x),(disjointb v x);simpl;lia. }
 rewrite !linear_add,!count_adj,linear_const,counted,(m80 _ U) in T.
 pose proof (deg30 _ _ U A). pose proof (deg30 _ _ U B). pose proof (deg30 _ _ U V). unfold corners,row in *;lia.
Qed.
Lemma exact_top {X} (f:X->Z) L n : (forall x,In x L -> f x<=n) ->
 tally f L=mass L*n -> forall x,In x L -> f x=n.
Proof.
 induction L as [|a L IH];[intros _ _ _ []|].
 intros H T. assert (V:forall x,In x L -> f x<=n) by (intros;apply H;right;auto).
 pose proof (sum_below _ _ _ V). specialize (H a (in_eq _ _)).
 assert (M:mass (a::L)=1+mass L) by (unfold mass;cbn [length];lia).
 rewrite M,Z.mul_add_distr_r in T;cbn [tally] in T.
 intros x [<-|I];[lia|apply IH;auto;lia].
Qed.

Lemma no3 F a b c : large80 F -> In a F -> In b F -> In c F ->
 apart80 F a b -> apart80 F b c -> apart80 F a c -> False.
Proof.
 intros U A B C X Y Z.
 assert (T:tally (fun v=>adj a v+adj b v+adj c v) F<=mass F*1).
 { apply sum_below;intros v V;specialize (X v V);specialize (Y v V);specialize (Z v V);lia. }
 rewrite !linear_add,!count_adj,(m80 _ U) in T.
 pose proof (deg30 _ _ U A);pose proof (deg30 _ _ U B);pose proof (deg30 _ _ U C);lia.
Qed.

Definition eight_hits a b c d x y z t v :=
 adj a v+adj b v+adj c v+adj d v+adj x v+adj y v+adj z v+adj t v.
Definition frame8 F a b c d x y z t :=
 In a F /\ In b F /\ In c F /\ In d F /\ In x F /\ In y F /\ In z F /\ In t F /\
 apart80 F a b /\ apart80 F c d /\ apart80 F a x /\ apart80 F a y /\
 apart80 F b z /\ apart80 F b t /\ apart80 F c x /\ apart80 F c z /\
 apart80 F d y /\ apart80 F d t /\ apart80 F x t.
Lemma mask8 a b c d x y z t :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=x -> 0<=y -> 0<=z -> 0<=t ->
 a+b<=1 -> c+d<=1 -> a+x<=1 -> a+y<=1 -> b+z<=1 -> b+t<=1 ->
 c+x<=1 -> c+z<=1 -> d+y<=1 -> d+t<=1 -> x+t<=1 ->
 a+b+c+d+x+y+z+t<=3.
Proof. lia. Qed.
Ltac open_frame8 P :=
 destruct P as (A&B&C&D&X&Y&Z&T&ab&cd&ax&ay&bz&bt&cx&cz&dy&dt&xt).
Lemma tight8 F a b c d x y z t : large80 F -> frame8 F a b c d x y z t ->
 mass (miss a F)=30 /\ mass (miss b F)=30 /\ mass (miss c F)=30 /\ mass (miss d F)=30 /\
 mass (miss x F)=30 /\ mass (miss y F)=30 /\ mass (miss z F)=30 /\ mass (miss t F)=30 /\
 forall v,In v F -> eight_hits a b c d x y z t v=3.
Proof.
 intros U P. open_frame8 P.
 assert (K:forall v,In v F -> eight_hits a b c d x y z t v<=3).
 { intros v V. unfold eight_hits;apply mask8;try apply adj01;auto. }
 pose proof (sum_below _ _ _ K) as L. rewrite (m80 _ U) in L.
 assert (H:tally (eight_hits a b c d x y z t) F=
 mass (miss a F)+mass (miss b F)+mass (miss c F)+mass (miss d F)+
 mass (miss x F)+mass (miss y F)+mass (miss z F)+mass (miss t F)).
 { unfold eight_hits;rewrite !linear_add,!count_adj;auto. }
 apply (deg30 _ _ U) in A,B,C,D,X,Y,Z,T.
 unfold row in *. repeat split;try lia. exact (exact_top _ _ _ K ltac:(rewrite (m80 _ U);lia)).
Qed.

Lemma forced_yz F a b c d x y z t : large80 F -> frame8 F a b c d x y z t -> apart80 F y z.
Proof.
 intros U P. destruct (tight8 _ _ _ _ _ _ _ _ _ U P) as (_&_&_&_&_&_&_&_&H).
 open_frame8 P. specialize (H y Y). unfold eight_hits in H.
 assert (J:forall i j, In i F -> In j F -> apart80 F i j -> apart80 F i y -> adj j y=0).
 { intros i j I K L M. pose proof (adj01 j y).
   assert (adj j y<>1) by (rewrite adj_one;intro R;apply (no3 _ _ _ _ U I K Y L (ap_edge _ _ _ U K Y R) M)). lia. }
 pose proof (J _ _ A B ab ay). pose proof (J _ _ D C (ap_sym _ _ _ cd) dy).
 pose proof (J _ _ A X ax ay). pose proof (J _ _ D T dt dy).
 pose proof (J _ _ A Y ay ay). pose proof (adj01 a y);pose proof (adj01 d y);pose proof (adj01 z y).
 apply ap_sym,ap_edge;auto. apply adj_one;lia.
Qed.

Lemma triples8 a b c d x y z t :
 0<=a<=1 -> 0<=b<=1 -> 0<=c<=1 -> 0<=d<=1 -> 0<=x<=1 -> 0<=y<=1 -> 0<=z<=1 -> 0<=t<=1 ->
 a+b<=1 -> c+d<=1 -> a+x<=1 -> a+y<=1 -> b+z<=1 -> b+t<=1 ->
 c+x<=1 -> c+z<=1 -> d+y<=1 -> d+t<=1 -> x+t<=1 -> y+z<=1 ->
 a+b+c+d+x+y+z+t=3 ->
 (b=1 /\ x=1 /\ y=1) \/ (a=1 /\ z=1 /\ t=1) \/
 (d=1 /\ x=1 /\ z=1) \/ (c=1 /\ y=1 /\ t=1) \/
 (a=1 /\ c=1 /\ t=1) \/ (a=1 /\ d=1 /\ z=1) \/
 (b=1 /\ c=1 /\ y=1) \/ (b=1 /\ d=1 /\ x=1).
Proof. intros. destruct (Z.eq_dec a 0), (Z.eq_dec b 0), (Z.eq_dec c 0), (Z.eq_dec d 0);
 repeat first [solve [left;lia]|right|solve [lia]]. Qed.
Theorem impossible8 F a b c d x y z t : large80 F -> frame8 F a b c d x y z t -> False.
Proof.
 intros U P. pose proof (forced_yz _ _ _ _ _ _ _ _ _ U P) as yz.
 destruct (tight8 _ _ _ _ _ _ _ _ _ U P) as (_&_&_&_&_&_&_&_&H).
 open_frame8 P. pose proof (total80 _ U) as M.
 assert (Q:tally (fun v=>mass (miss v F)) F<=mass F*30).
 2:{ rewrite (m80 _ U) in Q;lia. }
 apply sum_below;intros v V.
 pose proof (triples8 _ _ _ _ _ _ _ _ (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _)
   (adj01 _ _) (adj01 _ _) (adj01 _ _) (adj01 _ _) (ab v V) (cd v V) (ax v V) (ay v V)
   (bz v V) (bt v V) (cx v V) (cz v V) (dy v V) (dt v V) (xt v V) (yz v V) (H v V)) as R.
 assert (J:forall i,In i F -> adj i v=1 -> apart80 F i v).
 { intros i I L;apply ap_edge;auto;apply adj_one;auto. }
 destruct R as [R|[R|[R|[R|[R|[R|[R|R]]]]]]];destruct R as (R&S&W);
   apply J in R,S,W;try assumption.
 all: pose proof (ap_sym _ _ _ R);pose proof (ap_sym _ _ _ S);pose proof (ap_sym _ _ _ W).
 - pose proof (tight8 _ v b c d x y z t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a v c d x y z t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a b v d x y z t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a b c v x y z t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a b c d v y z t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a b c d x v z t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a b c d x y v t U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
 - pose proof (tight8 _ a b c d x y z v U ltac:(repeat apply conj;assumption)) as K;unfold row in *;lia.
Qed.

Lemma cross4 F a b c d : large80 F -> In a F -> In b F -> In c F -> In d F ->
 apart80 F a b -> apart80 F c d ->
 ~apart80 F a c -> ~apart80 F a d -> ~apart80 F b c -> ~apart80 F b d ->
 forall x t,In x (corners F a c) -> In t (corners F b d) -> ~Disjoint x t.
Proof.
 intros U A B C D ab cd ac ad bc bd x t H K X.
 destruct (ap_dec F a d) as [Y|(y&Y&ay&dy)];[contradiction|].
 destruct (ap_dec F b c) as [Z|(z&Z&bz&cz)];[contradiction|].
 apply corner_in in H,K. destruct H as (R&ax&cx);destruct K as (T&bt&dt).
 apply adj_one in ax,cx,ay,dy,bz,cz,bt,dt.
 apply (impossible8 _ a b c d x y z t U). repeat apply conj;auto using ap_edge.
Qed.
Definition inside4 a b c d v :=
 (disjointb a v || disjointb b v) && (disjointb c v || disjointb d v).
Lemma no_matching4 F a b c d : large80 F -> In a F -> In b F -> In c F -> In d F ->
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
   pose proof (cross4 _ _ _ _ _ U A B C D ab cd ac ad bc bd) as W.
   pose proof (cross4 _ _ _ _ _ U A B D C ab (ap_sym _ _ _ cd) ad ac bd bc) as W'.
   apply filter_In in X as [X _];apply filter_In in T as [T _].
   destruct I as [I|[I|[I|I]]],J as [J|[J|[J|J]]];
     try solve [auto using Disjoint_sym|intro O;eapply W;eauto using Disjoint_sym|intro O;eapply W';eauto using Disjoint_sym];
     intro O;pose proof (ap_edge _ _ _ U X T O) as K;
     apply corner_in in I,J;rewrite !adj_one in I,J;destruct I as (_&L&M),J as (_&N&P);
     apply Disjoint_sym in L,M,N,P;rewrite <-adj_one in L,M,N,P;
     pose proof (K _ A);pose proof (K _ B);pose proof (K _ C);pose proof (K _ D);lia. }
 pose proof (stable34 _ S U ltac:(intros v V;apply filter_In in V;tauto) (NoDup_filter _ (simple _ (proj1 U))) H) as G.
 pose proof (corner10 _ _ _ U A C ac);pose proof (corner10 _ _ _ U A D ad).
 pose proof (corner10 _ _ _ U B C bc);pose proof (corner10 _ _ _ U B D bd).
 assert (E:mass S=mass (corners F a c)+mass (corners F a d)+mass (corners F b c)+mass (corners F b d)).
 { unfold S,corners. rewrite <-!counted,<-!linear_add. apply sum_same.
   intros v V;specialize (ab _ V);specialize (cd _ V).
   unfold inside4,adj,Pentagon.bit in *. destruct (disjointb a v),(disjointb b v),
    (disjointb c v),(disjointb d v);simpl in *;lia. }
 unfold S,row in *;lia.
Qed.
