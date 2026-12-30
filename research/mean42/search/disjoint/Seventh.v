(** Two short layers plus the partition of the rest. No finite support hypothesis. *)
Require Export Pentagon Bounds.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Definition dense18 F := forall v,In v F -> 18<=num v F.
Definition seven F a b c d e f g :=
 In a F /\ In b F /\ In c F /\ In d F /\ In e F /\ In f F /\ In g F /\
 Disjoint a b /\ Disjoint b c /\ Disjoint c d /\ Disjoint d e /\
 Disjoint e f /\ Disjoint f g /\ Disjoint g a.

Lemma pair_or_stable L : Intersecting L \/ exists a b, In a L /\ In b L /\ Disjoint a b.
Proof.
 assert (K:forall a, (exists b,In b L /\ Disjoint a b) \/ ~(exists b,In b L /\ Disjoint a b)).
 { intro a;destruct (split_list L (Disjoint a)) as [D|D].
   - intros b _;rewrite <-disjointb_correct;destruct (disjointb a b);intuition discriminate.
   - auto.
   - right;intros (b&B&H);apply (D _ B H). }
 destruct (split_list L (fun a=>exists b,In b L /\ Disjoint a b) (fun a _=>K a)) as [(a&A&b&B&P)|N].
 - right;exists a,b;auto.
 - left;intros a b A B D;apply (N _ A);exists b;auto.
Qed.
Lemma both_small F Z a b : Regular 4 F -> In a F -> In b F -> Disjoint a b ->
 incl (miss a F) Z -> incl (miss b F) Z -> num a F+num b F<=length Z.
Proof.
 intros U A B D P Q.
 unfold num. rewrite <-app_length. apply NoDup_incl_length;[|apply incl_app;auto].
 assert (H:forall x, In x (miss a F) -> ~In x (miss b F)).
 { intros x I J;apply in_DisjointFrom in I as [I K];apply in_DisjointFrom in J as [_ T].
   apply (triangle _ U a b x A B I D T),Disjoint_sym,K. }
 assert (X:NoDup (miss a F)) by (apply NoDup_filter,simple,U).
 assert (Y:NoDup (miss b F)) by (apply NoDup_filter,simple,U).
 clear P Q. generalize (miss a F) X H;clear H X.
 intros L W;induction W;[auto|]. intro Dis;constructor.
 - rewrite in_app_iff;intros [T|T];[contradiction|apply (Dis _ (in_eq _ _) T)].
 - apply IHW;intros;apply Dis;right;auto.
Qed.
Lemma fourth_layer F v : Regular 4 F -> length F=69 -> dense18 F -> ~loop5 F -> In v F ->
 bipartite F \/ exists b c d e f g,seven F v b c d e f g.
Proof.
 intros U L M N V. destruct (layers _ _ U N V) as (X&Y&Z&P&H&I&J&K&R&E).
 destruct (subperm _ _ _ P) as (XF&YZ&_).
 destruct (subperm _ _ _ (Permutation_refl (Y++Z))) as (Y1&Z1&_).
 assert (YF:incl Y F) by (eapply incl_tran;eauto). assert (ZF:incl Z F) by (eapply incl_tran;eauto).
 assert (allF:incl F (X++Y++Z)) by (intros w W;eapply Permutation_in;eauto).
 assert (A:18<=length X) by (rewrite H;auto).
 assert (B:18<=length Y).
 { destruct (Exists_exists (fun _ :row=>True) X) as [W _].
   assert (T:Exists (fun _ :row=>True) X) by (destruct X;[simpl in A;lia|constructor;auto]).
   destruct (W T) as (x&Q&_). apply (Nat.le_trans _ _ _ (M _ (XF _ Q))).
   apply NoDup_incl_length;[apply NoDup_filter,simple,U|].
   intros w G;apply in_DisjointFrom in G as [G O]. apply allF in G;rewrite !in_app_iff in G.
   destruct G as [G|[G|G]];[exfalso;apply (I _ _ Q G O)|auto|exfalso;apply (K _ _ Q G O)]. }
 pose proof (Permutation_length P) as Len;rewrite !app_length in Len.
 set (S:=filter (reaches Y) Z). set (T:=filter (fun x=>negb (reaches Y x)) Z).
 assert (Q:Permutation Z (S++T)) by apply part_perm.
 destruct (subperm _ _ _ Q) as (SZ&TZ&_).
 assert (YT:sealed Y T).
 { intros y t D G O;apply filter_In in G as [_ G];apply negb_true_iff in G.
   apply Bool.not_true_iff_false in G;apply G,reaches_spec;exists y;auto. }
 assert (W:forall t, In t T -> incl (miss t F) Z).
 { intros t D w G;apply in_DisjointFrom in G as [G O];apply Disjoint_sym in O.
   apply allF in G;rewrite !in_app_iff in G. destruct G as [G|[G|G]];auto.
   - exfalso;apply (K _ _ G (TZ _ D) O).
   - exfalso;apply (YT _ _ G D O). }
 assert (TT:Intersecting T).
 { intros a b AA BB O. pose proof (ZF _ (TZ _ AA)) as A1;pose proof (ZF _ (TZ _ BB)) as B1.
   pose proof (both_small _ _ _ _ U A1 B1 O (W _ AA) (W _ BB)).
   pose proof (M _ A1);pose proof (M _ B1);lia. }
 destruct (pair_or_stable S) as [SS|(d&e&D&C&O)].
 - left;exists (X++S),(Y++T);split.
   + eapply Permutation_trans;[exact P|]. rewrite <-app_assoc.
     apply Permutation_app_head. eapply Permutation_trans;[apply Permutation_app_head,Q|apply Permutation_app_swap_app].
   + split;apply join_stable;auto. intros x z x1 z1;apply K;auto.
 - right. pose proof (ZF _ (SZ _ D)) as DF;pose proof (ZF _ (SZ _ C)) as EF.
   apply filter_In in D as [_ D];apply filter_In in C as [_ C].
   apply reaches_spec in D as (c&CY&cd);apply reaches_spec in C as (f&FY&fe).
   destruct (R _ CY) as (b&BX&bc);destruct (R _ FY) as (g&GX&gf).
   rewrite E in BX,GX;apply in_DisjointFrom in BX as [BF vb];apply in_DisjointFrom in GX as [GF vg].
   exists b,c,d,e,f,g. unfold seven;repeat split;auto using Disjoint_sym.
Qed.

Local Open Scope Z_scope.
Definition extra F a:=mass (miss a F)-18.
Definition level F a b c d e f g :=
 extra F a+extra F b+extra F c+extra F d+extra F e+extra F f+extra F g.
Definition ceiling7 F n:=forall a b c d e f g,seven F a b c d e f g -> level F a b c d e f g<=n.
Definition hits a b c d e f g v:=adj a v+adj b v+adj c v+adj d v+adj e v+adj f v+adj g v.
Lemma shift7 F a b c d e f g : seven F a b c d e f g -> seven F b c d e f g a.
Proof. unfold seven;intros (?&?&?&?&?&?&?&?&?&?&?&?&?&?);repeat split;auto. Qed.
Ltac rotations7 H :=
 let B:=fresh "Brot" in let C:=fresh "Crot" in let D:=fresh "Drot" in
 let E:=fresh "Erot" in let G:=fresh "Frot" in let J:=fresh "Grot" in
 pose proof (shift7 _ _ _ _ _ _ _ _ H) as B;
 pose proof (shift7 _ _ _ _ _ _ _ _ B) as C;
 pose proof (shift7 _ _ _ _ _ _ _ _ C) as D;
 pose proof (shift7 _ _ _ _ _ _ _ _ D) as E;
 pose proof (shift7 _ _ _ _ _ _ _ _ E) as G;
 pose proof (shift7 _ _ _ _ _ _ _ _ G) as J.

Lemma forbid F a b c d e f g v : Regular 4 F -> ~loop5 F -> In v F ->
 seven F a b c d e f g -> adj a v+adj b v<=1 /\ adj a v+adj d v<=1.
Proof.
 intros U N V (A&B&C&D&E&G&H&ab&bc&cd&_);split;[eapply adj_edge;eauto|].
 pose proof (adj01 a v);pose proof (adj01 d v).
 assert (~(adj a v=1 /\ adj d v=1)).
 { rewrite !adj_one;intros [P Q];apply N. exists v,a,b,c,d;split.
   - intros x [<-|[<-|[<-|[<-|[<-|[]]]]]];auto.
   - repeat split;auto using Disjoint_sym. }
 lia.
Qed.
Lemma two_consecutive a b c d e f g :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=e -> 0<=f -> 0<=g ->
 a+b<=1 /\ a+d<=1 -> b+c<=1 /\ b+e<=1 -> c+d<=1 /\ c+f<=1 ->
 d+e<=1 /\ d+g<=1 -> e+f<=1 /\ e+a<=1 -> f+g<=1 /\ f+b<=1 -> g+a<=1 /\ g+c<=1 ->
 a+b+c+d+e+f+g<=2 /\
 (a+b+c+d+e+f+g<=1 \/ a+c=2 \/ b+d=2 \/ c+e=2 \/ d+f=2 \/ e+g=2 \/ f+a=2 \/ g+b=2).
Proof. lia. Qed.
Lemma hit_bound F a b c d e f g v : Regular 4 F -> ~loop5 F -> In v F ->
 seven F a b c d e f g -> hits a b c d e f g v<=2 /\
 (hits a b c d e f g v<=1 \/ adj a v+adj c v=2 \/ adj b v+adj d v=2 \/
  adj c v+adj e v=2 \/ adj d v+adj f v=2 \/ adj e v+adj g v=2 \/ adj f v+adj a v=2 \/ adj g v+adj b v=2).
Proof.
 intros U N V H. rotations7 H. unfold hits;apply two_consecutive;
 first [apply adj01 |eapply forbid;[exact U|exact N|exact V|eassumption]].
Qed.
Lemma max12 F : Regular 4 F -> length F=69%nat -> ~loop5 F -> ceiling7 F 12.
Proof.
 intros U L N a b c d e f g H.
 assert (T:tally (hits a b c d e f g) F<=mass F*2).
 { apply sum_below;intros v V;apply (hit_bound _ _ _ _ _ _ _ _ _ U N V H). }
 unfold hits in T. rewrite !linear_add,!count_adj in T. unfold level,extra,mass in *. rewrite L in T;lia.
Qed.
Lemma extra_min F a : dense18 F -> In a F -> 0<=extra F a.
Proof. intros M A;specialize (M a A);unfold num,extra,mass in *;lia. Qed.
Lemma extra_max F : Regular 4 F -> length F=69%nat -> dense18 F -> ~loop5 F ->
 bipartite F \/ forall a,In a F -> extra F a<=12.
Proof.
 intros U L M N. destruct (choose_win F ltac:(intro K;rewrite K in L;discriminate)) as (a&A&W).
 destruct (fourth_layer F a U L M N A) as [B|(b&c&d&e&f&g&H)];auto. right.
 pose proof (max12 _ U L N _ _ _ _ _ _ _ H) as J. unfold level in J.
 destruct H as (_&B&C&D&E&G&K&_). apply (extra_min _ _ M) in B,C,D,E,G,K.
 intros x X;specialize (W x X);unfold num,extra,mass in *;lia.
Qed.

Lemma replace7 F v n a b c d e f g : ceiling7 F n -> In v F ->
 seven F a b c d e f g -> n<=level F a b c d e f g ->
 adj a v+adj c v=2 -> extra F v<=extra F b*adj a v.
Proof.
 intros W V H J P. pose proof (adj01 a v);pose proof (adj01 c v).
 assert (A:adj a v=1) by lia. assert (C:adj c v=1) by lia. rewrite A,Z.mul_1_r.
 apply adj_one in A,C. specialize (W a v c d e f g).
 assert (T:seven F a v c d e f g).
 { destruct H as (?&?&?&?&?&?&?&?&?&?&?&?&?&?);unfold seven;repeat split;auto using Disjoint_sym. }
 specialize (W T);unfold level in *;lia.
Qed.
Definition charge F a b c d e f g v :=
 12*(2-hits a b c d e f g v)+
 extra F b*adj a v+extra F c*adj b v+extra F d*adj c v+extra F e*adj d v+
 extra F f*adj e v+extra F g*adj f v+extra F a*adj g v.
Lemma charge7 F n a b c d e f g : Regular 4 F -> ~loop5 F -> dense18 F ->
 ceiling7 F n -> seven F a b c d e f g -> n<=level F a b c d e f g ->
 forall v,In v F -> extra F v<=12 -> extra F v<=charge F a b c d e f g v.
Proof.
 intros U N M W H J v V K.
 destruct (hit_bound _ _ _ _ _ _ _ _ _ U N V H) as [T B].
 assert (G:forall x y,In x F -> 0<=extra F x*adj y v).
 { intros x y Y;apply Z.mul_nonneg_nonneg;[apply extra_min;auto|apply adj01]. }
 destruct (proj1 (conj H H)) as (A1&A2&A3&A4&A5&A6&A7&_).
 pose proof (G _ a A2);pose proof (G _ b A3);pose proof (G _ c A4);pose proof (G _ d A5).
 pose proof (G _ e A6);pose proof (G _ f A7);pose proof (G _ g A1).
 rotations7 H. unfold charge.
 destruct B as [B|[B|[B|[B|[B|[B|[B|B]]]]]]];[lia|..];
 match type of B with
 | adj ?x _ + adj ?z _=2 =>
   match goal with
   | R:seven F x ?y z _ _ _ _ |- _ =>
     let Q:=fresh in pose proof (replace7 _ _ _ _ _ _ _ _ _ _ W V R (ltac:(unfold level in *;lia)) B) as Q;lia
   end
 end.
Qed.

Lemma quadratic a b c d e f g :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=e -> 0<=f -> 0<=g ->
 a+b+c+d+e+f+g<=12 ->
 a*b+b*c+c*d+d*e+e*f+f*g+g*a<=48.
Proof.
 intros. set (x:=a+c+e). set (y:=b+d+f).
 assert (T:x*y+y*g+g*x<=48).
 { assert (Hxy:0<=x+y+g<=12) by (unfold x,y;lia).
   pose proof (Z.square_nonneg (x-y));pose proof (Z.square_nonneg (x-g));pose proof (Z.square_nonneg (y-g)).
   assert ((x+y+g)^2<=144) by nia. nia. }
 unfold x,y in T;nia.
Qed.
Lemma combine7 a b c d e f g o :
 o-18*69<=12*(2*69-(a+b+c+d+e+f+g))+(b-18)*a+(c-18)*b+(d-18)*c+(e-18)*d+(f-18)*e+(g-18)*f+(a-18)*g ->
 a-18+(b-18)+(c-18)+(d-18)+(e-18)+(f-18)+(g-18)<=12 ->
 (a-18)*(b-18)+(b-18)*(c-18)+(c-18)*(d-18)+(d-18)*(e-18)+(e-18)*(f-18)+(f-18)*(g-18)+(g-18)*(a-18)<=48 ->
 o<=1506.
Proof. intros S T H. assert (Q:forall u v,(v-18)*u=(u-18)*(v-18)+18*(v-18)) by (intros;ring).
 rewrite (Q a b),(Q b c),(Q c d),(Q d e),(Q e f),(Q f g),(Q g a) in S;lia. Qed.
Lemma charge_sum F n a b c d e f g : Regular 4 F -> length F=69%nat -> ~loop5 F -> dense18 F ->
 (forall a,In a F -> extra F a<=12) -> ceiling7 F n ->
 seven F a b c d e f g -> n<=level F a b c d e f g -> ordered F<=1506.
Proof.
 intros U L N M D W H J.
 assert (S:tally (extra F) F<=tally (charge F a b c d e f g) F).
 { apply sum_lte;intros v V;apply (charge7 _ _ _ _ _ _ _ _ _ U N M W H J v V);auto. }
 unfold charge,hits in S.
 rewrite !linear_add in S. repeat rewrite linear_mul in S.
 rewrite sum_sub,linear_const,!linear_add,!count_adj in S.
 pose proof (max12 _ U L N _ _ _ _ _ _ _ H) as T. unfold level in T.
 destruct H as (A&B&C&E&G&K&Y&_). apply (extra_min _ _ M) in A,B,C,E,G,K,Y.
 pose proof (quadratic _ _ _ _ _ _ _ A B C E G K Y T).
 unfold extra in *. rewrite sum_sub,linear_const in S.
 assert (MF:mass F=69) by (unfold mass;rewrite L;reflexivity).
 unfold Family,row in *. rewrite !MF in S.
 apply (combine7 (mass (miss a F)) (mass (miss b F)) (mass (miss c F)) (mass (miss d F))
   (mass (miss e F)) (mass (miss f F)) (mass (miss g F)));[exact S|exact T|exact H].
Qed.
Lemma seven_limit F : Regular 4 F -> length F=69%nat -> ~loop5 F -> dense18 F ->
 (forall a,In a F -> extra F a<=12) -> 1506<ordered F ->
 forall k:nat,ceiling7 F (12-Z.of_nat k).
Proof.
 intros U L N M D O k;induction k as [|k IH].
 - apply max12;auto.
 - intros a b c d e f g H. pose proof (IH _ _ _ _ _ _ _ H) as T.
   destruct (Z_le_dec (12-Z.of_nat k) (level F a b c d e f g)) as [J|J];[|lia].
   pose proof (charge_sum _ _ _ _ _ _ _ _ _ U L N M D IH H J);lia.
Qed.
Theorem dense_graph F : Regular 4 F -> length F=69%nat -> ~loop5 F -> dense18 F ->
 bipartite F \/ ordered F<=1506.
Proof.
 intros U L N M. destruct (extra_max F U L M N) as [B|D];auto.
 destruct (Z_le_gt_dec (ordered F) 1506) as [OK|High];auto.
 destruct (choose_win F ltac:(intro K;rewrite K in L;discriminate)) as (a&A&_).
 destruct (fourth_layer _ _ U L M N A) as [B|(b&c&d&e&f&g&K)];auto. exfalso.
 pose proof (seven_limit _ U L N M D (ltac:(lia)) 13%nat _ _ _ _ _ _ _ K) as T.
 destruct K as (_&B&C&E&G&Q&Y&_). apply (extra_min _ _ M) in A,B,C,E,G,Q,Y.
 unfold level in T;lia.
Qed.

Lemma triple_pos F R : 0<=triples F R.
Proof. unfold triples. generalize R at 2. intro L;induction L;cbn [tally];lia. Qed.
Lemma singleton_bound F R x : Regular 4 F -> In R F -> In x R -> (s F R x<=10)%nat.
Proof. intros U I X;apply at_most;[apply Lx_reg,U|apply link_in;auto]. Qed.
Lemma floor18 F : Regular 4 F -> length F=69%nat -> capped F 16 -> dense18 F.
Proof.
 intros U L M v V. pose proof (row_bill _ _ U V) as T.
 unfold bill in T. rewrite (incidence_tally 4 _ _ _ U V) in T.
 assert (A:tally (fun x=>2*(deg F x+Z.of_nat (s F v x))) v <=mass v*52).
 { apply sum_below;intros x X. pose proof (singleton_bound _ _ _ U V X).
   assert (I:In x (points F)) by (apply in_points;exists v;auto). specialize (M _ I);lia. }
 pose proof (triple_pos F v). pose proof (member_size _ _ U _ V).
 pose proof (meeting_disjoint_partition v F). unfold mass,num,miss in *;lia.
Qed.
Theorem capped_pentagon F : Regular 4 F -> length F=69%nat -> capped F 16 ->
 bipartite F \/ seeded F.
Proof.
 intros U L M. destruct (loop_dec F) as [B|N];[right;apply seeds;auto|].
 destruct (dense_graph _ U L N (floor18 _ U L M)) as [B|J];auto.
 pose proof (Bounds.cap16 _ U L M). pose proof (partition_sum F F).
 unfold ordered,total_meetings,mass in *;rewrite L in H0;lia.
Qed.
