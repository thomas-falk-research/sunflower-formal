(** Improve the weighted inequality by one at every root. *)
Require Export AverageWalk47.
Import ListNotations. Local Open Scope nat_scope.

Lemma limit47 e k : bound false e k<8.
Proof. unfold bound;destruct e,(k<=?9);lia. Qed.
Lemma low47 z m p : forall i,nth i (limits47 z m p) 0<=8.
Proof.
 intros [|[|[|[|i]]]];unfold limits47;cbn [nth].
 - destruct (3<?m);[lia|pose proof (limit47 (special z m p) (kd z p));lia].
 - unfold flag47;destruct (2<?m);lia.
 - unfold flag47;destruct (1<?m);lia.
 - unfold flag47;destruct (0<?m);lia.
 - destruct i;auto;cbn;lia.
Qed.
Lemma reverse47 F R a b c d :
 rev47 (ps F R a b c d)=ps F R d c b a.
Proof.
 unfold rev47,ps;cbn [i j Profiles.k Profiles.l Profiles.u v].
 rewrite (pair_flip F R c d),(pair_flip F R b d),(pair_flip F R b c),
  (pair_flip F R a d),(pair_flip F R a c),(pair_flip F R a b);reflexivity.
Qed.

Lemma block_equal47 F R a b c d m z :
 Regular 4 F -> In R F -> Frame R a b c d -> Special.ordered F R a b c d m ->
 let p:=ps F R a b c d in
 compatible z m p ->
 length (Meeting R F)=1+Profiles.pairs p+tr z+s F R a+s F R b+s F R c+s F R d ->
 score z m p=47 ->
 ((3<?m)=false -> s F R d=bound false (special z m p) (kd z p)) -> False.
Proof.
 intros U I H O p K L T D. pose proof (read_cert47 _ _ _ K T) as G.
 assert (V:Frame R d c b a) by (apply (frame_order _ _ _ _ _ _ _ _ _ H);apply (Permutation_rev [a;b;c;d])).
 destruct O as (A&B&C&M).
 destruct (align47 _ _ _ _ _ _ (limits47 z m p) U I V) as (J&Y&Q&Z&P&W).
 - unfold limits47;cbn [nth];rewrite M;destruct (marked F R d);[auto|];pose proof (limit47 (special z m p) (kd z p));lia.
 - unfold limits47,flag47;cbn [nth];rewrite C;destruct (marked F R c);auto;lia.
 - unfold limits47,flag47;cbn [nth];rewrite B;destruct (marked F R b);auto;lia.
 - unfold limits47,flag47;cbn [nth];rewrite A;destruct (marked F R a);auto;lia.
 - unfold p in G;rewrite reverse47,P in G.
   refine (run47 _ _ _ _ _ _ _ (tr z) Q Z _ (low47 _ _ _) eq_refl _ G).
   + unfold limits47;cbn [nth];destruct (3<?m) eqn:Low;[lia|intros _;symmetry;apply D;reflexivity].
   + rewrite <-P,W,L. unfold Profiles.pairs,p,ps;cbn [i j Profiles.k Profiles.l Profiles.u v].
     rewrite (pair_flip F R c d),(pair_flip F R b d),(pair_flip F R b c),
       (pair_flip F R a d),(pair_flip F R a c),(pair_flip F R a b);lia.
Qed.

Lemma local47 F R : Regular 4 F -> In R F ->
 (mass (Meeting R F)<=47+gain (weights F) R)%Z.
Proof.
 intros U I.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 set (z:=recolor f (raw F R a b c d)).
 set (p:=ps F R a b c d).
 assert (V:compatible z m p) by (exact (get_compatible _ _ _ _ _ _ _ _ U I H O L N K)).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&G).
 fold z p in KA,KB,KC,KD,G.
 assert (Q:Point (0<?m) (special z m p) (ka z p) (s F R a) (mx F a) /\
           Point (1<?m) (special z m p) (kb z p) (s F R b) (mx F b) /\
           Point (2<?m) (special z m p) (kc z p) (s F R c) (mx F c) /\
           Point (3<?m) (special z m p) (kd z p) (s F R d) (mx F d)).
 { rewrite KA,KB,KC,KD. unfold z;rewrite (paint_special f N).
   pose proof (exception_ok _ _ _ _ _ _ _ U I H O) as W.
   destruct O as (A&B&C&D). frame_split H.
   split;[apply realise_point;try assumption;[apply inside;auto|intros E T;apply W in E as [-> _];discriminate]|].
   split;[apply realise_point;try assumption;[apply inside;auto|intros E T;apply W in E as [-> _];discriminate]|].
   split;apply realise_point;try assumption;[apply inside;auto|intros E _;apply W in E;tauto|
        apply inside;auto|intros E _;apply W in E;tauto]. }
 destruct Q as (A&B&C&D).
 pose proof (flag _ _ _ _ _ D) as FD.
 apply point_cap in A,B,C,D. pose proof (score_bound _ _ _ V) as M.
 rewrite (gain_eq _ _ U I),(tsum_perm _ _ _ P);cbn [tally].
 rewrite <-KA,<-KB,<-KC,<-KD. unfold mass;rewrite G.
 apply Z.nlt_ge;intro Bad.
 assert (E:score z m p=47) by (unfold score in *;cbv zeta in *;lia).
 apply (block_equal47 _ _ _ _ _ _ _ _ U I H O V G E).
 intro Low;rewrite Low in FD,D. symmetry in FD;apply orb_false_iff in FD as [J _].
 unfold score in E;cbv zeta in E;rewrite Low in E.
 fold p;unfold contribution in A,B,C,D,Bad;rewrite J in D,Bad;lia.
Qed.

Theorem average47 F :
 Uniform 4 F -> Distinct F -> ~ ContainsKSunflower 3 F ->
 (tally (fun R=>mass (Meeting R F)) F<=47*mass F)%Z.
Proof.
 intros U D N. assert (V:Regular 4 F) by (split;auto).
 pose proof (gain_nonpositive F _ (weights_valid _ V)) as J.
 assert (K:forall L,incl L F ->
   (tally (fun R=>mass (Meeting R F)) L<=47*mass L+tally (gain (weights F)) L)%Z).
 { induction L as [|R L IH];intro I;[reflexivity|].
   specialize (IH (fun x X=>I x (in_cons _ _ _ X))).
   pose proof (local47 _ _ V (I R (in_eq _ _))) as B.
   cbn [tally]. unfold mass in *;cbn [length];rewrite Nat2Z.inj_succ;lia. }
 specialize (K F (incl_refl _));lia.
Qed.
