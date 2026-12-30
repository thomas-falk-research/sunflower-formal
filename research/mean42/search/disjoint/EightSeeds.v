Require Export Loads.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition twice5 a b R := Pentagon.bit (disjointb a R && disjointb b R).
Lemma count_both F a b : tally (twice5 a b) F=mass (common F a b).
Proof.
 unfold twice5;rewrite counted. unfold common,miss,DisjointFrom. rewrite filter_filter_comm;auto.
Qed.
Lemma load26 F a b c d e : Regular 4 F -> length F=69%nat -> circuit F a b c d e ->
 (26<=length (common F a b)+length (common F b c)+length (common F c d)+
 length (common F d e)+length (common F e a))%nat.
Proof.
 intros U L P. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (J:tally (hits5 a b c d e) F<=tally (fun R=>1+twice5 a b R+twice5 b c R+
  twice5 c d R+twice5 d e R+twice5 e a R) F).
 { apply sum_lte;intros R V.
   pose proof (adj_edge F R a c U V A C ac);pose proof (adj_edge F R b d U V B D bd).
   pose proof (adj_edge F R c e U V C E ce);pose proof (adj_edge F R d a U V D A da).
   pose proof (adj_edge F R e b U V E B eb).
   unfold hits5,twice5,adj in *. destruct (disjointb a R),(disjointb b R),(disjointb c R),
     (disjointb d R),(disjointb e R);cbn [andb Pentagon.bit] in *;lia. }
 unfold hits5 in J;rewrite !linear_add,linear_const,!count_adj,!count_both in J.
 pose proof (floor19 _ U L) as N. pose proof (N _ A);pose proof (N _ B).
 pose proof (N _ C);pose proof (N _ D);pose proof (N _ E).
 unfold num,mass in *;lia.
Qed.
Local Open Scope nat_scope.
Lemma pay_sum a b c d e : In (sides a b c d e) (orbit [1;2;2;2;2]) ->
 pay2 a b+pay2 b c+pay2 c d+pay2 d e+pay2 e a=12.
Proof.
 unfold sides,pay2. simpl. intro K. repeat destruct K as [K|K];try contradiction;
 injection K as W V T S R;rewrite <-W,<-V,<-T,<-S,<-R;reflexivity.
Qed.
Theorem eight_from_nine F : Regular 4 F -> length F=69 -> nine_types F -> eight_types F.
Proof.
 intros U L (a&b&c&d&e&P&(r&[J|J]&K)&V).
 2:{ exists a,b,c,d,e;split;auto. split;auto;exists r;auto. }
 subst r. pose proof (pay_sum _ _ _ _ _ K).
 pose proof (load26 _ _ _ _ _ _ U L P).
 pose proof (next_circuit _ _ _ _ _ _ P) as Q.
 pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S.
 pose proof (next_circuit _ _ _ _ _ _ S) as T.
 destruct (common_limit _ _ _ _ _ _ U L P);auto.
 destruct (common_limit _ _ _ _ _ _ U L Q);auto.
 destruct (common_limit _ _ _ _ _ _ U L R);auto.
 destruct (common_limit _ _ _ _ _ _ U L S);auto.
 destruct (common_limit _ _ _ _ _ _ U L T);auto;lia.
Qed.

Theorem unrestricted_branches F : Regular 4 F -> length F=69 ->
 (exists L x, incl L F /\ Regular 4 L /\ Intersecting L /\ length L=35 /\ narrow L x) \/
 (eight_types F /\ forall R, In R F -> 19<=num R F).
Proof.
 intros U L. destruct (branches69 _ U L) as [A|[B C]];[auto|right;split;[apply eight_from_nine;auto|auto]].
Qed.
Theorem via_eight_and_35 :
 (forall L x, Regular 4 L -> Intersecting L -> length L=35 -> narrow L x -> False) ->
 (forall F, Regular 4 F -> length F=69 -> eight_types F ->
   (forall R, In R F -> 19<=num R F) -> False) ->
 GAtMost 4 68.
Proof.
 intros A B. apply via_nine_and_35;auto.
 intros F U L T;apply (B F U L),eight_from_nine;auto.
Qed.
