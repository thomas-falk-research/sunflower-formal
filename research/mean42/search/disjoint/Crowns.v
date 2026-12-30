(** Better seven-walk count using three disjoint neighbourhoods. *)
Require Export Endpoint.
Import ListNotations. Local Open Scope Z_scope.

Definition space3 b e f v:=1-adj b v-adj e v-adj f v.
Lemma space3_ok F a b c d e f g v : Regular 4 F -> ~loop5 F -> In v F ->
 seven F a b c d e f g -> 0<=space3 b e f v /\
 (adj a v+adj c v=2 -> space3 b e f v=1).
Proof.
 intros U N V H. rotations7 H.
 pose proof (forbid _ _ _ _ _ _ _ _ _ U N V H).
 pose proof (forbid _ _ _ _ _ _ _ _ _ U N V Brot).
 pose proof (forbid _ _ _ _ _ _ _ _ _ U N V Crot).
 pose proof (forbid _ _ _ _ _ _ _ _ _ U N V Erot).
 pose proof (forbid _ _ _ _ _ _ _ _ _ U N V Frot).
 pose proof (adj01 a v);pose proof (adj01 b v);pose proof (adj01 c v).
 pose proof (adj01 e v);pose proof (adj01 f v). unfold space3. lia.
Qed.
Lemma space3_total F x y z : length F=69%nat -> dense18 F ->
 In x F -> In y F -> In z F -> Seventh.extra F x*tally (space3 x y z) F<=15*Seventh.extra F x.
Proof.
 intros L M X Y Z. rewrite Z.mul_comm. apply Z.mul_le_mono_nonneg_r;[apply extra_min;auto|].
 unfold space3. rewrite !sum_sub,!count_adj,linear_const.
 pose proof (M _ X);pose proof (M _ Y);pose proof (M _ Z). unfold mass,num,row,miss in *. lia.
Qed.
Definition reserve F a b c d e f g v:=
 12*(2-hits a b c d e f g v)+
 Seventh.extra F b*space3 b e f v+Seventh.extra F c*space3 c f g v+Seventh.extra F d*space3 d g a v+
 Seventh.extra F e*space3 e a b v+Seventh.extra F f*space3 f b c v+Seventh.extra F g*space3 g c d v+
 Seventh.extra F a*space3 a d e v.
Lemma pay_space F n a b c d e f g : Regular 4 F -> ~loop5 F -> dense18 F ->
 ceiling7 F n -> seven F a b c d e f g -> n<=Seventh.level F a b c d e f g ->
 forall v,In v F -> Seventh.extra F v<=12 -> Seventh.extra F v<=reserve F a b c d e f g v.
Proof.
 intros U N M W H J v V K.
 destruct (hit_bound _ _ _ _ _ _ _ _ _ U N V H) as [T B].
 assert (G:forall i j k l m o p,seven F i j k l m o p -> 0<=Seventh.extra F j*space3 j m o v).
 { intros i j k l m o p R. apply Z.mul_nonneg_nonneg.
   - apply (extra_min _ _ M). exact (proj1 (proj2 R)).
   - apply (space3_ok _ _ _ _ _ _ _ _ _ U N V R). }
 rotations7 H.
 pose proof (G _ _ _ _ _ _ _ H);pose proof (G _ _ _ _ _ _ _ Brot);
 pose proof (G _ _ _ _ _ _ _ Crot);pose proof (G _ _ _ _ _ _ _ Drot);
 pose proof (G _ _ _ _ _ _ _ Erot);pose proof (G _ _ _ _ _ _ _ Frot);
 pose proof (G _ _ _ _ _ _ _ Grot). unfold reserve.
 destruct B as [B|[B|[B|[B|[B|[B|[B|B]]]]]]];[lia|..];
 match type of B with
 | adj ?x _ + adj ?z _=2 =>
   match goal with
   | R:seven F x ?y z _ _ _ _ |- _ =>
     let Q:=fresh in pose proof (replace7 _ _ _ _ _ _ _ _ _ _ W V R (ltac:(unfold Seventh.level in *;lia)) B) as Q;
     pose proof (adj01 x v);pose proof (adj01 z v);
     rewrite (proj2 (space3_ok _ _ _ _ _ _ _ _ _ U N V R) B),Z.mul_1_r;
     rewrite (ltac:(lia):adj x v=1),Z.mul_1_r in Q;lia
   end
 end.
Qed.

Lemma reserve_sum F n a b c d e f g : Regular 4 F -> length F=69%nat -> ~loop5 F -> dense18 F ->
 (forall a,In a F -> Seventh.extra F a<=12) -> ceiling7 F n ->
 seven F a b c d e f g -> n<=Seventh.level F a b c d e f g -> Parity.ordered F<=1422.
Proof.
 intros U L N M D W H J.
 assert (S:tally (Seventh.extra F) F<=tally (reserve F a b c d e f g) F).
 { apply sum_lte;intros v V;apply (pay_space _ _ _ _ _ _ _ _ _ U N M W H J v V);auto. }
 unfold reserve,hits in S. rewrite !linear_add in S. repeat rewrite linear_mul in S.
 rewrite sum_sub,linear_const,!linear_add,!count_adj in S.
 pose proof (max12 _ U L N _ _ _ _ _ _ _ H) as T. unfold Seventh.level in T.
 destruct H as (A1&A2&A3&A4&A5&A6&A7&_).
 pose proof (space3_total _ _ _ _ L M A2 A5 A6).
 pose proof (space3_total _ _ _ _ L M A3 A6 A7).
 pose proof (space3_total _ _ _ _ L M A4 A7 A1).
 pose proof (space3_total _ _ _ _ L M A5 A1 A2).
 pose proof (space3_total _ _ _ _ L M A6 A2 A3).
 pose proof (space3_total _ _ _ _ L M A7 A3 A4).
 pose proof (space3_total _ _ _ _ L M A1 A4 A5).
 unfold Seventh.extra in *. rewrite sum_sub,linear_const in S.
 assert (MF:mass F=69) by (unfold mass;rewrite L;reflexivity).
 unfold Parity.ordered,Family,row in *. lia.
Qed.
Lemma tight_limit F : Regular 4 F -> length F=69%nat -> ~loop5 F -> dense18 F ->
 (forall a,In a F -> Seventh.extra F a<=12) -> 1422<Parity.ordered F ->
 forall k:nat,ceiling7 F (12-Z.of_nat k).
Proof.
 intros U L N M D O k;induction k as [|k IH].
 - apply max12;auto.
 - intros a b c d e f g H. pose proof (IH _ _ _ _ _ _ _ H) as T.
   destruct (Z_le_dec (12-Z.of_nat k) (Seventh.level F a b c d e f g)) as [J|J];[|lia].
   pose proof (reserve_sum _ _ _ _ _ _ _ _ _ U L N M D IH H J);lia.
Qed.
Theorem tight_graph F : Regular 4 F -> length F=69%nat -> ~loop5 F -> dense18 F ->
 bipartite F \/ Parity.ordered F<=1422.
Proof.
 intros U L N M. destruct (extra_max F U L M N) as [B|D];auto.
 destruct (Z_le_gt_dec (Parity.ordered F) 1422) as [OK|High];auto.
 destruct (choose_win F ltac:(intro K;rewrite K in L;discriminate)) as (a&A&_).
 destruct (fourth_layer _ _ U L M N A) as [B|(b&c&d&e&f&g&K)];auto. exfalso.
 pose proof (tight_limit _ U L N M D (ltac:(lia)) 13%nat _ _ _ _ _ _ _ K) as T.
 destruct K as (_&B&C&E&G&Q&Y&_). apply (extra_min _ _ M) in A,B,C,E,G,Q,Y.
 unfold Seventh.level in T;lia.
Qed.

Theorem dense_eleven F : Regular 4 F -> length F=69%nat -> dense18 F ->
 bipartite F \/ eleven F.
Proof.
 intros U L M. destruct (loop_dec F) as [B|N].
 - right. apply reduce_seed;auto using seeds.
 - destruct (tight_graph _ U L N M) as [B|Q];auto.
   pose proof (edges69 _ U L);lia.
Qed.
Theorem if_meeting51 : MeetingBound 4 51 ->
 forall F, Regular 4 F -> length F=69%nat -> bipartite F \/ eleven F.
Proof.
 intros B F U L. apply dense_eleven;auto.
 intros R I. destruct U as (A&C&D).
 specialize (B F R A C D I). pose proof (meeting_disjoint_partition R F). unfold num,miss;lia.
Qed.
