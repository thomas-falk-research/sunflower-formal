Require Export Order.
Import ListNotations. Local Open Scope nat_scope.
Lemma recover F R a b c d f :
 Regular 4 F -> In R F -> Frame R a b c d -> Inj f ->
 let z:=recolor f (raw F R a b c d) in let p:=ps F R a b c d in
 ka z p=k F R a /\ kb z p=k F R b /\ kc z p=k F R c /\ kd z p=k F R d /\
 length (Meeting R F)=1+Profiles.pairs p+tr z+s F R a+s F R b+s F R c+s F R d.
Proof.
 intros U I H N. cbv zeta. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 assert (C:In c R) by (apply inside;auto). assert (D:In d R) by (apply inside;auto).
 pose proof (k_count _ _ _ _ _ _ U I H) as KA.
 pose proof (k_count _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H)) as KB.
 pose proof (k_count _ _ _ _ _ _ U I (frame_cabd _ _ _ _ _ H)) as KC.
 pose proof (k_count _ _ _ _ _ _ U I (frame_dabc _ _ _ _ _ H)) as KD.
 rewrite (pair_flip F R b a) in KB.
 rewrite (pair_flip F R c a),(pair_flip F R c b) in KC.
 rewrite (pair_flip F R d a),(pair_flip F R d b),(pair_flip F R d c) in KD.
 pose proof (proj1 (expand R a b c d H F)) as G.
 rewrite (full_ct _ _ U I),(single_length _ _ _ A),(single_length _ _ _ B),
   (single_length _ _ _ C),(single_length _ _ _ D) in G.
 unfold ka,kb,kc,kd,Profiles.pairs. rewrite (paint_tr f N).
 unfold recolor,tr,raw,ps. cbn [za zb zc zd i j Profiles.k l u v].
 assert (O:forall x,occupied (f x)=occupied x) by (intro x;unfold occupied;rewrite (paint_ne f N);reflexivity).
 rewrite !O,(pigment_n _ _ _ U I A),(pigment_n _ _ _ U I B),(pigment_n _ _ _ U I C),(pigment_n _ _ _ U I D).
 repeat split;lia.
Qed.
Theorem encode_root F R : Regular 4 F -> In R F -> encoding F (weights F) R.
Proof.
 intros U I.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 exists (recolor f (raw F R a b c d)),m,(ps F R a b c d),
  (s F R a),(s F R b),(s F R c),(s F R d),(mx F a),(mx F b),(mx F c),(mx F d).
 split;[exact (get_compatible _ _ _ _ _ _ _ _ U I H O L N K)|].
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&G).
 rewrite KA,KB,KC,KD,(paint_special f N).
 pose proof (exception_ok _ _ _ _ _ _ _ U I H O) as W.
 destruct O as (A&B&C&D). frame_split H.
 split;[apply realise_point;try assumption;[apply inside;auto|intros E T;apply W in E as [-> _];discriminate]|].
 split;[apply realise_point;try assumption;[apply inside;auto|intros E T;apply W in E as [-> _];discriminate]|].
 split;[apply realise_point;try assumption;[apply inside;auto|intros E _;apply W in E;tauto]|].
 split;[apply realise_point;try assumption;[apply inside;auto|intros E _;apply W in E;tauto]|].
 split;[exact G|]. rewrite (gain_eq _ _ U I),(tsum_perm _ _ _ P). cbn [tally]. lia.
Qed.
Print Assumptions encode_root.
