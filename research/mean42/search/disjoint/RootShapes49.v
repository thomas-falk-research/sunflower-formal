Require Export RootTable49.
Import ListNotations. Local Open Scope nat_scope.

Definition root49 F R a b c d :=
 ([s F R a;s F R b;s F R c;s F R d], ps F R a b c d).
Definition attained49 F R :=
 exists a b c d, Frame R a b c d /\ In (root49 F R a b c d) shapes49.

Section Fixed.
Variables (F:Family) (R:list nat).
Definition detects49 (q:policy) :=
 forall a b c d, Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true -> attained49 F R.
Lemma detect49_left q : detects49 q -> detects49 (left_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma detect49_mid q : detects49 q -> detects49 (mid_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma detect49_right q : detects49 q -> detects49 (right_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Lemma detect49_either q r : detects49 q -> detects49 r -> detects49 (either q r).
Proof.
 intros T S a b c d H;unfold either.
 rewrite orb_true_iff;intros [X|X];[apply (T _ _ _ _ H X)|apply (S _ _ _ _ H X)].
Qed.
Lemma detect49_orders q : detects49 q -> detects49 (any_order q).
Proof.
 intro H.
 pose proof (detect49_either _ _ H (detect49_right _ H)) as T.
 pose proof (detect49_either _ _ T (detect49_either _ _ (detect49_mid _ T) (detect49_right _ (detect49_mid _ T)))) as U.
 pose proof (detect49_left _ U) as A.
 exact (detect49_either _ _ U (detect49_either _ _ A (detect49_either _ _ (detect49_mid _ A) (detect49_right _ (detect49_mid _ A))))).
Qed.

Lemma eq6_sound49 p q : eq6_49 p q=true -> p=q.
Proof.
 destruct p,q;unfold eq6_49;cbn [Profiles.i Profiles.j Profiles.k Profiles.l Profiles.u Profiles.v].
 rewrite !andb_true_iff,!Nat.eqb_eq. intros (((((A&B)&C)&D)&E)&G);subst;auto.
Qed.

Lemma detect49_match : detects49 match49.
Proof.
 intros a b c d H G. unfold match49 in G. apply existsb_exists in G as ([L p]&I&X).
 apply andb_true_iff in X as [T Q]. apply eq6_sound49 in Q.
 cbn [fst snd] in T,Q. unfold list_eq_dec49 in T;destruct (list_eq_dec _ _ _);try discriminate.
 subst L p. exists a,b,c,d;split;auto.
Qed.

Theorem shape_coverage49 : Regular 4 F -> In R F -> length (Meeting R F)=50 -> attained49 F R.
Proof.
 intros U I G.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L N K) as (J&M&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 apply (detect49_orders _ detect49_match _ _ _ _ H).
 destruct (any_order match49 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)) eqn:Y;auto.
 assert (Z:top49 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=false).
 { unfold top49,either at 1. rewrite Y.
   pose proof (safe_orders _ (safe_either _ _ safe_fork (safe_either _ _ safe_fan safe_square))
      _ _ _ _ _ _ U I H) as X. unfold final_test;rewrite X;reflexivity. }
 exfalso. assert (D:length (Meeting R F)<=49).
 { rewrite E. apply (score_sound _ _ _ _ table49 _ _ _ _ _ _ _ J M W A);[| | | |exact Z].
   all: destruct O as (M1&M2&M3&M4);frame_split H;
     rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto. }
 lia.
Qed.
End Fixed.
