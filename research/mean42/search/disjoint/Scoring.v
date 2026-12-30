Require Export Ranking.
Import ListNotations. Local Open Scope nat_scope.
Theorem cap_from_table q lim : safe q ->
 high_scores q lim Profiles.codes Profiles.tuples=true -> MeetingBound 4 lim.
Proof.
 intros S T F R G D V I.
 assert (U:Regular 4 F) by (split;auto).
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L N K) as (J&M&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 rewrite E. apply (score_sound _ _ _ _ T _ _ _ _ _ _ _ J M W A);[| | | |apply S;auto].
 all: destruct O as (M1&M2&M3&M4);frame_split H;
  rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto.
Qed.
