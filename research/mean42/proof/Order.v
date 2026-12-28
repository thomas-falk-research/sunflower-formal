Require Export Accept.
Import ListNotations. Local Open Scope nat_scope.
Lemma rank_at {X:Type} (p:X->bool) L n x :
 nth_error (filter p L ++ filter (fun a=>negb (p a)) L) n = Some x ->
 (n <? length (filter p L))=p x.
Proof.
 intro E. destruct (n <? length (filter p L)) eqn:M.
 - apply Nat.ltb_lt in M. rewrite nth_error_app1 in E;auto.
   apply nth_error_In,filter_In in E. symmetry. exact (proj2 E).
 - apply Nat.ltb_ge in M. rewrite nth_error_app2 in E;auto.
   apply nth_error_In,filter_In in E. symmetry. apply negb_true_iff. exact (proj2 E).
Qed.
Lemma ordered_frame F R : Regular 4 F -> In R F ->
 exists a b c d m, Frame R a b c d /\ Permutation R [a;b;c;d] /\
 ordered F R a b c d m /\ m<=4.
Proof.
 intros U I. destruct (member_size _ _ U R I) as [L D].
 pose proof (part_perm (marked F R) R) as P.
 pose proof (Permutation_length P) as K. rewrite L in K.
 assert (M:length (filter (marked F R) R)<=4) by (rewrite app_length in K;lia).
 pose proof (rank_at (marked F R) R) as E.
 destruct (filter (marked F R) R ++ filter (fun x=>negb (marked F R x)) R)
   as [|a [|b [|c [|d [|e T]]]]];try discriminate.
 exists a,b,c,d,(length (filter (marked F R) R)). split.
 - split;[exact (Permutation_NoDup P D)|]. split;intros z J;
   [exact (Permutation_in z P J)|exact (Permutation_in z (Permutation_sym P) J)].
 - split;[exact P|]. split;[unfold ordered;repeat split;apply E;reflexivity|exact M].
Qed.
Lemma realise_point F R x flag ex : Regular 4 F -> In R F -> In x R ->
 flag=marked F R x -> (ex=true -> flag=false -> s F R x<=3) ->
 Point flag ex (k F R x) (s F R x) (mx F x).
Proof.
 intros U I J A B. destruct (local_link _ _ _ U I J) as (X&K&_).
 constructor;auto;lia.
Qed.
