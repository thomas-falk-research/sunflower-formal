Require Export CensusAdvance.
Import ListNotations.
Local Open Scope nat_scope.
Lemma decode_len n u : length (decode n u)=n.
Proof. revert u;induction n;intros u;cbn [decode length];auto. Qed.
Lemma protected K u : eligible13 K -> retain K u=true.
Proof.
 intros (T&M&_). unfold retain. destruct (N.eqb u 0);[auto|].
 set (p:=decode (nl (fam K)) u).
 destruct (is_permb p) eqn:E;[|reflexivity].
 specialize (M p E (decode_len _ _)). unfold improves in M.
 rewrite (key_fam K T) in M. unfold rkey. rewrite M;reflexivity.
Qed.
Lemma screen_keeps K L c : eligible13 K -> In K L -> In K (screen L c).
Proof.
 intro M;revert c. induction L as [|a L IH];intros [|u c] J;cbn [screen];auto.
 destruct J as [<-|J];[rewrite (protected _ _ M);left;auto|].
 destruct (retain a u);[right|];apply IH,J.
Qed.
Lemma former K P : eligible13 (K++P) -> eligible13 K.
Proof.
 induction P using rev_ind;[rewrite app_nil_r;auto|].
 rewrite app_assoc;intro E;apply IHP,(past _ _ E).
Qed.
Definition passes13 n (A B:list (list N)) :=
 forall K P, In K A -> eligible13 (K++P) -> length P=n -> In (K++P) B.
Theorem walk_covers codes A B :
 walk13 codes A=B -> passes13 (length codes) A B.
Proof.
 intros <-. unfold passes13,walk13. revert A.
 induction codes as [|c codes IH];intros A K [|y P] I H D;cbn [length] in D;try discriminate.
 - rewrite app_nil_r;auto.
 - replace (K++y::P) with ((K++[y])++P) in H |- * by (rewrite <-app_assoc;auto).
   apply IH;[|exact H|lia]. pose proof (former _ _ H) as T.
   apply screen_keeps;auto. apply in_flat_map;exists K;split;auto;apply next_complete,T.
Qed.
Lemma passes_merge n A B C D : passes13 n A B -> passes13 n C D ->
 passes13 n (A++C) (B++D).
Proof.
 intros X Y K P I V E;apply in_app_iff in I;apply in_app_iff;destruct I;auto.
Qed.
Lemma passes_comp n m A B C : passes13 n A B -> passes13 m B C -> passes13 (n+m) A C.
Proof.
 intros U V K P I H D.
 replace (K++P) with ((K++firstn n P)++skipn n P) in H |- * by
  (rewrite <-app_assoc,firstn_skipn;auto).
 apply V;[apply U;[exact I|apply (former _ _ H)|rewrite firstn_length;lia]|exact H|rewrite skipn_length;lia].
Qed.
Lemma finish13 L : passes13 13 [[]] L ->
 forall G,short6 G -> length G=13 -> exists K, In K L /\ Covered G (fam K).
Proof.
 intros V G H D. destruct (short_node _ H) as (K&M&N&E).
 exists K;split;auto. exact (V [] K (or_introl eq_refl) M (eq_trans N D)).
Qed.
