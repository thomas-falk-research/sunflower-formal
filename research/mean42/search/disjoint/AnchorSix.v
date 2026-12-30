Require Export BlocksSix.
Import ListNotations. Local Open Scope nat_scope.
Lemma plant6 F a b c d e : Regular 4 F -> circuit F a b c d e ->
 target6 a b c d e -> ~six_choice F ->
 exists H g,length H=12 /\ label6 H g /\ numbered F g target12 anchors.
Proof.
 intros U P T Z. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct (origin6 _ _ _ _ _ _ U P T) as (i&j&k&l&m&n&o&p&q&u&v&w&N&aa&bb&cc&dd&ee).
 set (H:=[i;j;k;l;m;n;o;p;q;u;v;w]).
 destruct (number6 _ N) as (g&G).
 exists H,g;split;[auto|split;auto].
 split;[auto|split;[auto|split;[apply seq_NoDup|split;[apply G|]]]].
 assert (K:forall x,In x anchors -> NoDup x /\ incl x target12).
 { assert (S:forallb (fun x=>cg_nodupb x && containsb x target12) anchors=true) by reflexivity.
   rewrite forallb_forall in S;intros x X;specialize (S _ X).
   apply andb_true_iff in S as (J&O);split;[apply nodupb_NoDup,J|apply containsb_true_iff,O]. }
 intros x X. destruct (K _ X) as (M&Q). split;auto;split;auto.
 assert (V:rmap g x=map (fun t=>nth t H 0) x).
 { apply map_ext_in;intros t J. apply (proj2 G). apply Q,in_seq in J;exact (proj2 J). }
 rewrite V. destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]].
 - exists a;split;[auto|exact aa].
 - exists b;split;[auto|exact bb].
 - exists c;split;[auto|exact cc].
 - exists d;split;[auto|exact dd].
 - exists e;split;[auto|exact ee].
Qed.
