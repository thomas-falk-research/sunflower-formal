Require Export Neighbourhoods.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition bit (b:bool) : Z := if b then 1 else 0.
Definition pt (x:nat) (a:row) := bit (memb x a).
Definition adj (a b:row) := bit (disjointb a b).
Lemma bit01 b : 0<=bit b<=1.
Proof. destruct b;unfold bit;lia. Qed.
Lemma pt01 x a : 0<=pt x a<=1. Proof. apply bit01. Qed.
Lemma adj01 a b : 0<=adj a b<=1. Proof. apply bit01. Qed.
Lemma pt_one x a : pt x a=1 <-> In x a.
Proof. rewrite <-memb_true_iff;unfold pt,bit;destruct (memb x a);intuition discriminate. Qed.
Lemma adj_one a b : adj a b=1 <-> Disjoint a b.
Proof. rewrite <-disjointb_correct;unfold adj,bit;destruct (disjointb a b);intuition discriminate. Qed.
Lemma pt_edge x a b : Disjoint a b -> pt x a + pt x b<=1.
Proof.
 intro D;pose proof (pt01 x a);pose proof (pt01 x b).
 assert (~(pt x a=1 /\ pt x b=1)) by (rewrite !pt_one;intros [];apply (D x);auto). lia.
Qed.
Lemma adj_edge F v a b : Regular 4 F -> In v F -> In a F -> In b F -> Disjoint a b -> adj a v+adj b v<=1.
Proof.
 intros U V A B D. pose proof (adj01 a v);pose proof (adj01 b v).
 assert (~(adj a v=1 /\ adj b v=1)) by (rewrite !adj_one;intros [J K];apply (triangle _ U a b v A B V D K),Disjoint_sym,J). lia.
Qed.
Lemma linear_add {T} (f g:T->Z) L : tally (fun x=>f x+g x) L=tally f L+tally g L.
Proof. induction L;cbn [tally];lia. Qed.
Lemma linear_mul {T} (f:T->Z) L c : tally (fun x=>c*f x) L=c*tally f L.
Proof. induction L;cbn [tally];[ring|rewrite IHL;ring]. Qed.
Lemma linear_const {T} (L:list T) (c:Z) : tally (fun _=>c) L=c*mass L.
Proof. unfold mass;induction L;cbn [tally length];[ring|rewrite IHL,Nat2Z.inj_succ;ring]. Qed.
Lemma counted {T} (p:T->bool) (L:list T) : tally (fun x=>bit (p x)) L=mass (filter p L).
Proof. unfold bit. rewrite sum_mark;ring. Qed.
Lemma count_adj a F : tally (adj a) F=mass (miss a F).
Proof. apply counted. Qed.
Lemma count_pt R A : tally (fun x=>pt x A) R=mass (inter R A).
Proof.
 apply counted.
Qed.
Lemma count_inside R b : NoDup R -> NoDup b -> incl b R -> tally (fun x=>pt x b) R=mass b.
Proof.
 intros N M I. rewrite count_pt. unfold mass;f_equal. apply Permutation_length,NoDup_Permutation;auto using inter_NoDup.
 intro x;rewrite in_inter_iff;intuition.
Qed.
Lemma meet_lower R a : 1-adj a R<=mass (inter R a).
Proof.
 unfold mass;pose proof (adj01 a R). destruct (inter R a) as [|x l] eqn:E;[|cbn [length];lia].
 assert (adj a R=1).
 { apply adj_one,Disjoint_sym. intros x X Y. assert (In x (inter R a)) by (apply in_inter_iff;auto).
   rewrite E in H0;contradiction. }
 lia.
Qed.
Definition width a b:=length (inter a b).
Lemma hit_width a b : ~Disjoint a b -> (1<=width a b)%nat.
Proof.
 intros N;pose proof (meet_lower a b);pose proof (adj01 b a).
 assert (adj b a<>1) by (rewrite adj_one;auto using Disjoint_sym). unfold width,mass in *;lia.
Qed.
Lemma corner a b c : length b=4%nat -> NoDup a -> NoDup b -> Disjoint a c ->
 (width a b+width b c<=4)%nat.
Proof.
 intros L M N D. assert (Q:Permutation (inter a b) (inter b a)).
 { apply NoDup_Permutation;auto using inter_NoDup. intro x;rewrite !in_inter_iff;tauto. }
 pose proof (Permutation_length Q).
 assert (B:tally (fun x=>pt x a +pt x c) b<=mass b*1) by (apply sum_below;intros;apply pt_edge;auto).
 rewrite linear_add,!count_pt in B. unfold width,mass in *;lia.
Qed.

Definition circuit F a b c d e :=
 incl [a;b;c;d;e] F /\
 Disjoint a c /\ Disjoint b d /\ Disjoint c e /\ Disjoint d a /\ Disjoint e b.
Lemma circuit_members F a b c d e : circuit F a b c d e ->
 In a F /\ In b F /\ In c F /\ In d F /\ In e F.
Proof. intros [I _];repeat split;apply I;simpl;tauto. Qed.
Lemma induced F a b c d e : Regular 4 F -> circuit F a b c d e ->
 NoDup [a;b;c;d;e] /\ ~Disjoint a b /\ ~Disjoint b c /\ ~Disjoint c d /\ ~Disjoint d e /\ ~Disjoint e a.
Proof.
 intros U P;destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 assert (ab:~Disjoint a b) by (apply (triangle _ U b d a B D A bd da)).
 assert (bc:~Disjoint b c) by (apply (triangle _ U c e b C E B ce eb)).
 assert (cd:~Disjoint c d) by (apply (triangle _ U d a c D A C da ac)).
 assert (de:~Disjoint d e) by (apply (triangle _ U e b d E B D eb bd)).
 assert (ea:~Disjoint e a) by (apply (triangle _ U a c e A C E ac ce)).
 split;[|tauto]. repeat constructor;simpl;intros H;repeat destruct H as [H|H];try contradiction;
 subst;first [solve [eauto using Disjoint_sym]|solve [eapply nonloop;eassumption]].
Qed.

Definition sides a b c d e := [width a b;width b c;width c d;width d e;width e a].
Local Open Scope nat_scope.
Definition shapes := [[2;2;2;2;2];[1;1;3;1;3];[1;2;2;1;3];[1;2;2;2;2];
 [1;1;2;1;3];[1;1;2;2;2];[1;2;1;2;2];[1;1;1;1;3];[1;1;1;2;2];[1;1;2;1;2];[1;1;1;1;2];[1;1;1;1;1]].
Definition rotations (l:list nat):=map (fun i=>skipn i l++firstn i l) (seq 0 5).
Definition orbit l:=rotations l++rotations (rev l).
Definition matches w r:=if in_dec (list_eq_dec Nat.eq_dec) w (orbit r) then true else false.
Definition feasible a b c d e:= (a+b<=?4) && (b+c<=?4) && (c+d<=?4) && (d+e<=?4) && (e+a<=?4).
Definition options:=[1;2;3].
Definition vectors:=flat_map (fun a=>flat_map (fun b=>flat_map (fun c=>flat_map (fun d=>
 map (fun e=>[a;b;c;d;e]) (filter (feasible a b c d) options)) options) options) options) options.
Lemma table_checked : length vectors=57 /\ length shapes=12 /\
 forallb (fun w=>Nat.eqb (length (filter (matches w) shapes)) 1) vectors=true /\
 forallb (fun w=>if in_dec (list_eq_dec Nat.eq_dec) w vectors then true else false) shapes=true.
Proof. vm_compute;repeat split. Qed.
Lemma classify F a b c d e : Regular 4 F -> circuit F a b c d e ->
 In (sides a b c d e) vectors /\ exists r, In r shapes /\ In (sides a b c d e) (orbit r).
Proof.
 intros U P. destruct (induced _ _ _ _ _ _ U P) as (_&ab&bc&cd&de&ea).
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (_&ac&bd&ce&da&eb).
 destruct (member_size _ _ U _ A) as [La Na];destruct (member_size _ _ U _ B) as [Lb Nb].
 destruct (member_size _ _ U _ C) as [Lc Nc];destruct (member_size _ _ U _ D) as [Ld Nd].
 destruct (member_size _ _ U _ E) as [Le Ne].
 pose proof (corner a b c Lb Na Nb ac). pose proof (corner b c d Lc Nb Nc bd).
 pose proof (corner c d e Ld Nc Nd ce). pose proof (corner d e a Le Nd Ne da).
 pose proof (corner e a b La Ne Na eb).
 apply hit_width in ab;apply hit_width in bc;apply hit_width in cd;apply hit_width in de;apply hit_width in ea.
 assert (V:In (sides a b c d e) vectors).
 { unfold vectors. apply in_flat_map;exists (width a b);split;[simpl;lia|].
   apply in_flat_map;exists (width b c);split;[simpl;lia|].
   apply in_flat_map;exists (width c d);split;[simpl;lia|].
   apply in_flat_map;exists (width d e);split;[simpl;lia|].
   apply in_map_iff;exists (width e a);split;[reflexivity|]. apply filter_In;split;[simpl;lia|].
   unfold feasible;rewrite !andb_true_iff,!Nat.leb_le;lia. }
 split;auto. destruct table_checked as (_&_&T&_). rewrite forallb_forall in T.
 specialize (T _ V);apply Nat.eqb_eq in T.
 destruct (filter (matches (sides a b c d e)) shapes) as [|r L] eqn:Q;[discriminate|].
 assert (W:In r (filter (matches (sides a b c d e)) shapes)) by (rewrite Q;left;auto).
 apply filter_In in W as [I J]. exists r;split;auto. unfold matches in J;destruct (in_dec _ _ _);congruence.
Qed.

Local Open Scope Z_scope.
Lemma pt_inter x a b : pt x (inter a b)=pt x a * pt x b.
Proof.
 pose proof (pt01 x a);pose proof (pt01 x b);pose proof (pt01 x (inter a b)).
 assert (pt x (inter a b)=1 <-> pt x a=1 /\ pt x b=1) by (rewrite !pt_one,in_inter_iff;tauto).
 nia.
Qed.
Lemma point_count F a b c d e x : circuit F a b c d e ->
 let n:=pt x a+pt x b+pt x c+pt x d+pt x e in
 n<=2 /\ n<=2*pt x (points [a;b;c;d;e]) /\
 n-(pt x (inter a b)+pt x (inter b c)+pt x (inter c d)+pt x (inter d e)+pt x (inter e a))=
 pt x (points [a;b;c;d;e]).
Proof.
 intros (_&ac&bd&ce&da&eb). cbv zeta. rewrite !pt_inter.
 pose proof (pt_edge x _ _ ac);pose proof (pt_edge x _ _ bd);pose proof (pt_edge x _ _ ce).
 pose proof (pt_edge x _ _ da);pose proof (pt_edge x _ _ eb).
 pose proof (pt01 x a);pose proof (pt01 x b);pose proof (pt01 x c);pose proof (pt01 x d);pose proof (pt01 x e).
 pose proof (pt01 x (points [a;b;c;d;e])).
 assert (pt x (points [a;b;c;d;e])=1 <-> pt x a=1 \/ pt x b=1 \/ pt x c=1 \/ pt x d=1 \/ pt x e=1).
 { rewrite !pt_one,in_points. split.
   - intros (u&[<-|[<-|[<-|[<-|[<-|[]]]]]]&J);tauto.
   - intros [J|[J|[J|[J|J]]]];[exists a|exists b|exists c|exists d|exists e];simpl;tauto. }
 split;[lia|]. split;[lia|]. unfold pt,bit in *.
 destruct (memb x a),(memb x b),(memb x c),(memb x d),(memb x e);lia.
Qed.
Lemma support_size F a b c d e : Regular 4 F -> circuit F a b c d e ->
 (length (points [a;b;c;d;e])+fold_right Nat.add 0%nat (sides a b c d e)=20)%nat.
Proof.
 intros U P. set (S:=points [a;b;c;d;e]).
 assert (M:forall u,In u [a;b;c;d;e] -> length u=4%nat /\ NoDup u /\ incl u S).
 { intros u J. destruct (member_size _ _ U u (proj1 P _ J));repeat split;auto.
   intros x X;apply in_points;exists u;auto. }
 destruct (M a (ltac:(simpl;tauto))) as (La&Na&Ia).
 destruct (M b (ltac:(simpl;tauto))) as (Lb&Nb&Ib).
 destruct (M c (ltac:(simpl;tauto))) as (Lc&Nc&Ic).
 destruct (M d (ltac:(simpl;tauto))) as (Ld&Nd&Id).
 destruct (M e (ltac:(simpl;tauto))) as (Le&Ne&Ie).
 assert (N:NoDup S) by apply points_NoDup.
 assert (H: tally (fun x=>pt x a+pt x b+pt x c+pt x d+pt x e-
  (pt x (inter a b)+pt x (inter b c)+pt x (inter c d)+pt x (inter d e)+pt x (inter e a))) S=
  tally (fun x=>pt x S) S).
 { apply sum_same. intros x J. exact (proj2 (proj2 (point_count _ _ _ _ _ _ x P))). }
 assert (G:forall u v:row, incl u S -> incl (inter u v) S).
 { intros u v I x X;apply in_inter_iff in X;apply I;tauto. }
 rewrite sum_sub,!linear_add in H.
 repeat rewrite count_inside in H by auto using inter_NoDup,incl_refl.
 cbn [sides fold_right]. unfold width,mass in *. fold S. lia.
Qed.
Lemma trace F a b c d e R : Regular 4 F -> circuit F a b c d e -> In R F ->
 (num R [a;b;c;d;e]<=2)%nat /\ (2<=width R (points [a;b;c;d;e])<=4)%nat.
Proof.
 intros U P V. destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 destruct P as (I&ac&bd&ce&da&eb).
 pose proof (adj_edge F R a c U V A C ac);pose proof (adj_edge F R b d U V B D bd).
 pose proof (adj_edge F R c e U V C E ce);pose proof (adj_edge F R d a U V D A da).
 pose proof (adj_edge F R e b U V E B eb).
 assert (Total:adj a R+adj b R+adj c R+adj d R+adj e R<=2) by lia.
 split.
 - assert (J:mass (miss R [a;b;c;d;e])<=2).
   { rewrite <-count_adj. cbn [tally]. unfold adj in *. rewrite !(symmetry_dis R);lia. }
   unfold num,mass in *;lia.
 - assert (P:circuit F a b c d e) by (unfold circuit;auto 8).
   assert (Q:tally (fun x=>pt x a+pt x b+pt x c+pt x d+pt x e) R<=
             tally (fun x=>2*pt x (points [a;b;c;d;e])) R).
   { apply sum_lte;intros x _. exact (proj1 (proj2 (point_count _ _ _ _ _ _ x P))). }
   rewrite !linear_add,linear_mul,!count_pt in Q.
   pose proof (meet_lower R a);pose proof (meet_lower R b);pose proof (meet_lower R c).
   pose proof (meet_lower R d);pose proof (meet_lower R e).
   pose proof (member_size _ _ U _ V).
   assert (Len: (length (inter R (points [a;b;c;d;e])) <= length R)%nat) by (apply NoDup_incl_length;[apply inter_NoDup;tauto|apply inter_Subset_l]).
   unfold width,mass in *;lia.
Qed.
Local Open Scope nat_scope.
Definition seeded F := exists a b c d e, circuit F a b c d e /\ NoDup [a;b;c;d;e] /\
 (exists r, In r shapes /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).
Lemma seeds F : Regular 4 F -> loop5 F -> seeded F.
Proof.
 intros U (a&b&c&d&e&I&J).
 assert (P:circuit F a c e b d).
 { unfold circuit;split;[intros x X;apply I;simpl in *;tauto|destruct J as (J1&J2&J3&J4&J5);repeat split;apply Disjoint_sym;auto]. }
 exists a,c,e,b,d. split;auto. split;[apply (induced _ _ _ _ _ _ U P)|].
 split;[apply (classify _ _ _ _ _ _ U P)|intros R V;exact (trace _ _ _ _ _ _ _ U P V)].
Qed.
Theorem twelve_or_thirty F : Regular 4 F -> length F=69 -> large_stable F 30 \/ seeded F.
Proof. intros U L;destruct (graph69 _ U L);auto using seeds. Qed.

(** Neither premise requires the stronger intersecting bound 27. *)
Theorem via_pentagons :
 (forall L, Regular 4 L -> Intersecting L -> length L=30 -> False) ->
 (forall F, Regular 4 F -> length F=69 -> seeded F -> False) ->
 GAtMost 4 68.
Proof.
 intros T P H U D N. destruct (le_lt_dec (length H) 68);auto.
 set (F:=firstn 69 H). assert (V:Regular 4 F).
 { apply (reg_sub 4 H);[split;auto| |].
   - apply (NoDup_app_remove_r _ (skipn 69 H)). unfold F.
     rewrite firstn_skipn. apply SetNoDup_NoDup,D.
   - intros x X. rewrite <- (firstn_skipn 69 H). apply in_app_iff;auto. }
 assert (L:length F=69) by (apply firstn_length_le;lia).
 exfalso;destruct (twelve_or_thirty _ V L) as [(Q&I&W&J&E)|K].
 - apply (T Q);[eapply reg_sub;eauto|exact J|exact E].
 - exact (P _ V L K).
Qed.
