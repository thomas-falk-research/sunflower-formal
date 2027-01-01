Require Export PathClean.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Lemma meet_witness a b : ~Disjoint a b -> exists x,In x a /\ In x b.
Proof. rewrite <-disjointb_correct,<-disjointb_false_iff;destruct (disjointb a b);congruence. Qed.
Lemma touch_twice A B r : joined80 A B -> In r A -> 11<=length B ->
 2<=length (inter r (points B)).
Proof.
 intros [U J] I L. assert (R:In r (A++B)) by (apply in_app_iff;auto).
 assert (H:forall b,In b B -> exists x,In x (inter r (points B)) /\ In x b).
 { intros b V. destruct (meet_witness _ _ (J r b R (in_or_app _ _ _ (or_intror V)))) as (x&X&Y).
   exists x;split;auto;apply in_inter_iff;split;auto;eapply member_Subset_points;eauto. }
 destruct (inter r (points B)) as [|x [|y Z]] eqn:E;[| |simpl;lia].
 - destruct B as [|b M];[simpl in L;lia|]. destruct (H b (in_eq _ _)) as (t&[]&_).
 - assert (X:In x r) by (assert (Q:In x (inter r (points B))) by (rewrite E;left;auto);
                             apply in_inter_iff in Q;tauto).
   pose proof (singleton_bound _ _ _ U R X) as K. rewrite <-single_length in K by auto.
   assert (N:NoDup B) by (apply (NoDup_app_remove_r B A),simple,rev80;split;auto).
   assert (T:incl B (cell (A++B) r [x])).
   { intros b V. apply filter_In;split;[apply in_app_iff;auto|]. apply face_spec. split.
     - intros t W;apply in_inter_iff in W as [W G]. rewrite <-E;apply in_inter_iff;split;auto.
       apply in_points;exists b;auto.
     - destruct (H _ V) as (t&[<-|[]]&G). intros z [<-|[]];apply in_inter_iff;auto. }
   pose proof (NoDup_incl_length N T);unfold ct in K;lia.
Qed.
Definition side_two A S:=forall r,In r A -> length (inter r S)=2.
Lemma split_side P A B S : joined80 P A -> joined80 A B ->
 length P=11 -> length B=12 -> Disjoint (points P) (points B) ->
 (forall t,In t S <-> In t (points A) /\ In t (points B)) -> side_two A S.
Proof.
 intros J K L M D V r I.
 pose proof (touch_twice _ _ _ (rev80 _ _ J) I ltac:(lia)).
 pose proof (touch_twice _ _ _ K I ltac:(lia)).
 destruct (member_size _ _ (proj1 K) r (in_or_app _ _ _ (or_introl I))) as [T N].
 assert (W:NoDup (inter r (points P)++inter r (points B))).
 { apply cat_nodup;auto using inter_NoDup. intros x X Y.
   apply in_inter_iff in X,Y;apply (D x);tauto. }
 pose proof (NoDup_incl_length W (incl_app (inter_Subset_l r (points P)) (inter_Subset_l r (points B)))) as Q.
 assert (X:Permutation (inter r S) (inter r (points B))).
 { apply NoDup_Permutation;auto using inter_NoDup. intro t;rewrite !in_inter_iff,V.
   pose proof (member_Subset_points A r I t);tauto. }
 rewrite (Permutation_length X);rewrite app_length in Q;lia.
Qed.

Definition projected A S := map (fun r=>inter r S) A.
Lemma cover_rows A S r : In r (projected A S) <-> exists v,In v A /\ r=inter v S.
Proof. unfold projected;rewrite in_map_iff;split;intros (x&H&J);exists x;auto. Qed.
Lemma cross_meets A B S : joined80 A B ->
 (forall t,In t S <-> In t (points A) /\ In t (points B)) ->
 forall a b,In a (projected A S) -> In b (projected B S) -> ~Disjoint a b.
Proof.
 intros [_ J] V a b X Y. apply cover_rows in X as (x&I&->);apply cover_rows in Y as (y&K&->).
 destruct (meet_witness _ _ (J x y (in_or_app _ _ _ (or_introl I)) (in_or_app _ _ _ (or_intror K)))) as (t&H&G).
 assert (T:In t S) by (apply V;split;apply in_points;eauto).
 intro D;apply (D t);apply in_inter_iff;auto.
Qed.

Lemma pair_in_union L a b : length L=2 -> Disjoint a b ->
 ~Disjoint a L -> ~Disjoint b L -> incl L (a++b).
Proof.
 intros W D H G. destruct (meet_witness _ _ H) as (x&X&I).
 destruct (meet_witness _ _ G) as (y&Y&J).
 assert (N:x<>y) by (intros ->;apply (D y);auto).
 destruct L as [|s [|t [|u V]]];try discriminate.
 intros v V;apply in_app_iff. simpl in I,J,V.
 destruct I as [<-|[<-|[]]];destruct J as [E|[E|[]]];subst;intuition congruence.
Qed.
Lemma tiny_union A B S : NoDup S -> side_two A S -> side_two B S ->
 (forall x,In x S -> In x (points B)) ->
 (forall a b,In a (projected A S) -> In b (projected B S) -> ~Disjoint a b) ->
 forall a b,In a (projected A S) -> In b (projected A S) -> Disjoint a b -> length S<=4.
Proof.
 intros N I J V H a b X Y D.
 assert (T:incl S (a++b)).
 { intros x K. destruct (proj1 (in_points _ _) (V x K)) as (r&R&L).
   assert (W:In (inter r S) (projected B S)) by (apply cover_rows;exists r;auto).
   apply (pair_in_union _ _ _ (J _ R) D (H _ _ X W) (H _ _ Y W));apply in_inter_iff;auto. }
 pose proof (NoDup_incl_length N T) as G. rewrite app_length in G.
 apply cover_rows in X as (r&R&->);apply cover_rows in Y as (s&K&->).
 rewrite (I _ R),(I _ K) in G;lia.
Qed.
Lemma skips80 L x : Regular 4 L -> length L=24 -> exists r,In r L /\ ~In x r.
Proof.
 intros U W. destruct (split_list L (fun r=>~In x r)) as [H|H].
 - intros r _;destruct (in_dec Nat.eq_dec x r);tauto.
 - exact H.
 - assert (I:incl L (starF x L)).
   { intros r R;apply filter_In;split;auto;apply memb_true_iff.
     destruct (in_dec Nat.eq_dec x r);auto;exfalso;apply (H _ R);auto. }
   assert (G:In x (points L)).
   { destruct L as [|r M];[discriminate|]. apply in_points;exists r;split;[left;auto|].
     pose proof (I r (in_eq _ _)) as E. apply filter_In in E;apply memb_true_iff;tauto. }
   pose proof (all_degrees L U x G) as K. pose proof (NoDup_incl_length (simple _ U) I).
   unfold deg,mass in K;lia.
Qed.
Lemma pair_either (L:row) x y : length L=2 -> In x L -> In y L -> x<>y -> forall t,In t L -> t=x \/ t=y.
Proof.
 destruct L as [|a [|b [|c l]]];try discriminate. simpl;intuition congruence.
Qed.
Lemma no_star80 L S : NoDup S -> Regular 4 L -> length L=24 -> side_two L S ->
 incl S (points L) -> Intersecting (projected L S) -> length S<=4.
Proof.
 intros N U W I V J.
 assert (H:forall r,In r (projected L S) -> length r=2 /\ NoDup r).
 { intros r R;apply cover_rows in R as (a&A&->);split;auto.
   apply inter_NoDup;apply (member_size _ _ U _ A). }
 assert (Y:forall x,exists t,In t (projected L S) /\ ~In x t).
 { intro x;destruct (skips80 _ x U W) as (v&P&Q). exists (inter v S).
   split;[apply cover_rows;exists v;auto|intro R;apply in_inter_iff in R;tauto]. }
 destruct (Y 0) as (a&A&_). destruct (H _ A) as [M _].
 destruct a as [|x [|y [|u l]]];try discriminate.
 destruct (Y x) as (b&B&X). destruct (Y y) as (c&C&Z).
 destruct (meet_witness _ _ (J _ _ B C)) as (z&D&E).
 assert (P:forall r t,In r (projected L S) -> In t r -> t=x \/ t=y \/ t=z).
 { intros r t R K. destruct (meet_witness _ _ (J _ _ A R)) as (i&[<-|[<-|[]]]&G).
   - destruct (meet_witness _ _ (J _ _ B R)) as (j&Q&T).
     assert (L1:In y b) by (destruct (meet_witness _ _ (J _ _ A B)) as (p&[<-|[<-|[]]]&O);tauto).
     destruct (pair_either _ _ _ (proj1 (H _ R)) G T ltac:(congruence) t K) as [F|F];[auto|subst t].
     right;apply (pair_either _ _ _ (proj1 (H _ B)) L1 D ltac:(congruence) j Q).
   - destruct (meet_witness _ _ (J _ _ C R)) as (j&Q&T).
     assert (L1:In x c) by (destruct (meet_witness _ _ (J _ _ A C)) as (p&[<-|[<-|[]]]&O);tauto).
     destruct (pair_either _ _ _ (proj1 (H _ R)) G T ltac:(congruence) t K) as [F|F];[auto|subst t].
     destruct (pair_either _ _ _ (proj1 (H _ C)) L1 E ltac:(congruence) j Q);auto. }
 assert (G:incl S [x;y;z]).
 { intros t T;destruct (proj1 (in_points _ _) (V _ T)) as (r&R&K).
   assert (P1:In (inter r S) (projected L S)) by (apply cover_rows;exists r;auto).
   specialize (P _ _ P1 (proj2 (in_inter_iff _ _ _) (conj K T)));simpl;intuition congruence. }
 pose proof (NoDup_incl_length N G);simpl in *;lia.
Qed.

Definition square80 A B S :=
 joined80 A B /\ length A=12 /\ length B=12 /\ side_two (A++B) S /\
 (forall a b, In a A -> In b B -> ~Disjoint (inter a S) (inter b S)).
Lemma square_from_path P A B Q :
 joined80 P A -> joined80 A B -> joined80 B Q ->
 length P=11 -> length A=12 -> length B=12 -> length Q=11 ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) ->
 exists S,square80 A B S /\ NoDup S /\ length S<=4.
Proof.
 intros H J K LP LA LB LQ D E.
 set (S:=inter (points A) (points B)).
 assert (V:forall t,In t S <-> In t (points A) /\ In t (points B)) by (intro;apply in_inter_iff).
 assert (N:NoDup S) by (apply inter_NoDup,points_NoDup).
 pose proof (split_side _ _ _ _ H J LP LB D V) as X.
 pose proof (split_side _ _ _ S (rev80 _ _ K) (rev80 _ _ J) LQ LA E
              ltac:(intro t;rewrite V;tauto)) as Y.
 pose proof (cross_meets _ _ _ J V) as R.
 assert (T:side_two (A++B) S) by (intros r I;apply in_app_iff in I as [I|I];auto).
 exists S. split.
 - split;[exact J|]. split;auto. split;auto. split;auto.
   intros a b I G. apply R;apply cover_rows;eauto.
 - split;auto. destruct (pair_or_stable (projected A S)) as [M|(a&b&I&G&W)].
   2:{ exact (tiny_union _ _ _ N X Y (fun x H=>proj2 (proj1 (V x) H)) R a b I G W). }
   destruct (pair_or_stable (projected B S)) as [M'|(a&b&I&G&W)].
   2:{ exact (tiny_union _ _ _ N Y X (fun x H=>proj1 (proj1 (V x) H))
            (fun y x Y1 X1 L=>R x y X1 Y1 (@Disjoint_sym y x L)) a b I G W). }
   apply (no_star80 _ _ N (proj1 J) ltac:(rewrite app_length;lia) T).
   + intros x I. destruct (proj1 (in_points _ _) (proj1 (proj1 (V _) I))) as (v&Z&L).
     apply in_points;exists v;split;auto;apply in_app_iff;auto.
   + unfold projected;rewrite map_app. intros a b I G;apply in_app_iff in I,G.
     destruct I,G;unfold projected in *;auto;intro L;apply (R b a);auto using Disjoint_sym.
Qed.

Theorem small_square F : large80 F -> exists A B S,square80 A B S /\ NoDup S /\ length S<=4.
Proof.
 intro U. destruct (clean_path _ U) as (P&A&B&Q&H&J&K&LP&LA&LB&LQ&D&E).
 exists A,B. exact (square_from_path _ _ _ _ H J K LP LA LB LQ D E).
Qed.
