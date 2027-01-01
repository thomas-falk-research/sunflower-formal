(** The 10,18,16,12,22 case. *)
Require Export Count78.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition universal78 P (x:nat) := forall p,In p P -> In x p.

Lemma single78 P A r : joined80 P A -> In r A -> 1<=length P ->
 length (inter r (points P))<2 -> exists x,In x r /\ universal78 P x.
Proof.
 intros [_ H] R M L.
 assert (T:forall p, In p P -> exists x,In x (inter r (points P)) /\ In x p).
 { intros p I. destruct (meet_witness _ _ (H r p (in_or_app _ _ _ (or_intror R))
     (in_or_app _ _ _ (or_introl I)))) as (x&U&V).
   exists x;split;auto;apply in_inter_iff;split;auto;apply in_points;exists p;auto. }
 destruct (inter r (points P)) as [|x [|y l]] eqn:E;[| |simpl in L;lia].
 - destruct P as [|p P];[simpl in M;lia|]. destruct (T p (in_eq _ _)) as (z&[]&_).
 - exists x;split.
   + assert (I:In x (inter r (points P))) by (rewrite E;left;auto).
     apply in_inter_iff in I;tauto.
   + intros p I;destruct (T p I) as (z&[<-|[]]&V);auto.
Qed.

Lemma unique78 P x y : Regular 4 P -> 7<=length P ->
 universal78 P x -> universal78 P y -> x=y.
Proof.
 intros U L X Y. destruct (Nat.eq_dec x y);auto.
 pose proof (both_points P x y U n (fun p I=>conj (X p I) (Y p I)));lia.
Qed.

Lemma free_upper78 P B r : length r=4 -> NoDup r ->
 Disjoint (points P) (points B) -> 2<=length (inter r (points P)) ->
 length (inter r (points B))<=2.
Proof.
 intros M N D L.
 assert (W:NoDup (inter r (points P)++inter r (points B))).
 { apply cat_nodup;auto using inter_NoDup. intros x X Y.
   apply in_inter_iff in X,Y;apply (D x);tauto. }
 pose proof (NoDup_incl_length W (incl_app (inter_Subset_l _ _) (inter_Subset_l _ _))) as Q.
 rewrite app_length in Q;lia.
Qed.

Lemma common78 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 1<=length P -> 11<=length A -> 11<=length B -> 11<=length Q ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) ->
 exists x,In x (points A) /\ universal78 P x.
Proof.
 intros H J K LP LA LB LQ D E.
 destruct (split_list A (fun r=>length (inter r (points P))<2)) as [X|X].
 - intros r _;destruct (lt_dec (length (inter r (points P))) 2);tauto.
 - destruct X as (r&R&T). destruct (single78 _ _ _ H R LP T) as (x&I&V).
   exists x;split;auto;apply in_points;exists r;auto.
 - exfalso;apply (clash78 _ _ J).
   + exists B;split;[apply self79,(left80 _ _ K)|split;[unfold mass,row in *;lia|]].
     intros r R. destruct (member_size _ _ (left80 _ _ J) _ R) as [M N].
     specialize (X _ R);apply (free_upper78 _ _ _ M N D);lia.
   + exists A;split;[apply self79,(left80 _ _ J)|split;[unfold mass,row in *;lia|]].
     intros r R. destruct (member_size _ _ (left80 _ _ K) _ R) as [M N].
     apply (free_upper78 _ _ _ M N E). apply (touch_twice _ _ _ K R LQ).
Qed.

Lemma avoids78 P A B Q E x : joined80 P A -> joined80 A B -> joined80 B Q ->
 7<=length P -> 18<=length A -> 11<=length B -> 11<=length Q ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) ->
 limited78 6 A E -> universal78 P x -> forall e,In e E -> ~In x e.
Proof.
 intros H J K LP LA LB LQ D G V X e R Y. specialize (V e R).
 set (T:=miss e A).
 assert (L:11<=length T).
 { pose proof (meeting_disjoint_partition e A). unfold T,miss,mass,row in *;lia. }
 assert (U:part80 T A) by (apply subfilter79,(left80 _ _ J)).
 assert (W:Disjoint (points Q) (points T)).
 { intros t I M;apply in_points in M as (r&S&N);apply (G t I),in_points;exists r;split;auto;apply U,S. }
 destruct (common78 _ _ _ _ (keep80 _ _ _ _ H (self79 _ (left80 _ _ H)) U)
  (keep80 _ _ _ _ J U (self79 _ (left80 _ _ K))) K ltac:(lia) L LB LQ D W) as (y&I&T1).
 pose proof (unique78 _ _ _ (left80 _ _ H) LP X T1);subst y.
 apply in_points in I as (r&S&N);apply in_DisjointFrom in S as [_ S];apply (S x);auto.
Qed.

Lemma covers_intersect78 P x X Y : Regular 4 P -> 9<=length P -> universal78 P x ->
 length X=2 -> length Y=2 -> ~In x X -> ~In x Y ->
 (forall p, In p P -> ~Disjoint X p) -> (forall p,In p P -> ~Disjoint Y p) ->
 ~Disjoint X Y.
Proof.
 intros U L H M N R S I J D.
 set (T:=X++Y).
 assert (W:~In x T) by (unfold T;rewrite in_app_iff;tauto).
 set (cell:=fun a b=>starF x (bucket80 P T a b)).
 assert (G:forall a b,In a X -> In b Y -> length (cell a b)<=2).
 { intros a b A B. apply tail_two80;auto;intro E;subst b;apply (D a);auto. }
 assert (K:forall p,In p P -> exists a b, In a X /\ In b Y /\ In p (cell a b)).
 { intros p V. destruct (meet_witness _ _ (I _ V)) as (a&A&Z).
   destruct (meet_witness _ _ (J _ V)) as (b&B&Q).
   exists a,b;repeat split;auto. apply filter_In;split;[|apply memb_true_iff,H,V].
   apply in_bucket;split;auto;split;apply in_inter_iff;split;auto;apply in_app_iff;auto. }
 destruct X as [|a [|b [|y X]]];try discriminate.
 destruct Y as [|c [|d [|z Y]]];try discriminate.
 assert (V:incl P (cell a c++cell a d++cell b c++cell b d)).
 { intros p P1;destruct (K p P1) as (u&v&[<-|[<-|[]]]&[<-|[<-|[]]]&Q);
     rewrite !in_app_iff;tauto. }
 pose proof (NoDup_incl_length (simple _ U) V) as B;rewrite !app_length in B.
 pose proof (G a c ltac:(left;auto) ltac:(left;auto)).
 pose proof (G a d ltac:(left;auto) ltac:(right;left;auto)).
 pose proof (G b c ltac:(right;left;auto) ltac:(left;auto)).
 pose proof (G b d ltac:(right;left;auto) ltac:(right;left;auto)). lia.
Qed.

Lemma projected_small78 E S : Regular 4 E -> Intersecting E -> 21<=length E ->
 side_two E S -> NoDup S -> incl S (points E) -> Intersecting (PathProjection.projected E S) -> False.
Proof.
 intros U J M T N V I. pose proof (no_star_ge21 _ _ N U M T V I) as L.
 destruct (pad80 _ N L) as (a&b&c&d&W&K).
 assert (H:NoDup [a;c;b;d] /\ NoDup [a;d;b;c]).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   simpl in *;split;repeat constructor;simpl;intuition congruence. }
 pose proof (complementary_six _ _ _ _ _ _ U J T W).
 pose proof (complementary_six _ _ _ _ _ _ U J T (proj1 H)).
 pose proof (complementary_six _ _ _ _ _ _ U J T (proj2 H)).
 pose proof (bucket_cover _ _ _ _ _ _ U T W K);lia.
Qed.

Lemma ten_corner78 P Q E x : joined80 P E -> joined80 E Q ->
 9<=length P -> 11<=length Q -> 21<=length E ->
 Disjoint (points P) (points Q) -> universal78 P x -> (forall e,In e E -> ~In x e) -> False.
Proof.
 intros H J LP LQ LE D X G.
 set (S:=inter (points P) (points E)).
 assert (V:incl S (points E)) by (intros t T;apply in_inter_iff in T;tauto).
 assert (T:side_two E S).
 { intros e R. destruct (member_size _ _ (left80 _ _ J) _ R) as [M N].
   assert (K:2<=length (inter e (points P))).
   { destruct (le_lt_dec 2 (length (inter e (points P))));auto.
     destruct (single78 _ _ _ H R ltac:(lia) l) as (y&Y&W).
     pose proof (unique78 _ _ _ (left80 _ _ H) ltac:(lia) X W);subst y.
     exfalso;exact (G e R Y). }
   pose proof (free_upper78 _ _ _ M N (@Disjoint_sym _ _ D) (touch_twice _ _ _ J R LQ)).
   assert (Z:Permutation (inter e S) (inter e (points P))).
   { apply NoDup_Permutation;auto using inter_NoDup. intro t;unfold S;rewrite !in_inter_iff.
     pose proof (member_Subset_points E e R t);tauto. }
   rewrite (Permutation_length Z);lia. }
 assert (I:Intersecting E) by (intros e f R F;apply (proj2 J);apply in_app_iff;auto).
 apply (projected_small78 _ _ (left80 _ _ J) I LE T ltac:(apply inter_NoDup,points_NoDup) V).
 assert (C:forall e,In e E -> forall p,In p P -> ~Disjoint (inter e S) p).
 { intros e R p P1. destruct (meet_witness e p (proj2 H _ _ (in_or_app _ _ _ (or_intror R))
     (in_or_app _ _ _ (or_introl P1)))) as (t&A&B).
   intro F;apply (F t);auto. unfold S;rewrite !in_inter_iff;split;auto;split;apply in_points;eauto. }
 intros a b A B. apply cover_rows in A,B. destruct A as (e&R&->),B as (f&F&->).
 apply (covers_intersect78 _ _ _ _ (left80 _ _ H) LP X (T _ R) (T _ F));auto;
   intro Z;apply in_inter_iff in Z;[apply (G e R)|apply (G f F)];tauto.
Qed.
