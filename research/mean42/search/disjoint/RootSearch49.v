(** Finite exterior search on the 21 count shapes. The computation in
    this file is distinct from the soundness of its representation. *)
Require Export RootEnds49.
Import ListNotations. Local Open Scope nat_scope.

Definition root4 := [0;1;2;3].
Definition sun49 (x y z:list nat) :=
 if forallb (fun t=>Bool.eqb (memb t y) (memb t z)) x then
   forallb (fun t=>if memb t z then memb t x else true) y
 else false.
Fixpoint conflict49 x (F:Family) :=
 match F with
 | [] => false
 | y::G => if existsb (sun49 x y) G then true else conflict49 x G
 end.
Definition blocked49 S x y :=
 match inter x y with
 | [t] => 8<=?nth t S 0
 | _ => false
 end.
Fixpoint add49 S L F :=
 match L with
 | [] => Some F
 | x::M => if existsb (blocked49 S x) F then None
           else if conflict49 x F then None else add49 S M (x::F)
 end.

Definition has49 T F := existsb (containsb T) F.
Definition cleared49 F i j k :=
 existsb (fun b=>seteqf (inter root4 b) [0;k] &&
   forallb (fun u=>has49 [i;u] F && has49 [j;u] F) (setminus b root4)) F.
Definition supports49 S F :=
 (9<=?nth 1 S 0) && (9<=?nth 2 S 0) && (10=?nth 3 S 0) &&
 let bc:=cleared49 F 1 2 3 in
 let bd:=cleared49 F 1 3 2 in
 let cd:=cleared49 F 2 3 1 in
 ((bc && bd) || (bc && cd) || (bd && cd)).

Fixpoint cover49 fuel F (U:Family) budget :=
 match U with
 | [] => 0<?budget
 | t::_ =>
   match fuel with
   | O => false
   | S f =>
     existsb (fun p=> if length p=?2 then
       let cost:=if has49 (0::p) F then 1 else 2 in
       cover49 f F (filter (fun a=>negb (containsb p a)) U) (budget-cost)
       else false) (subs_le 2 t)
   end
 end.
Definition end49 S n F :=
 if supports49 S F then true else
 let U:=filter (fun t=>negb (conflict49 (0::t) F)) (subs_le 3 (seq 4 (n-4))) in
 cover49 4 F U (nth 0 S 0).

Definition bundle49 (t:list nat) m (P:list nat) : list Family :=
 match m,P with
 | 0,[] => [[]]
 | 1,_ => [[t++P]]
 | 2,[a;b;c] => [[t++[a;b];t++[a;c]];[t++[b;a];t++[b;c]];[t++[c;a];t++[c;b]]]
 | 3,[a;b;c] => [[t++[a;b];t++[a;c];t++[b;c]]]
 | _,_ => []
 end.
Definition points_needed49 (t:list nat) m :=
 match m with 0 => 0 | 1 => 4-length t | _ => 3 end.
Definition step49 S n F t m (next:nat->Family->bool) :=
 let k:=points_needed49 t m in
 forallb (fun u=>
   let fresh:=k-length u in
   forallb (fun L=>match add49 S L F with
      | None => true | Some G => next (n+fresh) G end)
     (bundle49 t m (u++seq n fresh))) (subs_le k (seq 4 (n-4))).
Fixpoint walk49 S (plan:list (list nat*nat)) n F :=
 match plan with
 | [] => end49 S n F
 | (t,m)::ts => step49 S n F t m (walk49 S ts)
 end.
Definition plan49 p (H:list nat) :=
 map (fun i=>(setminus root4 [i],1)) H ++
 [([2;3],v p);([1;3],Profiles.u p);([1;2],Profiles.l p);
  ([0;3],Profiles.k p);([0;2],j p);([0;1],i p)].
Definition try49 S p :=
 forallb (fun H=>if 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=?50
    then walk49 S (plan49 p H) 4 [root4] else true) (subs_le 4 root4).
Definition search49 := forallb (fun q=>try49 (fst q) (snd q)) shapes49.
Lemma all_cases49 : search49=true.
Proof. vm_compute. reflexivity. Qed.
