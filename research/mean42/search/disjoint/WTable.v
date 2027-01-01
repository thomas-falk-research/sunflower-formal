(** Integer check for complete Wagner blow-ups. In the cyclic order the
    degree of class i is the sum of the two neighboring classes and
    the opposite class. Arguments to table77 are the degree surpluses. *)
From Coq Require Import List Bool ZArith Lia.
Import ListNotations. Local Open Scope Z_scope.

Definition wide77 a e b h := (9<=?a) && (11<=?e+b) && (11<=?e+h).
Definition strong77 a b c d e (f:Z) g h :=
 wide77 a e b h && wide77 c g b d && (19<=?a+c).
Definition pattern77 a b c d e f g h :=
 (strong77 a b c d e f g h && ((21<=?a+c) || strong77 g h a b c d e f)) ||
 ((11<=?g) && (11<=?h) && (((11<=?a+d) && (11<=?f)) || ((11<=?a) && (11<=?c+f)))) ||
 ((7<=?e) && (7<=?f) && (11<=?c) && (11<=?d) && (11<=?g) && (11<=?h) && (11<=?a+f) && (11<=?b+e)).
Definition any77 a b c d e f g h :=
 pattern77 a b c d e f g h ||
 pattern77 b c d e f g h a ||
 pattern77 c d e f g h a b ||
 pattern77 d e f g h a b c ||
 pattern77 e f g h a b c d ||
 pattern77 f g h a b c d e ||
 pattern77 g h a b c d e f ||
 pattern77 h a b c d e f g.
Definition decide77 i j k l m n p q :=
 let a:=4+q+i+j in
 let b:=4+i+j+k in
 let c:=4+j+k+l in
 let d:=4+k+l+m in
 let e:=4+l+m+n in
 let f:=4+m+n+p in
 let g:=4+n+p+q in
 let h:=4+p+q+i in
 if 154<=?a*i+b*j+c*k+d*l+e*m+f*n+g*p+h*q then any77 a b c d e f g h else true.
Definition domain77 r:=filter (fun x=>x<=?r) [0;1;2;3;4;5;6;7].
Definition final77 i j k l m n p :=
 let q:=15-i-j-k-l-m-n-p in
 if q<=?7 then decide77 i j k l m n p q else true.
Definition range77 r :=
 forallb (fun i=>forallb (fun j=>forallb (fun k=>forallb (fun l=>forallb (fun m=>forallb (fun n=>forallb (final77 i j k l m n) (domain77 (r-i-j-k-l-m-n)))
  (domain77 (r-i-j-k-l-m)))
  (domain77 (r-i-j-k-l)))
  (domain77 (r-i-j-k)))
  (domain77 (r-i-j)))
  (domain77 (r-i)))
  (domain77 (r)).
Lemma table77 : range77 15=true.
Proof. vm_compute. reflexivity. Qed.
