Require Export ApplySix.
Import ListNotations. Local Open Scope nat_scope.
Definition sa:row:=[0;6;7;8].
Definition sb:row:=[0;1;9;10].
Definition sc:row:=[1;2;3;11].
Definition sd:row:=[2;3;4;5].
Definition se:row:=[4;5;6;7].
Definition anchors := [sa;sb;sc;sd;se].
Definition paths5 := [[sa;sb;sc;sd];[sb;sc;sd;se];[sc;sb;sa;se];[sb;sa;se;sd];[sa;se;sd;sc]].
Definition paths7 p := [sb;sa;p;sd]::[sb;sc;p;se]::paths5.
Definition cross2:Family := [[2;6];[2;7];[3;6];[3;7]].
Definition cross3:Family := [[2;6;8];[2;7;8];[3;6;8];[3;7;8]].
Definition fees0 := [Meet6 sa;Meet6 sb;Meet6 sc;Pass6 [4];Pass6 [5];
 Pass6 [0;6;7];Pass6 [0;9;10];Pass6 [1;2;3];Pass6 [1;9;10];
 Pass6 [2;3;11];Pass6 [6;7;8];Cell6 sc [2;11];Cell6 sc [3;11]].
Definition fees2 i j p := [Meet6 sa;Meet6 sb;Meet6 sc;Meet6 p;
 Pass6 [2;3;11];Pass6 [6;7;8];Pass6 [i;4;5;11];Pass6 [4;5;j;8];Pass6 sd;Pass6 se].
Definition fees3 i j p := [Meet6 sa;Meet6 sb;Meet6 sc;Meet6 se;Meet6 p;
 Pass6 [1;2;3];Pass6 [1;9;10];Pass6 [2;3;11];Pass6 [6;7;8];
 Cell6 sa [0];Cell6 se [4;5];Pass6 [4;5;13-j;8];Pass6 [1;5-i;9;10];Pass6 se].
Definition local2 t := let p:=t++[12;13] in
 check6 (seq 0 14) (p::anchors) (paths7 p) [] (fees2 (nth 0 t 0) (nth 1 t 0) p) [sa;sc] 3.
Definition local3 t := let p:=t++[12] in
 check6 (seq 0 13) (p::anchors) (paths7 p) cross2 (fees3 (nth 0 t 0) (nth 1 t 0) p) [] 4.
Definition enter6 := check6 target12 anchors paths5 (cross2++cross3) fees0 [sb;sb] 3.
Lemma check_enter : enter6=true.
Proof. exact (eq_refl true <: enter6=true). Qed.
Lemma check_two : forallb local2 cross2=true.
Proof. exact (eq_refl true <: forallb local2 cross2=true). Qed.
Lemma check_three : forallb local3 cross3=true.
Proof. exact (eq_refl true <: forallb local3 cross3=true). Qed.
