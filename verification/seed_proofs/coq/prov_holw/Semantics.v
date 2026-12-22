(** * Standard Type-Theoretic Semantics of HOL-W v2
    Exact semantics matching Lock 1 ABI Spec (§1.1–§1.3, §3.3, §5.7):
    - Every HOL-W type denotes a nonempty Coq [Domain] ([dom_car : Type; dom_inh : inhabited dom_car]).
    - [TY_BOOL] denotes [bool], [TY_FUN] denotes Coq function space [->],
      [TY_IND] denotes an arbitrary infinite domain (e.g. [nat]).
    - [CONST_EQ] denotes classical decidable equality into [bool] via [ClassicalEpsilon].
    - [CONST_CHOICE] denotes Hilbert choice via [ClassicalEpsilon.epsilon].
    - Uses ONLY Coq stdlib [ClassicalEpsilon] and [FunctionalExtensionality]
      (ZERO [Eqdep]/[UIP] on [Type], ZERO [PropExtensionality], ZERO local axioms). *)

From Coq Require Import List NArith PeanoNat Bool Lia.
From Coq Require Import ClassicalEpsilon FunctionalExtensionality Eqdep_dec.
Import ListNotations.
From ProvHolw Require Import Syntax Typing.

(** ** Nonempty Semantic Domains and Classical Primitives *)

Record Domain : Type := mkDom {
  dom_car : Type;
  dom_inh : inhabited dom_car
}.

Definition dom_default (D : Domain) : dom_car D :=
  epsilon (dom_inh D) (fun _ => True).

Definition DomBool : Domain := mkDom bool (inhabits false).
Definition DomUnit : Domain := mkDom unit (inhabits tt).

Definition DomFun (A B : Domain) : Domain :=
  mkDom (dom_car A -> dom_car B) (inhabits (fun _ => dom_default B)).

Definition eq_bool {A : Type} (x y : A) : bool :=
  if excluded_middle_informative (x = y) then true else false.

Lemma eq_bool_true_iff : forall (A : Type) (x y : A),
    eq_bool x y = true <-> x = y.
Proof.
  intros A x y; unfold eq_bool; destruct (excluded_middle_informative (x = y));
    split; congruence.
Qed.

Lemma eq_bool_refl : forall (A : Type) (x : A), eq_bool x x = true.
Proof.
  intros A x; apply eq_bool_true_iff; reflexivity.
Qed.

Lemma eq_bool_false_iff : forall (A : Type) (x y : A),
    eq_bool x y = false <-> x <> y.
Proof.
  intros A x y; unfold eq_bool; destruct (excluded_middle_informative (x = y));
    split; congruence.
Qed.

Definition choice_op (D : Domain) (P : dom_car D -> bool) : dom_car D :=
  epsilon (dom_inh D) (fun x => P x = true).

Lemma choice_op_spec : forall D P x,
    P x = true -> P (choice_op D P) = true.
Proof.
  intros D P x Hx.
  unfold choice_op.
  exact (epsilon_spec (dom_inh D) (fun y => P y = true) (ex_intro _ x Hx)).
Qed.

(** ** UIP-Free Transport Combinators on [Domain] Equalities *)

Definition f_eq2 {A B C : Type} (f : A -> B -> C) {x1 y1 : A} {x2 y2 : B}
    (e1 : x1 = y1) (e2 : x2 = y2) : f x1 x2 = f y1 y2 :=
  match e1, e2 with eq_refl, eq_refl => eq_refl end.

Definition cast_dom {D1 D2 : Domain} (e : D1 = D2) (x : dom_car D1) : dom_car D2 :=
  match e with eq_refl => x end.

Lemma cast_dom_refl : forall D (x : dom_car D), cast_dom eq_refl x = x.
Proof. reflexivity. Qed.

Lemma cast_dom_trans : forall D1 D2 D3 (e1 : D1 = D2) (e2 : D2 = D3) (x : dom_car D1),
    cast_dom e2 (cast_dom e1 x) = cast_dom (eq_trans e1 e2) x.
Proof. intros D1 D2 D3 [] [] x; reflexivity. Qed.

Lemma cast_dom_sym_l : forall D1 D2 (e : D1 = D2) (x : dom_car D1),
    cast_dom (eq_sym e) (cast_dom e x) = x.
Proof. intros D1 D2 [] x; reflexivity. Qed.

Lemma cast_dom_sym_r : forall D1 D2 (e : D1 = D2) (x : dom_car D2),
    cast_dom e (cast_dom (eq_sym e) x) = x.
Proof. intros D1 D2 [] x; reflexivity. Qed.

Lemma cast_dom_fun_app :
  forall D1 D2 R1 R2 (ed : D1 = D2) (er : R1 = R2)
    (f : dom_car (DomFun D1 R1)) (x : dom_car D1),
    cast_dom (f_eq2 DomFun ed er) f (cast_dom ed x) = cast_dom er (f x).
Proof. intros D1 D2 R1 R2 ed er f x; destruct ed, er; reflexivity. Qed.

Lemma cast_dom_fun_lam :
  forall D1 D2 R1 R2 (ed : D1 = D2) (er : R1 = R2)
    (f : dom_car D1 -> dom_car R1) (g : dom_car D2 -> dom_car R2),
    (forall x1, cast_dom er (f x1) = g (cast_dom ed x1)) ->
    cast_dom (f_eq2 DomFun ed er) f = g.
Proof.
  intros D1 D2 R1 R2 ed er f g H; destruct ed, er; simpl in *.
  extensionality x; exact (H x).
Qed.

Lemma eq_trans_f_equal : forall (A B : Type) (f : A -> B) (x y z : A) (p : x = y) (q : y = z),
    eq_trans (f_equal f p) (f_equal f q) = f_equal f (eq_trans p q).
Proof. intros A B f x y z p q; destruct p, q; reflexivity. Qed.

Lemma eq_trans_f_eq2 :
  forall (A B C : Type) (f : A -> B -> C)
    (a1 a2 a3 : A) (b1 b2 b3 : B)
    (pa : a1 = a2) (qa : a2 = a3) (pb : b1 = b2) (qb : b2 = b3),
    eq_trans (f_eq2 f pa pb) (f_eq2 f qa qb) =
    f_eq2 f (eq_trans pa qa) (eq_trans pb qb).
Proof. intros A B C f a1 a2 a3 b1 b2 b3 pa qa pb qb; destruct pa, qa, pb, qb; reflexivity. Qed.

Lemma f_equal_eq_sym : forall (A B : Type) (f : A -> B) (x y : A) (p : x = y),
    f_equal f (eq_sym p) = eq_sym (f_equal f p).
Proof. intros A B f x y p; destruct p; reflexivity. Qed.

Lemma f_equal_compose : forall (A B C : Type) (f : A -> B) (g : B -> C) (x y : A) (p : x = y),
    f_equal g (f_equal f p) = f_equal (fun u => g (f u)) p.
Proof. intros A B C f g x y p; destruct p; reflexivity. Qed.

Lemma f_eq2_cons_eq_sym :
  forall (A : Type) (a1 a2 : A) (l1 l2 : list A) (pa : a1 = a2) (pl : l1 = l2),
    eq_sym (f_eq2 cons pa pl) = f_eq2 cons (eq_sym pa) (eq_sym pl).
Proof. intros A a1 a2 l1 l2 pa pl; destruct pa, pl; reflexivity. Qed.

Lemma f_equal_nth_cons_0 :
  forall (A : Type) (d : A) (a1 a2 : A) (l1 l2 : list A) (pa : a1 = a2) (pl : l1 = l2),
    f_equal (fun ds => nth 0 ds d) (f_eq2 cons pa pl) = pa.
Proof. intros A d a1 a2 l1 l2 pa pl; destruct pa, pl; reflexivity. Qed.

Lemma f_equal_nth_cons_S :
  forall (A : Type) (d : A) (a1 a2 : A) (l1 l2 : list A) (pa : a1 = a2) (pl : l1 = l2) (v : nat),
    f_equal (fun ds => nth (S v) ds d) (f_eq2 cons pa pl) = f_equal (fun ds => nth v ds d) pl.
Proof. intros A d a1 a2 l1 l2 pa pl v; destruct pa, pl; reflexivity. Qed.

Lemma f_equal_cons_split :
  forall (A B : Type) (f : A -> B) (g : A -> list B) (x1 x2 : A) (p : x1 = x2),
    f_equal (fun u => f u :: g u) p = f_eq2 cons (f_equal f p) (f_equal g p).
Proof. intros A B f g x1 x2 p; destruct p; reflexivity. Qed.

Lemma HTy_uip : forall (t1 t2 : HTy) (p q : t1 = t2), p = q.
Proof. intros t1 t2 p q; apply UIP_dec; exact HTy_eq_dec. Qed.

Lemma cast_hty_refl : forall (P : HTy -> Type) (t : HTy) (e : t = t) (x : P t),
    eq_rect t P x t e = x.
Proof.
  intros P t e x; rewrite (HTy_uip t t e eq_refl); reflexivity.
Qed.

(** ** HOL-W Models and Type Interpretation *)

Record TypeInterp : Type := mkTyInterp {
  ti_ind : Domain;
  ti_tyc : N -> list Domain -> Domain
}.

Definition eval_ty_app_op (TI : TypeInterp) (c : N) (ds : list Domain) : Domain :=
  match c, ds with
  | 0%N, [] => DomBool
  | 1%N, [d; r] => DomFun d r
  | 2%N, [] => ti_ind TI
  | _, _ => ti_tyc TI c ds
  end.

Fixpoint eval_ty_ti (TI : TypeInterp) (env : nat -> Domain) (ty : HTy) : Domain :=
  match ty with
  | HTyVar v => env v
  | HTyApp c args => eval_ty_app_op TI c (map (eval_ty_ti TI env) args)
  end.

Definition tyenv_of_list (ds : list Domain) (v : nat) : Domain :=
  nth v ds DomUnit.

Record Model : Type := mkModel {
  m_ti    : TypeInterp;
  m_const : forall (c : N) (sig_ty : HTy) (ds : list Domain),
              dom_car (eval_ty_ti m_ti (tyenv_of_list ds) sig_ty)
}.

Definition eval_ty (M : Model) (env : nat -> Domain) (ty : HTy) : Domain :=
  eval_ty_ti (m_ti M) env ty.

Definition is_infinite_domain (D : Domain) : Prop :=
  exists f : dom_car D -> dom_car D,
    (forall x y, f x = f y -> x = y) /\
    ~ (forall y, exists x, f x = y).

Definition valid_model (M : Model) (sig : Sig) : Prop :=
  sig_wf sig /\ is_infinite_domain (ti_ind (m_ti M)).

(** Non-vacuity: every well-formed signature admits a valid standard model (using [nat] for [ind]). *)
Definition DomNat : Domain := mkDom nat (inhabits 0).

Lemma DomNat_infinite : is_infinite_domain DomNat.
Proof.
  exists S; split.
  - intros x y H; lia.
  - intro Hsurj; destruct (Hsurj 0) as [x Hx]; discriminate.
Qed.

Theorem exists_valid_model : forall sig, sig_wf sig -> exists M, valid_model M sig.
Proof.
  intros sig Hswf.
  set (TI := mkTyInterp DomNat (fun _ _ => DomUnit)).
  exists (mkModel TI (fun _ sig_ty ds => dom_default (eval_ty_ti TI (tyenv_of_list ds) sig_ty))).
  split; [exact Hswf | exact DomNat_infinite].
Qed.

(** ** Canonical Type-Substitution Equalities and Coherence (Zero UIP) *)

Fixpoint eval_ty_subst_pf (TI : TypeInterp) (env : nat -> Domain) (f : nat -> HTy) (ty : HTy)
  : eval_ty_ti TI env (ty_subst_fn f ty) =
    eval_ty_ti TI (fun v => eval_ty_ti TI env (f v)) ty :=
  match ty with
  | HTyVar v => eq_refl
  | HTyApp c args =>
      f_equal (eval_ty_app_op TI c)
        ((fix go (l : list HTy)
           : map (eval_ty_ti TI env) (map (ty_subst_fn f) l) =
             map (eval_ty_ti TI (fun v => eval_ty_ti TI env (f v))) l :=
           match l with
           | [] => eq_refl
           | a :: l' => f_eq2 cons (eval_ty_subst_pf TI env f a) (go l')
           end) args)
  end.

Lemma eval_ty_subst_pf_bool : forall TI env f,
    eval_ty_subst_pf TI env f HTyBool = eq_refl.
Proof. reflexivity. Qed.

Lemma eval_ty_subst_pf_fun : forall TI env f d r,
    eval_ty_subst_pf TI env f (HTyFun d r) =
    f_eq2 DomFun (eval_ty_subst_pf TI env f d) (eval_ty_subst_pf TI env f r).
Proof.
  intros TI env f d r; simpl.
  destruct (eval_ty_subst_pf TI env f d), (eval_ty_subst_pf TI env f r); reflexivity.
Qed.

Lemma nth_ty_eq_nth : forall tys v,
    v < length tys -> nth_ty tys v = nth v tys HTyBool.
Proof.
  intros tys; induction tys as [| t0 ts' IH]; intros [| v'] H; simpl in *; try lia.
  - reflexivity.
  - unfold nth_ty in *; simpl.
    destruct (nth_error ts' v') eqn:E.
    + specialize (IH v' ltac:(lia)); rewrite E in IH; exact IH.
    + apply nth_error_None in E; lia.
Qed.

Fixpoint nth_eval_ty_raw (TI : TypeInterp) (env : nat -> Domain) (tys : list HTy) (v : nat) {struct tys}
  : v < length tys ->
    eval_ty_ti TI env (nth v tys HTyBool) = tyenv_of_list (map (eval_ty_ti TI env) tys) v :=
  match tys as tys0
    return v < length tys0 ->
           eval_ty_ti TI env (nth v tys0 HTyBool) = tyenv_of_list (map (eval_ty_ti TI env) tys0) v
  with
  | [] => fun H => False_rect _ (Nat.nlt_0_r _ H)
  | t0 :: ts' =>
      match v as v0
        return v0 < S (length ts') ->
               eval_ty_ti TI env (nth v0 (t0 :: ts') HTyBool) =
               tyenv_of_list (map (eval_ty_ti TI env) (t0 :: ts')) v0
      with
      | 0 => fun _ => eq_refl
      | S v' => fun H => nth_eval_ty_raw TI env ts' v' (proj2 (Nat.succ_lt_mono v' (length ts')) H)
      end
  end.

Definition nth_eval_ty_pf (TI : TypeInterp) (env : nat -> Domain) (tys : list HTy) (v : nat)
    (H : v < length tys)
  : eval_ty_ti TI env (nth_ty tys v) = tyenv_of_list (map (eval_ty_ti TI env) tys) v :=
  eq_trans (f_equal (eval_ty_ti TI env) (nth_ty_eq_nth tys v H)) (nth_eval_ty_raw TI env tys v H).

Lemma nth_eval_ty_pf_0 : forall TI env t0 ts (H : 0 < length (t0 :: ts)),
    nth_eval_ty_pf TI env (t0 :: ts) 0 H = eq_refl.
Proof.
  intros TI env t0 ts H; unfold nth_eval_ty_pf.
  rewrite (HTy_uip _ _ (nth_ty_eq_nth (t0 :: ts) 0 H) eq_refl); reflexivity.
Qed.

Fixpoint ty_max_var_lt_b (ar : nat) (t : HTy) : bool :=
  match t with
  | HTyVar v => v <? ar
  | HTyApp _ args => forallb (ty_max_var_lt_b ar) args
  end.

Lemma ty_max_var_lt_b_iff : forall ar t,
    ty_max_var_lt_b ar t = true <-> ty_max_var_lt ar t.
Proof.
  intros ar t; induction t using HTy_ind_strong; simpl.
  - rewrite Nat.ltb_lt; split; [constructor; exact H | intro H0; inversion H0; assumption].
  - rewrite forallb_forall; split.
    + intro Hall; constructor; rewrite Forall_forall in *; intros a Ha; apply (H a Ha); auto.
    + intro H0; inversion H0 as [| ? ? Hall]; subst; rewrite Forall_forall in *;
      intros a Ha; apply (H a Ha); apply Hall; exact Ha.
Qed.

Definition andb_l {a b : bool} (H : a && b = true) : a = true :=
  proj1 (proj1 (andb_true_iff a b) H).

Definition andb_r {a b : bool} (H : a && b = true) : b = true :=
  proj2 (proj1 (andb_true_iff a b) H).

Fixpoint eval_ty_list_pf (TI : TypeInterp) (env : nat -> Domain) (tys : list HTy) (t : HTy) {struct t}
  : ty_max_var_lt_b (length tys) t = true ->
    eval_ty_ti TI env (ty_subst_list tys t) =
    eval_ty_ti TI (tyenv_of_list (map (eval_ty_ti TI env) tys)) t :=
  match t as t0
    return ty_max_var_lt_b (length tys) t0 = true ->
           eval_ty_ti TI env (ty_subst_list tys t0) =
           eval_ty_ti TI (tyenv_of_list (map (eval_ty_ti TI env) tys)) t0
  with
  | HTyVar v => fun H => nth_eval_ty_pf TI env tys v (proj1 (Nat.ltb_lt v (length tys)) H)
  | HTyApp c args =>
      fun H =>
        f_equal (eval_ty_app_op TI c)
          ((fix go (l : list HTy)
             : forallb (ty_max_var_lt_b (length tys)) l = true ->
               map (eval_ty_ti TI env) (map (ty_subst_list tys) l) =
               map (eval_ty_ti TI (tyenv_of_list (map (eval_ty_ti TI env) tys))) l :=
             match l as l0
               return forallb (ty_max_var_lt_b (length tys)) l0 = true ->
                      map (eval_ty_ti TI env) (map (ty_subst_list tys) l0) =
                      map (eval_ty_ti TI (tyenv_of_list (map (eval_ty_ti TI env) tys))) l0
             with
             | [] => fun _ => eq_refl
             | a :: l' =>
                 fun Hall =>
                   f_eq2 cons
                     (eval_ty_list_pf TI env tys a (andb_l Hall))
                     (go l' (andb_r Hall))
             end) args H)
  end.

Fixpoint eval_ty_map_subst_pf (TI : TypeInterp) (env : nat -> Domain) (g : nat -> HTy)
    (tys : list HTy)
  : map (eval_ty_ti TI env) (map (ty_subst_fn g) tys) =
    map (eval_ty_ti TI (fun v => eval_ty_ti TI env (g v))) tys :=
  match tys with
  | [] => eq_refl
  | a :: l' => f_eq2 cons (eval_ty_subst_pf TI env g a) (eval_ty_map_subst_pf TI env g l')
  end.

Lemma eval_ty_list_pf_irrel :
  forall TI env tys t (H1 H2 : ty_max_var_lt_b (length tys) t = true),
    eval_ty_list_pf TI env tys t H1 = eval_ty_list_pf TI env tys t H2.
Proof.
  intros TI env tys t H1 H2.
  rewrite (UIP_dec bool_dec H1 H2); reflexivity.
Qed.

Lemma eq_sym_trans : forall (A : Type) (x y z : A) (p : x = y) (q : y = z),
    eq_sym (eq_trans p q) = eq_trans (eq_sym q) (eq_sym p).
Proof. intros A x y z p q; destruct p, q; reflexivity. Qed.

Lemma nth_eval_ty_raw_subst_coh :
  forall TI env g tys v (H1 : v < length (map (ty_subst_fn g) tys)) (H2 : v < length tys)
    (el : nth v (map (ty_subst_fn g) tys) HTyBool = ty_subst_fn g (nth v tys HTyBool)),
    eq_trans (eq_sym (nth_eval_ty_raw TI env (map (ty_subst_fn g) tys) v H1))
      (eq_trans (f_equal (eval_ty_ti TI env) el)
                (eval_ty_subst_pf TI env g (nth v tys HTyBool))) =
    eq_trans
      (f_equal (fun ds => tyenv_of_list ds v) (eval_ty_map_subst_pf TI env g tys))
      (eq_sym (nth_eval_ty_raw TI (fun w => eval_ty_ti TI env (g w)) tys v H2)).
Proof.
  intros TI env g tys.
  induction tys as [| t0 ts' IH]; intros v H1 H2 el.
  - simpl in H2; lia.
  - destruct v as [| v']; simpl in *.
    + rewrite (HTy_uip _ _ el eq_refl); simpl.
      unfold tyenv_of_list; rewrite f_equal_nth_cons_0, !eq_trans_refl_l; reflexivity.
    + unfold tyenv_of_list in *; rewrite f_equal_nth_cons_S; apply IH.
Qed.

Lemma eval_ty_subst_pf_nat :
  forall TI env g u1 u2 (e : u1 = u2),
    eq_trans (f_equal (eval_ty_ti TI env) (f_equal (ty_subst_fn g) e))
             (eval_ty_subst_pf TI env g u2) =
    eq_trans (eval_ty_subst_pf TI env g u1)
             (f_equal (eval_ty_ti TI (fun w => eval_ty_ti TI env (g w))) e).
Proof. intros TI env g u1 u2 []; simpl; rewrite eq_trans_refl_l; reflexivity. Qed.

Lemma nth_eval_ty_subst_coh :
  forall TI env g tys v (H1 : v < length (map (ty_subst_fn g) tys)) (H2 : v < length tys)
    (el : nth_ty (map (ty_subst_fn g) tys) v = ty_subst_fn g (nth_ty tys v)),
    eq_trans (eq_sym (nth_eval_ty_pf TI env (map (ty_subst_fn g) tys) v H1))
      (eq_trans (f_equal (eval_ty_ti TI env) el)
                (eval_ty_subst_pf TI env g (nth_ty tys v))) =
    eq_trans
      (f_equal (fun ds => tyenv_of_list ds v) (eval_ty_map_subst_pf TI env g tys))
      (eq_sym (nth_eval_ty_pf TI (fun w => eval_ty_ti TI env (g w)) tys v H2)).
Proof.
  intros TI env g tys v H1 H2 el.
  unfold nth_eval_ty_pf.
  rewrite !eq_sym_trans, <- !f_equal_eq_sym.
  set (p1 := nth_ty_eq_nth (map (ty_subst_fn g) tys) v H1).
  set (p2 := nth_ty_eq_nth tys v H2).
  set (el' := eq_trans (eq_sym p1) (eq_trans el (f_equal (ty_subst_fn g) p2))).
  assert (Hstep : forall (a b c d : HTy) (q1 : a = b) (q2 : c = d) (qel : a = ty_subst_fn g c),
    eq_trans (f_equal (eval_ty_ti TI env) (eq_sym q1))
      (eq_trans (f_equal (eval_ty_ti TI env) qel)
                (eval_ty_subst_pf TI env g c)) =
    eq_trans (f_equal (eval_ty_ti TI env) (eq_trans (eq_sym q1) (eq_trans qel (f_equal (ty_subst_fn g) q2))))
      (eq_trans (eval_ty_subst_pf TI env g d)
                (f_equal (eval_ty_ti TI (fun w => eval_ty_ti TI env (g w))) (eq_sym q2)))).
  { intros a b c d [] [] qel; simpl; rewrite !eq_trans_refl_l; reflexivity. }
  assert (Hraw := nth_eval_ty_raw_subst_coh TI env g tys v H1 H2 el').
  rewrite <- !eq_trans_assoc.
  rewrite (Hstep _ _ _ _ p1 p2 el).
  fold el'.
  rewrite !eq_trans_assoc.
  rewrite <- (eq_trans_assoc (eq_sym (nth_eval_ty_raw TI env (map (ty_subst_fn g) tys) v H1))).
  rewrite Hraw.
  rewrite <- !eq_trans_assoc; reflexivity.
Qed.

Lemma eval_ty_subst_list_coh :
  forall TI env g tys sig_ty
    (H1 : ty_max_var_lt_b (length (map (ty_subst_fn g) tys)) sig_ty = true)
    (H2 : ty_max_var_lt_b (length tys) sig_ty = true)
    (el : ty_subst_list (map (ty_subst_fn g) tys) sig_ty =
          ty_subst_fn g (ty_subst_list tys sig_ty)),
    eq_trans (eq_sym (eval_ty_list_pf TI env (map (ty_subst_fn g) tys) sig_ty H1))
      (eq_trans (f_equal (eval_ty_ti TI env) el)
                (eval_ty_subst_pf TI env g (ty_subst_list tys sig_ty))) =
    eq_trans
      (f_equal (fun ds => eval_ty_ti TI (tyenv_of_list ds) sig_ty)
               (eval_ty_map_subst_pf TI env g tys))
      (eq_sym (eval_ty_list_pf TI (fun w => eval_ty_ti TI env (g w)) tys sig_ty H2)).
Proof.
  intros TI env g tys sig_ty.
  induction sig_ty using HTy_ind_strong; intros H1 H2 el.
  - simpl. apply nth_eval_ty_subst_coh.
  - simpl in H1, H2.
    change (ty_subst_list (map (ty_subst_fn g) tys) (HTyApp c args))
      with (HTyApp c (map (ty_subst_list (map (ty_subst_fn g) tys)) args)) in el |- *.
    change (ty_subst_list tys (HTyApp c args))
      with (HTyApp c (map (ty_subst_list tys) args)) in el |- *.
    change (ty_subst_fn g (HTyApp c (map (ty_subst_list tys) args)))
      with (HTyApp c (map (ty_subst_fn g) (map (ty_subst_list tys) args))) in el |- *.
    assert (Hal : map (ty_subst_list (map (ty_subst_fn g) tys)) args =
                  map (ty_subst_fn g) (map (ty_subst_list tys) args)).
    { injection el; auto. }
    assert (Hel_eq : el = f_equal (HTyApp c) Hal) by (apply HTy_uip).
    rewrite Hel_eq; clear el Hel_eq.
    assert (Happ_eq :
      f_equal (eval_ty_ti TI env) (f_equal (HTyApp c) Hal) =
      f_equal (eval_ty_app_op TI c) (f_equal (map (eval_ty_ti TI env)) Hal)).
    { destruct Hal; reflexivity. }
    rewrite Happ_eq; clear Happ_eq.
    cbn [eval_ty_list_pf eval_ty_subst_pf eval_ty_ti].
    rewrite <- !f_equal_eq_sym, !eq_trans_f_equal.
    rewrite <- (f_equal_compose _ _ _
                  (fun ds => map (eval_ty_ti TI (tyenv_of_list ds)) args)
                  (eval_ty_app_op TI c)).
    rewrite !eq_trans_f_equal.
    f_equal.
    clear c.
    revert H1 H2 Hal.
    induction args as [| a l' IHl]; intros H1 H2 Hal; cbn [map forallb] in *.
    + rewrite (UIP_dec (list_eq_dec HTy_eq_dec) Hal eq_refl).
      clear H; destruct (eval_ty_map_subst_pf TI env g tys); reflexivity.
    + inversion H as [| ? ? IHa IHrest]; subst.
      assert (Ha_eq : ty_subst_list (map (ty_subst_fn g) tys) a =
                      ty_subst_fn g (ty_subst_list tys a)) by (injection Hal; auto).
      assert (Hl_eq : map (ty_subst_list (map (ty_subst_fn g) tys)) l' =
                      map (ty_subst_fn g) (map (ty_subst_list tys) l')) by (injection Hal; auto).
      assert (Hhal : Hal = f_eq2 cons Ha_eq Hl_eq)
        by (apply UIP_dec; apply list_eq_dec; exact HTy_eq_dec).
      rewrite Hhal; clear Hal Hhal.
      assert (Hmap_cons :
        f_equal (map (eval_ty_ti TI env)) (f_eq2 cons Ha_eq Hl_eq) =
        f_eq2 cons (f_equal (eval_ty_ti TI env) Ha_eq)
                      (f_equal (map (eval_ty_ti TI env)) Hl_eq)).
      { destruct Ha_eq, Hl_eq; reflexivity. }
      rewrite Hmap_cons, (f_equal_cons_split _ _
        (fun ds => eval_ty_ti TI (tyenv_of_list ds) a)
        (fun ds => map (eval_ty_ti TI (tyenv_of_list ds)) l')),
        !f_eq2_cons_eq_sym, !eq_trans_f_eq2.
      f_equal.
      * apply IHa.
      * exact (IHl IHrest (andb_r H1) (andb_r H2) Hl_eq).
Qed.

(** ** Bound-Variable Heterogeneous Lists and Term Evaluation *)

Inductive HList {A : Type} (P : A -> Type) : list A -> Type :=
| hnil  : HList P []
| hcons : forall {a l}, P a -> HList P l -> HList P (a :: l).

Arguments hnil {A P}.
Arguments hcons {A P a l}.

Fixpoint hlist_app {A : Type} {P : A -> Type} {l1 l2 : list A}
    (h1 : HList P l1) (h2 : HList P l2) : HList P (l1 ++ l2) :=
  match h1 with
  | hnil => h2
  | hcons x h1' => hcons x (hlist_app h1' h2)
  end.

Fixpoint hlist_nth {A : Type} {P : A -> Type} {l : list A}
    (hl : HList P l) (i : nat) : option { a : A & P a } :=
  match hl, i with
  | hnil, _ => None
  | @hcons _ _ a _ x _, 0 => Some (existT P a x)
  | hcons _ tl, S i' => hlist_nth tl i'
  end.

Lemma hlist_nth_app1 :
  forall (A : Type) (P : A -> Type) (l1 l2 : list A)
    (h1 : HList P l1) (h2 : HList P l2) (i : nat),
    i < length l1 ->
    hlist_nth (hlist_app h1 h2) i = hlist_nth h1 i.
Proof.
  intros A P l1 l2 h1 h2; induction h1 as [| a l1' x h1' IH]; intros i Hi; simpl in *.
  - lia.
  - destruct i as [| i']; [reflexivity | apply IH; lia].
Qed.

Lemma hlist_nth_app2 :
  forall (A : Type) (P : A -> Type) (l1 l2 : list A)
    (h1 : HList P l1) (h2 : HList P l2) (i : nat),
    length l1 <= i ->
    hlist_nth (hlist_app h1 h2) i = hlist_nth h2 (i - length l1).
Proof.
  intros A P l1 l2 h1 h2; induction h1 as [| a l1' x h1' IH]; intros i Hi; simpl in *.
  - rewrite Nat.sub_0_r; reflexivity.
  - destruct i as [| i']; [lia | apply IH; lia].
Qed.

Lemma hlist_nth_none_iff :
  forall (A : Type) (P : A -> Type) (l : list A) (hl : HList P l) (i : nat),
    hlist_nth hl i = None <-> nth_error l i = None.
Proof.
  intros A P l hl; induction hl; intros [| i']; simpl; try (split; congruence); apply IHhl.
Qed.

Lemma hlist_nth_some_nth_error :
  forall (A : Type) (P : A -> Type) (l : list A) (hl : HList P l) (i : nat) a v,
    hlist_nth hl i = Some (existT P a v) -> nth_error l i = Some a.
Proof.
  intros A P l hl; induction hl; intros [| i'] a0 v H; simpl in *; try discriminate.
  - inversion H; reflexivity.
  - exact (IHhl i' a0 v H).
Qed.

Definition eval_const (M : Model) (c : N) (sig_ty : HTy) (ds : list Domain)
  : dom_car (eval_ty M (tyenv_of_list ds) sig_ty) :=
  if (c =? CONST_EQ)%N then
    match HTy_eq_dec sig_ty ty_eq_sig with
    | left e =>
        eq_rect ty_eq_sig (fun t => dom_car (eval_ty M (tyenv_of_list ds) t))
                (@eq_bool (dom_car (nth 0 ds DomUnit))) sig_ty (eq_sym e)
    | right _ => m_const M c sig_ty ds
    end
  else if (c =? CONST_CHOICE)%N then
    match HTy_eq_dec sig_ty ty_choice_sig with
    | left e =>
        eq_rect ty_choice_sig (fun t => dom_car (eval_ty M (tyenv_of_list ds) t))
                (choice_op (nth 0 ds DomUnit)) sig_ty (eq_sym e)
    | right _ => m_const M c sig_ty ds
    end
  else m_const M c sig_ty ds.

Definition bcons {M : Model} {tyenv : nat -> Domain} {a : HTy} {env : list HTy}
    (x : dom_car (eval_ty M tyenv a))
    (tl : HList (fun u => dom_car (eval_ty M tyenv u)) env)
  : HList (fun u => dom_car (eval_ty M tyenv u)) (a :: env) :=
  @hcons HTy (fun u => dom_car (eval_ty M tyenv u)) a env x tl.

Definition bool_match_pf {A : Type} (b : bool) (f : b = true -> A) (d : A) : A :=
  match b as b0 return (b = b0 -> A) with
  | true => fun H => f H
  | false => fun _ => d
  end eq_refl.

Lemma bool_match_pf_true :
  forall (A : Type) (b : bool) (f : b = true -> A) (d : A) (H : b = true),
    bool_match_pf b f d = f H.
Proof.
  intros A b f d H; unfold bool_match_pf.
  destruct b; [f_equal; apply UIP_dec; exact bool_dec | discriminate].
Qed.

(** Total semantic evaluation function on HOL-W terms (matches [tm_has_ty] on well-typed terms). *)
Fixpoint eval_tm (M : Model) (sig : Sig) (tyenv : nat -> Domain)
  (env : list HTy)
  (benv : HList (fun u => dom_car (eval_ty M tyenv u)) env)
  (fenv : forall (id : N) (ty : HTy), dom_car (eval_ty M tyenv ty))
  (t : HTm) (ty : HTy) {struct t} : dom_car (eval_ty M tyenv ty) :=
  match t with
  | HTmBVar i _ =>
      match hlist_nth benv i with
      | Some (existT _ bty' v) =>
          match HTy_eq_dec bty' ty with
          | left e => eq_rect bty' (fun u => dom_car (eval_ty M tyenv u)) v ty e
          | right _ => dom_default (eval_ty M tyenv ty)
          end
      | None => dom_default (eval_ty M tyenv ty)
      end
  | HTmFVar id fty =>
      match HTy_eq_dec fty ty with
      | left _ => fenv id ty
      | right _ => dom_default (eval_ty M tyenv ty)
      end
  | HTmConst c tys =>
      match sig_const_sig sig c with
      | Some (_, sig_ty) =>
          bool_match_pf (ty_max_var_lt_b (length tys) sig_ty)
            (fun Hlt =>
               match HTy_eq_dec (ty_subst_list tys sig_ty) ty with
               | left e =>
                   eq_rect (ty_subst_list tys sig_ty) (fun u => dom_car (eval_ty M tyenv u))
                     (cast_dom (eq_sym (eval_ty_list_pf (m_ti M) tyenv tys sig_ty Hlt))
                               (eval_const M c sig_ty (map (eval_ty M tyenv) tys)))
                     ty e
               | right _ => dom_default (eval_ty M tyenv ty)
               end)
            (dom_default (eval_ty M tyenv ty))
      | None => dom_default (eval_ty M tyenv ty)
      end
  | HTmApp f x =>
      match type_of sig env x with
      | Some dom =>
          (eval_tm M sig tyenv env benv fenv f (HTyFun dom ty))
          (eval_tm M sig tyenv env benv fenv x dom)
      | None => dom_default (eval_ty M tyenv ty)
      end
  | HTmAbs _ body =>
      match ty as ty0 return dom_car (eval_ty M tyenv ty0) with
      | HTyApp c args =>
          match c as c0, args as args0
            return dom_car (eval_ty_app_op (m_ti M) c0 (map (eval_ty M tyenv) args0))
          with
          | 1%N, [d; r] =>
              fun (x : dom_car (eval_ty M tyenv d)) =>
                eval_tm M sig tyenv (d :: env) (bcons x benv) fenv body r
          | c0, args0 => dom_default (eval_ty_app_op (m_ti M) c0 (map (eval_ty M tyenv) args0))
          end
      | HTyVar v => dom_default (tyenv v)
      end
  end.

Definition holds_in (M : Model) (sig : Sig)
    (tyenv : nat -> Domain)
    (fenv : forall id ty, dom_car (eval_ty M tyenv ty))
    (c : HTm) : Prop :=
  eval_tm M sig tyenv [] hnil fenv c HTyBool = true.

Definition satisfies (M : Model) (sig : Sig) (c : HTm) : Prop :=
  forall tyenv fenv, holds_in M sig tyenv fenv c.

(** ** Fundamental Semantic Lemmas *)

(** Simplification equations for [eval_tm] on well-typed terms. *)

Lemma eval_tm_fvar_eq : forall M sig tyenv env benv fenv id ty,
    eval_tm M sig tyenv env benv fenv (HTmFVar id ty) ty = fenv id ty.
Proof.
  intros; simpl; destruct (HTy_eq_dec ty ty) as [e | Hneq]; [reflexivity | contradiction].
Qed.

Lemma eval_tm_app_eq : forall M sig tyenv env benv fenv f x dom cod,
    tm_has_ty sig env x dom ->
    eval_tm M sig tyenv env benv fenv (HTmApp f x) cod =
    (eval_tm M sig tyenv env benv fenv f (HTyFun dom cod))
    (eval_tm M sig tyenv env benv fenv x dom).
Proof.
  intros M sig tyenv env benv fenv f x dom cod Hx; simpl.
  apply tm_has_ty_iff_type_of in Hx; rewrite Hx; reflexivity.
Qed.

Lemma eval_tm_abs_eq : forall M sig tyenv env benv fenv dom body cod,
    eval_tm M sig tyenv env benv fenv (HTmAbs dom body) (HTyFun dom cod) =
    fun x => eval_tm M sig tyenv (dom :: env) (bcons x benv) fenv body cod.
Proof. reflexivity. Qed.

Lemma eval_tm_const_eq :
  forall M sig tyenv env benv fenv c tys ar sig_ty
    (Hcs : sig_const_sig sig c = Some (ar, sig_ty))
    (Hlt : ty_max_var_lt_b (length tys) sig_ty = true)
    (ty : HTy) (e : ty_subst_list tys sig_ty = ty),
    eval_tm M sig tyenv env benv fenv (HTmConst c tys) ty =
    eq_rect (ty_subst_list tys sig_ty) (fun u => dom_car (eval_ty M tyenv u))
      (cast_dom (eq_sym (eval_ty_list_pf (m_ti M) tyenv tys sig_ty Hlt))
                (eval_const M c sig_ty (map (eval_ty M tyenv) tys)))
      ty e.
Proof.
  intros M sig tyenv env benv fenv c tys ar sig_ty Hcs Hlt ty e; simpl; rewrite Hcs.
  rewrite (bool_match_pf_true _ _ _ _ Hlt).
  destruct (HTy_eq_dec (ty_subst_list tys sig_ty) ty) as [e' | Hneq]; [| contradiction].
  rewrite (HTy_uip _ _ e' e); reflexivity.
Qed.

Lemma eval_tm_const_eq_op : forall M sig tyenv env benv fenv ty,
    eval_tm M sig tyenv env benv fenv (HTmConst CONST_EQ [ty]) (HTyFun ty (HTyFun ty HTyBool)) =
    @eq_bool (dom_car (eval_ty M tyenv ty)).
Proof.
  intros; simpl.
  match goal with
  | |- context [HTy_eq_dec ?a ?b] => destruct (HTy_eq_dec a b) as [e |]; [| contradiction]
  end.
  rewrite (HTy_uip _ _ e eq_refl); simpl.
  unfold eval_const; simpl; rewrite !nth_eval_ty_pf_0; reflexivity.
Qed.

Lemma eval_tm_const_choice_op : forall M sig tyenv env benv fenv ty,
    eval_tm M sig tyenv env benv fenv (HTmConst CONST_CHOICE [ty])
            (HTyFun (HTyFun ty HTyBool) ty) =
    choice_op (eval_ty M tyenv ty).
Proof.
  intros; simpl.
  match goal with
  | |- context [HTy_eq_dec ?a ?b] => destruct (HTy_eq_dec a b) as [e |]; [| contradiction]
  end.
  rewrite (HTy_uip _ _ e eq_refl); simpl.
  unfold eval_const; simpl; rewrite !nth_eval_ty_pf_0; reflexivity.
Qed.

(** Free-variable environment update (respecting [(id, ty)] identity!). *)
Definition fenv_upd {M : Model} {tyenv : nat -> Domain}
    (fenv : forall id ty, dom_car (eval_ty M tyenv ty))
    (id0 : N) (ty0 : HTy) (v : dom_car (eval_ty M tyenv ty0))
    (id : N) (ty : HTy) : dom_car (eval_ty M tyenv ty) :=
  if (id =? id0)%N then
    match HTy_eq_dec ty0 ty with
    | left e => eq_rect ty0 (fun u => dom_car (eval_ty M tyenv u)) v ty e
    | right _ => fenv id ty
    end
  else fenv id ty.

Lemma fenv_upd_same : forall M tyenv fenv id0 ty0 v,
    @fenv_upd M tyenv fenv id0 ty0 v id0 ty0 = v.
Proof.
  intros; unfold fenv_upd; rewrite N.eqb_refl.
  destruct (HTy_eq_dec ty0 ty0) as [e |]; [rewrite (HTy_uip _ _ e eq_refl); reflexivity | contradiction].
Qed.

Lemma fenv_upd_other : forall M tyenv fenv id0 ty0 v id ty,
    (id <> id0 \/ ty <> ty0) ->
    @fenv_upd M tyenv fenv id0 ty0 v id ty = fenv id ty.
Proof.
  intros M tyenv fenv id0 ty0 v id ty Hneq; unfold fenv_upd.
  destruct (N.eqb_spec id id0) as [-> |]; [| reflexivity].
  destruct (HTy_eq_dec ty0 ty) as [-> |]; [| reflexivity].
  destruct Hneq; contradiction.
Qed.

(** Bound-variable weakening invariance. *)
Lemma eval_tm_weaken_app :
  forall M sig tyenv env1 env2 benv1 benv2 fenv t ty,
    tm_has_ty sig env1 t ty ->
    eval_tm M sig tyenv (env1 ++ env2) (hlist_app benv1 benv2) fenv t ty =
    eval_tm M sig tyenv env1 benv1 fenv t ty.
Proof.
  intros M sig tyenv env1 env2 benv1 benv2 fenv t; revert env1 benv1.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env1 benv1 ty Hty.
  - inversion Hty as [? ? ? Hwf Hnth | | | |]; subst; simpl.
    assert (Hi : i < length env1) by (apply nth_error_Some; congruence).
    rewrite hlist_nth_app1; [reflexivity | exact Hi].
  - reflexivity.
  - reflexivity.
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst.
    rewrite (eval_tm_app_eq M sig tyenv (env1 ++ env2) _ _ _ _ dom ty
               (tm_has_ty_weaken_app _ _ _ _ _ Hx)).
    rewrite (eval_tm_app_eq M sig tyenv env1 _ _ _ _ dom ty Hx).
    rewrite IHf, IHx; [reflexivity | exact Hx | exact Hf].
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst.
    rewrite !eval_tm_abs_eq; extensionality v.
    exact (IHb (dom :: env1) (bcons v benv1) cod Hbody).
Qed.

Lemma eval_tm_closed_benv_irrel :
  forall M sig tyenv env benv fenv t ty,
    tm_has_ty sig [] t ty ->
    eval_tm M sig tyenv env benv fenv t ty =
    eval_tm M sig tyenv [] hnil fenv t ty.
Proof.
  intros M sig tyenv env benv fenv t ty Hty.
  exact (eval_tm_weaken_app M sig tyenv [] env hnil benv fenv t ty Hty).
Qed.

(** Free-variable irrelevance when [(id0, ty0)] is not free in [t]. *)
Lemma eval_tm_fvar_irrel :
  forall M sig tyenv env benv fenv1 fenv2 t ty,
    tm_has_ty sig env t ty ->
    (forall id u, tm_free_in id u t = true -> fenv1 id u = fenv2 id u) ->
    eval_tm M sig tyenv env benv fenv1 t ty =
    eval_tm M sig tyenv env benv fenv2 t ty.
Proof.
  intros M sig tyenv env benv fenv1 fenv2 t; revert env benv.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env benv ty Hty Hagree.
  - reflexivity.
  - inversion Hty; subst; rewrite !eval_tm_fvar_eq.
    apply Hagree; simpl; rewrite N.eqb_refl, HTy_eqb_refl; reflexivity.
  - reflexivity.
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst.
    rewrite !(eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx).
    rewrite (IHf env benv (HTyFun dom ty) Hf), (IHx env benv dom Hx); [reflexivity | |].
    + intros id u Hu; apply Hagree; simpl; rewrite Hu, orb_true_r; reflexivity.
    + intros id u Hu; apply Hagree; simpl; rewrite Hu; reflexivity.
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst.
    rewrite !eval_tm_abs_eq; extensionality v.
    apply IHb; [exact Hbody | exact Hagree].
Qed.

Lemma eval_tm_fenv_upd_irrel :
  forall M sig tyenv env benv fenv id0 ty0 v t ty,
    tm_has_ty sig env t ty ->
    tm_free_in id0 ty0 t = false ->
    eval_tm M sig tyenv env benv (@fenv_upd M tyenv fenv id0 ty0 v) t ty =
    eval_tm M sig tyenv env benv fenv t ty.
Proof.
  intros M sig tyenv env benv fenv id0 ty0 v t ty Hty Hnf.
  apply eval_tm_fvar_irrel; [exact Hty |].
  intros id u Hu; apply fenv_upd_other.
  destruct (N.eq_dec id id0) as [-> |]; [| left; assumption].
  destruct (HTy_eq_dec u ty0) as [-> |]; [| right; assumption].
  congruence.
Qed.

(** Semantics of [tm_abstract] (for [ABS] and [mk_forall]). *)
Lemma eval_tm_abstract :
  forall M sig tyenv id0 ty0 v env benv fenv t ty,
    ty_wf sig ty0 ->
    tm_has_ty sig env t ty ->
    eval_tm M sig tyenv (env ++ [ty0]) (hlist_app benv (bcons v hnil)) fenv
            (tm_abstract id0 ty0 (length env) t) ty =
    eval_tm M sig tyenv env benv (@fenv_upd M tyenv fenv id0 ty0 v) t ty.
Proof.
  intros M sig tyenv id0 ty0 v env benv fenv t; revert env benv.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env benv ty Hty0 Hty.
  - inversion Hty as [? ? ? Hwf Hnth | | | |]; subst; simpl.
    assert (Hi : i < length env) by (apply nth_error_Some; congruence).
    rewrite hlist_nth_app1; [reflexivity | exact Hi].
  - inversion Hty; subst; simpl.
    destruct ((id =? id0)%N && HTy_eqb ty ty0) eqn:E.
    + rewrite andb_true_iff, N.eqb_eq, HTy_eqb_eq in E; destruct E as [-> ->].
      simpl; rewrite hlist_nth_app2; [| lia].
      rewrite Nat.sub_diag; simpl.
      destruct (HTy_eq_dec ty0 ty0) as [e |]; [| contradiction].
      rewrite (HTy_uip _ _ e eq_refl); simpl.
      destruct (HTy_eq_dec ty0 ty0) as [e2 |]; [| contradiction].
      symmetry; apply fenv_upd_same.
    + simpl; destruct (HTy_eq_dec ty ty) as [_ |]; [| contradiction].
      symmetry; apply fenv_upd_other.
      destruct (N.eq_dec id id0) as [-> |]; [| left; assumption].
      destruct (HTy_eq_dec ty ty0) as [-> |]; [| right; assumption].
      rewrite N.eqb_refl, HTy_eqb_refl in E; discriminate.
  - reflexivity.
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst; cbn [tm_abstract].
    pose proof (tm_abstract_has_ty sig id0 ty0 env x dom Hty0 Hx) as Hxa.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hxa).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx).
    rewrite (IHf env benv (HTyFun dom ty) Hty0 Hf), (IHx env benv dom Hty0 Hx); reflexivity.
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst; cbn [tm_abstract].
    rewrite !eval_tm_abs_eq; extensionality x.
    exact (IHb (dom :: env) (bcons x benv) cod Hty0 Hbody).
Qed.

Lemma eval_tm_abstract_0 :
  forall M sig tyenv id0 ty0 v fenv t ty,
    ty_wf sig ty0 ->
    tm_has_ty sig [] t ty ->
    eval_tm M sig tyenv [ty0] (bcons v hnil) fenv (tm_abstract id0 ty0 0 t) ty =
    eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv id0 ty0 v) t ty.
Proof.
  intros M sig tyenv id0 ty0 v fenv t ty Hty0 Hty.
  exact (eval_tm_abstract M sig tyenv id0 ty0 v [] hnil fenv t ty Hty0 Hty).
Qed.

(** Semantics of [tm_inst_bvar] (for [BETA]). *)
Lemma eval_tm_inst_bvar :
  forall M sig tyenv arg ty1 env1 env2 benv1 benv2 fenv t ty,
    tm_has_ty sig [] arg ty1 ->
    tm_has_ty sig (env1 ++ ty1 :: env2) t ty ->
    eval_tm M sig tyenv (env1 ++ env2) (hlist_app benv1 benv2) fenv
            (tm_inst_bvar (length env1) arg t) ty =
    eval_tm M sig tyenv (env1 ++ ty1 :: env2)
            (hlist_app benv1 (bcons (eval_tm M sig tyenv [] hnil fenv arg ty1) benv2))
            fenv t ty.
Proof.
  intros M sig tyenv arg ty1 env1 env2 benv1 benv2 fenv t; revert env1 benv1.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env1 benv1 ty Harg Hty.
  - inversion Hty as [? ? ? Hwf Hnth | | | |]; subst; simpl.
    destruct (Nat.eqb_spec i (length env1)) as [-> | Hneq].
    + rewrite nth_error_app2 in Hnth; [| lia].
      rewrite Nat.sub_diag in Hnth; simpl in Hnth; inversion Hnth; subst.
      rewrite hlist_nth_app2; [| lia].
      rewrite Nat.sub_diag; simpl.
      destruct (HTy_eq_dec ty ty) as [e |]; [| contradiction].
      rewrite (HTy_uip _ _ e eq_refl); simpl.
      apply eval_tm_closed_benv_irrel; exact Harg.
    + destruct (Nat.ltb_spec (length env1) i) as [Hgt | Hle].
      * simpl.
        destruct i as [| i']; [lia | simpl].
        rewrite !hlist_nth_app2 by lia.
        assert (Hsub : S i' - length env1 = S (i' - length env1)) by lia.
        rewrite Hsub; reflexivity.
      * simpl.
        rewrite !hlist_nth_app1 by lia; reflexivity.
  - reflexivity.
  - reflexivity.
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst; cbn [tm_inst_bvar].
    pose proof (tm_inst_bvar_has_ty sig arg ty1 env1 env2 x dom Harg Hx) as Hxi.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hxi).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx).
    rewrite (IHf env1 benv1 (HTyFun dom ty) Harg Hf), (IHx env1 benv1 dom Harg Hx); reflexivity.
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst; cbn [tm_inst_bvar].
    rewrite !eval_tm_abs_eq; extensionality x.
    exact (IHb (dom :: env1) (bcons x benv1) cod Harg Hbody).
Qed.

Lemma eval_tm_inst_bvar_0 :
  forall M sig tyenv arg ty1 fenv body ty2,
    tm_has_ty sig [] arg ty1 ->
    tm_has_ty sig [ty1] body ty2 ->
    eval_tm M sig tyenv [] hnil fenv (tm_inst_bvar 0 arg body) ty2 =
    eval_tm M sig tyenv [ty1] (bcons (eval_tm M sig tyenv [] hnil fenv arg ty1) hnil) fenv body ty2.
Proof.
  intros M sig tyenv arg ty1 fenv body ty2 Harg Hbody.
  exact (eval_tm_inst_bvar M sig tyenv arg ty1 [] [] hnil hnil fenv body ty2 Harg Hbody).
Qed.

(** Semantics of simultaneous free-variable substitution [tm_subst_fvar] (for [INST_TERM]). *)
Definition fenv_subst (M : Model) (sig : Sig) (tyenv : nat -> Domain)
    (fenv : forall id ty, dom_car (eval_ty M tyenv ty))
    (fsub : list ((N * HTy) * HTm))
    (id : N) (ty : HTy) : dom_car (eval_ty M tyenv ty) :=
  match list_lookup fkey_eqb (id, ty) fsub with
  | Some r => eval_tm M sig tyenv [] hnil fenv r ty
  | None => fenv id ty
  end.

Lemma eval_tm_subst_fvar :
  forall M sig tyenv fsub env benv fenv t ty,
    Forall (fun e => tm_has_ty sig [] (snd e) (snd (fst e))) fsub ->
    tm_has_ty sig env t ty ->
    eval_tm M sig tyenv env benv fenv (tm_subst_fvar fsub t) ty =
    eval_tm M sig tyenv env benv (fenv_subst M sig tyenv fenv fsub) t ty.
Proof.
  intros M sig tyenv fsub env benv fenv t; revert env benv.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env benv ty Hfsub Hty.
  - reflexivity.
  - inversion Hty; subst; cbn [tm_subst_fvar].
    rewrite eval_tm_fvar_eq; unfold fenv_subst.
    destruct (list_lookup fkey_eqb (id, ty) fsub) as [r |] eqn:E.
    + apply list_lookup_some_in in E; [| exact fkey_eqb_eq].
      rewrite Forall_forall in Hfsub; specialize (Hfsub _ E); simpl in Hfsub.
      apply eval_tm_closed_benv_irrel; exact Hfsub.
    + rewrite eval_tm_fvar_eq; reflexivity.
  - reflexivity.
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst; cbn [tm_subst_fvar].
    pose proof (tm_has_ty_subst_fvar sig fsub env x dom Hfsub Hx) as Hxs.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hxs).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx).
    rewrite (IHf env benv (HTyFun dom ty) Hfsub Hf), (IHx env benv dom Hfsub Hx); reflexivity.
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst; cbn [tm_subst_fvar].
    rewrite !eval_tm_abs_eq; extensionality x.
    exact (IHb (dom :: env) (bcons x benv) cod Hfsub Hbody).
Qed.

(** Semantics of simultaneous type substitution [tm_subst_ty_fn] (for [INST_TYPE]). *)

Fixpoint hlist_cast_subst {M : Model} {tyenv : nat -> Domain} (g : nat -> HTy) {env : list HTy}
    (benv : HList (fun u => dom_car (eval_ty M tyenv (ty_subst_fn g u))) env)
  : HList (fun u => dom_car (eval_ty M (fun v => eval_ty M tyenv (g v)) u)) env :=
  match benv with
  | hnil => hnil
  | @hcons _ _ a _ x tl =>
      bcons (cast_dom (eval_ty_subst_pf (m_ti M) tyenv g a) x) (hlist_cast_subst g tl)
  end.

Fixpoint hlist_map_ty {M : Model} {tyenv : nat -> Domain} (g : nat -> HTy) {env : list HTy}
    (benv : HList (fun u => dom_car (eval_ty M tyenv (ty_subst_fn g u))) env)
  : HList (fun u => dom_car (eval_ty M tyenv u)) (map (ty_subst_fn g) env) :=
  match benv with
  | hnil => hnil
  | @hcons _ _ a _ x tl => @bcons M tyenv (ty_subst_fn g a) (map (ty_subst_fn g) _) x (hlist_map_ty g tl)
  end.

Lemma hlist_nth_subst_comm :
  forall M tyenv g env
    (benv : HList (fun u => dom_car (eval_ty M tyenv (ty_subst_fn g u))) env)
    i a v,
    hlist_nth (hlist_cast_subst g benv) i = Some (existT _ a v) ->
    exists v1,
      hlist_nth (hlist_map_ty g benv) i = Some (existT _ (ty_subst_fn g a) v1) /\
      cast_dom (eval_ty_subst_pf (m_ti M) tyenv g a) v1 = v.
Proof.
  intros M tyenv g env benv; induction benv as [| a0 l x tl IH]; intros [| i'] a v H; simpl in *;
    try discriminate.
  - inversion H as [[H0 H1]]; subst a0.
    apply inj_pair2_eq_dec in H1; [| exact HTy_eq_dec].
    exists x; split; [reflexivity | congruence].
  - exact (IH i' a v H).
Qed.

Lemma eval_tm_subst_ty_fn :
  forall M sig tyenv g env
    (benv : HList (fun u => dom_car (eval_ty M tyenv (ty_subst_fn g u))) env)
    fenv t ty,
    sig_wf sig ->
    (forall v, ty_wf sig (g v)) ->
    tm_has_ty sig env t ty ->
    cast_dom (eval_ty_subst_pf (m_ti M) tyenv g ty)
      (eval_tm M sig tyenv (map (ty_subst_fn g) env) (hlist_map_ty g benv) fenv
               (tm_subst_ty_fn g t) (ty_subst_fn g ty)) =
    eval_tm M sig (fun v => eval_ty M tyenv (g v)) env (hlist_cast_subst g benv)
      (fun id u => cast_dom (eval_ty_subst_pf (m_ti M) tyenv g u) (fenv id (ty_subst_fn g u)))
      t ty.
Proof.
  intros M sig tyenv g env benv fenv t; revert env benv.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env benv ty Hswf Hg Hty.
  - inversion Hty as [? ? ? Hwf Hnth | | | |]; subst; simpl.
    destruct (hlist_nth (hlist_cast_subst g benv) i) as [[bty' v] |] eqn:Er.
    + pose proof (hlist_nth_some_nth_error _ _ _ _ _ _ _ Er) as Hnth'.
      rewrite Hnth in Hnth'; inversion Hnth'; subst bty'.
      destruct (hlist_nth_subst_comm M tyenv g env benv i ty v Er) as [v1 [El Hv1]].
      rewrite El.
      destruct (HTy_eq_dec (ty_subst_fn g ty) (ty_subst_fn g ty)) as [e1 |]; [| contradiction].
      destruct (HTy_eq_dec ty ty) as [e2 |]; [| contradiction].
      rewrite (HTy_uip _ _ e1 eq_refl), (HTy_uip _ _ e2 eq_refl); exact Hv1.
    + apply hlist_nth_none_iff in Er; congruence.
  - inversion Hty; subst; cbn [tm_subst_ty_fn].
    rewrite !eval_tm_fvar_eq; reflexivity.
  - inversion Hty as [| | ? ? ? ar sig_ty Hcs Hlen Hall | |]; subst; cbn [tm_subst_ty_fn].
    destruct (sig_wf_const_props sig c (length tys) sig_ty Hswf Hcs) as [_ Hmax].
    assert (Hlt2 : ty_max_var_lt_b (length tys) sig_ty = true)
      by (apply ty_max_var_lt_b_iff; exact Hmax).
    assert (Hlt1 : ty_max_var_lt_b (length (map (ty_subst_fn g) tys)) sig_ty = true)
      by (rewrite length_map; exact Hlt2).
    assert (el : ty_subst_list (map (ty_subst_fn g) tys) sig_ty =
                 ty_subst_fn g (ty_subst_list tys sig_ty))
      by (symmetry; apply ty_subst_fn_subst_list; exact Hmax).
    rewrite (eval_tm_const_eq M sig tyenv _ _ _ c (map (ty_subst_fn g) tys) _ sig_ty Hcs Hlt1 _ el).
    rewrite (eval_tm_const_eq M sig _ _ _ _ c tys _ sig_ty Hcs Hlt2 _ eq_refl).
    assert (Hrect_cast : forall (u1 u2 : HTy) (e : u1 = u2) (x : dom_car (eval_ty M tyenv u1)),
      eq_rect u1 (fun u => dom_car (eval_ty M tyenv u)) x u2 e =
      cast_dom (f_equal (eval_ty_ti (m_ti M) tyenv) e) x).
    { intros u1 u2 [] x; reflexivity. }
    rewrite Hrect_cast; cbn [eq_rect].
    rewrite !cast_dom_trans.
    rewrite (eval_ty_subst_list_coh (m_ti M) tyenv g tys sig_ty Hlt1 Hlt2 el).
    rewrite <- cast_dom_trans.
    f_equal.
    set (eds := eval_ty_map_subst_pf (m_ti M) tyenv g tys).
    set (ds1 := map (eval_ty_ti (m_ti M) tyenv) (map (ty_subst_fn g) tys)) in *.
    set (ds2 := map (eval_ty_ti (m_ti M) (fun v => eval_ty M tyenv (g v))) tys) in *.
    assert (Hgen : forall (d1 d2 : list Domain) (ed : d1 = d2),
      cast_dom (f_equal (fun ds => eval_ty_ti (m_ti M) (tyenv_of_list ds) sig_ty) ed)
               (eval_const M c sig_ty d1) = eval_const M c sig_ty d2).
    { intros d1 d2 []; reflexivity. }
    exact (Hgen ds1 ds2 eds).
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst; cbn [tm_subst_ty_fn].
    pose proof (tm_has_ty_subst_ty_fn sig g env x dom Hswf Hg Hx) as Hxs.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ (ty_subst_fn g dom) (ty_subst_fn g ty) Hxs).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx).
    specialize (IHf env benv (HTyFun dom ty) Hswf Hg Hf).
    specialize (IHx env benv dom Hswf Hg Hx).
    rewrite eval_ty_subst_pf_fun in IHf.
    rewrite <- IHf, <- IHx.
    symmetry; apply cast_dom_fun_app.
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst; cbn [tm_subst_ty_fn ty_subst_fn map].
    rewrite !eval_tm_abs_eq, eval_ty_subst_pf_fun.
    apply cast_dom_fun_lam; intro x1.
    exact (IHb (dom :: env) (@hcons HTy (fun u => dom_car (eval_ty M tyenv (ty_subst_fn g u))) dom env x1 benv) cod Hswf Hg Hbody).
Qed.

(** ** Semantics of Derived Connectives and 3 Foundational `0x07` Rules (Lock 1 §1.2, §1.3) *)

Lemma eval_tm_mk_eq :
  forall M sig tyenv env benv fenv ty l r,
    tm_has_ty sig env l ty ->
    tm_has_ty sig env r ty ->
    eval_tm M sig tyenv env benv fenv (mk_eq ty l r) HTyBool =
    eq_bool (eval_tm M sig tyenv env benv fenv l ty)
            (eval_tm M sig tyenv env benv fenv r ty).
Proof.
  intros M sig tyenv env benv fenv ty l r Hl Hr; unfold mk_eq.
  rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ ty HTyBool Hr).
  rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ ty (HTyFun ty HTyBool) Hl).
  rewrite eval_tm_const_eq_op; reflexivity.
Qed.

Lemma eval_tm_mk_true : forall M sig tyenv env benv fenv,
    sig_wf sig ->
    eval_tm M sig tyenv env benv fenv mk_true HTyBool = true.
Proof.
  intros M sig tyenv env benv fenv Hswf; unfold mk_true.
  assert (Hid : tm_has_ty sig env (HTmAbs HTyBool (HTmBVar 0 HTyBool)) (HTyFun HTyBool HTyBool)).
  { apply ty_abs; [apply ty_wf_bool | apply ty_bvar; [apply ty_wf_bool | reflexivity]]. }
  rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hid Hid).
  apply eq_bool_refl.
Qed.

Lemma eval_tm_mk_false : forall M sig tyenv env benv fenv,
    sig_wf sig ->
    eval_tm M sig tyenv env benv fenv mk_false HTyBool = false.
Proof.
  intros M sig tyenv env benv fenv Hswf; unfold mk_false.
  assert (H1 : tm_has_ty sig env (HTmAbs HTyBool (HTmBVar 0 HTyBool)) (HTyFun HTyBool HTyBool)).
  { apply ty_abs; [apply ty_wf_bool | apply ty_bvar; [apply ty_wf_bool | reflexivity]]. }
  assert (H2 : tm_has_ty sig env (HTmAbs HTyBool mk_true) (HTyFun HTyBool HTyBool)).
  { apply ty_abs; [apply ty_wf_bool | apply mk_true_has_ty; exact Hswf]. }
  rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ H1 H2).
  apply eq_bool_false_iff; intro Heq.
  apply (f_equal (fun f => f false)) in Heq.
  rewrite !eval_tm_abs_eq in Heq.
  rewrite eval_tm_mk_true in Heq; [| exact Hswf].
  simpl in Heq; discriminate.
Qed.

Lemma eval_tm_mk_and : forall M sig tyenv fenv p q,
    sig_wf sig ->
    tm_has_ty sig [] p HTyBool ->
    tm_has_ty sig [] q HTyBool ->
    eval_tm M sig tyenv [] hnil fenv (mk_and p q) HTyBool =
    andb (eval_tm M sig tyenv [] hnil fenv p HTyBool)
         (eval_tm M sig tyenv [] hnil fenv q HTyBool).
Proof.
  intros M sig tyenv fenv p q Hswf Hp Hq; unfold mk_and.
  set (bb := HTyFun HTyBool HTyBool).
  set (bbb := HTyFun HTyBool bb).
  set (bbb_b := HTyFun bbb HTyBool).
  assert (Hbbb : ty_wf sig bbb) by (apply ty_wf_fun; [apply ty_wf_bool | apply ty_wf_fun; apply ty_wf_bool]).
  assert (Hl : tm_has_ty sig [] (HTmAbs bbb (HTmApp (HTmApp (HTmBVar 0 bbb) p) q)) bbb_b).
  { apply ty_abs; [exact Hbbb |].
    eapply ty_app; [eapply ty_app; [apply ty_bvar; [exact Hbbb | reflexivity] | apply tm_has_ty_weaken_closed; exact Hp]
                   | apply tm_has_ty_weaken_closed; exact Hq]. }
  assert (Hr : tm_has_ty sig [] (HTmAbs bbb (HTmApp (HTmApp (HTmBVar 0 bbb) mk_true) mk_true)) bbb_b).
  { apply ty_abs; [exact Hbbb |].
    eapply ty_app; [eapply ty_app; [apply ty_bvar; [exact Hbbb | reflexivity] | apply mk_true_has_ty; exact Hswf]
                   | apply mk_true_has_ty; exact Hswf]. }
  rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hl Hr).
  set (vp := eval_tm M sig tyenv [] hnil fenv p HTyBool).
  set (vq := eval_tm M sig tyenv [] hnil fenv q HTyBool).
  assert (Hbody_l : forall f : bool -> bool -> bool,
    eval_tm M sig tyenv [] hnil fenv (HTmAbs bbb (HTmApp (HTmApp (HTmBVar 0 bbb) p) q)) bbb_b f =
    f vp vq).
  { intro f; unfold bbb_b; rewrite eval_tm_abs_eq.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyBool HTyBool (tm_has_ty_weaken_closed _ _ _ _ Hq)).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyBool bb (tm_has_ty_weaken_closed _ _ _ _ Hp)).
    rewrite !(eval_tm_closed_benv_irrel M sig tyenv [bbb] _ fenv _ HTyBool) by assumption.
    reflexivity. }
  assert (Hbody_r : forall f : bool -> bool -> bool,
    eval_tm M sig tyenv [] hnil fenv (HTmAbs bbb (HTmApp (HTmApp (HTmBVar 0 bbb) mk_true) mk_true)) bbb_b f =
    f true true).
  { intro f; unfold bbb_b; rewrite eval_tm_abs_eq.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyBool HTyBool (mk_true_has_ty _ _ Hswf)).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyBool bb (mk_true_has_ty _ _ Hswf)).
    rewrite !eval_tm_mk_true by exact Hswf.
    reflexivity. }
  destruct vp eqn:Ep, vq eqn:Eq; cbn [andb].
  - apply eq_bool_true_iff; extensionality f; rewrite Hbody_l, Hbody_r; reflexivity.
  - apply eq_bool_false_iff; intro H; apply (f_equal (fun g => g (fun _ b => b))) in H.
    rewrite Hbody_l, Hbody_r in H; discriminate.
  - apply eq_bool_false_iff; intro H; apply (f_equal (fun g => g (fun a _ => a))) in H.
    rewrite Hbody_l, Hbody_r in H; discriminate.
  - apply eq_bool_false_iff; intro H; apply (f_equal (fun g => g (fun a _ => a))) in H.
    rewrite Hbody_l, Hbody_r in H; discriminate.
Qed.

Lemma eval_tm_mk_imp : forall M sig tyenv fenv p q,
    sig_wf sig ->
    tm_has_ty sig [] p HTyBool ->
    tm_has_ty sig [] q HTyBool ->
    eval_tm M sig tyenv [] hnil fenv (mk_imp p q) HTyBool =
    implb (eval_tm M sig tyenv [] hnil fenv p HTyBool)
          (eval_tm M sig tyenv [] hnil fenv q HTyBool).
Proof.
  intros M sig tyenv fenv p q Hswf Hp Hq; unfold mk_imp.
  rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ (mk_and_has_ty _ _ _ Hswf Hp Hq) Hp).
  rewrite (eval_tm_mk_and _ _ _ _ _ _ Hswf Hp Hq).
  destruct (eval_tm M sig tyenv [] hnil fenv p HTyBool),
           (eval_tm M sig tyenv [] hnil fenv q HTyBool); simpl.
  - apply eq_bool_refl.
  - apply eq_bool_false_iff; discriminate.
  - apply eq_bool_refl.
  - apply eq_bool_refl.
Qed.

Lemma eval_tm_mk_imp_true_iff : forall M sig tyenv fenv p q,
    sig_wf sig ->
    tm_has_ty sig [] p HTyBool ->
    tm_has_ty sig [] q HTyBool ->
    (eval_tm M sig tyenv [] hnil fenv (mk_imp p q) HTyBool = true <->
     (eval_tm M sig tyenv [] hnil fenv p HTyBool = true ->
      eval_tm M sig tyenv [] hnil fenv q HTyBool = true)).
Proof.
  intros M sig tyenv fenv p q Hswf Hp Hq.
  rewrite (eval_tm_mk_imp _ _ _ _ _ _ Hswf Hp Hq).
  destruct (eval_tm M sig tyenv [] hnil fenv p HTyBool),
           (eval_tm M sig tyenv [] hnil fenv q HTyBool); simpl; split; try congruence; auto.
Qed.

Lemma eval_tm_mk_not_true_iff : forall M sig tyenv fenv p,
    sig_wf sig ->
    tm_has_ty sig [] p HTyBool ->
    (eval_tm M sig tyenv [] hnil fenv (mk_not p) HTyBool = true <->
     eval_tm M sig tyenv [] hnil fenv p HTyBool <> true).
Proof.
  intros M sig tyenv fenv p Hswf Hp; unfold mk_not.
  rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf Hp (mk_false_has_ty _ _ Hswf)).
  rewrite (eval_tm_mk_false _ _ _ _ _ _ Hswf).
  split; intros H H1; [specialize (H H1); discriminate | exfalso; exact (H H1)].
Qed.

Lemma eval_tm_mk_forall_true_iff : forall M sig tyenv fenv id ty body,
    sig_wf sig ->
    ty_wf sig ty ->
    tm_has_ty sig [] body HTyBool ->
    (eval_tm M sig tyenv [] hnil fenv (mk_forall id ty body) HTyBool = true <->
     forall v : dom_car (eval_ty M tyenv ty),
       eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv id ty v) body HTyBool = true).
Proof.
  intros M sig tyenv fenv id ty body Hswf Hty Hbody; unfold mk_forall.
  assert (Hl : tm_has_ty sig [] (HTmAbs ty (tm_abstract id ty 0 body)) (HTyFun ty HTyBool)).
  { apply ty_abs; [exact Hty | exact (tm_abstract_has_ty sig id ty [] body HTyBool Hty Hbody)]. }
  assert (Hr : tm_has_ty sig [] (HTmAbs ty mk_true) (HTyFun ty HTyBool)).
  { apply ty_abs; [exact Hty | apply mk_true_has_ty; exact Hswf]. }
  rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hl Hr), eq_bool_true_iff.
  rewrite !eval_tm_abs_eq.
  split.
  - intros Heq v.
    apply (f_equal (fun g => g v)) in Heq.
    rewrite eval_tm_mk_true in Heq by exact Hswf.
    rewrite (eval_tm_abstract_0 M sig tyenv id ty v fenv body HTyBool Hty Hbody) in Heq.
    exact Heq.
  - intros Hall; extensionality v.
    rewrite eval_tm_mk_true by exact Hswf.
    rewrite (eval_tm_abstract_0 M sig tyenv id ty v fenv body HTyBool Hty Hbody).
    exact (Hall v).
Qed.

Lemma eval_tm_mk_exists_true_iff : forall M sig tyenv fenv id ty body q_id,
    sig_wf sig ->
    ty_wf sig ty ->
    tm_has_ty sig [] body HTyBool ->
    tm_free_in q_id HTyBool body = false ->
    (q_id <> id \/ HTyBool <> ty) ->
    (eval_tm M sig tyenv [] hnil fenv (mk_exists id ty body q_id) HTyBool = true <->
     exists v : dom_car (eval_ty M tyenv ty),
       eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv id ty v) body HTyBool = true).
Proof.
  intros M sig tyenv fenv id ty body q_id Hswf Hty Hbody Hqnf Hqneq; unfold mk_exists.
  assert (Hq : tm_has_ty sig [] (HTmFVar q_id HTyBool) HTyBool) by (apply ty_fvar, ty_wf_bool).
  assert (Hinner : tm_has_ty sig [] (mk_forall id ty (mk_imp body (HTmFVar q_id HTyBool))) HTyBool).
  { apply mk_forall_has_ty; [exact Hswf | exact Hty | apply mk_imp_has_ty; assumption]. }
  rewrite (eval_tm_mk_forall_true_iff _ _ _ _ _ _ _ Hswf (ty_wf_bool sig)
             (mk_imp_has_ty _ _ _ Hswf Hinner Hq)).
  split.
  - intros Hall.
    destruct (classic (exists v, eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv id ty v) body HTyBool = true))
      as [Hex | Hnex]; [exact Hex |].
    exfalso.
    specialize (Hall false).
    rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf Hinner Hq) in Hall.
    rewrite eval_tm_fvar_eq, fenv_upd_same in Hall.
    assert (Hant : eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv q_id HTyBool false)
                     (mk_forall id ty (mk_imp body (HTmFVar q_id HTyBool))) HTyBool = true).
    { rewrite (eval_tm_mk_forall_true_iff _ _ _ _ _ _ _ Hswf Hty (mk_imp_has_ty _ _ _ Hswf Hbody Hq)).
      intro v.
      rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf Hbody Hq).
      intro Hbv.
      exfalso; apply Hnex; exists v.
      assert (Hswap :
        eval_tm M sig tyenv [] hnil
          (@fenv_upd M tyenv (@fenv_upd M tyenv fenv q_id HTyBool false) id ty v) body HTyBool =
        eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv id ty v) body HTyBool).
      { apply eval_tm_fvar_irrel; [exact Hbody |].
        intros id' u' Hu'.
        destruct (N.eq_dec id' id) as [-> | Hnid].
        - destruct (HTy_eq_dec u' ty) as [-> | Hnty].
          + rewrite !fenv_upd_same; reflexivity.
          + rewrite !(fenv_upd_other _ _ _ id ty v id u' (or_intror Hnty)).
            apply fenv_upd_other.
            destruct (N.eq_dec id q_id) as [-> |]; [| left; assumption].
            destruct (HTy_eq_dec u' HTyBool) as [-> |]; [| right; assumption].
            congruence.
        - rewrite !(fenv_upd_other _ _ _ id ty v id' u' (or_introl Hnid)).
          apply fenv_upd_other.
          destruct (N.eq_dec id' q_id) as [-> |]; [| left; assumption].
          destruct (HTy_eq_dec u' HTyBool) as [-> |]; [| right; assumption].
          congruence. }
      rewrite <- Hswap; exact Hbv. }
    specialize (Hall Hant); discriminate.
  - intros [v Hv] q.
    rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf Hinner Hq).
    rewrite eval_tm_fvar_eq, fenv_upd_same.
    intro Hfa.
    rewrite (eval_tm_mk_forall_true_iff _ _ _ _ _ _ _ Hswf Hty (mk_imp_has_ty _ _ _ Hswf Hbody Hq)) in Hfa.
    specialize (Hfa v).
    rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf Hbody Hq) in Hfa.
    rewrite eval_tm_fvar_eq, (fenv_upd_other _ _ _ id ty v q_id HTyBool Hqneq), fenv_upd_same in Hfa.
    apply Hfa.
    assert (Hswap :
      eval_tm M sig tyenv [] hnil
        (@fenv_upd M tyenv (@fenv_upd M tyenv fenv q_id HTyBool q) id ty v) body HTyBool =
      eval_tm M sig tyenv [] hnil (@fenv_upd M tyenv fenv id ty v) body HTyBool).
    { apply eval_tm_fvar_irrel; [exact Hbody |].
      intros id' u' Hu'.
      destruct (N.eq_dec id' id) as [-> | Hnid].
      - destruct (HTy_eq_dec u' ty) as [-> | Hnty].
        + rewrite !fenv_upd_same; reflexivity.
        + rewrite !(fenv_upd_other _ _ _ id ty v id u' (or_intror Hnty)).
          apply fenv_upd_other.
          destruct (N.eq_dec id q_id) as [-> |]; [| left; assumption].
          destruct (HTy_eq_dec u' HTyBool) as [-> |]; [| right; assumption].
          congruence.
      - rewrite !(fenv_upd_other _ _ _ id ty v id' u' (or_introl Hnid)).
        apply fenv_upd_other.
        destruct (N.eq_dec id' q_id) as [-> |]; [| left; assumption].
        destruct (HTy_eq_dec u' HTyBool) as [-> |]; [| right; assumption].
        congruence. }
    rewrite Hswap; exact Hv.
Qed.

(** Soundness of the 3 foundational `0x07` axioms in every valid model! *)

Lemma htm_ax_eta_sound : forall M sig,
    valid_model M sig -> satisfies M sig htm_ax_eta.
Proof.
  intros M sig [Hswf _] tyenv fenv; unfold holds_in, htm_ax_eta.
  set (t0 := HTyVar 0); set (t1 := HTyVar 1); set (fty := HTyFun t0 t1).
  assert (Hf : tm_has_ty sig [] (HTmFVar 0%N fty) fty) by (apply ty_fvar, ty_wf_fun; constructor).
  assert (Hl : tm_has_ty sig [] (HTmAbs t0 (HTmApp (HTmFVar 0%N fty) (HTmBVar 0 t0))) fty).
  { apply ty_abs; [constructor |].
    eapply ty_app; [apply ty_fvar, ty_wf_fun; constructor | apply ty_bvar; [constructor | reflexivity]]. }
  rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hl Hf), eq_bool_true_iff.
  unfold fty; rewrite eval_tm_abs_eq, eval_tm_fvar_eq.
  extensionality x.
  assert (Hbv : tm_has_ty sig [t0] (HTmBVar 0 t0) t0) by (apply ty_bvar; [apply ty_wf_var | reflexivity]).
  rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ t0 t1 Hbv).
  rewrite eval_tm_fvar_eq; reflexivity.
Qed.

Lemma htm_ax_choice_sound : forall M sig,
    valid_model M sig -> satisfies M sig htm_ax_choice.
Proof.
  intros M sig [Hswf _] tyenv fenv; unfold holds_in, htm_ax_choice.
  set (t0 := HTyVar 0); set (pty := HTyFun t0 HTyBool).
  set (vp := HTmFVar 0%N pty); set (vx := HTmFVar 1%N t0).
  set (ch := HTmConst CONST_CHOICE [t0]).
  assert (Hp : tm_has_ty sig [] vp pty) by (apply ty_fvar, ty_wf_fun; [constructor | apply ty_wf_bool]).
  assert (Hx : tm_has_ty sig [] vx t0) by (apply ty_fvar; constructor).
  assert (Hch : tm_has_ty sig [] ch (HTyFun pty t0)).
  { change (HTyFun pty t0) with (ty_subst_list [t0] ty_choice_sig).
    eapply ty_const; [reflexivity | reflexivity | repeat constructor]. }
  assert (Hpx : tm_has_ty sig [] (HTmApp vp vx) HTyBool) by (eapply ty_app; eassumption).
  assert (Hchp : tm_has_ty sig [] (HTmApp ch vp) t0) by (eapply ty_app; eassumption).
  assert (Hpchp : tm_has_ty sig [] (HTmApp vp (HTmApp ch vp)) HTyBool) by (eapply ty_app; eassumption).
  rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf Hpx Hpchp).
  rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ t0 HTyBool Hx).
  rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ t0 HTyBool Hchp).
  rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ pty t0 Hp).
  unfold vp, vx, ch, pty.
  rewrite !eval_tm_fvar_eq, eval_tm_const_choice_op.
  intro H; eapply choice_op_spec; exact H.
Qed.

Lemma htm_ax_infinity_sound : forall M sig,
    valid_model M sig -> satisfies M sig htm_ax_infinity.
Proof.
  intros M sig [Hswf Hinf] tyenv fenv; unfold holds_in, htm_ax_infinity.
  set (ind_fn := HTyFun HTyInd HTyInd).
  set (f := HTmFVar 0%N ind_fn).
  set (x := HTmFVar 1%N HTyInd).
  set (y := HTmFVar 2%N HTyInd).
  set (fx := HTmApp f x).
  set (fy := HTmApp f y).
  set (inj_body := mk_imp (mk_eq HTyInd fx fy) (mk_eq HTyInd x y)).
  set (inj := mk_forall 1%N HTyInd (mk_forall 2%N HTyInd inj_body)).
  set (ex_x := mk_exists 1%N HTyInd (mk_eq HTyInd fx y) 10%N).
  set (surj := mk_forall 2%N HTyInd ex_x).
  set (both := mk_and inj (mk_not surj)).
  assert (Hind : ty_wf sig HTyInd) by apply ty_wf_ty_ind.
  assert (Hfn : ty_wf sig ind_fn) by (apply ty_wf_fun; exact Hind).
  assert (Hf_ty : tm_has_ty sig [] f ind_fn) by (apply ty_fvar; exact Hfn).
  assert (Hx_ty : tm_has_ty sig [] x HTyInd) by (apply ty_fvar; exact Hind).
  assert (Hy_ty : tm_has_ty sig [] y HTyInd) by (apply ty_fvar; exact Hind).
  assert (Hfx_ty : tm_has_ty sig [] fx HTyInd) by (eapply ty_app; eassumption).
  assert (Hfy_ty : tm_has_ty sig [] fy HTyInd) by (eapply ty_app; eassumption).
  assert (Hinj_body_ty : tm_has_ty sig [] inj_body HTyBool).
  { apply mk_imp_has_ty; [exact Hswf | apply mk_eq_has_ty; assumption | apply mk_eq_has_ty; assumption]. }
  assert (Hinj_ty : tm_has_ty sig [] inj HTyBool).
  { apply mk_forall_has_ty; [exact Hswf | exact Hind | apply mk_forall_has_ty; assumption]. }
  assert (Hex_x_ty : tm_has_ty sig [] ex_x HTyBool).
  { apply mk_exists_has_ty; [exact Hswf | exact Hind | apply mk_eq_has_ty; assumption]. }
  assert (Hsurj_ty : tm_has_ty sig [] surj HTyBool) by (apply mk_forall_has_ty; assumption).
  assert (Hboth_ty : tm_has_ty sig [] both HTyBool).
  { apply mk_and_has_ty; [exact Hswf | exact Hinj_ty | apply mk_not_has_ty; assumption]. }
  rewrite (eval_tm_mk_exists_true_iff M sig tyenv fenv 0%N ind_fn both 11%N
             Hswf Hfn Hboth_ty ltac:(reflexivity) ltac:(left; discriminate)).
  destruct Hinf as [fn [Hfn_inj Hfn_nsurj]].
  exists fn.
  rewrite (eval_tm_mk_and _ _ _ _ _ _ Hswf Hinj_ty (mk_not_has_ty _ _ Hswf Hsurj_ty)).
  rewrite andb_true_iff; split.
  - (* Injectivity of [fn] *)
    unfold inj.
    rewrite (eval_tm_mk_forall_true_iff _ _ _ _ _ _ _ Hswf Hind (mk_forall_has_ty _ _ _ _ Hswf Hind Hinj_body_ty)).
    intro vx.
    rewrite (eval_tm_mk_forall_true_iff _ _ _ _ _ _ _ Hswf Hind Hinj_body_ty).
    intro vy.
    unfold inj_body.
    rewrite (eval_tm_mk_imp_true_iff _ _ _ _ _ _ Hswf
               (mk_eq_has_ty _ _ _ _ _ Hswf Hfx_ty Hfy_ty)
               (mk_eq_has_ty _ _ _ _ _ Hswf Hx_ty Hy_ty)).
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hfx_ty Hfy_ty).
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hx_ty Hy_ty).
    unfold fx, fy.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyInd HTyInd Hx_ty).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyInd HTyInd Hy_ty).
    unfold f, x, y.
    rewrite !eval_tm_fvar_eq, !eq_bool_true_iff.
    rewrite fenv_upd_same.
    rewrite (fenv_upd_other _ _ _ 2%N HTyInd vy 1%N HTyInd ltac:(left; discriminate)), fenv_upd_same.
    rewrite (fenv_upd_other _ _ _ 2%N HTyInd vy 0%N ind_fn ltac:(left; discriminate)).
    rewrite (fenv_upd_other _ _ _ 1%N HTyInd vx 0%N ind_fn ltac:(left; discriminate)), fenv_upd_same.
    exact (Hfn_inj vx vy).
  - (* Non-surjectivity of [fn] *)
    rewrite (eval_tm_mk_not_true_iff _ _ _ _ _ Hswf Hsurj_ty).
    intro Hsurj.
    unfold surj in Hsurj.
    rewrite (eval_tm_mk_forall_true_iff _ _ _ _ _ _ _ Hswf Hind Hex_x_ty) in Hsurj.
    apply Hfn_nsurj; intro vy.
    specialize (Hsurj vy).
    unfold ex_x in Hsurj.
    rewrite (eval_tm_mk_exists_true_iff M sig tyenv _ 1%N HTyInd (mk_eq HTyInd fx y) 10%N Hswf Hind
               (mk_eq_has_ty _ _ _ _ _ Hswf Hfx_ty Hy_ty)
               ltac:(reflexivity) ltac:(left; discriminate)) in Hsurj.
    destruct Hsurj as [vx Hvx]; exists vx.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hfx_ty Hy_ty) in Hvx.
    unfold fx in Hvx.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ HTyInd HTyInd Hx_ty) in Hvx.
    unfold f, x, y in Hvx.
    rewrite !eval_tm_fvar_eq, eq_bool_true_iff in Hvx.
    rewrite fenv_upd_same in Hvx.
    rewrite (fenv_upd_other _ _ _ 1%N HTyInd vx 2%N HTyInd ltac:(left; discriminate)), fenv_upd_same in Hvx.
    rewrite (fenv_upd_other _ _ _ 1%N HTyInd vx 0%N ind_fn ltac:(left; discriminate)) in Hvx.
    rewrite (fenv_upd_other _ _ _ 2%N HTyInd vy 0%N ind_fn ltac:(left; discriminate)), fenv_upd_same in Hvx.
    exact Hvx.
Qed.

(** ** Conservative Model Extension (Lock 1 §3.3)
    Given [valid_model M sig] and [sig_extends sig sig'], constructs [M'] extending [M]
    with [valid_model M' sig'] and agreeing with [M] on every type and term well-typed in [sig]. *)

Definition extend_ti (TI : TypeInterp) (sig : Sig) : TypeInterp :=
  mkTyInterp (ti_ind TI)
    (fun c ds =>
       match list_lookup N.eqb c (sig_tycs sig) with
       | Some _ => ti_tyc TI c ds
       | None => DomUnit
       end).

Definition eval_ty_app_op_extend
    (TI : TypeInterp) (sig : Sig) (c : N) (ar : nat) (ds : list Domain)
    (Hc : sig_ctor_arity sig c = Some ar) (Hlen : length ds = ar)
  : eval_ty_app_op (extend_ti TI sig) c ds = eval_ty_app_op TI c ds.
Proof.
  destruct c as [| [p | [p | p |] |]].
  - destruct ds; [exact eq_refl |].
    exfalso; unfold sig_ctor_arity, TY_BOOL in Hc; simpl in *; congruence.
  - unfold eval_ty_app_op, extend_ti, sig_ctor_arity, TY_BOOL, TY_FUN, TY_IND in *; simpl in *.
    rewrite Hc; exact eq_refl.
  - unfold eval_ty_app_op, extend_ti, sig_ctor_arity, TY_BOOL, TY_FUN, TY_IND in *; simpl in *.
    rewrite Hc; exact eq_refl.
  - unfold eval_ty_app_op, extend_ti, sig_ctor_arity, TY_BOOL, TY_FUN, TY_IND in *; simpl in *.
    rewrite Hc; exact eq_refl.
  - destruct ds; [exact eq_refl |].
    exfalso; unfold sig_ctor_arity, TY_BOOL, TY_FUN, TY_IND in Hc; simpl in *; congruence.
  - destruct ds as [| d [| r [|]]]; [| | exact eq_refl |];
      exfalso; unfold sig_ctor_arity, TY_BOOL, TY_FUN in Hc; simpl in *;
      inversion Hc; lia.
Defined.

Lemma eval_ty_app_op_extend_any :
  forall TI sig c ar ds,
    sig_ctor_arity sig c = Some ar ->
    length ds = ar ->
    eval_ty_app_op (extend_ti TI sig) c ds = eval_ty_app_op TI c ds.
Proof. exact eval_ty_app_op_extend. Qed.

Definition opt_match_pf {A B : Type} (o : option A)
    (f : forall x, o = Some x -> B) (g : o = None -> B) : B :=
  match o as o0 return (o = o0 -> B) with
  | Some x => fun H => f x H
  | None => fun H => g H
  end eq_refl.

Lemma opt_match_pf_some :
  forall (A B : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
    (o : option A) (x : A) (H : o = Some x)
    (f : forall y, o = Some y -> B) (g : o = None -> B),
    opt_match_pf o f g = f x H.
Proof.
  intros A B eq_dec o x H f g; unfold opt_match_pf.
  destruct o as [y |]; [| discriminate].
  inversion H; subst y.
  f_equal; apply UIP_dec; intros [a|] [b|]; try (right; discriminate);
    [destruct (eq_dec a b) as [-> |]; [left; reflexivity | right; congruence] | left; reflexivity].
Qed.

Fixpoint eval_ty_extend_pf (TI : TypeInterp) (sig : Sig) (env : nat -> Domain) (t : HTy) {struct t}
  : ty_wf_b sig t = true ->
    eval_ty_ti (extend_ti TI sig) env t = eval_ty_ti TI env t :=
  match t as t0
    return ty_wf_b sig t0 = true ->
           eval_ty_ti (extend_ti TI sig) env t0 = eval_ty_ti TI env t0
  with
  | HTyVar _ => fun _ => eq_refl
  | HTyApp c args =>
      fun H =>
        opt_match_pf (sig_ctor_arity sig c)
          (fun ar Hc =>
             eq_trans
               (eval_ty_app_op_extend TI sig c ar _ Hc
                  (eq_trans (length_map _ _)
                     (proj1 (Nat.eqb_eq _ _)
                        (andb_l (eq_ind (sig_ctor_arity sig c)
                                   (fun o => match o with
                                             | Some a => (length args =? a) && forallb (ty_wf_b sig) args
                                             | None => false
                                             end = true) H (Some ar) Hc)))))
               (f_equal (eval_ty_app_op TI c)
                  ((fix go (l : list HTy)
                     : forallb (ty_wf_b sig) l = true ->
                       map (eval_ty_ti (extend_ti TI sig) env) l = map (eval_ty_ti TI env) l :=
                     match l as l0
                       return forallb (ty_wf_b sig) l0 = true ->
                              map (eval_ty_ti (extend_ti TI sig) env) l0 = map (eval_ty_ti TI env) l0
                     with
                     | [] => fun _ => eq_refl
                     | a :: l' => fun Hall =>
                         f_eq2 cons
                           (eval_ty_extend_pf TI sig env a (andb_l Hall))
                           (go l' (andb_r Hall))
                     end) args
                     (andb_r (eq_ind (sig_ctor_arity sig c)
                                (fun o => match o with
                                          | Some a => (length args =? a) && forallb (ty_wf_b sig) args
                                          | None => false
                                          end = true) H (Some ar) Hc)))))
          (fun Hnone =>
             False_rect _ (diff_false_true
               (eq_ind (sig_ctor_arity sig c)
                  (fun o => match o with
                            | Some a => (length args =? a) && forallb (ty_wf_b sig) args
                            | None => false
                            end = true) H None Hnone)))
  end.

Lemma eval_ty_extend_pf_bool : forall TI sig env (H : ty_wf_b sig HTyBool = true),
    eval_ty_extend_pf TI sig env HTyBool H = eq_refl.
Proof.
  intros TI sig env H; rewrite (UIP_dec bool_dec H eq_refl); reflexivity.
Qed.

Lemma eval_ty_extend_pf_irrel :
  forall TI sig env t (H1 H2 : ty_wf_b sig t = true),
    eval_ty_extend_pf TI sig env t H1 = eval_ty_extend_pf TI sig env t H2.
Proof. intros TI sig env t H1 H2; rewrite (UIP_dec bool_dec H1 H2); reflexivity. Qed.

Lemma eval_ty_extend_pf_fun :
  forall TI sig env d r (H : ty_wf_b sig (HTyFun d r) = true)
    (Hd : ty_wf_b sig d = true) (Hr : ty_wf_b sig r = true),
    eval_ty_extend_pf TI sig env (HTyFun d r) H =
    f_eq2 DomFun (eval_ty_extend_pf TI sig env d Hd) (eval_ty_extend_pf TI sig env r Hr).
Proof.
  intros TI sig env d r H Hd Hr.
  unfold HTyFun in *; simpl.
  erewrite (eval_ty_extend_pf_irrel TI sig env d _ Hd).
  erewrite (eval_ty_extend_pf_irrel TI sig env r _ Hr).
  rewrite eq_trans_refl_l.
  destruct (eval_ty_extend_pf TI sig env d Hd), (eval_ty_extend_pf TI sig env r Hr); reflexivity.
Qed.

Fixpoint eval_ty_map_extend_pf (TI : TypeInterp) (sig : Sig) (env : nat -> Domain) (tys : list HTy)
  : forallb (ty_wf_b sig) tys = true ->
    map (eval_ty_ti (extend_ti TI sig) env) tys = map (eval_ty_ti TI env) tys :=
  match tys as l0
    return forallb (ty_wf_b sig) l0 = true ->
           map (eval_ty_ti (extend_ti TI sig) env) l0 = map (eval_ty_ti TI env) l0
  with
  | [] => fun _ => eq_refl
  | a :: l' => fun H =>
      f_eq2 cons
        (eval_ty_extend_pf TI sig env a (andb_l H))
        (eval_ty_map_extend_pf TI sig env l' (andb_r H))
  end.

Lemma eval_ty_extend_pf_app :
  forall TI sig env c args ar
    (Hc : sig_ctor_arity sig c = Some ar)
    (Hlen : length args = ar)
    (Hall : forallb (ty_wf_b sig) args = true)
    (Hwf : ty_wf_b sig (HTyApp c args) = true),
    eval_ty_extend_pf TI sig env (HTyApp c args) Hwf =
    eq_trans
      (eval_ty_app_op_extend TI sig c ar (map (eval_ty_ti (extend_ti TI sig) env) args) Hc
         (eq_trans (length_map _ _) Hlen))
      (f_equal (eval_ty_app_op TI c) (eval_ty_map_extend_pf TI sig env args Hall)).
Proof.
  intros TI sig env c args ar Hc Hlen Hall Hwf.
  cbn [eval_ty_extend_pf].
  rewrite (opt_match_pf_some nat _ Nat.eq_dec _ ar Hc).
  f_equal.
  - f_equal; apply UIP_dec; exact Nat.eq_dec.
  - f_equal.
    generalize (andb_r (eq_ind (sig_ctor_arity sig c)
                         (fun o => match o with
                                   | Some a => (length args =? a) && forallb (ty_wf_b sig) args
                                   | None => false
                                   end = true) Hwf (Some ar) Hc)).
    intro Hall'; rewrite (UIP_dec bool_dec Hall' Hall); clear Hall'.
    clear Hc Hlen Hwf ar c; revert Hall.
    induction args as [| a l' IH]; intro Hall; simpl; [reflexivity |].
    f_equal; apply IH.
Qed.

Lemma nth_eval_ty_raw_extend_coh :
  forall TI sig env tys v (Hwf : forallb (ty_wf_b sig) tys = true)
    (Hlt : v < length tys)
    (Hwfv : ty_wf_b sig (nth v tys HTyBool) = true),
    eq_trans (eq_sym (nth_eval_ty_raw (extend_ti TI sig) env tys v Hlt))
      (eval_ty_extend_pf TI sig env (nth v tys HTyBool) Hwfv) =
    eq_trans
      (f_equal (fun ds => tyenv_of_list ds v) (eval_ty_map_extend_pf TI sig env tys Hwf))
      (eq_sym (nth_eval_ty_raw TI env tys v Hlt)).
Proof.
  intros TI sig env tys; induction tys as [| t0 ts' IH]; intros v Hwf Hlt Hwfv; simpl in *.
  - lia.
  - destruct v as [| v'].
    + rewrite (UIP_dec bool_dec Hwfv (andb_l Hwf)).
      unfold tyenv_of_list; rewrite f_equal_nth_cons_0, !eq_trans_refl_l; reflexivity.
    + unfold tyenv_of_list in *; rewrite f_equal_nth_cons_S; apply IH.
Qed.

Lemma eval_ty_extend_pf_nat :
  forall TI sig env u1 u2 (e : u1 = u2) (H1 : ty_wf_b sig u1 = true) (H2 : ty_wf_b sig u2 = true),
    eq_trans (f_equal (eval_ty_ti (extend_ti TI sig) env) e) (eval_ty_extend_pf TI sig env u2 H2) =
    eq_trans (eval_ty_extend_pf TI sig env u1 H1) (f_equal (eval_ty_ti TI env) e).
Proof.
  intros TI sig env u1 u2 [] H1 H2; simpl.
  rewrite (UIP_dec bool_dec H1 H2), eq_trans_refl_l; reflexivity.
Qed.

Lemma nth_eval_ty_extend_coh :
  forall TI sig env tys v (Hwf : forallb (ty_wf_b sig) tys = true)
    (Hlt : v < length tys)
    (Hwfv : ty_wf_b sig (nth_ty tys v) = true),
    eq_trans (eq_sym (nth_eval_ty_pf (extend_ti TI sig) env tys v Hlt))
      (eval_ty_extend_pf TI sig env (nth_ty tys v) Hwfv) =
    eq_trans
      (f_equal (fun ds => tyenv_of_list ds v) (eval_ty_map_extend_pf TI sig env tys Hwf))
      (eq_sym (nth_eval_ty_pf TI env tys v Hlt)).
Proof.
  intros TI sig env tys v Hwf Hlt Hwfv.
  unfold nth_eval_ty_pf.
  rewrite !eq_sym_trans, <- !f_equal_eq_sym.
  set (p := nth_ty_eq_nth tys v Hlt).
  assert (Hwf_nth : ty_wf_b sig (nth v tys HTyBool) = true) by (rewrite <- p; exact Hwfv).
  rewrite <- eq_trans_assoc.
  rewrite (eval_ty_extend_pf_nat TI sig env (nth v tys HTyBool) (nth_ty tys v) (eq_sym p) Hwf_nth Hwfv).
  rewrite eq_trans_assoc.
  rewrite (nth_eval_ty_raw_extend_coh TI sig env tys v Hwf Hlt Hwf_nth).
  rewrite <- eq_trans_assoc; reflexivity.
Qed.

Lemma eval_ty_extend_list_coh :
  forall TI sig env tys sig_ty
    (Hwf_tys : forallb (ty_wf_b sig) tys = true)
    (Hwf_st : ty_wf_b sig sig_ty = true)
    (Hlt : ty_max_var_lt_b (length tys) sig_ty = true)
    (Hwf_sub : ty_wf_b sig (ty_subst_list tys sig_ty) = true),
    eq_trans (eq_sym (eval_ty_list_pf (extend_ti TI sig) env tys sig_ty Hlt))
      (eval_ty_extend_pf TI sig env (ty_subst_list tys sig_ty) Hwf_sub) =
    eq_trans
      (eval_ty_extend_pf TI sig (tyenv_of_list (map (eval_ty_ti (extend_ti TI sig) env) tys)) sig_ty Hwf_st)
      (eq_trans
         (f_equal (fun ds => eval_ty_ti TI (tyenv_of_list ds) sig_ty)
                  (eval_ty_map_extend_pf TI sig env tys Hwf_tys))
         (eq_sym (eval_ty_list_pf TI env tys sig_ty Hlt))).
Proof.
  intros TI sig env tys sig_ty Hwf_tys.
  induction sig_ty using HTy_ind_strong; intros Hwf_st Hlt Hwf_sub.
  - simpl. rewrite eq_trans_refl_l. apply nth_eval_ty_extend_coh.
  - change (ty_subst_list tys (HTyApp c args))
      with (HTyApp c (map (ty_subst_list tys) args)) in Hwf_sub |- *.
    assert (Hst_b : ty_wf_b sig (HTyApp c args) = true) by exact Hwf_st.
    cbn [ty_wf_b] in Hst_b.
    destruct (sig_ctor_arity sig c) as [ar |] eqn:Ec; [| discriminate].
    assert (Hlen2 : length args = ar) by (apply Nat.eqb_eq; exact (andb_l Hst_b)).
    assert (Hall2 : forallb (ty_wf_b sig) args = true) by exact (andb_r Hst_b).
    assert (Hsub_b : ty_wf_b sig (HTyApp c (map (ty_subst_list tys) args)) = true) by exact Hwf_sub.
    cbn [ty_wf_b] in Hsub_b; rewrite Ec in Hsub_b.
    assert (Hlen1 : length (map (ty_subst_list tys) args) = ar) by (apply Nat.eqb_eq; exact (andb_l Hsub_b)).
    assert (Hall1 : forallb (ty_wf_b sig) (map (ty_subst_list tys) args) = true) by exact (andb_r Hsub_b).
    rewrite (eval_ty_extend_pf_app TI sig env c (map (ty_subst_list tys) args) ar Ec Hlen1 Hall1 Hwf_sub).
    rewrite (eval_ty_extend_pf_app TI sig (tyenv_of_list (map (eval_ty_ti (extend_ti TI sig) env) tys)) c args ar Ec Hlen2 Hall2 Hwf_st).
    cbn [eval_ty_list_pf eval_ty_ti].
    assert (Hnat : forall (d1 d2 : list Domain) (pd : d1 = d2)
                          (Hl1 : length d1 = ar) (Hl2 : length d2 = ar),
      eq_trans (eq_sym (f_equal (eval_ty_app_op (extend_ti TI sig) c) pd))
               (eval_ty_app_op_extend TI sig c ar d1 Ec Hl1) =
      eq_trans (eval_ty_app_op_extend TI sig c ar d2 Ec Hl2)
               (eq_sym (f_equal (eval_ty_app_op TI c) pd))).
    { intros d1 d2 [] Hl1 Hl2; simpl.
      rewrite (UIP_dec Nat.eq_dec Hl1 Hl2), eq_trans_refl_l; reflexivity. }
    rewrite eq_trans_assoc.
    rewrite (Hnat _ _ _ (eq_trans (length_map _ _) Hlen1) (eq_trans (length_map _ _) Hlen2)).
    rewrite <- !eq_trans_assoc.
    f_equal.
    rewrite <- !f_equal_eq_sym, !eq_trans_f_equal.
    rewrite <- (f_equal_compose _ _ _
                  (fun ds => map (eval_ty_ti TI (tyenv_of_list ds)) args)
                  (eval_ty_app_op TI c)).
    rewrite !eq_trans_f_equal.
    f_equal.
    cbn [ty_max_var_lt_b] in Hlt.
    clear Hst_b Hsub_b Hlen1 Hlen2 Hwf_st Hwf_sub Hnat Ec ar c.
    revert Hall1 Hall2 Hlt.
    induction args as [| a l' IHl]; intros Hall1 Hall2 Hlt; cbn [map forallb eval_ty_map_extend_pf] in *.
    + clear H; destruct (eval_ty_map_extend_pf TI sig env tys Hwf_tys); reflexivity.
    + inversion H as [| ? ? IHa IHrest]; subst.
      rewrite (f_equal_cons_split _ _
        (fun ds => eval_ty_ti TI (tyenv_of_list ds) a)
        (fun ds => map (eval_ty_ti TI (tyenv_of_list ds)) l')),
        !f_eq2_cons_eq_sym, !eq_trans_f_eq2.
      f_equal.
      * exact (IHa (andb_l Hall2) (andb_l Hlt) (andb_l Hall1)).
      * exact (IHl IHrest (andb_r Hall1) (andb_r Hall2) (andb_r Hlt)).
Qed.

Definition extend_model (M : Model) (sig : Sig) : Model :=
  mkModel (extend_ti (m_ti M) sig)
    (fun c sig_ty ds =>
       bool_match_pf (ty_wf_b sig sig_ty)
         (fun Hwf =>
            cast_dom (eq_sym (eval_ty_extend_pf (m_ti M) sig (tyenv_of_list ds) sig_ty Hwf))
                     (m_const M c sig_ty ds))
         (dom_default (eval_ty_ti (extend_ti (m_ti M) sig) (tyenv_of_list ds) sig_ty))).

Lemma extend_model_valid : forall M sig sig',
    valid_model M sig ->
    sig_extends sig sig' ->
    valid_model (extend_model M sig) sig'.
Proof.
  intros M sig sig' [_ Hinf] [Hswf' _].
  split; [exact Hswf' | exact Hinf].
Qed.

Lemma eval_const_extend :
  forall M sig c sig_ty ds (Hwf : ty_wf_b sig sig_ty = true),
    cast_dom (eval_ty_extend_pf (m_ti M) sig (tyenv_of_list ds) sig_ty Hwf)
             (eval_const (extend_model M sig) c sig_ty ds) =
    eval_const M c sig_ty ds.
Proof.
  intros M sig c sig_ty ds Hwf.
  unfold eval_const; simpl.
  assert (Hm :
    cast_dom (eval_ty_extend_pf (m_ti M) sig (tyenv_of_list ds) sig_ty Hwf)
             (m_const (extend_model M sig) c sig_ty ds) =
    m_const M c sig_ty ds).
  { simpl; rewrite (bool_match_pf_true _ _ _ _ Hwf), cast_dom_sym_r; reflexivity. }
  destruct (c =? CONST_EQ)%N.
  - destruct (HTy_eq_dec sig_ty ty_eq_sig) as [-> | Hneq].
    + rewrite (eval_ty_extend_pf_irrel _ _ _ _ Hwf eq_refl); reflexivity.
    + exact Hm.
  - destruct (c =? CONST_CHOICE)%N.
    + destruct (HTy_eq_dec sig_ty ty_choice_sig) as [-> | Hneq].
      * rewrite (eval_ty_extend_pf_irrel _ _ _ _ Hwf eq_refl); reflexivity.
      * exact Hm.
    + exact Hm.
Qed.

Fixpoint hlist_cast_ext {M : Model} {sig : Sig} {tyenv : nat -> Domain} {env : list HTy}
    (benv : HList (fun u => dom_car (eval_ty (extend_model M sig) tyenv u)) env)
  : forallb (ty_wf_b sig) env = true ->
    HList (fun u => dom_car (eval_ty M tyenv u)) env :=
  match benv in HList _ l return forallb (ty_wf_b sig) l = true ->
                                HList (fun u => dom_car (eval_ty M tyenv u)) l with
  | hnil => fun _ => hnil
  | @hcons _ _ a _ x tl => fun H =>
      bcons (cast_dom (eval_ty_extend_pf (m_ti M) sig tyenv a (andb_l H)) x)
            (hlist_cast_ext tl (andb_r H))
  end.

Lemma hlist_cast_ext_cons :
  forall M sig tyenv a env x benv (Ha : ty_wf_b sig a = true)
    (Henv : forallb (ty_wf_b sig) env = true)
    (Hcons : forallb (ty_wf_b sig) (a :: env) = true),
    hlist_cast_ext (@bcons (extend_model M sig) tyenv a env x benv) Hcons =
    bcons (cast_dom (eval_ty_extend_pf (m_ti M) sig tyenv a Ha) x)
          (hlist_cast_ext benv Henv).
Proof.
  intros; simpl.
  rewrite (UIP_dec bool_dec (andb_l Hcons) Ha), (UIP_dec bool_dec (andb_r Hcons) Henv); reflexivity.
Qed.

Lemma hlist_nth_ext_comm :
  forall M sig tyenv env (Henv : forallb (ty_wf_b sig) env = true)
    (benv : HList (fun u => dom_car (eval_ty (extend_model M sig) tyenv u)) env)
    i a v,
    hlist_nth (hlist_cast_ext benv Henv) i = Some (existT _ a v) ->
    exists v1 (Hwf : ty_wf_b sig a = true),
      hlist_nth benv i = Some (existT _ a v1) /\
      cast_dom (eval_ty_extend_pf (m_ti M) sig tyenv a Hwf) v1 = v.
Proof.
  intros M sig tyenv env Henv benv; induction benv as [| a0 l x tl IH];
    intros [| i'] a v H; cbn [hlist_cast_ext hlist_nth bcons] in *; try discriminate.
  - inversion H as [[H0 H1]]; subst a0.
    apply inj_pair2_eq_dec in H1; [| exact HTy_eq_dec].
    exists x, (andb_l Henv); split; [reflexivity | try reflexivity; exact H1].
  - exact (IH (andb_r Henv) i' a v H).
Qed.

Lemma eval_tm_extend_model :
  forall M sig sig' tyenv env
    (Henv : forallb (ty_wf_b sig) env = true)
    (benv : HList (fun u => dom_car (eval_ty (extend_model M sig) tyenv u)) env)
    fenv t ty (Hwf_ty : ty_wf_b sig ty = true),
    sig_wf sig ->
    sig_extends sig sig' ->
    tm_has_ty sig env t ty ->
    cast_dom (eval_ty_extend_pf (m_ti M) sig tyenv ty Hwf_ty)
      (eval_tm (extend_model M sig) sig' tyenv env benv fenv t ty) =
    eval_tm M sig tyenv env (hlist_cast_ext benv Henv)
      (fun id u =>
         bool_match_pf (ty_wf_b sig u)
           (fun Hw => cast_dom (eval_ty_extend_pf (m_ti M) sig tyenv u Hw) (fenv id u))
           (dom_default (eval_ty M tyenv u)))
      t ty.
Proof.
  intros M sig sig' tyenv env Henv benv fenv t; revert env Henv benv.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IHb];
    intros env Henv benv ty Hwf_ty Hswf Hext Hty.
  - inversion Hty as [? ? ? Hwf Hnth | | | |]; subst; simpl.
    destruct (hlist_nth (hlist_cast_ext benv Henv) i) as [[bty' v] |] eqn:Er.
    + pose proof (hlist_nth_some_nth_error _ _ _ _ _ _ _ Er) as Hnth'.
      rewrite Hnth in Hnth'; inversion Hnth'; subst bty'.
      destruct (hlist_nth_ext_comm M sig tyenv env Henv benv i ty v Er) as [v1 [Hwf1 [El Hv1]]].
      rewrite El.
      destruct (HTy_eq_dec ty ty) as [e |]; [| contradiction].
      rewrite (HTy_uip _ _ e eq_refl); simpl.
      rewrite (UIP_dec bool_dec Hwf_ty Hwf1); exact Hv1.
    + apply hlist_nth_none_iff in Er; congruence.
  - inversion Hty; subst; rewrite !eval_tm_fvar_eq.
    rewrite (bool_match_pf_true _ _ _ _ Hwf_ty); reflexivity.
  - inversion Hty as [| | ? ? ? ar sig_ty Hcs Hlen Hall | |]; subst.
    pose proof (sig_extends_const sig sig' c (length tys, sig_ty) Hext Hcs) as Hcs'.
    destruct (sig_wf_const_props sig c (length tys) sig_ty Hswf Hcs) as [Hst_wf Hmax].
    assert (Hst_wfb : ty_wf_b sig sig_ty = true) by (apply ty_wf_b_iff; exact Hst_wf).
    assert (Htys_wfb : forallb (ty_wf_b sig) tys = true).
    { rewrite forallb_forall; intros a Ha; apply ty_wf_b_iff; rewrite Forall_forall in Hall; auto. }
    assert (Hlt : ty_max_var_lt_b (length tys) sig_ty = true)
      by (apply ty_max_var_lt_b_iff; exact Hmax).
    rewrite (eval_tm_const_eq (extend_model M sig) sig' tyenv _ _ _ c tys _ sig_ty Hcs' Hlt _ eq_refl).
    rewrite (eval_tm_const_eq M sig tyenv _ _ _ c tys _ sig_ty Hcs Hlt _ eq_refl).
    cbn [eq_rect m_ti extend_model]; rewrite cast_dom_trans.
    unfold eval_ty; cbn [m_ti extend_model].
    rewrite (eval_ty_extend_list_coh (m_ti M) sig tyenv tys sig_ty Htys_wfb Hst_wfb Hlt Hwf_ty).
    rewrite <- !cast_dom_trans.
    f_equal.
    rewrite eval_const_extend.
    set (eds := eval_ty_map_extend_pf (m_ti M) sig tyenv tys Htys_wfb).
    set (ds1 := map (eval_ty_ti (extend_ti (m_ti M) sig) tyenv) tys) in *.
    set (ds2 := map (eval_ty_ti (m_ti M) tyenv) tys) in *.
    assert (Hgen : forall (d1 d2 : list Domain) (ed : d1 = d2),
      cast_dom (f_equal (fun ds => eval_ty_ti (m_ti M) (tyenv_of_list ds) sig_ty) ed)
               (eval_const M c sig_ty d1) = eval_const M c sig_ty d2).
    { intros d1 d2 []; reflexivity. }
    exact (Hgen ds1 ds2 eds).
  - inversion Hty as [| | | ? ? ? dom ? Hf Hx |]; subst.
    pose proof (sig_extends_tm_has_ty sig sig' env x dom Hext Hx) as Hx'.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx').
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ dom ty Hx).
    assert (Hdom_wf : ty_wf_b sig dom = true)
      by (apply ty_wf_b_iff; eapply tm_has_ty_ty_wf; eassumption).
    assert (Hfun_wf : ty_wf_b sig (HTyFun dom ty) = true)
      by (apply ty_wf_b_iff; apply ty_wf_fun; apply ty_wf_b_iff; assumption).
    specialize (IHf env Henv benv (HTyFun dom ty) Hfun_wf Hswf Hext Hf).
    specialize (IHx env Henv benv dom Hdom_wf Hswf Hext Hx).
    rewrite (eval_ty_extend_pf_fun _ _ _ dom ty Hfun_wf Hdom_wf Hwf_ty) in IHf.
    rewrite <- IHf, <- IHx; symmetry; apply cast_dom_fun_app.
  - inversion Hty as [| | | | ? ? ? cod Hdom Hbody]; subst.
    assert (Hdom_wf : ty_wf_b sig dom = true) by (apply ty_wf_b_iff; exact Hdom).
    assert (Hcod_wf : ty_wf_b sig cod = true)
      by (apply ty_wf_b_iff; eapply tm_has_ty_ty_wf; eassumption).
    assert (Hcons : forallb (ty_wf_b sig) (dom :: env) = true)
      by (simpl; rewrite Hdom_wf, Henv; reflexivity).
    rewrite !eval_tm_abs_eq, (eval_ty_extend_pf_fun _ _ _ dom cod Hwf_ty Hdom_wf Hcod_wf).
    apply cast_dom_fun_lam; intro x1.
    rewrite <- (hlist_cast_ext_cons M sig tyenv dom env x1 benv Hdom_wf Henv Hcons).
    exact (IHb (dom :: env) Hcons (@bcons (extend_model M sig) tyenv dom env x1 benv) cod Hcod_wf Hswf Hext Hbody).
Qed.

Lemma extend_model_satisfies_iff :
  forall M sig sig' c,
    valid_model M sig ->
    sig_extends sig sig' ->
    tm_has_ty sig [] c HTyBool ->
    (satisfies (extend_model M sig) sig' c <-> satisfies M sig c).
Proof.
  intros M sig sig' c [Hswf _] Hext Hty.
  split.
  - intros Hsat tyenv fenv; unfold holds_in.
    set (fenv_up := fun id u =>
           bool_match_pf (ty_wf_b sig u)
             (fun Hw => cast_dom (eq_sym (eval_ty_extend_pf (m_ti M) sig tyenv u Hw)) (fenv id u))
             (dom_default (eval_ty (extend_model M sig) tyenv u))).
    pose proof (eval_tm_extend_model M sig sig' tyenv [] eq_refl hnil fenv_up c HTyBool eq_refl Hswf Hext Hty) as Heq.
    rewrite eval_ty_extend_pf_bool, cast_dom_refl in Heq.
    assert (Hfenv_eq :
      eval_tm M sig tyenv [] hnil
        (fun id u =>
           bool_match_pf (ty_wf_b sig u)
             (fun Hw => cast_dom (eval_ty_extend_pf (m_ti M) sig tyenv u Hw) (fenv_up id u))
             (dom_default (eval_ty M tyenv u))) c HTyBool =
      eval_tm M sig tyenv [] hnil fenv c HTyBool).
    { apply eval_tm_fvar_irrel; [exact Hty |].
      intros id u Hu.
      assert (Hu_wf : ty_wf_b sig u = true).
      { clear Heq fenv_up Hsat.
        revert Hty Hu; generalize (@nil HTy); generalize HTyBool.
        induction c as [? ? | ? ? | ? ? | f IHf x IHx | dom b IHb];
          intros ty0 env Hty Hu; simpl in *; try discriminate.
        - rewrite andb_true_iff, N.eqb_eq, HTy_eqb_eq in Hu; destruct Hu as [-> ->].
          inversion Hty; subst; apply ty_wf_b_iff; assumption.
        - inversion Hty as [| | | ? ? ? dom0 ? Hf Hx |]; subst; rewrite orb_true_iff in Hu.
          destruct Hu as [Hu1 | Hu2]; [exact (IHf _ _ Hf Hu1) | exact (IHx _ _ Hx Hu2)].
        - inversion Hty as [| | | | ? ? ? cod0 Hdom Hb]; subst; exact (IHb _ _ Hb Hu). }
      unfold fenv_up.
      rewrite !(bool_match_pf_true _ _ _ _ Hu_wf), cast_dom_sym_r; reflexivity. }
    simpl in Heq; rewrite <- Hfenv_eq, <- Heq; exact (Hsat tyenv fenv_up).
  - intros Hsat tyenv fenv; unfold holds_in.
    pose proof (eval_tm_extend_model M sig sig' tyenv [] eq_refl hnil fenv c HTyBool eq_refl Hswf Hext Hty) as Heq.
    rewrite eval_ty_extend_pf_bool, cast_dom_refl in Heq.
    rewrite Heq; apply Hsat.
Qed.
