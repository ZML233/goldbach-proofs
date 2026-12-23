import Mathlib
import Conjectures.CenterManuscripts.SparseEliminantSearch

namespace Conjectures.CenterManuscripts.PlaneAbsoluteAux

open Primrec MvPolynomial CertificateOps.SparseArithmetic

-- ============================================================
-- 1. Basic Primrec combinators for ℤ, Bool, and List
-- ============================================================

lemma mulIntP : Primrec₂ (fun x y : ℤ => x * y) := by
  have hp1 : Primrec₂ (fun x y : ℤ => x.toNat * y.toNat + (-x).toNat * (-y).toNat) :=
    (nat_add.comp
      (nat_mul.comp (toNatP.comp fst) (toNatP.comp snd))
      (nat_mul.comp (negP.comp fst) (negP.comp snd))).to₂
  have hp2 : Primrec₂ (fun x y : ℤ => x.toNat * (-y).toNat + (-x).toNat * y.toNat) :=
    (nat_add.comp
      (nat_mul.comp (toNatP.comp fst) (negP.comp snd))
      (nat_mul.comp (negP.comp fst) (toNatP.comp snd))).to₂
  refine (diffP.comp hp1 hp2).to₂.of_eq ?_
  intro x y
  have hx : x = (x.toNat : ℤ) - ((-x).toNat : ℤ) := by omega
  have hy : y = (y.toNat : ℤ) - ((-y).toNat : ℤ) := by omega
  conv_rhs => rw [hx, hy]
  push_cast
  ring

lemma negIntP : Primrec (fun x : ℤ => -x) :=
  (diffP.comp negP toNatP).of_eq (fun x => by omega)

lemma natCastIntP : Primrec (fun n : ℕ => (n : ℤ)) :=
  (diffP.comp Primrec.id (const 0)).of_eq (fun n => by simp)

lemma andBoolP : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.ite (Primrec.eq.comp fst (const true)) snd (const false)).to₂.of_eq
    (fun a b => by cases a <;> cases b <;> rfl)

lemma orBoolP : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.ite (Primrec.eq.comp fst (const true)) (const true) snd).to₂.of_eq
    (fun a b => by cases a <;> cases b <;> rfl)

lemma notBoolP : Primrec (fun a : Bool => !a) :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (const true)) (const false) (const true)).of_eq
    (fun a => by cases a <;> rfl)

lemma maxNatP : Primrec₂ (fun a b : ℕ => max a b) :=
  (Primrec.ite (Primrec.nat_le.comp fst snd) snd fst).to₂.of_eq (fun a b => by
    by_cases h : a ≤ b
    · simp [h]
    · simp [h]; omega)

lemma eqBoolP {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => decide (a = b)) :=
  (Primrec.ite Primrec.eq (const true) (const false)).to₂.of_eq
    (fun a b => by by_cases h : a = b <;> simp [h])

lemma leBoolP : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  (Primrec.ite Primrec.nat_le (const true) (const false)).to₂.of_eq
    (fun a b => by by_cases h : a ≤ b <;> simp [h])

lemma ltBoolP : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
  (Primrec.ite Primrec.nat_lt (const true) (const false)).to₂.of_eq
    (fun a b => by by_cases h : a < b <;> simp [h])

def allList {α : Type*} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x acc => f x && acc) true

def anyList {α : Type*} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x acc => f x || acc) false

def flatMapList {α β : Type*} (l : List α) (f : α → List β) : List β :=
  l.foldr (fun x acc => f x ++ acc) []

@[simp] lemma flatMapList_nil {α β : Type*} (f : α → List β) : flatMapList [] f = [] := rfl
@[simp] lemma flatMapList_cons {α β : Type*} (a : α) (r : List α) (f : α → List β) :
    flatMapList (a :: r) f = f a ++ flatMapList r f := rfl

lemma allList_eq_true {α : Type*} (l : List α) (f : α → Bool) :
    allList l f = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [allList]
  | cons a t ih =>
    simp only [allList, List.foldr_cons, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

lemma anyList_eq_true {α : Type*} (l : List α) (f : α → Bool) :
    anyList l f = true ↔ ∃ x ∈ l, f x = true := by
  induction l with
  | nil => simp [anyList]
  | cons a t ih =>
    simp only [anyList, List.foldr_cons, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

lemma mem_flatMapList {α β : Type*} (l : List α) (f : α → List β) (y : β) :
    y ∈ flatMapList l f ↔ ∃ x ∈ l, y ∈ f x := by
  induction l with
  | nil => simp [flatMapList]
  | cons a t ih =>
    simp only [flatMapList, List.foldr_cons, List.mem_append, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

lemma prim_allList {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {f : α → β → Bool} (hL : Primrec L) (hf : Primrec₂ f) :
    Primrec (fun a => allList (L a) (f a)) :=
  list_foldr hL (const true)
    (andBoolP.comp (hf.comp fst (fst.comp snd)) (snd.comp snd)).to₂

lemma prim_anyList {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {f : α → β → Bool} (hL : Primrec L) (hf : Primrec₂ f) :
    Primrec (fun a => anyList (L a) (f a)) :=
  list_foldr hL (const false)
    (orBoolP.comp (hf.comp fst (fst.comp snd)) (snd.comp snd)).to₂

lemma prim_flatMapList {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {L : α → List β} {f : α → β → List γ} (hL : Primrec L) (hf : Primrec₂ f) :
    Primrec (fun a => flatMapList (L a) (f a)) :=
  list_foldr hL (const [])
    (list_append.comp (hf.comp fst (fst.comp snd)) (snd.comp snd)).to₂

-- ============================================================
-- 2. Exact total degree of sparse bivariate polynomial
-- ============================================================

abbrev BivList := List (ℤ × ℕ × ℕ)

noncomputable def polyZ (l : BivList) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable def polyQ (l : BivList) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (polyZ l)

private lemma mv_coeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff R m).map_add p q

lemma polyZ_coeff_key (l : BivList) (k : ℕ × ℕ) :
    (polyZ l).coeff (key k) = getC l k := by
  induction l with
  | nil => simp [polyZ, getC]
  | cons t l ih =>
    have e : key t.2 = key k ↔ t.2 = k := by
      constructor
      · intro h
        exact (keyval _).symm.trans ((congrArg (fun d : Fin 2 →₀ ℕ => (d 0, d 1)) h).trans (keyval _))
      · exact congrArg key
    change (C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 + polyZ l).coeff (key k) = _
    rw [mv_coeff_add, ih, C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      coeff_monomial, mul_one]
    change (if key t.2 = key k then t.1 else 0) + getC l k = _
    simp only [e, getC, List.foldr_cons]
    split_ifs <;> simp

lemma fin2_eq_key (d : Fin 2 →₀ ℕ) : d = key (d 0, d 1) := by
  ext i
  fin_cases i <;> simp [key]

lemma key_sum (k : ℕ × ℕ) : (key k).sum (fun _ n => n) = k.1 + k.2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  simp [key]

def exactDeg (l : BivList) : ℕ :=
  l.foldr (fun t acc => if getC l t.2 = 0 then acc else max (t.2.1 + t.2.2) acc) 0

lemma prim_exactDeg : Primrec exactDeg := by
  unfold exactDeg
  exact list_foldr Primrec.id (const 0)
    (Primrec.ite
      (Primrec.eq.comp (getP.comp fst (snd.comp (fst.comp snd))) (const 0))
      (snd.comp snd)
      (maxNatP.comp
        (nat_add.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp (snd.comp (fst.comp snd))))
        (snd.comp snd))).to₂

private lemma foldr_max_le (l : BivList) (P : ℤ × ℕ × ℕ → Prop) [DecidablePred P] (N : ℕ)
    (h : ∀ t ∈ l, ¬ P t → t.2.1 + t.2.2 ≤ N) :
    l.foldr (fun t acc => if P t then acc else max (t.2.1 + t.2.2) acc) 0 ≤ N := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    split_ifs with hP
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    · exact max_le (h a (by simp) hP) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private lemma le_foldr_max (l : BivList) (P : ℤ × ℕ × ℕ → Prop) [DecidablePred P]
    {t : ℤ × ℕ × ℕ} (ht : t ∈ l) (hP : ¬ P t) :
    t.2.1 + t.2.2 ≤ l.foldr (fun t acc => if P t then acc else max (t.2.1 + t.2.2) acc) 0 := by
  induction l with
  | nil => cases ht
  | cons a r ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ht with rfl | hr
    · simp [hP]
    · split_ifs
      · exact ih hr
      · exact le_trans (ih hr) (le_max_right _ _)

lemma exactDeg_eq (l : BivList) : exactDeg l = (polyQ l).totalDegree := by
  apply le_antisymm
  · apply foldr_max_le
    intro t _ hne
    have hcoeff : (polyQ l).coeff (key t.2) ≠ 0 := by
      unfold polyQ
      rw [coeff_map, polyZ_coeff_key]
      exact Int.cast_ne_zero.mpr hne
    have hmem : key t.2 ∈ (polyQ l).support := mem_support_iff.mpr hcoeff
    simpa [key_sum] using le_totalDegree hmem
  · unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro d hd
    have hcoeff : (polyQ l).coeff d ≠ 0 := mem_support_iff.mp hd
    rw [fin2_eq_key d] at hcoeff ⊢
    unfold polyQ at hcoeff
    rw [coeff_map, polyZ_coeff_key] at hcoeff
    have hne : getC l (d 0, d 1) ≠ 0 := fun h0 => hcoeff (by simp [h0])
    have hex : ∃ t ∈ l, t.2 = (d 0, d 1) := by
      by_contra hnone
      push Not at hnone
      exact hne (missing l (d 0, d 1) hnone)
    rcases hex with ⟨t, ht, htk⟩
    have hne' : getC l t.2 ≠ 0 := by rw [htk]; exact hne
    have hle := le_foldr_max l (fun t => getC l t.2 = 0) ht hne'
    rw [key_sum, ← htk]
    exact hle

-- ============================================================
-- 3. Sparse multivariate polynomials over ℤ in V = Bool × (Fin 2 →₀ ℕ)
-- ============================================================

abbrev Var := Bool × ℕ × ℕ
abbrev VDom := Bool × (Fin 2 →₀ ℕ)
abbrev MPolyZ := List (ℤ × List Var)

noncomputable def toVar (v : Var) : VDom := (v.1, key v.2)

noncomputable def fromVar (v : VDom) : Var := (v.1, (v.2 0, v.2 1))

lemma fromVar_toVar (v : Var) : fromVar (toVar v) = v := by
  rcases v with ⟨b, a, c⟩
  simp [fromVar, toVar, key]

lemma toVar_fromVar (v : VDom) : toVar (fromVar v) = v := by
  rcases v with ⟨b, d⟩
  simp only [toVar, fromVar, Prod.mk.injEq, true_and]
  exact (fin2_eq_key d).symm

lemma toVar_injective : Function.Injective toVar :=
  Function.LeftInverse.injective fromVar_toVar

noncomputable def monomOf (ms : List Var) : VDom →₀ ℕ :=
  (ms.map (fun v => Finsupp.single (toVar v) 1)).sum

lemma monomOf_append (ms₁ ms₂ : List Var) :
    monomOf (ms₁ ++ ms₂) = monomOf ms₁ + monomOf ms₂ := by
  simp [monomOf]

def countVar (ms : List Var) (v : Var) : ℕ :=
  ms.foldr (fun w acc => if w = v then acc + 1 else acc) 0

@[simp] lemma countVar_nil (v : Var) : countVar [] v = 0 := rfl
@[simp] lemma countVar_cons (w : Var) (r : List Var) (v : Var) :
    countVar (w :: r) v = if w = v then countVar r v + 1 else countVar r v := rfl

lemma prim_countVar : Primrec₂ countVar :=
  (list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
      (succ.comp (snd.comp snd)) (snd.comp snd)).to₂).to₂

lemma monomOf_apply (ms : List Var) (v : Var) :
    monomOf ms (toVar v) = countVar ms v := by
  induction ms with
  | nil => simp [monomOf]
  | cons w r ih =>
    simp only [monomOf, List.map_cons, List.sum_cons, Finsupp.add_apply, countVar_cons]
    change Finsupp.single (toVar w) 1 (toVar v) + monomOf r (toVar v) = _
    rw [ih, Finsupp.single_apply]
    have heq : toVar w = toVar v ↔ w = v := toVar_injective.eq_iff
    by_cases h : w = v
    · simp [h, add_comm]
    · simp [heq, h]

lemma monomOf_apply_eq_zero_of_not_mem (ms : List Var) (v : Var) (hv : v ∉ ms) :
    monomOf ms (toVar v) = 0 := by
  rw [monomOf_apply]
  induction ms with
  | nil => rfl
  | cons w r ih =>
    simp only [List.mem_cons, not_or] at hv
    rw [countVar_cons, ite_eq_right (Ne.symm hv.1), ih hv.2]

def sameMonomB (ms₁ ms₂ : List Var) : Bool :=
  allList (ms₁ ++ ms₂) (fun v => decide (countVar ms₁ v = countVar ms₂ v))

lemma prim_sameMonomB : Primrec₂ sameMonomB := by
  unfold sameMonomB
  have h1 := prim_allList (list_append.comp fst snd)
    (eqBoolP.comp
      (prim_countVar.comp (fst.comp fst) snd)
      (prim_countVar.comp (snd.comp fst) snd)).to₂
  exact h1.to₂

lemma sameMonomB_iff (ms₁ ms₂ : List Var) :
    sameMonomB ms₁ ms₂ = true ↔ monomOf ms₁ = monomOf ms₂ := by
  rw [sameMonomB, allList_eq_true]
  constructor
  · intro h
    ext u
    rw [← toVar_fromVar u]
    let v := fromVar u
    by_cases hv : v ∈ ms₁ ++ ms₂
    · have hc := of_decide_eq_true (h v hv)
      rw [monomOf_apply, monomOf_apply, hc]
    · rw [List.mem_append, not_or] at hv
      rw [monomOf_apply_eq_zero_of_not_mem _ _ hv.1,
        monomOf_apply_eq_zero_of_not_mem _ _ hv.2]
  · intro heq v _
    rw [decide_eq_true_eq, ← monomOf_apply, ← monomOf_apply, heq]

noncomputable def evalMZ (P : MPolyZ) : MvPolynomial VDom ℤ :=
  (P.map (fun t => MvPolynomial.monomial (monomOf t.2) t.1)).sum

lemma evalMZ_append (P Q : MPolyZ) : evalMZ (P ++ Q) = evalMZ P + evalMZ Q := by
  simp [evalMZ]

def coeffMZ (P : MPolyZ) (ms : List Var) : ℤ :=
  P.foldr (fun t acc => if sameMonomB t.2 ms then t.1 + acc else acc) 0

@[simp] lemma coeffMZ_nil (ms : List Var) : coeffMZ [] ms = 0 := rfl
@[simp] lemma coeffMZ_cons (t : ℤ × List Var) (r : MPolyZ) (ms : List Var) :
    coeffMZ (t :: r) ms = if sameMonomB t.2 ms then t.1 + coeffMZ r ms else coeffMZ r ms := rfl

lemma prim_coeffMZ : Primrec₂ coeffMZ :=
  (list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp (prim_sameMonomB.comp (snd.comp (fst.comp snd)) (snd.comp fst)) (const true))
      (sumP.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂).to₂

lemma evalMZ_coeff (P : MPolyZ) (ms : List Var) :
    (evalMZ P).coeff (monomOf ms) = coeffMZ P ms := by
  induction P with
  | nil => simp [evalMZ]
  | cons t r ih =>
    change (MvPolynomial.monomial (monomOf t.2) t.1 + evalMZ r).coeff (monomOf ms) = coeffMZ (t :: r) ms
    rw [coeffMZ_cons, mv_coeff_add, coeff_monomial, ih]
    by_cases h : sameMonomB t.2 ms = true
    · have hm := (sameMonomB_iff t.2 ms).1 h
      simp [h, hm]
    · have hm : monomOf t.2 ≠ monomOf ms := fun e => h ((sameMonomB_iff t.2 ms).2 e)
      have hf : sameMonomB t.2 ms = false := Bool.eq_false_iff.2 h
      simp [hf, hm]

lemma evalMZ_coeff_zero_of_not_mem (P : MPolyZ) (d : VDom →₀ ℕ)
    (h : ∀ t ∈ P, monomOf t.2 ≠ d) : (evalMZ P).coeff d = 0 := by
  induction P with
  | nil => simp [evalMZ]
  | cons t r ih =>
    change (MvPolynomial.monomial (monomOf t.2) t.1 + evalMZ r).coeff d = 0
    rw [mv_coeff_add, coeff_monomial]
    have ht : monomOf t.2 ≠ d := h t (by simp)
    have hr : (evalMZ r).coeff d = 0 := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
    simp [ht, hr]

def mulMZ (P Q : MPolyZ) : MPolyZ :=
  flatMapList P (fun t1 => Q.map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)))

lemma prim_mulMZ : Primrec₂ mulMZ := by
  unfold mulMZ
  have hinner : Primrec₂ (fun (pq : MPolyZ × MPolyZ) (t1 : ℤ × List Var) =>
      pq.2.map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2))) :=
    (list_map (snd.comp fst)
      ((mulIntP.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
       (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂).to₂
  exact (prim_flatMapList fst hinner).to₂

private lemma evalMZ_map_mul_term (t1 : ℤ × List Var) (Q : MPolyZ) :
    evalMZ (Q.map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2))) =
      MvPolynomial.monomial (monomOf t1.2) t1.1 * evalMZ Q := by
  induction Q with
  | nil => simp [evalMZ]
  | cons t2 s ih2 =>
    change MvPolynomial.monomial (monomOf (t1.2 ++ t2.2)) (t1.1 * t2.1) +
        evalMZ (s.map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2))) =
      MvPolynomial.monomial (monomOf t1.2) t1.1 * (MvPolynomial.monomial (monomOf t2.2) t2.1 + evalMZ s)
    rw [mul_add, monomOf_append, ← monomial_mul_monomial, ih2]

lemma evalMZ_mulMZ (P Q : MPolyZ) : evalMZ (mulMZ P Q) = evalMZ P * evalMZ Q := by
  induction P with
  | nil => simp [mulMZ, evalMZ]
  | cons t1 r ih =>
    change evalMZ (Q.map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)) ++ mulMZ r Q) = _
    rw [evalMZ_append, evalMZ_map_mul_term, ih]
    simp only [evalMZ, List.map_cons, List.sum_cons, add_mul]

def isConstMZ (P : MPolyZ) (N : ℕ) : Bool :=
  decide (coeffMZ P [] = (N : ℤ)) &&
  allList P (fun t => sameMonomB t.2 [] || decide (coeffMZ P t.2 = 0))

lemma prim_isConstMZ : Primrec₂ isConstMZ := by
  unfold isConstMZ
  have h1 : Primrec (fun p : MPolyZ × ℕ => decide (coeffMZ p.1 [] = (p.2 : ℤ))) :=
    eqBoolP.comp (prim_coeffMZ.comp fst (const [])) (natCastIntP.comp snd)
  have h2 : Primrec (fun p : MPolyZ × ℕ =>
      allList p.1 (fun t => sameMonomB t.2 [] || decide (coeffMZ p.1 t.2 = 0))) :=
    prim_allList fst
      (orBoolP.comp
        (prim_sameMonomB.comp (snd.comp snd) (const []))
        (eqBoolP.comp (prim_coeffMZ.comp (fst.comp fst) (snd.comp snd)) (const 0))).to₂
  exact (andBoolP.comp h1 h2).to₂

lemma isConstMZ_iff (P : MPolyZ) (N : ℕ) :
    isConstMZ P N = true ↔ evalMZ P = MvPolynomial.C (N : ℤ) := by
  unfold isConstMZ
  rw [Bool.and_eq_true, decide_eq_true_eq, allList_eq_true]
  constructor
  · rintro ⟨h0, hrest⟩
    ext d
    by_cases hd0 : d = 0
    · subst hd0
      have h0' : (0 : VDom →₀ ℕ) = monomOf [] := by simp [monomOf]
      rw [h0', evalMZ_coeff, h0]
      simp [monomOf]
    · rw [coeff_C, ite_eq_right (Ne.symm hd0)]
      by_cases hex : ∃ t ∈ P, monomOf t.2 = d
      · rcases hex with ⟨t, ht, htd⟩
        rw [← htd, evalMZ_coeff]
        have htr := hrest t ht
        rw [Bool.or_eq_true] at htr
        rcases htr with hsame | hzero
        · exfalso
          have := (sameMonomB_iff t.2 []).1 hsame
          simp [monomOf] at this
          exact hd0 (htd.symm.trans this)
        · exact of_decide_eq_true hzero
      · push Not at hex
        exact evalMZ_coeff_zero_of_not_mem P d hex
  · intro heq
    constructor
    · rw [← evalMZ_coeff, heq]
      simp [monomOf]
    · intro t ht
      rw [Bool.or_eq_true]
      by_cases h0 : monomOf t.2 = 0
      · left; exact (sameMonomB_iff t.2 []).2 (by simpa [monomOf] using h0)
      · right
        rw [decide_eq_true_eq, ← evalMZ_coeff, heq, coeff_C, ite_eq_right (Ne.symm h0)]

def deltaCoeffMZ (l : BivList) (e f i j : ℕ) : MPolyZ :=
  flatMapList (List.range (i + 1)) (fun a1 =>
    flatMapList (List.range (j + 1)) (fun b1 =>
      if a1 + b1 ≤ e ∧ (i - a1) + (j - b1) ≤ f then
        [(1, [(false, a1, b1), (true, i - a1, j - b1)])]
      else [])) ++ [(-getC l (i, j), [])]

lemma prim_deltaCoeffMZ :
    Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ => deltaCoeffMZ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold deltaCoeffMZ
  let P_i : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  let P_j : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  let P_e : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ => p.2.1) := fst.comp snd
  let P_f : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ => p.2.2.1) := fst.comp (snd.comp snd)
  have hinner : Primrec₂ (fun (q : (BivList × ℕ × ℕ × ℕ × ℕ) × ℕ) (b1 : ℕ) =>
      if q.2 + b1 ≤ q.1.2.1 ∧ (q.1.2.2.2.1 - q.2) + (q.1.2.2.2.2 - b1) ≤ q.1.2.2.1 then
        [((1 : ℤ), [(false, q.2, b1), (true, q.1.2.2.2.1 - q.2, q.1.2.2.2.2 - b1)])]
      else []) := by
    have hcond : PrimrecPred (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        r.1.2 + r.2 ≤ r.1.1.2.1 ∧ (r.1.1.2.2.2.1 - r.1.2) + (r.1.1.2.2.2.2 - r.2) ≤ r.1.1.2.2.1) :=
      PrimrecPred.and
        (Primrec.nat_le.comp (nat_add.comp (snd.comp fst) snd) (P_e.comp (fst.comp fst)))
        (Primrec.nat_le.comp
          (nat_add.comp
            (nat_sub.comp (P_i.comp (fst.comp fst)) (snd.comp fst))
            (nat_sub.comp (P_j.comp (fst.comp fst)) snd))
          (P_f.comp (fst.comp fst)))
    have hvar1 : Primrec (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => (false, r.1.2, r.2)) :=
      (const false).pair ((snd.comp fst).pair snd)
    have hvar2 : Primrec (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        (true, r.1.1.2.2.2.1 - r.1.2, r.1.1.2.2.2.2 - r.2)) :=
      (const true).pair
        ((nat_sub.comp (P_i.comp (fst.comp fst)) (snd.comp fst)).pair
         (nat_sub.comp (P_j.comp (fst.comp fst)) snd))
    have hitem : Primrec (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        [((1 : ℤ), [(false, r.1.2, r.2), (true, r.1.1.2.2.2.1 - r.1.2, r.1.1.2.2.2.2 - r.2)])]) :=
      list_cons.comp
        ((const (1 : ℤ)).pair (list_cons.comp hvar1 (list_cons.comp hvar2 (const []))))
        (const [])
    exact (Primrec.ite hcond hitem (const [])).to₂
  have hmid : Primrec₂ (fun (p : BivList × ℕ × ℕ × ℕ × ℕ) (a1 : ℕ) =>
      flatMapList (List.range (p.2.2.2.2 + 1)) (fun b1 =>
        if a1 + b1 ≤ p.2.1 ∧ (p.2.2.2.1 - a1) + (p.2.2.2.2 - b1) ≤ p.2.2.1 then
          [((1 : ℤ), [(false, a1, b1), (true, p.2.2.2.1 - a1, p.2.2.2.2 - b1)])]
        else [])) :=
    (prim_flatMapList (list_range.comp (succ.comp (P_j.comp fst))) hinner).to₂
  have hpart1 := prim_flatMapList (list_range.comp (succ.comp P_i)) hmid
  have hpart2 : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ => [(-getC p.1 (p.2.2.2.1, p.2.2.2.2), ([] : List Var))]) :=
    list_cons.comp ((negIntP.comp (getP.comp fst (P_i.pair P_j))).pair (const [])) (const [])
  exact list_append.comp hpart1 hpart2

private lemma evalMZ_flatMapList {α : Type*} (L : List α) (f : α → MPolyZ) :
    evalMZ (flatMapList L f) = (L.map (fun x => evalMZ (f x))).sum := by
  induction L with
  | nil => simp [evalMZ]
  | cons a r ih =>
    rw [flatMapList_cons, evalMZ_append, List.map_cons, List.sum_cons, ih]

lemma map_evalMZ_deltaCoeffMZ (l : BivList) (e f i j : ℕ) :
    let R := MvPolynomial VDom ℚ
    let form := fun (b : Bool) (d : ℕ) =>
      ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
        (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
    let delta := form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
    MvPolynomial.map (Int.castRingHom ℚ) (evalMZ (deltaCoeffMZ l e f i j)) =
      delta.coeff (key (i, j)) := by
  classical
  intro R form delta
  have hform_coeff : ∀ (b : Bool) (d : ℕ) (m : Fin 2 →₀ ℕ),
      (form b d).coeff m = if m.sum (fun _ n => n) ≤ d then MvPolynomial.X (b, m) else 0 := by
    intro b d m
    dsimp [form]
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply, Finsupp.sum]
  have hprod : (form false e * form true f).coeff (key (i, j)) =
      ∑ a1 ∈ Finset.range (i + 1), ∑ b1 ∈ Finset.range (j + 1),
        if a1 + b1 ≤ e ∧ (i - a1) + (j - b1) ≤ f then
          (MvPolynomial.X (false, key (a1, b1)) * MvPolynomial.X (true, key (i - a1, j - b1)) : R)
        else 0 := by
    rw [coeff_mul, ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (x.1 0, x.1 1)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 : x.1 0 + x.2 0 = i := by
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hx
        simpa [key] using this
      have h1 : x.1 1 + x.2 1 = j := by
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hx
        simpa [key] using this
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · intro x hx y hy hxy
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      have hx1 : x.1 = y.1 := by
        rw [fin2_eq_key x.1, fin2_eq_key y.1]
        have h0 := congrArg Prod.fst hxy
        have h1 := congrArg Prod.snd hxy
        simp only at h0 h1
        rw [h0, h1]
      have hx2 : x.2 = y.2 := by
        have : x.1 + x.2 = x.1 + y.2 := hx.trans (hy.symm.trans (by rw [hx1]))
        exact add_left_cancel this
      exact Prod.ext hx1 hx2
    · intro ab hab
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      refine ⟨(key ab, key (i - ab.1, j - ab.2)), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext k
        fin_cases k <;> simp [key] <;> omega
      · simp [key]
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 : x.1 0 + x.2 0 = i := by
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hx
        simpa [key] using this
      have h1 : x.1 1 + x.2 1 = j := by
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hx
        simpa [key] using this
      have hx1 : x.1 = key (x.1 0, x.1 1) := fin2_eq_key x.1
      have hx2 : x.2 = key (i - x.1 0, j - x.1 1) := by
        rw [fin2_eq_key x.2]
        have e1 : x.2 0 = i - x.1 0 := by omega
        have e2 : x.2 1 = j - x.1 1 := by omega
        rw [e1, e2]
      rw [hform_coeff, hform_coeff, hx1, hx2, key_sum, key_sum]
      by_cases hc1 : x.1 0 + x.1 1 ≤ e <;> by_cases hc2 : (i - x.1 0) + (j - x.1 1) ≤ f <;>
        simp [key, hc1, hc2]
  dsimp [delta, deltaCoeffMZ]
  rw [hprod, evalMZ_append, map_add, evalMZ_flatMapList]
  have htail : MvPolynomial.map (Int.castRingHom ℚ) (evalMZ [(-getC l (i, j), [])]) =
      -(MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)).coeff (key (i, j)) := by
    rw [coeff_map]
    unfold polyQ
    rw [coeff_map, polyZ_coeff_key]
    simp [evalMZ, monomOf, map_neg]
  rw [htail, sub_eq_add_neg]
  congr 1
  rw [map_list_sum, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
  have hr : (List.range (i + 1)).toFinset = Finset.range (i + 1) := by
    ext x; simp
  rw [hr]
  refine Finset.sum_congr rfl (fun a1 _ => ?_)
  dsimp only [Function.comp_apply]
  rw [evalMZ_flatMapList, map_list_sum, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
  have hr2 : (List.range (j + 1)).toFinset = Finset.range (j + 1) := by
    ext x; simp
  rw [hr2]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs
  · simp only [evalMZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      monomOf, toVar, map_monomial, map_one, MvPolynomial.X]
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  · simp [evalMZ]

lemma exists_MPolyZ_of_mvpoly (f : MvPolynomial VDom ℤ) : ∃ P : MPolyZ, evalMZ P = f := by
  classical
  have hrep : ∀ (u : VDom) (n : ℕ), monomOf (List.replicate n (fromVar u)) = Finsupp.single u n := by
    intro u n
    induction n with
    | zero => simp [monomOf]
    | succ k ihk =>
      simp only [List.replicate_succ, monomOf, List.map_cons, List.sum_cons] at ihk ⊢
      rw [ihk, toVar_fromVar, ← Finsupp.single_add, add_comm 1 k]
  have hmon : ∀ d : VDom →₀ ℕ, ∃ ms : List Var, monomOf ms = d := by
    intro d
    induction d using Finsupp.induction with
    | zero => exact ⟨[], by simp [monomOf]⟩
    | single_add u n g _ _ ih =>
      rcases ih with ⟨ms, hms⟩
      exact ⟨List.replicate n (fromVar u) ++ ms, by rw [monomOf_append, hrep, hms]⟩
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rcases hmon d with ⟨ms, hms⟩
    exact ⟨[(a, ms)], by simp [evalMZ, hms]⟩
  | add p q hp hq =>
    rcases hp with ⟨P, hP⟩
    rcases hq with ⟨Q, hQ⟩
    exact ⟨P ++ Q, by rw [evalMZ_append, hP, hQ]⟩

lemma exists_common_den_mvpoly {ι : Type*} (s : Finset ι) (c : ι → MvPolynomial VDom ℚ) :
    ∃ (N : ℕ), 0 < N ∧ ∀ x ∈ s, ∃ g : MvPolynomial VDom ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) g = (N : ℚ) • c x := by
  classical
  have hone : ∀ p : MvPolynomial VDom ℚ, ∃ N : ℕ, 0 < N ∧ ∃ g : MvPolynomial VDom ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) g = (N : ℚ) • p := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial d a =>
      refine ⟨a.den, a.pos, MvPolynomial.monomial d a.num, ?_⟩
      rw [map_monomial, smul_monomial]
      congr 1
      change (a.num : ℚ) = (a.den : ℚ) * a
      rw [mul_comm, Rat.mul_den_eq_num]
    | add p q hp hq =>
      rcases hp with ⟨N1, hN1, g1, hg1⟩
      rcases hq with ⟨N2, hN2, g2, hg2⟩
      refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, (N2 : ℤ) • g1 + (N1 : ℤ) • g2, ?_⟩
      rw [map_add, map_zsmul, map_zsmul, hg1, hg2, smul_add]
      have h1 : (N2 : ℤ) • ((N1 : ℚ) • p) = ((N1 * N2 : ℕ) : ℚ) • p := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul, mul_comm]
      have h2 : (N1 : ℤ) • ((N2 : ℚ) • q) = ((N1 * N2 : ℕ) : ℚ) • q := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul]
      rw [h1, h2]
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.zero_lt_one, fun _ h => by simp at h⟩
  | insert a t ha ih =>
    rcases ih with ⟨N1, hN1, h1⟩
    rcases hone (c a) with ⟨N2, hN2, ga, hga⟩
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxt
    · refine ⟨(N1 : ℤ) • ga, ?_⟩
      rw [map_zsmul, hga, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul]
    · rcases h1 x hxt with ⟨gx, hgx⟩
      refine ⟨(N2 : ℤ) • gx, ?_⟩
      rw [map_zsmul, hgx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul, mul_comm]

-- ============================================================
-- 4. Sparse univariate polynomials over ℤ for divisibility witness
-- ============================================================

abbrev UPolyZ := List (ℤ × ℕ)

noncomputable def evalUZ (w : UPolyZ) : Polynomial ℤ :=
  (w.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum

lemma evalUZ_append (w₁ w₂ : UPolyZ) : evalUZ (w₁ ++ w₂) = evalUZ w₁ + evalUZ w₂ := by
  simp [evalUZ]

def coeffUZ (w : UPolyZ) (k : ℕ) : ℤ :=
  w.foldr (fun t acc => if t.2 = k then t.1 + acc else acc) 0

@[simp] lemma coeffUZ_nil (k : ℕ) : coeffUZ [] k = 0 := rfl
@[simp] lemma coeffUZ_cons (t : ℤ × ℕ) (r : UPolyZ) (k : ℕ) :
    coeffUZ (t :: r) k = if t.2 = k then t.1 + coeffUZ r k else coeffUZ r k := rfl

lemma prim_coeffUZ : Primrec₂ coeffUZ :=
  (list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (snd.comp fst))
      (sumP.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂).to₂

lemma evalUZ_coeff (w : UPolyZ) (k : ℕ) : (evalUZ w).coeff k = coeffUZ w k := by
  induction w with
  | nil => simp [evalUZ]
  | cons t r ih =>
    change (Polynomial.C t.1 * Polynomial.X ^ t.2 + evalUZ r).coeff k = coeffUZ (t :: r) k
    rw [coeffUZ_cons, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ih]
    by_cases h : t.2 = k
    · simp [h]
    · simp [h, Ne.symm h]

lemma coeffUZ_zero_of_not_mem (w : UPolyZ) (k : ℕ) (h : ∀ t ∈ w, t.2 ≠ k) :
    coeffUZ w k = 0 := by
  induction w with
  | nil => rfl
  | cons t r ih =>
    rw [coeffUZ_cons, ite_eq_right (h t (by simp))]
    exact ih (fun x hx => h x (List.mem_cons_of_mem t hx))

def mulUZ (w₁ w₂ : UPolyZ) : UPolyZ :=
  flatMapList w₁ (fun t1 => w₂.map (fun t2 => (t1.1 * t2.1, t1.2 + t2.2)))

lemma prim_mulUZ : Primrec₂ mulUZ := by
  unfold mulUZ
  have hinner : Primrec₂ (fun (p : UPolyZ × UPolyZ) (t1 : ℤ × ℕ) =>
      p.2.map (fun t2 => (t1.1 * t2.1, t1.2 + t2.2))) :=
    (list_map (snd.comp fst)
      ((mulIntP.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
       (nat_add.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂).to₂
  exact (prim_flatMapList fst hinner).to₂

private lemma evalUZ_map_mul_term (t1 : ℤ × ℕ) (w₂ : UPolyZ) :
    evalUZ (w₂.map (fun t2 => (t1.1 * t2.1, t1.2 + t2.2))) =
      Polynomial.C t1.1 * Polynomial.X ^ t1.2 * evalUZ w₂ := by
  induction w₂ with
  | nil => simp [evalUZ]
  | cons t2 s ih2 =>
    change Polynomial.C (t1.1 * t2.1) * Polynomial.X ^ (t1.2 + t2.2) +
        evalUZ (s.map (fun t2 => (t1.1 * t2.1, t1.2 + t2.2))) =
      Polynomial.C t1.1 * Polynomial.X ^ t1.2 * (Polynomial.C t2.1 * Polynomial.X ^ t2.2 + evalUZ s)
    rw [mul_add, ih2, map_mul, pow_add]
    ring

lemma evalUZ_mulUZ (w₁ w₂ : UPolyZ) : evalUZ (mulUZ w₁ w₂) = evalUZ w₁ * evalUZ w₂ := by
  induction w₁ with
  | nil => simp [mulUZ, evalUZ]
  | cons t1 r ih =>
    change evalUZ (w₂.map (fun t2 => (t1.1 * t2.1, t1.2 + t2.2)) ++ mulUZ r w₂) = _
    rw [evalUZ_append, evalUZ_map_mul_term, ih]
    simp only [evalUZ, List.map_cons, List.sum_cons, add_mul]

def scaleUZ (a : ℤ) (w : UPolyZ) : UPolyZ :=
  w.map (fun t => (a * t.1, t.2))

lemma prim_scaleUZ : Primrec₂ scaleUZ :=
  (list_map snd ((mulIntP.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂).to₂

lemma evalUZ_scaleUZ (a : ℤ) (w : UPolyZ) : evalUZ (scaleUZ a w) = Polynomial.C a * evalUZ w := by
  induction w with
  | nil => simp [scaleUZ, evalUZ]
  | cons t r ih =>
    simp only [scaleUZ, List.map_cons, evalUZ, List.sum_cons, mul_add] at ih ⊢
    rw [ih, map_mul]
    ring

def eqUZB (w₁ w₂ : UPolyZ) : Bool :=
  allList (w₁ ++ w₂) (fun t => decide (coeffUZ w₁ t.2 = coeffUZ w₂ t.2))

lemma prim_eqUZB : Primrec₂ eqUZB := by
  unfold eqUZB
  exact (prim_allList (list_append.comp fst snd)
    (eqBoolP.comp
      (prim_coeffUZ.comp (fst.comp fst) (snd.comp snd))
      (prim_coeffUZ.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

lemma eqUZB_iff (w₁ w₂ : UPolyZ) : eqUZB w₁ w₂ = true ↔ evalUZ w₁ = evalUZ w₂ := by
  rw [eqUZB, allList_eq_true]
  constructor
  · intro h
    ext k
    rw [evalUZ_coeff, evalUZ_coeff]
    by_cases hex : ∃ t ∈ w₁ ++ w₂, t.2 = k
    · rcases hex with ⟨t, ht, rfl⟩
      exact of_decide_eq_true (h t ht)
    · push Not at hex
      rw [coeffUZ_zero_of_not_mem w₁ k (fun t ht => hex t (List.mem_append_left _ ht)),
        coeffUZ_zero_of_not_mem w₂ k (fun t ht => hex t (List.mem_append_right _ ht))]
  · intro heq t _
    rw [decide_eq_true_eq, ← evalUZ_coeff, ← evalUZ_coeff, heq]

def hasPosDegUZB (w : UPolyZ) : Bool :=
  anyList w (fun t => decide (0 < t.2) && !decide (coeffUZ w t.2 = 0))

lemma prim_hasPosDegUZB : Primrec hasPosDegUZB := by
  unfold hasPosDegUZB
  exact prim_anyList Primrec.id
    (andBoolP.comp
      (ltBoolP.comp (const 0) (snd.comp snd))
      (notBoolP.comp (eqBoolP.comp (prim_coeffUZ.comp fst (snd.comp snd)) (const 0)))).to₂

lemma hasPosDegUZB_iff (w : UPolyZ) : hasPosDegUZB w = true ↔ 0 < (evalUZ w).natDegree := by
  rw [hasPosDegUZB, anyList_eq_true]
  constructor
  · rintro ⟨t, _, ht⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      ← evalUZ_coeff] at ht
    have hle := Polynomial.le_natDegree_of_ne_zero ht.2
    omega
  · intro hpos
    have hne : (evalUZ w).coeff (evalUZ w).natDegree ≠ 0 := by
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0; rw [h0, Polynomial.natDegree_zero] at hpos; omega
    rw [evalUZ_coeff] at hne
    have hex : ∃ t ∈ w, t.2 = (evalUZ w).natDegree := by
      by_contra hnone
      push Not at hnone
      exact hne (coeffUZ_zero_of_not_mem w _ hnone)
    rcases hex with ⟨t, ht, htk⟩
    refine ⟨t, ht, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, htk]
    exact ⟨hpos, hne⟩

def lookupU (tbl : List (Var × UPolyZ)) (v : Var) : UPolyZ :=
  tbl.foldr (fun p acc => if p.1 = v then p.2 else acc) []

@[simp] lemma lookupU_nil (v : Var) : lookupU [] v = [] := rfl
@[simp] lemma lookupU_cons (p : Var × UPolyZ) (r : List (Var × UPolyZ)) (v : Var) :
    lookupU (p :: r) v = if p.1 = v then p.2 else lookupU r v := rfl

def lookupQ (tbl : List ((ℕ × ℕ) × UPolyZ)) (k : ℕ × ℕ) : UPolyZ :=
  tbl.foldr (fun p acc => if p.1 = k then p.2 else acc) []

@[simp] lemma lookupQ_nil (k : ℕ × ℕ) : lookupQ [] k = [] := rfl
@[simp] lemma lookupQ_cons (p : (ℕ × ℕ) × UPolyZ) (r : List ((ℕ × ℕ) × UPolyZ)) (k : ℕ × ℕ) :
    lookupQ (p :: r) k = if p.1 = k then p.2 else lookupQ r k := rfl

lemma prim_lookupU : Primrec₂ lookupU :=
  (list_foldr fst (const [])
    (Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (snd.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp snd)).to₂).to₂

lemma prim_lookupQ : Primrec₂ lookupQ :=
  (list_foldr fst (const [])
    (Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (snd.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp snd)).to₂).to₂

lemma lookupU_eq_nil_of_not_mem (tbl : List (Var × UPolyZ)) (v : Var)
    (h : ∀ p ∈ tbl, p.1 ≠ v) : lookupU tbl v = [] := by
  induction tbl with
  | nil => rfl
  | cons a r ih =>
    rw [lookupU_cons, ite_eq_right (h a (by simp))]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

def evalDeltaU (l : BivList) (e f i j Du : ℕ) (uTbl : List (Var × UPolyZ)) : UPolyZ :=
  flatMapList (List.range (i + 1)) (fun a1 =>
    flatMapList (List.range (j + 1)) (fun b1 =>
      if a1 + b1 ≤ e ∧ (i - a1) + (j - b1) ≤ f then
        mulUZ (lookupU uTbl (false, a1, b1)) (lookupU uTbl (true, i - a1, j - b1))
      else [])) ++ [(-((Du : ℤ) * (Du : ℤ) * getC l (i, j)), 0)]

lemma prim_evalDeltaU :
    Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) =>
      evalDeltaU p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold evalDeltaU
  let P_e : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => p.2.1) := fst.comp snd
  let P_f : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => p.2.2.1) := fst.comp (snd.comp snd)
  let P_i : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  let P_j : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => p.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  let P_Du : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => p.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  let P_u : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => p.2.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have hinner : Primrec₂ (fun (q : (BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ)) × ℕ) (b1 : ℕ) =>
      if q.2 + b1 ≤ q.1.2.1 ∧ (q.1.2.2.2.1 - q.2) + (q.1.2.2.2.2.1 - b1) ≤ q.1.2.2.1 then
        mulUZ (lookupU q.1.2.2.2.2.2.2 (false, q.2, b1))
              (lookupU q.1.2.2.2.2.2.2 (true, q.1.2.2.2.1 - q.2, q.1.2.2.2.2.1 - b1))
      else []) := by
    have hcond : PrimrecPred (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ)) × ℕ) × ℕ =>
        r.1.2 + r.2 ≤ r.1.1.2.1 ∧ (r.1.1.2.2.2.1 - r.1.2) + (r.1.1.2.2.2.2.1 - r.2) ≤ r.1.1.2.2.1) :=
      PrimrecPred.and
        (Primrec.nat_le.comp (nat_add.comp (snd.comp fst) snd) (P_e.comp (fst.comp fst)))
        (Primrec.nat_le.comp
          (nat_add.comp
            (nat_sub.comp (P_i.comp (fst.comp fst)) (snd.comp fst))
            (nat_sub.comp (P_j.comp (fst.comp fst)) snd))
          (P_f.comp (fst.comp fst)))
    have hv1 : Primrec (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ)) × ℕ) × ℕ => (false, r.1.2, r.2)) :=
      (const false).pair ((snd.comp fst).pair snd)
    have hv2 : Primrec (fun r : ((BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ)) × ℕ) × ℕ =>
        (true, r.1.1.2.2.2.1 - r.1.2, r.1.1.2.2.2.2.1 - r.2)) :=
      (const true).pair
        ((nat_sub.comp (P_i.comp (fst.comp fst)) (snd.comp fst)).pair
         (nat_sub.comp (P_j.comp (fst.comp fst)) snd))
    have hmul := prim_mulUZ.comp
      (prim_lookupU.comp (P_u.comp (fst.comp fst)) hv1)
      (prim_lookupU.comp (P_u.comp (fst.comp fst)) hv2)
    exact (Primrec.ite hcond hmul (const [])).to₂
  have hmid : Primrec₂ (fun (p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ)) (a1 : ℕ) =>
      flatMapList (List.range (p.2.2.2.2.1 + 1)) (fun b1 =>
        if a1 + b1 ≤ p.2.1 ∧ (p.2.2.2.1 - a1) + (p.2.2.2.2.1 - b1) ≤ p.2.2.1 then
          mulUZ (lookupU p.2.2.2.2.2.2 (false, a1, b1))
                (lookupU p.2.2.2.2.2.2 (true, p.2.2.2.1 - a1, p.2.2.2.2.1 - b1))
        else [])) :=
    (prim_flatMapList (list_range.comp (succ.comp (P_j.comp fst))) hinner).to₂
  have hpart1 := prim_flatMapList (list_range.comp (succ.comp P_i)) hmid
  have hDuZ : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) => (p.2.2.2.2.2.1 : ℤ)) :=
    natCastIntP.comp P_Du
  have hpart2 : Primrec (fun p : BivList × ℕ × ℕ × ℕ × ℕ × ℕ × List (Var × UPolyZ) =>
      [(-((p.2.2.2.2.2.1 : ℤ) * (p.2.2.2.2.2.1 : ℤ) * getC p.1 (p.2.2.2.1, p.2.2.2.2.1)), 0)]) :=
    list_cons.comp
      ((negIntP.comp (mulIntP.comp (mulIntP.comp hDuZ hDuZ) (getP.comp fst (P_i.pair P_j)))).pair (const 0))
      (const [])
  exact list_append.comp hpart1 hpart2

private lemma evalUZ_flatMapList {α : Type*} (L : List α) (f : α → UPolyZ) :
    evalUZ (flatMapList L f) = (L.map (fun x => evalUZ (f x))).sum := by
  induction L with
  | nil => simp [evalUZ]
  | cons a r ih =>
    rw [flatMapList_cons, evalUZ_append, List.map_cons, List.sum_cons, ih]

private lemma map_evalUZ_flatMap_eq {α : Type*} (Du : ℕ) (u : VDom → Polynomial ℚ)
    (L : List α) (F : α → UPolyZ) (G : α → MPolyZ)
    (hFG : ∀ x ∈ L, Polynomial.map (Int.castRingHom ℚ) (evalUZ (F x)) =
      ((Du : ℚ) ^ 2) • MvPolynomial.aeval u (MvPolynomial.map (Int.castRingHom ℚ) (evalMZ (G x)))) :
    Polynomial.map (Int.castRingHom ℚ) (evalUZ (flatMapList L F)) =
      ((Du : ℚ) ^ 2) • MvPolynomial.aeval u (MvPolynomial.map (Int.castRingHom ℚ) (evalMZ (flatMapList L G))) := by
  induction L with
  | nil => simp [evalUZ, evalMZ]
  | cons a r ih =>
    rw [flatMapList_cons, flatMapList_cons, evalUZ_append, Polynomial.map_add,
      evalMZ_append, map_add, map_add, smul_add,
      hFG a (by simp), ih (fun x hx => hFG x (List.mem_cons_of_mem a hx))]

lemma map_evalUZ_evalDeltaU (l : BivList) (e f i j Du : ℕ) (hDu : 0 < Du)
    (uTbl : List (Var × UPolyZ)) :
    let R := MvPolynomial VDom ℚ
    let form := fun (b : Bool) (d : ℕ) =>
      ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
        (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
    let delta := form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
    let u : VDom → Polynomial ℚ := fun v =>
      ((Du : ℚ)⁻¹) • Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupU uTbl (fromVar v)))
    Polynomial.map (Int.castRingHom ℚ) (evalUZ (evalDeltaU l e f i j Du uTbl)) =
      ((Du : ℚ) ^ 2) • MvPolynomial.aeval u (delta.coeff (key (i, j))) := by
  classical
  intro R form delta u
  have hDuQ : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hDu)
  rw [← map_evalMZ_deltaCoeffMZ l e f i j]
  dsimp only [deltaCoeffMZ, evalDeltaU]
  rw [evalMZ_append, map_add, map_add, smul_add, evalUZ_append, Polynomial.map_add]
  have hpart1 :
      Polynomial.map (Int.castRingHom ℚ)
        (evalUZ (flatMapList (List.range (i + 1)) (fun a1 =>
          flatMapList (List.range (j + 1)) (fun b1 =>
            if a1 + b1 ≤ e ∧ (i - a1) + (j - b1) ≤ f then
              mulUZ (lookupU uTbl (false, a1, b1)) (lookupU uTbl (true, i - a1, j - b1))
            else [])))) =
      ((Du : ℚ) ^ 2) • MvPolynomial.aeval u
        (MvPolynomial.map (Int.castRingHom ℚ)
          (evalMZ (flatMapList (List.range (i + 1)) (fun a1 =>
            flatMapList (List.range (j + 1)) (fun b1 =>
              if a1 + b1 ≤ e ∧ (i - a1) + (j - b1) ≤ f then
                [(1, [(false, a1, b1), (true, i - a1, j - b1)])]
              else []))))) := by
    refine map_evalUZ_flatMap_eq Du u _ _ _ (fun a1 _ => map_evalUZ_flatMap_eq Du u _ _ _ (fun b1 _ => ?_))
    split_ifs
    · rw [evalUZ_mulUZ, Polynomial.map_mul]
      have hterm : evalMZ [(1, [(false, a1, b1), (true, i - a1, j - b1)])] =
          MvPolynomial.X (toVar (false, a1, b1)) * MvPolynomial.X (toVar (true, i - a1, j - b1)) := by
        simp [evalMZ, monomOf, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hterm, map_mul, map_X, map_X, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      dsimp only [u]
      rw [fromVar_toVar, fromVar_toVar, smul_mul_smul_comm, smul_smul]
      have h1 : (Du : ℚ) ^ 2 * ((Du : ℚ)⁻¹ * (Du : ℚ)⁻¹) = 1 := by field_simp [hDuQ]
      rw [h1, one_smul]
    · simp [evalUZ, evalMZ]
  have hpart2 :
      Polynomial.map (Int.castRingHom ℚ) (evalUZ [(-((Du : ℤ) * (Du : ℤ) * getC l (i, j)), 0)]) =
      ((Du : ℚ) ^ 2) • MvPolynomial.aeval u (MvPolynomial.map (Int.castRingHom ℚ) (evalMZ [(-getC l (i, j), [])])) := by
    simp [evalMZ, evalUZ, monomOf, Polynomial.smul_eq_C_mul, pow_two]
  rw [hpart1, hpart2]

lemma exists_UPolyZ_of_poly (q : Polynomial ℤ) : ∃ w : UPolyZ, evalUZ w = q := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rcases hp with ⟨w1, hw1⟩
    rcases hr with ⟨w2, hw2⟩
    exact ⟨w1 ++ w2, by rw [evalUZ_append, hw1, hw2]⟩
  | monomial n a =>
    refine ⟨[(a, n)], ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [evalUZ]

private lemma poly_map_zsmul (z : ℤ) (p : Polynomial ℤ) :
    Polynomial.map (Int.castRingHom ℚ) (z • p) = z • Polynomial.map (Int.castRingHom ℚ) p := by
  rw [zsmul_eq_mul, zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast]

lemma exists_common_den_poly {ι : Type*} (s : Finset ι) (c : ι → Polynomial ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s, ∃ g : Polynomial ℤ,
      Polynomial.map (Int.castRingHom ℚ) g = (N : ℚ) • c x := by
  classical
  have hone : ∀ p : Polynomial ℚ, ∃ N : ℕ, 0 < N ∧ ∃ g : Polynomial ℤ,
      Polynomial.map (Int.castRingHom ℚ) g = (N : ℚ) • p := by
    intro p
    induction p using Polynomial.induction_on' with
    | monomial n a =>
      refine ⟨a.den, a.pos, Polynomial.monomial n a.num, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.smul_monomial]
      congr 1
      change (a.num : ℚ) = (a.den : ℚ) * a
      rw [mul_comm, Rat.mul_den_eq_num]
    | add p q hp hq =>
      rcases hp with ⟨N1, hN1, g1, hg1⟩
      rcases hq with ⟨N2, hN2, g2, hg2⟩
      refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, (N2 : ℤ) • g1 + (N1 : ℤ) • g2, ?_⟩
      rw [Polynomial.map_add, poly_map_zsmul, poly_map_zsmul, hg1, hg2, smul_add]
      have h1 : (N2 : ℤ) • ((N1 : ℚ) • p) = ((N1 * N2 : ℕ) : ℚ) • p := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul, mul_comm]
      have h2 : (N1 : ℤ) • ((N2 : ℚ) • q) = ((N1 * N2 : ℕ) : ℚ) • q := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul]
      rw [h1, h2]
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.zero_lt_one, fun _ h => by simp at h⟩
  | insert a t ha ih =>
    rcases ih with ⟨N1, hN1, h1⟩
    rcases hone (c a) with ⟨N2, hN2, ga, hga⟩
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxt
    · refine ⟨(N1 : ℤ) • ga, ?_⟩
      rw [poly_map_zsmul, hga, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul]
    · rcases h1 x hxt with ⟨gx, hgx⟩
      refine ⟨(N2 : ℤ) • gx, ?_⟩
      rw [poly_map_zsmul, hgx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, Nat.cast_mul, mul_comm]

end Conjectures.CenterManuscripts.PlaneAbsoluteAux
