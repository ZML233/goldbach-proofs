import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
First-order language and ZFC set theory layer inside an arbitrary model,
mirroring the Challenge encoding by Elliot Glazer (Apache-2.0) and supporting
the Erdos 1170 construction adapted from dotcsv/ErdosProblems (MIT,
commit ba0cbda4909749d616c90f91430bfda26f9fc6f3, Copyright (c) 2026 DotCSV).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

abbrev L : FirstOrder.Language.{0, 0} :=
  ⟨(fun n => match n with | 0 => Bool | 1 => Bool | 2 => Unit | _ => Empty),
   (fun n => match n with | 2 => Unit | _ => Empty)⟩

abbrev Fm : Type := ∀ n : ℕ, L.BoundedFormula Empty n
abbrev Tm : Type := ∀ n : ℕ, L.Term (Empty ⊕ Fin n)

noncomputable def varT (ℓ : ℕ) : Tm :=
  letI := Classical.propDecidable
  fun n => if h : ℓ < n then .var (Sum.inr ⟨ℓ, h⟩) else .func (false : L.Functions 0) Fin.elim0

def empT : Tm := fun _ => .func (false : L.Functions 0) Fin.elim0
def omT : Tm := fun _ => .func (true : L.Functions 0) Fin.elim0
def powT (t : Tm) : Tm := fun n => .func (false : L.Functions 1) ![t n]
def unionT (t : Tm) : Tm := fun n => .func (true : L.Functions 1) ![t n]
def pairT (s t : Tm) : Tm := fun n => .func (Unit.unit : L.Functions 2) ![s n, t n]

def rel {k : ℕ} (s t : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  FirstOrder.Language.Relations.boundedFormula₂ (Unit.unit : L.Relations 2) s t

def memF (s t : Tm) : Fm := fun n => rel (s n) (t n)
def eqF (s t : Tm) : Fm := fun n => (s n).bdEqual (t n)
def andF (φ ψ : Fm) : Fm := fun n => φ n ⊓ ψ n
def orF (φ ψ : Fm) : Fm := fun n => φ n ⊔ ψ n
def impF (φ ψ : Fm) : Fm := fun n => (φ n).imp (ψ n)
def iffF (φ ψ : Fm) : Fm := fun n => (φ n).iff (ψ n)
def notF (φ : Fm) : Fm := fun n => (φ n).not
def allF (φ : ℕ → Fm) : Fm := fun n => (φ n (n + 1)).all
def exF (φ : ℕ → Fm) : Fm := fun n => (φ n (n + 1)).ex
noncomputable def allIn (t : Tm) (φ : ℕ → Fm) : Fm := allF fun x => impF (memF (varT x) t) (φ x)
noncomputable def exIn (t : Tm) (φ : ℕ → Fm) : Fm := exF fun x => andF (memF (varT x) t) (φ x)

def toSentence (φ : Fm) : L.Sentence := φ 0
noncomputable def subsetF (s t : Tm) : Fm := allF fun z => impF (memF (varT z) s) (memF (varT z) t)

noncomputable def axiomOfEmptyset : L.Sentence := toSentence <|
  allF fun x => notF (memF (varT x) empT)

noncomputable def axiomOfOrderedPairs : L.Sentence := toSentence <|
  allF fun x => allF fun y => allF fun z => allF fun w =>
    iffF (eqF (pairT (varT x) (varT y)) (pairT (varT z) (varT w)))
      (andF (eqF (varT x) (varT z)) (eqF (varT y) (varT w)))

noncomputable def axiomOfExtensionality : L.Sentence := toSentence <|
  allF fun x => allF fun y =>
    impF (allF fun z => iffF (memF (varT z) (varT x)) (memF (varT z) (varT y)))
      (eqF (varT x) (varT y))

noncomputable def axiomOfUnion : L.Sentence := toSentence <|
  allF fun u => allF fun x =>
    iffF (memF (varT x) (unionT (varT u)))
      (exF fun y => andF (memF (varT y) (varT u)) (memF (varT x) (varT y)))

noncomputable def axiomOfPowerset : L.Sentence := toSentence <|
  allF fun z => allF fun y =>
    iffF (memF (varT y) (powT (varT z)))
      (allF fun x => impF (memF (varT x) (varT y)) (memF (varT x) (varT z)))

noncomputable def ordF (a : ℕ) : Fm :=
  andF
    (andF
      (allF fun y => impF (memF (varT y) (varT a)) (allF fun z => impF (memF (varT z) (varT a))
        (orF (orF (eqF (varT y) (varT z)) (memF (varT y) (varT z))) (memF (varT z) (varT y)))))
      (allF fun y => impF (subsetF (varT y) (varT a)) (impF (notF (eqF (varT y) empT))
        (exF fun z => andF (memF (varT z) (varT y))
          (allF fun w => impF (memF (varT w) (varT y)) (notF (memF (varT w) (varT z))))))))
    (allF fun y => impF (memF (varT y) (varT a)) (subsetF (varT y) (varT a)))

noncomputable def axiomOfInfinity : L.Sentence := toSentence <|
  andF
    (andF
      (andF
        (memF empT omT)
        (allF fun x => impF (memF (varT x) omT)
          (exF fun y => andF (memF (varT y) omT) (memF (varT x) (varT y)))))
      (exF fun a => andF (ordF a) (eqF omT (varT a))))
    (allF fun a => impF (ordF a) (impF
      (andF (memF empT (varT a))
        (allF fun x => impF (memF (varT x) (varT a))
          (exF fun y => andF (memF (varT y) (varT a)) (memF (varT x) (varT y)))))
      (subsetF omT (varT a))))

noncomputable def axiomOfRegularity : L.Sentence := toSentence <|
  allF fun x => impF (notF (eqF (varT x) empT))
    (exF fun y => andF (memF (varT y) (varT x))
      (allF fun z => impF (memF (varT z) (varT x)) (notF (memF (varT z) (varT y)))))

noncomputable def zornsLemma : L.Sentence := toSentence <|
  allF fun x => impF (notF (eqF (varT x) empT)) (impF
    (allF fun y => impF
      (andF (subsetF (varT y) (varT x))
        (allF fun w₁ => allF fun w₂ =>
          impF (andF (memF (varT w₁) (varT y)) (memF (varT w₂) (varT y)))
            (orF (subsetF (varT w₁) (varT w₂)) (subsetF (varT w₂) (varT w₁)))))
      (memF (unionT (varT y)) (varT x)))
    (exF fun m => andF (memF (varT m) (varT x))
      (allF fun z => impF (memF (varT z) (varT x))
        (impF (subsetF (varT m) (varT z)) (eqF (varT m) (varT z))))))

def collectionAxiom (n : ℕ) (ψ : L.BoundedFormula Empty (n + 2)) : L.Sentence :=
  let v {k : ℕ} [NeZero k] (i : ℕ) : L.Term (Empty ⊕ Fin k) :=
    .var (Sum.inr (Fin.ofNat k i))
  let mem {k : ℕ} [NeZero k] (i j : ℕ) : L.BoundedFormula Empty k :=
    rel (v i) (v j)
  let existsValue : L.BoundedFormula Empty (n + 1) :=
    ((mem (n+1) n).imp (ψ.liftAt 1 n).ex).all
  let collects : L.BoundedFormula Empty (n + 2) :=
    ((mem (n+2) n).imp ((mem (n+3) (n+1)) ⊓ ψ.liftAt 2 n).ex).all
  let covers : L.BoundedFormula Empty (n + 2) :=
    ((mem (n+2) (n+1)).imp
      ((mem (n+3) n) ⊓ (((v (n+4)).bdEqual (v (n+2))) ⊓ ψ.liftAt 3 n).ex).ex).all
  FirstOrder.Language.BoundedFormula.alls (existsValue.imp (collects ⊓ covers).ex)

noncomputable def ZFC : L.Theory :=
  {axiomOfEmptyset, axiomOfOrderedPairs, axiomOfExtensionality, axiomOfUnion,
   axiomOfPowerset, axiomOfInfinity, axiomOfRegularity, zornsLemma} ∪
  ⋃ n : ℕ, Set.range (collectionAxiom n)

noncomputable def app (f x y : Tm) : Fm := memF (pairT x y) f

noncomputable def functionOn (f dom cod : Tm) : Fm := allIn dom fun i => exIn cod fun x =>
  andF (app f (varT i) (varT x))
    (allF fun y => impF (app f (varT i) (varT y)) (eqF (varT y) (varT x)))

noncomputable def injects (dom cod : Tm) : Fm := exF fun f =>
  andF (functionOn (varT f) dom cod) (allIn dom fun i => allIn dom fun j => allIn cod fun x =>
    impF (andF (app (varT f) (varT i) (varT x)) (app (varT f) (varT j) (varT x)))
      (eqF (varT i) (varT j)))

noncomputable def hartogs (a : Tm) (b : ℕ) : Fm := andF (ordF b)
  (andF (notF (injects (varT b) a)) (allIn (varT b) fun t => injects (varT t) a))

noncomputable def homogeneous (red : Bool) (R α κ : Tm) : Fm := exF fun f =>
  andF (functionOn (varT f) α κ)
    (allIn α fun i => allIn (varT i) fun j => allIn κ fun x => allIn κ fun y =>
      impF (andF (app (varT f) (varT j) (varT x)) (app (varT f) (varT i) (varT y)))
        (andF (memF (varT x) (varT y))
          (let edge := memF (pairT (varT x) (varT y)) R; if red then edge else notF edge)))

noncomputable def P : L.Sentence := toSentence (exF fun ω₁ => exF fun ω₂ =>
  andF (hartogs omT ω₁) (andF (hartogs (varT ω₁) ω₂)
    (allIn (varT ω₂) fun α => allF fun R =>
      orF (homogeneous true (varT R) (varT α) (varT ω₂))
          (homogeneous false (varT R) (varT α) (varT ω₂)))))

/-! ## Semantic primitives inside an arbitrary L-structure -/

section Primitives
universe u
variable {M : Type u} [L.Structure M]

def Mem (a b : M) : Prop :=
  Structure.RelMap (L := L) (Unit.unit : L.Relations 2) ![a, b]

def emp : M := Structure.funMap (L := L) (false : L.Functions 0) Fin.elim0
def om : M := Structure.funMap (L := L) (true : L.Functions 0) Fin.elim0
def pow (a : M) : M := Structure.funMap (L := L) (false : L.Functions 1) ![a]
def union (a : M) : M := Structure.funMap (L := L) (true : L.Functions 1) ![a]
def pair (a b : M) : M := Structure.funMap (L := L) (Unit.unit : L.Functions 2) ![a, b]

def Sub (a b : M) : Prop := ∀ z : M, Mem z a → Mem z b

def IsOrd (a : M) : Prop :=
  ((∀ y, Mem y a → ∀ z, Mem z a → (y = z ∨ Mem y z) ∨ Mem z y) ∧
   (∀ y, Sub y a → y ≠ emp → ∃ z, Mem z y ∧ ∀ w, Mem w y → ¬ Mem w z)) ∧
  (∀ y, Mem y a → Sub y a)

def App (f x y : M) : Prop := Mem (pair x y) f

def FuncOn (f dom cod : M) : Prop :=
  ∀ i, Mem i dom → ∃ x, Mem x cod ∧ App f i x ∧ ∀ y, App f i y → y = x

def InjOn_M (f dom cod : M) : Prop :=
  FuncOn f dom cod ∧
  ∀ i, Mem i dom → ∀ j, Mem j dom → ∀ x, Mem x cod → App f i x → App f j x → i = j

def Injects (dom cod : M) : Prop := ∃ f : M, InjOn_M f dom cod

def IsHartogs (a b : M) : Prop :=
  IsOrd b ∧ ¬ Injects b a ∧ ∀ t, Mem t b → Injects t a

def Homog (red : Bool) (R α κ : M) : Prop :=
  ∃ f : M, FuncOn f α κ ∧
    ∀ i, Mem i α → ∀ j, Mem j i → ∀ x, Mem x κ → ∀ y, Mem y κ →
      App f j x → App f i y → Mem x y ∧ (if red then Mem (pair x y) R else ¬ Mem (pair x y) R)

/-! ### Realization helpers -/

@[simp] lemma snoc_lt {α : Type*} {n ℓ : ℕ} (xs : Fin n → α) (a : α)
    (h : ℓ < n + 1) (hn : ℓ < n) :
    Fin.snoc (α := fun _ => α) xs a ⟨ℓ, h⟩ = xs ⟨ℓ, hn⟩ := by
  change Fin.snoc (α := fun _ => α) xs a (Fin.castSucc ⟨ℓ, hn⟩) = xs ⟨ℓ, hn⟩
  exact Fin.snoc_castSucc (α := fun _ => α) a xs ⟨ℓ, hn⟩

@[simp] lemma snoc_eq {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α)
    (h : n < n + 1) :
    Fin.snoc (α := fun _ => α) xs a ⟨n, h⟩ = a := by
  change Fin.snoc (α := fun _ => α) xs a (Fin.last n) = a
  exact Fin.snoc_last (α := fun _ => α) a xs

lemma snoc_get {α : Type*} {n ℓ : ℕ} (xs : Fin n → α) (a : α) (h : ℓ < n + 1) :
    Fin.snoc (α := fun _ => α) xs a ⟨ℓ, h⟩ = if hn : ℓ < n then xs ⟨ℓ, hn⟩ else a := by
  by_cases hn : ℓ < n
  · simp [snoc_lt xs a h hn, hn]
  · have he : ℓ = n := by omega
    subst he
    simp [hn]

@[simp] lemma realize_varT_lt {n ℓ : ℕ} (h : ℓ < n) (xs : Fin n → M) :
    (varT ℓ n).realize (Sum.elim Empty.elim xs) = xs ⟨ℓ, h⟩ := by
  simp [varT, h]

@[simp] lemma realize_empT {n : ℕ} (xs : Fin n → M) :
    (empT n).realize (Sum.elim Empty.elim xs) = emp := by
  simp [empT, emp]
  congr 1; funext i; exact i.elim0

@[simp] lemma realize_omT {n : ℕ} (xs : Fin n → M) :
    (omT n).realize (Sum.elim Empty.elim xs) = om := by
  simp [omT, om]
  congr 1; funext i; exact i.elim0

@[simp] lemma realize_powT {n : ℕ} (t : Tm) (xs : Fin n → M) :
    (powT t n).realize (Sum.elim Empty.elim xs) = pow ((t n).realize (Sum.elim Empty.elim xs)) := by
  simp [powT, pow]
  congr 1; funext i; fin_cases i; rfl

@[simp] lemma realize_unionT {n : ℕ} (t : Tm) (xs : Fin n → M) :
    (unionT t n).realize (Sum.elim Empty.elim xs) =
      union ((t n).realize (Sum.elim Empty.elim xs)) := by
  simp [unionT, union]
  congr 1; funext i; fin_cases i; rfl

@[simp] lemma realize_pairT {n : ℕ} (s t : Tm) (xs : Fin n → M) :
    (pairT s t n).realize (Sum.elim Empty.elim xs) =
      pair ((s n).realize (Sum.elim Empty.elim xs)) ((t n).realize (Sum.elim Empty.elim xs)) := by
  simp [pairT, pair]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] lemma realize_rel {k : ℕ} (s t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (rel s t).Realize Empty.elim xs ↔
      Mem (s.realize (Sum.elim Empty.elim xs)) (t.realize (Sum.elim Empty.elim xs)) := by
  unfold rel Mem Relations.boundedFormula₂ Relations.boundedFormula
  change Structure.RelMap (L := L) (Unit.unit : L.Relations 2)
      (fun i : Fin 2 => (![s, t] i).realize (Sum.elim Empty.elim xs)) ↔ _
  have heq : (fun i : Fin 2 => (![s, t] i).realize (Sum.elim Empty.elim xs)) =
      ![s.realize (Sum.elim Empty.elim xs), t.realize (Sum.elim Empty.elim xs)] := by
    funext i; fin_cases i <;> rfl
  rw [heq]

@[simp] lemma realize_memF {n : ℕ} (s t : Tm) (xs : Fin n → M) :
    (memF s t n).Realize Empty.elim xs ↔
      Mem ((s n).realize (Sum.elim Empty.elim xs)) ((t n).realize (Sum.elim Empty.elim xs)) :=
  realize_rel (s n) (t n) xs

@[simp] lemma realize_eqF {n : ℕ} (s t : Tm) (xs : Fin n → M) :
    (eqF s t n).Realize Empty.elim xs ↔
      (s n).realize (Sum.elim Empty.elim xs) = (t n).realize (Sum.elim Empty.elim xs) := by
  simp [eqF, BoundedFormula.realize_bdEqual]

@[simp] lemma realize_andF {n : ℕ} (φ ψ : Fm) (xs : Fin n → M) :
    (andF φ ψ n).Realize Empty.elim xs ↔
      (φ n).Realize Empty.elim xs ∧ (ψ n).Realize Empty.elim xs := by
  simp [andF]

@[simp] lemma realize_orF {n : ℕ} (φ ψ : Fm) (xs : Fin n → M) :
    (orF φ ψ n).Realize Empty.elim xs ↔
      (φ n).Realize Empty.elim xs ∨ (ψ n).Realize Empty.elim xs := by
  simp [orF]

@[simp] lemma realize_impF {n : ℕ} (φ ψ : Fm) (xs : Fin n → M) :
    (impF φ ψ n).Realize Empty.elim xs ↔
      ((φ n).Realize Empty.elim xs → (ψ n).Realize Empty.elim xs) := by
  simp [impF]

@[simp] lemma realize_iffF {n : ℕ} (φ ψ : Fm) (xs : Fin n → M) :
    (iffF φ ψ n).Realize Empty.elim xs ↔
      ((φ n).Realize Empty.elim xs ↔ (ψ n).Realize Empty.elim xs) := by
  simp [iffF]

@[simp] lemma realize_notF {n : ℕ} (φ : Fm) (xs : Fin n → M) :
    (notF φ n).Realize Empty.elim xs ↔ ¬ (φ n).Realize Empty.elim xs := by
  simp [notF]

@[simp] lemma realize_allF {n : ℕ} (φ : ℕ → Fm) (xs : Fin n → M) :
    (allF φ n).Realize Empty.elim xs ↔
      ∀ a : M, (φ n (n + 1)).Realize Empty.elim (Fin.snoc xs a) := by
  simp [allF]

@[simp] lemma realize_exF {n : ℕ} (φ : ℕ → Fm) (xs : Fin n → M) :
    (exF φ n).Realize Empty.elim xs ↔
      ∃ a : M, (φ n (n + 1)).Realize Empty.elim (Fin.snoc xs a) := by
  simp [exF]

@[simp] lemma realize_app {n : ℕ} (f x y : Tm) (xs : Fin n → M) :
    (app f x y n).Realize Empty.elim xs ↔
      App ((f n).realize (Sum.elim Empty.elim xs))
          ((x n).realize (Sum.elim Empty.elim xs))
          ((y n).realize (Sum.elim Empty.elim xs)) := by
  simp [app, App]

lemma realize_subsetF_var {n s t : ℕ} (hs : s < n) (ht : t < n) (xs : Fin n → M) :
    (subsetF (varT s) (varT t) n).Realize Empty.elim xs ↔ Sub (xs ⟨s, hs⟩) (xs ⟨t, ht⟩) := by
  unfold subsetF Sub
  simp only [realize_allF, realize_impF, realize_memF,
    realize_varT_lt (Nat.lt_succ_self n),
    realize_varT_lt (Nat.lt_succ_of_lt hs),
    realize_varT_lt (Nat.lt_succ_of_lt ht),
    snoc_eq, snoc_lt _ _ _ hs, snoc_lt _ _ _ ht]

lemma realize_subsetF_om_var {n t : ℕ} (ht : t < n) (xs : Fin n → M) :
    (subsetF omT (varT t) n).Realize Empty.elim xs ↔ Sub om (xs ⟨t, ht⟩) := by
  unfold subsetF Sub
  simp only [realize_allF, realize_impF, realize_memF, realize_omT,
    realize_varT_lt (Nat.lt_succ_self n),
    realize_varT_lt (Nat.lt_succ_of_lt ht),
    snoc_eq, snoc_lt _ _ _ ht]

lemma realize_ordF {n a : ℕ} (ha : a < n) (xs : Fin n → M) :
    (ordF a n).Realize Empty.elim xs ↔ IsOrd (xs ⟨a, ha⟩) := by
  unfold ordF IsOrd
  simp only [realize_andF, realize_allF, realize_impF, realize_orF, realize_notF,
    realize_exF, realize_memF, realize_eqF, realize_empT,
    realize_subsetF_var (show n + 1 < n + 2 by omega) (show a < n + 2 by omega),
    realize_subsetF_var (show n < n + 1 by omega) (show a < n + 1 by omega),
    realize_varT_lt (show a < n + 1 by omega),
    realize_varT_lt (show n < n + 1 by omega),
    realize_varT_lt (show a < n + 2 by omega),
    realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show n < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    snoc_lt _ _ _ ha,
    snoc_lt _ _ _ (show a < n + 1 by omega),
    snoc_lt _ _ _ (show n < n + 1 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_eq]

lemma realize_functionOn_var {n f d c : ℕ} (hf : f < n) (hd : d < n) (hc : c < n) (xs : Fin n → M) :
    (functionOn (varT f) (varT d) (varT c) n).Realize Empty.elim xs ↔
      FuncOn (xs ⟨f, hf⟩) (xs ⟨d, hd⟩) (xs ⟨c, hc⟩) := by
  unfold functionOn FuncOn allIn exIn
  simp only [realize_allF, realize_exF, realize_impF, realize_andF,
    realize_memF, realize_eqF, realize_app,
    realize_varT_lt (show d < n + 1 by omega),
    realize_varT_lt (show n < n + 1 by omega),
    realize_varT_lt (show f < n + 2 by omega),
    realize_varT_lt (show c < n + 2 by omega),
    realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show f < n + 3 by omega),
    realize_varT_lt (show n < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    snoc_lt _ _ _ hf, snoc_lt _ _ _ hd, snoc_lt _ _ _ hc,
    snoc_lt _ _ _ (show f < n + 1 by omega),
    snoc_lt _ _ _ (show c < n + 1 by omega),
    snoc_lt _ _ _ (show n < n + 1 by omega),
    snoc_lt _ _ _ (show f < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_eq]

lemma realize_functionOn_var_om {n f d : ℕ} (hf : f < n) (hd : d < n) (xs : Fin n → M) :
    (functionOn (varT f) (varT d) omT n).Realize Empty.elim xs ↔
      FuncOn (xs ⟨f, hf⟩) (xs ⟨d, hd⟩) om := by
  unfold functionOn FuncOn allIn exIn
  simp only [realize_allF, realize_exF, realize_impF, realize_andF,
    realize_memF, realize_eqF, realize_app, realize_omT,
    realize_varT_lt (show d < n + 1 by omega),
    realize_varT_lt (show n < n + 1 by omega),
    realize_varT_lt (show f < n + 2 by omega),
    realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show f < n + 3 by omega),
    realize_varT_lt (show n < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    snoc_lt _ _ _ hf, snoc_lt _ _ _ hd,
    snoc_lt _ _ _ (show f < n + 1 by omega),
    snoc_lt _ _ _ (show n < n + 1 by omega),
    snoc_lt _ _ _ (show f < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_eq]

lemma realize_injects_var {n d c : ℕ} (hd : d < n) (hc : c < n) (xs : Fin n → M) :
    (injects (varT d) (varT c) n).Realize Empty.elim xs ↔
      Injects (xs ⟨d, hd⟩) (xs ⟨c, hc⟩) := by
  unfold injects Injects InjOn_M
  simp only [realize_exF, realize_andF,
    realize_functionOn_var (show n < n + 1 by omega) (show d < n + 1 by omega)
      (show c < n + 1 by omega),
    snoc_lt _ _ _ hd, snoc_lt _ _ _ hc, snoc_eq]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  simp only [allIn, realize_allF, realize_impF, realize_andF, realize_memF,
    realize_eqF, realize_app,
    realize_varT_lt (show d < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show d < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    realize_varT_lt (show c < n + 4 by omega),
    realize_varT_lt (show n < n + 4 by omega),
    realize_varT_lt (show n + 1 < n + 4 by omega),
    realize_varT_lt (show n + 2 < n + 4 by omega),
    realize_varT_lt (show n + 3 < n + 4 by omega),
    snoc_lt _ _ _ hd, snoc_lt _ _ _ hc,
    snoc_lt _ _ _ (show d < n + 1 by omega),
    snoc_lt _ _ _ (show c < n + 1 by omega),
    snoc_lt _ _ _ (show d < n + 2 by omega),
    snoc_lt _ _ _ (show c < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 1 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
    snoc_lt _ _ _ (show c < n + 3 by omega),
    snoc_lt _ _ _ (show n < n + 3 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 3 by omega),
    snoc_lt _ _ _ (show n + 2 < n + 3 by omega),
    snoc_eq]
  simp only [and_imp]

lemma realize_injects_var_om {n d : ℕ} (hd : d < n) (xs : Fin n → M) :
    (injects (varT d) omT n).Realize Empty.elim xs ↔
      Injects (xs ⟨d, hd⟩) om := by
  unfold injects Injects InjOn_M
  simp only [realize_exF, realize_andF,
    realize_functionOn_var_om (show n < n + 1 by omega) (show d < n + 1 by omega),
    snoc_lt _ _ _ hd, snoc_eq]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  simp only [allIn, realize_allF, realize_impF, realize_andF, realize_memF,
    realize_eqF, realize_app, realize_omT,
    realize_varT_lt (show d < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show d < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    realize_varT_lt (show n < n + 4 by omega),
    realize_varT_lt (show n + 1 < n + 4 by omega),
    realize_varT_lt (show n + 2 < n + 4 by omega),
    realize_varT_lt (show n + 3 < n + 4 by omega),
    snoc_lt _ _ _ hd,
    snoc_lt _ _ _ (show d < n + 1 by omega),
    snoc_lt _ _ _ (show d < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 1 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 3 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 3 by omega),
    snoc_lt _ _ _ (show n + 2 < n + 3 by omega),
    snoc_eq]
  simp only [and_imp]

lemma realize_hartogs_var {n a b : ℕ} (ha : a < n) (hb : b < n) (xs : Fin n → M) :
    (hartogs (varT a) b n).Realize Empty.elim xs ↔ IsHartogs (xs ⟨a, ha⟩) (xs ⟨b, hb⟩) := by
  unfold hartogs IsHartogs allIn
  simp only [realize_andF, realize_notF, realize_allF, realize_impF, realize_memF,
    realize_ordF hb, realize_injects_var hb ha,
    realize_injects_var (show n < n + 1 by omega) (show a < n + 1 by omega),
    realize_varT_lt (show b < n + 1 by omega),
    realize_varT_lt (show n < n + 1 by omega),
    snoc_lt _ _ _ ha, snoc_lt _ _ _ hb, snoc_eq]

lemma realize_hartogs_om {n b : ℕ} (hb : b < n) (xs : Fin n → M) :
    (hartogs omT b n).Realize Empty.elim xs ↔ IsHartogs om (xs ⟨b, hb⟩) := by
  unfold hartogs IsHartogs allIn
  simp only [realize_andF, realize_notF, realize_allF, realize_impF, realize_memF,
    realize_ordF hb, realize_injects_var_om hb,
    realize_injects_var_om (show n < n + 1 by omega),
    realize_varT_lt (show b < n + 1 by omega),
    realize_varT_lt (show n < n + 1 by omega),
    snoc_lt _ _ _ hb, snoc_eq]

lemma realize_homogeneous_var {n r α κ : ℕ} (red : Bool)
    (hr : r < n) (hα : α < n) (hκ : κ < n) (xs : Fin n → M) :
    (homogeneous red (varT r) (varT α) (varT κ) n).Realize Empty.elim xs ↔
      Homog red (xs ⟨r, hr⟩) (xs ⟨α, hα⟩) (xs ⟨κ, hκ⟩) := by
  unfold homogeneous Homog
  simp only [realize_exF, realize_andF,
    realize_functionOn_var (show n < n + 1 by omega) (show α < n + 1 by omega)
      (show κ < n + 1 by omega),
    snoc_lt _ _ _ hα, snoc_lt _ _ _ hκ, snoc_eq]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  cases red <;>
  simp only [allIn, Bool.false_eq_true, ↓reduceIte,
    realize_allF, realize_impF, realize_andF, realize_notF,
    realize_memF, realize_pairT, realize_app,
    realize_varT_lt (show α < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    realize_varT_lt (show κ < n + 4 by omega),
    realize_varT_lt (show n + 3 < n + 4 by omega),
    realize_varT_lt (show κ < n + 5 by omega),
    realize_varT_lt (show r < n + 5 by omega),
    realize_varT_lt (show n < n + 5 by omega),
    realize_varT_lt (show n + 1 < n + 5 by omega),
    realize_varT_lt (show n + 2 < n + 5 by omega),
    realize_varT_lt (show n + 3 < n + 5 by omega),
    realize_varT_lt (show n + 4 < n + 5 by omega),
    snoc_lt _ _ _ hr, snoc_lt _ _ _ hα, snoc_lt _ _ _ hκ,
    snoc_lt _ _ _ (show r < n + 1 by omega),
    snoc_lt _ _ _ (show α < n + 1 by omega),
    snoc_lt _ _ _ (show κ < n + 1 by omega),
    snoc_lt _ _ _ (show n < n + 1 by omega),
    snoc_lt _ _ _ (show r < n + 2 by omega),
    snoc_lt _ _ _ (show κ < n + 2 by omega),
    snoc_lt _ _ _ (show n < n + 2 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
    snoc_lt _ _ _ (show r < n + 3 by omega),
    snoc_lt _ _ _ (show κ < n + 3 by omega),
    snoc_lt _ _ _ (show n < n + 3 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 3 by omega),
    snoc_lt _ _ _ (show n + 2 < n + 3 by omega),
    snoc_lt _ _ _ (show r < n + 4 by omega),
    snoc_lt _ _ _ (show n < n + 4 by omega),
    snoc_lt _ _ _ (show n + 1 < n + 4 by omega),
    snoc_lt _ _ _ (show n + 2 < n + 4 by omega),
    snoc_lt _ _ _ (show n + 3 < n + 4 by omega),
    snoc_lt _ _ _ (show κ < n + 4 by omega),
    snoc_eq, and_imp]

lemma realize_P_not_iff :
    M ⊨ P.not ↔
      ∀ ω₁ ω₂ : M, IsHartogs om ω₁ → IsHartogs ω₁ ω₂ →
        ∃ α : M, Mem α ω₂ ∧ ∃ R : M, ¬ Homog true R α ω₂ ∧ ¬ Homog false R α ω₂ := by
  have h0 : ∀ ω₁ ω₂ : M,
      ((andF (hartogs omT 0) (andF (hartogs (varT 0) 1)
        (allIn (varT 1) fun α => allF fun R =>
          orF (homogeneous true (varT R) (varT α) (varT 1))
              (homogeneous false (varT R) (varT α) (varT 1)))) 2).Realize Empty.elim
        (Fin.snoc (Fin.snoc default ω₁) ω₂)) ↔
      IsHartogs om ω₁ ∧ IsHartogs ω₁ ω₂ ∧
        ∀ α : M, Mem α ω₂ → ∀ R : M, Homog true R α ω₂ ∨ Homog false R α ω₂ := by
    intro ω₁ ω₂
    simp only [realize_andF,
      realize_hartogs_om (show (0:ℕ) < 2 by omega),
      realize_hartogs_var (show (0:ℕ) < 2 by omega) (show (1:ℕ) < 2 by omega),
      allIn, realize_allF, realize_impF, realize_orF, realize_memF,
      realize_homogeneous_var true (show (3:ℕ) < 4 by omega) (show (2:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega),
      realize_homogeneous_var false (show (3:ℕ) < 4 by omega) (show (2:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega),
      realize_varT_lt (show (1:ℕ) < 3 by omega),
      realize_varT_lt (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ _ (show (0:ℕ) < 1 by omega),
      snoc_lt _ _ _ (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ _ (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ _ (show (2:ℕ) < 3 by omega),
      snoc_eq]
  have hP : M ⊨ P ↔
      ∃ ω₁ ω₂ : M, IsHartogs om ω₁ ∧ IsHartogs ω₁ ω₂ ∧
        ∀ α : M, Mem α ω₂ → ∀ R : M, Homog true R α ω₂ ∨ Homog false R α ω₂ := by
    unfold P toSentence
    rw [Sentence.Realize, Formula.Realize]
    have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    rw [hdef]
    simp only [realize_exF]
    refine exists_congr fun ω₁ => exists_congr fun ω₂ => h0 ω₁ ω₂
  change M ⊨ P.not ↔ _
  rw [Sentence.realize_not, hP]
  push Not
  rfl

end Primitives

/-! ## Extracting ZFC axioms inside an arbitrary model M ⊨ ZFC -/

section Axioms
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

lemma realize_mem_ZFC (hM : M ⊨ ZFC) {φ : L.Sentence} (hφ : φ ∈ ZFC) : M ⊨ φ :=
  hM.realize_of_mem φ hφ

private lemma default_eq_elim : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _

lemma ax_emptyset (hM : M ⊨ ZFC) : ∀ x : M, ¬ Mem x emp := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfEmptyset ∈ ZFC)
  unfold axiomOfEmptyset toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simpa only [realize_allF, realize_notF, realize_memF, realize_empT,
    realize_varT_lt (show (0:ℕ) < 1 by omega), snoc_eq] using h

lemma ax_pair_inj (hM : M ⊨ ZFC) : ∀ x y z w : M, pair x y = pair z w ↔ x = z ∧ y = w := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfOrderedPairs ∈ ZFC)
  unfold axiomOfOrderedPairs toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  intro x y z w
  simp only [realize_allF] at h
  have := h x y z w
  simpa only [realize_iffF, realize_eqF, realize_andF, realize_pairT,
    realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
    realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega), snoc_lt _ _ _ (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 3 by omega), snoc_lt _ _ _ (show (1:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 3 by omega), snoc_lt _ _ _ (show (2:ℕ) < 3 by omega),
    snoc_eq] using this

lemma ax_ext (hM : M ⊨ ZFC) : ∀ x y : M, (∀ z : M, Mem z x ↔ Mem z y) → x = y := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfExtensionality ∈ ZFC)
  unfold axiomOfExtensionality toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simp only [realize_allF] at h
  intro x y hxy
  have := h x y
  simp only [realize_impF, realize_allF, realize_iffF, realize_memF, realize_eqF,
    realize_varT_lt (show (0:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega), snoc_lt _ _ _ (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 2 by omega), snoc_eq] at this
  exact this hxy

lemma ax_union (hM : M ⊨ ZFC) : ∀ u x : M, Mem x (union u) ↔ ∃ y : M, Mem y u ∧ Mem x y := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfUnion ∈ ZFC)
  unfold axiomOfUnion toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simp only [realize_allF] at h
  intro u x
  have := h u x
  simpa only [realize_iffF, realize_memF, realize_unionT, realize_exF, realize_andF,
    realize_varT_lt (show (0:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega), snoc_lt _ _ _ (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 2 by omega), snoc_eq] using this

lemma ax_pow (hM : M ⊨ ZFC) : ∀ z y : M, Mem y (pow z) ↔ Sub y z := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfPowerset ∈ ZFC)
  unfold axiomOfPowerset toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simp only [realize_allF] at h
  intro z y
  have := h z y
  simpa only [Sub, realize_iffF, realize_memF, realize_powT, realize_allF, realize_impF,
    realize_varT_lt (show (0:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega), snoc_lt _ _ _ (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 2 by omega), snoc_eq] using this

lemma ax_infinity (hM : M ⊨ ZFC) :
    ((Mem (emp : M) om ∧ ∀ x : M, Mem x om → ∃ y : M, Mem y om ∧ Mem x y) ∧ IsOrd (om : M)) ∧
    (∀ a : M, IsOrd a → (Mem emp a ∧ ∀ x : M, Mem x a → ∃ y : M, Mem y a ∧ Mem x y) → Sub om a) := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfInfinity ∈ ZFC)
  unfold axiomOfInfinity toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simp only [realize_andF, realize_memF, realize_empT, realize_omT, realize_allF,
    realize_impF, realize_exF, realize_eqF,
    realize_ordF (show (0:ℕ) < 1 by omega),
    realize_subsetF_om_var (show (0:ℕ) < 1 by omega),
    realize_varT_lt (show (0:ℕ) < 1 by omega),
    realize_varT_lt (show (0:ℕ) < 2 by omega),
    realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 2 by omega), snoc_eq] at h
  rcases h with ⟨⟨h0, ⟨a, ha, haeq⟩⟩, hmin⟩
  exact ⟨⟨h0, haeq ▸ ha⟩, fun a hoa hcl => hmin a hoa hcl⟩

lemma ax_regularity (hM : M ⊨ ZFC) :
    ∀ x : M, x ≠ emp → ∃ y : M, Mem y x ∧ ∀ z : M, Mem z x → ¬ Mem z y := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : axiomOfRegularity ∈ ZFC)
  unfold axiomOfRegularity toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simp only [realize_allF] at h
  intro x hx
  have := h x
  simp only [realize_impF, realize_notF, realize_eqF, realize_empT, realize_exF,
    realize_andF, realize_memF, realize_allF,
    realize_varT_lt (show (0:ℕ) < 1 by omega),
    realize_varT_lt (show (0:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega), snoc_lt _ _ _ (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 2 by omega), snoc_eq] at this
  exact this hx

lemma ax_zorn (hM : M ⊨ ZFC) :
    ∀ x : M, x ≠ emp →
      (∀ y : M, Sub y x →
        (∀ w₁ : M, Mem w₁ y → ∀ w₂ : M, Mem w₂ y → Sub w₁ w₂ ∨ Sub w₂ w₁) →
        Mem (union y) x) →
      ∃ m : M, Mem m x ∧ ∀ z : M, Mem z x → Sub m z → m = z := by
  have h := realize_mem_ZFC hM (by simp [ZFC] : zornsLemma ∈ ZFC)
  unfold zornsLemma toSentence at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  simp only [realize_allF, realize_impF, realize_notF, realize_eqF, realize_empT,
    realize_andF, realize_orF, realize_exF, realize_memF, realize_unionT,
    realize_subsetF_var (show (1:ℕ) < 2 by omega) (show (0:ℕ) < 2 by omega),
    realize_subsetF_var (show (2:ℕ) < 4 by omega) (show (3:ℕ) < 4 by omega),
    realize_subsetF_var (show (3:ℕ) < 4 by omega) (show (2:ℕ) < 4 by omega),
    realize_subsetF_var (show (1:ℕ) < 3 by omega) (show (2:ℕ) < 3 by omega),
    realize_varT_lt (show (0:ℕ) < 1 by omega),
    realize_varT_lt (show (0:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    realize_varT_lt (show (1:ℕ) < 4 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
    realize_varT_lt (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 1 by omega),
    snoc_lt _ _ _ (show (0:ℕ) < 2 by omega), snoc_lt _ _ _ (show (1:ℕ) < 2 by omega),
    snoc_lt _ _ _ (show (1:ℕ) < 3 by omega), snoc_lt _ _ _ (show (2:ℕ) < 3 by omega),
    snoc_eq] at h
  intro x hx hch
  exact h x hx fun y ⟨hy, htr⟩ => hch y hy fun w₁ hw₁ w₂ hw₂ => htr w₁ w₂ ⟨hw₁, hw₂⟩

lemma eq_emp_iff (hM : M ⊨ ZFC) (a : M) : a = emp ↔ ∀ z : M, ¬ Mem z a :=
  ⟨fun he => he ▸ ax_emptyset hM, fun h => ax_ext hM a emp fun z =>
    ⟨fun hz => (h z hz).elim, fun hz => (ax_emptyset hM z hz).elim⟩⟩

lemma sub_refl (a : M) : Sub a a := fun _ h => h
lemma sub_trans {a b c : M} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := fun z hz => h2 z (h1 z hz)
lemma sub_antisymm (hM : M ⊨ ZFC) {a b : M} (h1 : Sub a b) (h2 : Sub b a) : a = b :=
  ax_ext hM a b fun z => ⟨h1 z, h2 z⟩
lemma emp_sub (hM : M ⊨ ZFC) (a : M) : Sub emp a :=
  fun z hz => (ax_emptyset hM z hz).elim

/-! ### Collection, Separation, Replacement, Singleton -/

private lemma fin_ofNat_eq {k i : ℕ} [NeZero k] (h : i < k) :
    Fin.ofNat k i = ⟨i, h⟩ := by
  ext; exact Nat.mod_eq_of_lt h

lemma ax_collection (hM : M ⊨ ZFC) {n : ℕ} (ψ : L.BoundedFormula Empty (n + 2))
    (ps : Fin n → M) (A : M)
    (htot : ∀ x : M, Mem x A → ∃ y : M, ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y)) :
    ∃ B : M,
      (∀ x : M, Mem x A → ∃ y : M, Mem y B ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y)) ∧
      (∀ y : M, Mem y B → ∃ x : M, Mem x A ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y)) := by
  have hmem : collectionAxiom n ψ ∈ ZFC := by
    simp only [ZFC, Set.mem_union, Set.mem_iUnion, Set.mem_range]
    exact Or.inr ⟨n, ψ, rfl⟩
  have h := realize_mem_ZFC hM hmem
  change (collectionAxiom n ψ).Realize M at h
  unfold collectionAxiom at h
  rw [Sentence.Realize, Formula.Realize, default_eq_elim] at h
  dsimp only at h
  have hA : _ := (BoundedFormula.realize_alls (φ := _)).mp h (Fin.snoc ps A)
  rw [BoundedFormula.realize_imp] at hA
  have hlift : ∀ {d : ℕ} (xs : Fin (n + 2 + d) → M),
      (ψ.liftAt d n).Realize Empty.elim xs ↔
      ψ.Realize Empty.elim (xs ∘ fun i => if (i : ℕ) < n then Fin.castAdd d i else i.addNat d) :=
    fun xs => BoundedFormula.realize_liftAt (by omega : n ≤ n + 2)
  have hcomp1 : ∀ (x y : M),
      (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y) ∘
        (fun i : Fin (n + 2) => if (i : ℕ) < n then Fin.castAdd 1 i else i.addNat 1) =
      Fin.snoc (Fin.snoc ps x) y := by
    intro x y; funext i; simp only [Function.comp_apply]
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceIte]
      have hA_l : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps A) x) y ⟨i.1, by omega⟩ =
          ps ⟨i.1, hi⟩ := by
        rw [snoc_lt _ _ (show i.1 < n + 3 by omega) (show i.1 < n + 2 by omega),
            snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
            snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
      have hA_r : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) y ⟨i.1, by omega⟩ =
          ps ⟨i.1, hi⟩ := by
        rw [snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
            snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
      exact hA_l.trans hA_r.symm
    · by_cases h1 : i.1 = n
      · simp only [hi, ↓reduceIte]
        have hval : (i.addNat 1 : ℕ) = n + 1 := by simp [h1]
        rw [show i.addNat 1 = ⟨n + 1, by omega⟩ from Fin.ext hval,
            show i = ⟨n, by omega⟩ from Fin.ext h1,
            snoc_lt _ _ _ (by omega), snoc_eq, snoc_lt _ _ _ (by omega), snoc_eq]
      · simp only [hi, ↓reduceIte]
        have h2 : i.1 = n + 1 := by omega
        rw [show i.addNat 1 = ⟨n + 2, by omega⟩ from Fin.ext (by simp [h2]),
            show i = ⟨n + 1, by omega⟩ from Fin.ext h2,
            snoc_eq, snoc_eq]
  have hcomp2 : ∀ (B x y : M),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) x) y) ∘
        (fun i : Fin (n + 2) => if (i : ℕ) < n then Fin.castAdd 2 i else i.addNat 2) =
      Fin.snoc (Fin.snoc ps x) y := by
    intro B x y; funext i; simp only [Function.comp_apply]
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceIte]
      have hA_l : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) x) y ⟨i.1, by omega⟩ =
          ps ⟨i.1, hi⟩ := by
        rw [snoc_lt _ _ (show i.1 < n + 4 by omega) (show i.1 < n + 3 by omega),
            snoc_lt _ _ (show i.1 < n + 3 by omega) (show i.1 < n + 2 by omega),
            snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
            snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
      have hA_r : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) y ⟨i.1, by omega⟩ =
          ps ⟨i.1, hi⟩ := by
        rw [snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
            snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
      exact hA_l.trans hA_r.symm
    · by_cases h1 : i.1 = n
      · simp only [hi, ↓reduceIte]
        rw [show i.addNat 2 = ⟨n + 2, by omega⟩ from Fin.ext (by simp [h1]),
            show i = ⟨n, by omega⟩ from Fin.ext h1,
            snoc_lt _ _ _ (by omega), snoc_eq, snoc_lt _ _ _ (by omega), snoc_eq]
      · simp only [hi, ↓reduceIte]
        have h2 : i.1 = n + 1 := by omega
        rw [show i.addNat 2 = ⟨n + 3, by omega⟩ from Fin.ext (by simp [h2]),
            show i = ⟨n + 1, by omega⟩ from Fin.ext h2,
            snoc_eq, snoc_eq]
  have hcomp3 : ∀ (B y x y' : M),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y) x) y') ∘
        (fun i : Fin (n + 2) => if (i : ℕ) < n then Fin.castAdd 3 i else i.addNat 3) =
      Fin.snoc (Fin.snoc ps x) y' := by
    intro B y x y'; funext i; simp only [Function.comp_apply]
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceIte]
      have hA_l : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y) x) y' ⟨i.1, by omega⟩ =
          ps ⟨i.1, hi⟩ := by
        rw [snoc_lt _ _ (show i.1 < n + 5 by omega) (show i.1 < n + 4 by omega),
            snoc_lt _ _ (show i.1 < n + 4 by omega) (show i.1 < n + 3 by omega),
            snoc_lt _ _ (show i.1 < n + 3 by omega) (show i.1 < n + 2 by omega),
            snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
            snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
      have hA_r : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) y' ⟨i.1, by omega⟩ =
          ps ⟨i.1, hi⟩ := by
        rw [snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
            snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
      exact hA_l.trans hA_r.symm
    · by_cases h1 : i.1 = n
      · simp only [hi, ↓reduceIte]
        rw [show i.addNat 3 = ⟨n + 3, by omega⟩ from Fin.ext (by simp [h1]),
            show i = ⟨n, by omega⟩ from Fin.ext h1,
            snoc_lt _ _ _ (by omega), snoc_eq, snoc_lt _ _ _ (by omega), snoc_eq]
      · simp only [hi, ↓reduceIte]
        have h2 : i.1 = n + 1 := by omega
        rw [show i.addNat 3 = ⟨n + 4, by omega⟩ from Fin.ext (by simp [h2]),
            show i = ⟨n + 1, by omega⟩ from Fin.ext h2,
            snoc_eq, snoc_eq]
  have hex : ∀ x : M, Mem x A → ∃ y : M, (ψ.liftAt 1 n).Realize Empty.elim
      (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y) := by
    intro x hx
    obtain ⟨y, hy⟩ := htot x hx
    exact ⟨y, by rw [hlift, hcomp1]; exact hy⟩
  have hres := hA (by
    rw [BoundedFormula.realize_all]
    intro x
    rw [BoundedFormula.realize_imp, realize_rel, BoundedFormula.realize_ex]
    simp only [Term.realize_var, Sum.elim_inr,
      fin_ofNat_eq (show n + 1 < n + 2 by omega),
      fin_ofNat_eq (show n < n + 2 by omega),
      snoc_eq, snoc_lt _ _ _ (show n < n + 1 by omega)]
    exact hex x)
  rw [BoundedFormula.realize_ex] at hres
  obtain ⟨B, hB⟩ := hres
  rw [BoundedFormula.realize_inf] at hB
  refine ⟨B, ?_, ?_⟩
  · intro x hx
    have hc := hB.1
    rw [BoundedFormula.realize_all] at hc
    have hcx := hc x
    rw [BoundedFormula.realize_imp, realize_rel, BoundedFormula.realize_ex] at hcx
    simp only [Term.realize_var, Sum.elim_inr,
      fin_ofNat_eq (show n + 2 < n + 3 by omega),
      fin_ofNat_eq (show n < n + 3 by omega),
      snoc_eq, snoc_lt _ _ _ (show n < n + 2 by omega),
      snoc_lt _ _ _ (show n < n + 1 by omega)] at hcx
    obtain ⟨y, hy⟩ := hcx hx
    rw [BoundedFormula.realize_inf, realize_rel, hlift, hcomp2] at hy
    simp only [Term.realize_var, Sum.elim_inr,
      fin_ofNat_eq (show n + 3 < n + 4 by omega),
      fin_ofNat_eq (show n + 1 < n + 4 by omega),
      snoc_eq, snoc_lt _ _ _ (show n + 1 < n + 3 by omega),
      snoc_lt _ _ _ (show n + 1 < n + 2 by omega)] at hy
    exact ⟨y, hy.1, hy.2⟩
  · intro y hy
    have hv := hB.2
    rw [BoundedFormula.realize_all] at hv
    have hvy := hv y
    rw [BoundedFormula.realize_imp, realize_rel, BoundedFormula.realize_ex] at hvy
    simp only [Term.realize_var, Sum.elim_inr,
      fin_ofNat_eq (show n + 2 < n + 3 by omega),
      fin_ofNat_eq (show n + 1 < n + 3 by omega),
      snoc_eq, snoc_lt _ _ _ (show n + 1 < n + 2 by omega)] at hvy
    obtain ⟨x, hx⟩ := hvy hy
    rw [BoundedFormula.realize_inf, realize_rel, BoundedFormula.realize_ex] at hx
    simp only [Term.realize_var, Sum.elim_inr,
      fin_ofNat_eq (show n + 3 < n + 4 by omega),
      fin_ofNat_eq (show n < n + 4 by omega),
      snoc_eq, snoc_lt _ _ _ (show n < n + 3 by omega),
      snoc_lt _ _ _ (show n < n + 2 by omega),
      snoc_lt _ _ _ (show n < n + 1 by omega)] at hx
    obtain ⟨y', hy'⟩ := hx.2
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, hlift, hcomp3] at hy'
    simp only [Term.realize_var, Sum.elim_inr,
      fin_ofNat_eq (show n + 4 < n + 5 by omega),
      fin_ofNat_eq (show n + 2 < n + 5 by omega),
      snoc_eq, snoc_lt _ _ _ (show n + 2 < n + 4 by omega),
      snoc_lt _ _ _ (show n + 2 < n + 3 by omega)] at hy'
    exact ⟨x, hx.1, hy'.1 ▸ hy'.2⟩

/-- Separation from any L-formula φ of depth n + 1 (parameters 0..n-1, element n). -/
lemma sep_exists (hM : M ⊨ ZFC) {n : ℕ} (φ : L.BoundedFormula Empty (n + 1))
    (ps : Fin n → M) (A : M) :
    ∃ B : M, ∀ x : M, Mem x B ↔ Mem x A ∧ φ.Realize Empty.elim (Fin.snoc ps x) := by
  by_cases hne : ∃ x₀ : M, Mem x₀ A ∧ φ.Realize Empty.elim (Fin.snoc ps x₀)
  · obtain ⟨x₀, hx₀A, hx₀φ⟩ := hne
    let φ' : L.BoundedFormula Empty (n + 3) := (φ.liftAt 1 n).liftAt 1 (n + 2)
    let ψ : L.BoundedFormula Empty (n + 3) :=
      (φ' ⊓ (Term.var (Sum.inr ⟨n + 2, by omega⟩)).bdEqual (Term.var (Sum.inr ⟨n + 1, by omega⟩))) ⊔
      (φ'.not ⊓ (Term.var (Sum.inr ⟨n + 2, by omega⟩)).bdEqual (Term.var (Sum.inr ⟨n, by omega⟩)))
    have hψ : ∀ x y : M,
        ψ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ps x₀) x) y) ↔
        (φ.Realize Empty.elim (Fin.snoc ps x) ∧ y = x) ∨
        (¬ φ.Realize Empty.elim (Fin.snoc ps x) ∧ y = x₀) := by
      intro x y
      have hφ' : φ'.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ps x₀) x) y) ↔
          φ.Realize Empty.elim (Fin.snoc ps x) := by
        simp only [φ', BoundedFormula.realize_liftAt (by omega : n + 2 ≤ n + 2),
          BoundedFormula.realize_liftAt (by omega : n ≤ n + 1)]
        refine Iff.of_eq (congrArg (φ.Realize Empty.elim) ?_)
        funext i; simp only [Function.comp_apply]
        by_cases hi : i.1 < n
        · have h1 : (if i.1 < n then Fin.castAdd 1 i else i.addNat 1) = ⟨i.1, show i.1 < n + 2 by omega⟩ := by
            ext; simp [hi]
          rw [h1]
          have h2 : i.1 < n + 2 := by omega
          simp only [h2, ↓reduceIte]
          have hA_l : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps x₀) x) y ⟨i.1, by omega⟩ =
              ps ⟨i.1, hi⟩ := by
            rw [snoc_lt _ _ (show i.1 < n + 3 by omega) (show i.1 < n + 2 by omega),
                snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
                snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
          have hA_r : Fin.snoc (α := fun _ => M) ps x i = ps ⟨i.1, hi⟩ :=
            snoc_lt _ _ i.2 hi
          exact hA_l.trans hA_r.symm
        · have he : i.1 = n := by omega
          have h1 : (if i.1 < n then Fin.castAdd 1 i else i.addNat 1) = ⟨n + 1, show n + 1 < n + 2 by omega⟩ := by
            ext; simp [he]
          rw [h1]
          have h2 : n + 1 < n + 2 := by omega
          simp only [h2, ↓reduceIte]
          have hA_l : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps x₀) x) y ⟨n + 1, by omega⟩ = x := by
            rw [snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega), snoc_eq]
          have hA_r : Fin.snoc (α := fun _ => M) ps x i = x := by
            have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext he
            rw [this, snoc_eq]
          exact hA_l.trans hA_r.symm
      simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, hφ',
        Term.realize_var, Sum.elim_inr,
        snoc_eq, snoc_lt _ _ _ (show n + 1 < n + 2 by omega),
        snoc_lt _ _ _ (show n < n + 2 by omega),
        snoc_lt _ _ _ (show n < n + 1 by omega)]
    obtain ⟨B, hcol, hcov⟩ := ax_collection hM ψ (Fin.snoc ps x₀) A fun x _ => by
      by_cases hx : φ.Realize Empty.elim (Fin.snoc ps x)
      · exact ⟨x, (hψ x x).mpr (Or.inl ⟨hx, rfl⟩)⟩
      · exact ⟨x₀, (hψ x x₀).mpr (Or.inr ⟨hx, rfl⟩)⟩
    refine ⟨B, fun z => ⟨fun hz => ?_, fun ⟨hzA, hzφ⟩ => ?_⟩⟩
    · obtain ⟨x, hxA, hxψ⟩ := hcov z hz
      rcases (hψ x z).mp hxψ with ⟨hxφ, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hxA, hxφ⟩
      · exact ⟨hx₀A, hx₀φ⟩
    · obtain ⟨y, hyB, hyψ⟩ := hcol z hzA
      rcases (hψ z y).mp hyψ with ⟨_, rfl⟩ | ⟨hn, _⟩
      · exact hyB
      · exact (hn hzφ).elim
  · refine ⟨emp, fun x => ⟨fun hx => (ax_emptyset hM x hx).elim, fun h => (hne ⟨x, h⟩).elim⟩⟩

/-- Replacement from any L-formula ψ of depth n + 2 (parameters 0..n-1, input n, output n+1). -/
lemma repl_exists (hM : M ⊨ ZFC) {n : ℕ} (ψ : L.BoundedFormula Empty (n + 2))
    (ps : Fin n → M) (A : M)
    (hfun : ∀ x : M, Mem x A → ∃! y : M, ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y)) :
    ∃ B : M, ∀ y : M, Mem y B ↔ ∃ x : M, Mem x A ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) := by
  obtain ⟨B, hcol, hcov⟩ := ax_collection hM ψ ps A fun x hx => (hfun x hx).exists
  refine ⟨B, fun y => ⟨hcov y, fun ⟨x, hxA, hxy⟩ => ?_⟩⟩
  obtain ⟨y', hy'B, hxy'⟩ := hcol x hxA
  exact (hfun x hxA).unique hxy' hxy ▸ hy'B

/-- Helper to use sep_exists with an Fm. -/
lemma sep_Fm (hM : M ⊨ ZFC) {n : ℕ} (φ : Fm) (ps : Fin n → M) (A : M)
    (Q : M → Prop) (hQ : ∀ x : M, (φ (n + 1)).Realize Empty.elim (Fin.snoc ps x) ↔ Q x) :
    ∃ B : M, ∀ x : M, Mem x B ↔ Mem x A ∧ Q x := by
  obtain ⟨B, hB⟩ := sep_exists hM (φ (n + 1)) ps A
  exact ⟨B, fun x => (hB x).trans (and_congr_right fun _ => hQ x)⟩

/-- Helper to use repl_exists with an Fm. -/
lemma repl_Fm (hM : M ⊨ ZFC) {n : ℕ} (ψ : Fm) (ps : Fin n → M) (A : M)
    (R : M → M → Prop)
    (hR : ∀ x y : M, (ψ (n + 2)).Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) ↔ R x y)
    (hfun : ∀ x : M, Mem x A → ∃! y : M, R x y) :
    ∃ B : M, ∀ y : M, Mem y B ↔ ∃ x : M, Mem x A ∧ R x y := by
  obtain ⟨B, hB⟩ := repl_exists hM (ψ (n + 2)) ps A fun x hx => by
    obtain ⟨y, hy, hu⟩ := hfun x hx
    exact ⟨y, (hR x y).mpr hy, fun y' hy' => hu y' ((hR x y').mp hy')⟩
  exact ⟨B, fun y => (hB y).trans (exists_congr fun x => and_congr_right fun _ => hR x y)⟩

lemma singleton_exists (hM : M ⊨ ZFC) (a : M) : ∃ s : M, ∀ z : M, Mem z s ↔ z = a := by
  obtain ⟨B, hB⟩ := repl_Fm hM (eqF (varT 2) (varT 0)) ![a] (pow emp) (fun _ y => y = a)
    (fun x y => by simp [snoc_lt _ _ _ (show (0:ℕ) < 1 by omega), snoc_lt _ _ _ (show (0:ℕ) < 2 by omega)])
    (fun _ _ => ⟨a, rfl, fun _ hy => hy⟩)
  refine ⟨B, fun z => (hB z).trans ⟨fun ⟨_, _, hz⟩ => hz, fun hz =>
    ⟨emp, (ax_pow hM emp emp).mpr (emp_sub hM emp), hz⟩⟩⟩

lemma not_mem_self (hM : M ⊨ ZFC) (a : M) : ¬ Mem a a := by
  intro ha
  obtain ⟨s, hs⟩ := singleton_exists hM a
  have hne : s ≠ emp := fun h => ax_emptyset hM a (h ▸ (hs a).mpr rfl)
  obtain ⟨y, hy, hmin⟩ := ax_regularity hM s hne
  have hya : y = a := (hs y).mp hy
  subst hya
  exact hmin y ((hs y).mpr rfl) ha

lemma not_mem_two_cycle (hM : M ⊨ ZFC) (a b : M) : ¬ (Mem a b ∧ Mem b a) := by
  rintro ⟨hab, hba⟩
  obtain ⟨B, hB⟩ := repl_Fm hM
    (orF (andF (eqF (varT 2) empT) (eqF (varT 3) (varT 0)))
         (andF (notF (eqF (varT 2) empT)) (eqF (varT 3) (varT 1))))
    ![a, b] (pow (pow emp))
    (fun x y => (x = emp ∧ y = a) ∨ (x ≠ emp ∧ y = b))
    (fun x y => by
      simp [show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ _ (show (0:ℕ) < 2 by omega), snoc_lt _ _ _ (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ _ (show (1:ℕ) < 2 by omega), snoc_lt _ _ _ (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ _ (show (2:ℕ) < 3 by omega)])
    (fun x _ => by
      by_cases hx : x = emp
      · exact ⟨a, Or.inl ⟨hx, rfl⟩, fun y hy => hy.elim And.right (fun h => (h.1 hx).elim)⟩
      · exact ⟨b, Or.inr ⟨hx, rfl⟩, fun y hy => hy.elim (fun h => (hx h.1).elim) And.right⟩)
  have hmem : ∀ z : M, Mem z B ↔ z = a ∨ z = b := by
    intro z; rw [hB]; constructor
    · rintro ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨emp, (ax_pow hM (pow emp) emp).mpr (emp_sub hM (pow emp)), Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨pow emp, (ax_pow hM (pow emp) (pow emp)).mpr (sub_refl _), Or.inr ⟨?_, rfl⟩⟩
        intro he
        have hmem_pe : Mem (emp : M) (pow emp) := (ax_pow hM emp emp).mpr (emp_sub hM emp)
        rw [he] at hmem_pe
        exact ax_emptyset hM emp hmem_pe
  have hne : B ≠ emp := fun h => ax_emptyset hM a (h ▸ (hmem a).mpr (Or.inl rfl))
  obtain ⟨y, hy, hmin⟩ := ax_regularity hM B hne
  rcases (hmem y).mp hy with rfl | rfl
  · exact hmin b ((hmem b).mpr (Or.inr rfl)) hba
  · exact hmin a ((hmem a).mpr (Or.inl rfl)) hab

end Axioms

end Erdos1170V2
