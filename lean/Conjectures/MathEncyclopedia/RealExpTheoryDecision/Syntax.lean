import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Reduction

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Syntax.lean
section
namespace OMA.TarskiH3

open FirstOrder FirstOrder.Language Encodable

abbrev L : Language := Language.orderedExpField

abbrev fAdd : L.Functions 2 := Sum.inl Ring.addFunc
abbrev fMul : L.Functions 2 := Sum.inl Ring.mulFunc
abbrev fNeg : L.Functions 1 := Sum.inl Ring.negFunc
abbrev fZero : L.Functions 0 := Sum.inl Ring.zeroFunc
abbrev fOne : L.Functions 0 := Sum.inl Ring.oneFunc
abbrev fExp : L.Functions 1 := Sum.inr (Sum.inl expFunc.exp)
abbrev rLe : L.Relations 2 := Sum.inr (Sum.inr leSymb)

inductive OTerm : Type
  | fvar (v : ℕ) : OTerm
  | bvar (k : ℕ) : OTerm
  | zero : OTerm
  | one : OTerm
  | neg (t : OTerm) : OTerm
  | exp (t : OTerm) : OTerm
  | add (t₁ t₂ : OTerm) : OTerm
  | mul (t₁ t₂ : OTerm) : OTerm
  deriving DecidableEq

inductive OForm : Type
  | bot : OForm
  | eq (t₁ t₂ : OTerm) : OForm
  | le (t₁ t₂ : OTerm) : OForm
  | imp (φ ψ : OForm) : OForm
  | all (k : ℕ) (φ : OForm) : OForm
  deriving DecidableEq

def OTerm.noBVar : OTerm → Bool
  | .fvar _ => true
  | .bvar _ => false
  | .zero => true
  | .one => true
  | .neg t => t.noBVar
  | .exp t => t.noBVar
  | .add t₁ t₂ => t₁.noBVar && t₂.noBVar
  | .mul t₁ t₂ => t₁.noBVar && t₂.noBVar

def OTerm.hasFVar (v : ℕ) : OTerm → Bool
  | .fvar w => decide (w = v)
  | .bvar _ => false
  | .zero => false
  | .one => false
  | .neg t => t.hasFVar v
  | .exp t => t.hasFVar v
  | .add t₁ t₂ => t₁.hasFVar v || t₂.hasFVar v
  | .mul t₁ t₂ => t₁.hasFVar v || t₂.hasFVar v

def OTerm.maxFVar : OTerm → ℕ
  | .fvar w => w + 1
  | .bvar _ => 0
  | .zero => 0
  | .one => 0
  | .neg t => t.maxFVar
  | .exp t => t.maxFVar
  | .add t₁ t₂ => max t₁.maxFVar t₂.maxFVar
  | .mul t₁ t₂ => max t₁.maxFVar t₂.maxFVar

lemma OTerm.hasFVar_eq_false_of_le (t : OTerm) {v : ℕ} (hv : t.maxFVar ≤ v) :
    t.hasFVar v = false := by
  induction t with
  | fvar w =>
    simp only [maxFVar] at hv
    simp [hasFVar, Nat.ne_of_lt (by omega : w < v)]
  | bvar _ | zero | one => rfl
  | neg t ih | exp t ih => exact ih hv
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp only [maxFVar, max_le_iff] at hv
    simp [hasFVar, ih₁ hv.1, ih₂ hv.2]

def OTerm.substB : OTerm → ℕ → OTerm → OTerm
  | .fvar v, _, _ => .fvar v
  | .bvar j, k, u => if j = k then u else .bvar j
  | .zero, _, _ => .zero
  | .one, _, _ => .one
  | .neg t, k, u => .neg (t.substB k u)
  | .exp t, k, u => .exp (t.substB k u)
  | .add t₁ t₂, k, u => .add (t₁.substB k u) (t₂.substB k u)
  | .mul t₁ t₂, k, u => .mul (t₁.substB k u) (t₂.substB k u)

def OTerm.bvarsSub (bound : List ℕ) : OTerm → Prop
  | .fvar _ => True
  | .bvar j => j ∈ bound
  | .zero => True
  | .one => True
  | .neg t => t.bvarsSub bound
  | .exp t => t.bvarsSub bound
  | .add t₁ t₂ => t₁.bvarsSub bound ∧ t₂.bvarsSub bound
  | .mul t₁ t₂ => t₁.bvarsSub bound ∧ t₂.bvarsSub bound

lemma OTerm.bvarsSub_nil_iff (t : OTerm) : t.bvarsSub [] ↔ t.noBVar = true := by
  induction t with
  | fvar _ | zero | one => simp [bvarsSub, noBVar]
  | bvar _ => simp [bvarsSub, noBVar]
  | neg t ih | exp t ih => simpa [bvarsSub, noBVar] using ih
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp [bvarsSub, noBVar, ih₁, ih₂]

lemma OTerm.bvarsSub_substB {t u : OTerm} {k : ℕ} {bound : List ℕ}
    (ht : t.bvarsSub (k :: bound)) (hu : u.noBVar = true) :
    (t.substB k u).bvarsSub bound := by
  have huB : ∀ b, u.bvarsSub b := by
    intro b
    clear ht
    induction u with
    | fvar _ | zero | one => trivial
    | bvar _ => simp [noBVar] at hu
    | neg t ih | exp t ih => exact ih hu
    | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
      simp only [noBVar, Bool.and_eq_true] at hu
      exact ⟨ih₁ hu.1, ih₂ hu.2⟩
  induction t with
  | fvar _ | zero | one => trivial
  | bvar j =>
    simp only [bvarsSub, List.mem_cons] at ht
    simp only [substB]
    split_ifs with h
    · exact huB bound
    · exact ht.resolve_left h
  | neg t ih | exp t ih => exact ih ht
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

def OTerm.isBounded (k : ℕ) : OTerm → Bool
  | .fvar _ => false
  | .bvar i => decide (i < k)
  | .zero => true
  | .one => true
  | .neg t => t.isBounded k
  | .exp t => t.isBounded k
  | .add t₁ t₂ => t₁.isBounded k && t₂.isBounded k
  | .mul t₁ t₂ => t₁.isBounded k && t₂.isBounded k

lemma OTerm.bvarsSub_range_of_isBounded {t : OTerm} {k : ℕ} (h : t.isBounded k = true) :
    t.bvarsSub (List.range k) := by
  induction t with
  | fvar _ => simp [isBounded] at h
  | bvar i => simp [isBounded, bvarsSub] at h ⊢; exact h
  | zero | one => trivial
  | neg t ih | exp t ih => exact ih h
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp only [isBounded, Bool.and_eq_true] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩

def OForm.size : OForm → ℕ
  | .bot => 1
  | .eq _ _ => 1
  | .le _ _ => 1
  | .imp φ ψ => 1 + φ.size + ψ.size
  | .all _ φ => 1 + φ.size

def OForm.hasFVar (v : ℕ) : OForm → Bool
  | .bot => false
  | .eq t₁ t₂ => t₁.hasFVar v || t₂.hasFVar v
  | .le t₁ t₂ => t₁.hasFVar v || t₂.hasFVar v
  | .imp φ ψ => φ.hasFVar v || ψ.hasFVar v
  | .all _ φ => φ.hasFVar v

def OForm.maxFVar : OForm → ℕ
  | .bot => 0
  | .eq t₁ t₂ => max t₁.maxFVar t₂.maxFVar
  | .le t₁ t₂ => max t₁.maxFVar t₂.maxFVar
  | .imp φ ψ => max φ.maxFVar ψ.maxFVar
  | .all _ φ => φ.maxFVar

lemma OForm.hasFVar_eq_false_of_le (φ : OForm) {v : ℕ} (hv : φ.maxFVar ≤ v) :
    φ.hasFVar v = false := by
  induction φ with
  | bot => rfl
  | eq t₁ t₂ | le t₁ t₂ =>
    simp only [maxFVar, max_le_iff] at hv
    simp [hasFVar, t₁.hasFVar_eq_false_of_le hv.1, t₂.hasFVar_eq_false_of_le hv.2]
  | imp φ ψ ih₁ ih₂ =>
    simp only [maxFVar, max_le_iff] at hv
    simp [hasFVar, ih₁ hv.1, ih₂ hv.2]
  | all _ φ ih => exact ih hv

def OForm.substB : OForm → ℕ → OTerm → OForm
  | .bot, _, _ => .bot
  | .eq t₁ t₂, k, u => .eq (t₁.substB k u) (t₂.substB k u)
  | .le t₁ t₂, k, u => .le (t₁.substB k u) (t₂.substB k u)
  | .imp φ ψ, k, u => .imp (φ.substB k u) (ψ.substB k u)
  | .all m φ, k, u => if m = k then .all m φ else .all m (φ.substB k u)

lemma OForm.size_substB (φ : OForm) (k : ℕ) (u : OTerm) : (φ.substB k u).size = φ.size := by
  induction φ with
  | bot | eq _ _ | le _ _ => rfl
  | imp φ ψ ih₁ ih₂ => simp [substB, size, ih₁, ih₂]
  | all m φ ih =>
    simp only [substB]
    split_ifs <;> simp [size, ih]

def OForm.closedAt (bound : List ℕ) : OForm → Prop
  | .bot => True
  | .eq t₁ t₂ => t₁.bvarsSub bound ∧ t₂.bvarsSub bound
  | .le t₁ t₂ => t₁.bvarsSub bound ∧ t₂.bvarsSub bound
  | .imp φ ψ => φ.closedAt bound ∧ ψ.closedAt bound
  | .all m φ => φ.closedAt (m :: bound)

lemma OForm.closedAt_mono {φ : OForm} {b₁ b₂ : List ℕ}
    (h : ∀ x, x ∈ b₁ → x ∈ b₂) (hc : φ.closedAt b₁) : φ.closedAt b₂ := by
  have hT : ∀ {t : OTerm} {a b : List ℕ}, (∀ x, x ∈ a → x ∈ b) → t.bvarsSub a → t.bvarsSub b := by
    intro t a b hab ht
    induction t with
    | fvar _ | zero | one => trivial
    | bvar j => exact hab j ht
    | neg t ih | exp t ih => exact ih ht
    | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  induction φ generalizing b₁ b₂ with
  | bot => trivial
  | eq t₁ t₂ | le t₁ t₂ => exact ⟨hT h hc.1, hT h hc.2⟩
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ h hc.1, ih₂ h hc.2⟩
  | all m φ ih =>
    apply ih _ hc
    intro x hx
    simp only [List.mem_cons] at hx ⊢
    exact hx.imp id (h x)

lemma OForm.closedAt_substB {φ : OForm} {k : ℕ} {u : OTerm} {bound : List ℕ}
    (hφ : φ.closedAt (k :: bound)) (hu : u.noBVar = true) :
    (φ.substB k u).closedAt bound := by
  induction φ generalizing bound with
  | bot => trivial
  | eq t₁ t₂ | le t₁ t₂ =>
    exact ⟨OTerm.bvarsSub_substB hφ.1 hu, OTerm.bvarsSub_substB hφ.2 hu⟩
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | all m φ ih =>
    simp only [substB]
    split_ifs with hmk
    · change φ.closedAt (m :: bound)
      refine closedAt_mono (fun x hx => ?_) hφ
      simp only [List.mem_cons] at hx ⊢
      rcases hx with h1 | h2 | hx
      · exact Or.inl h1
      · exact Or.inl (h2.trans hmk.symm)
      · exact Or.inr hx
    · refine ih (closedAt_mono (fun x hx => ?_) hφ)
      simp only [List.mem_cons] at hx ⊢
      tauto

def OForm.isBounded (k : ℕ) : OForm → Bool
  | .bot => true
  | .eq t₁ t₂ => t₁.isBounded k && t₂.isBounded k
  | .le t₁ t₂ => t₁.isBounded k && t₂.isBounded k
  | .imp φ ψ => φ.isBounded k && ψ.isBounded k
  | .all m φ => decide (m = k) && φ.isBounded (k + 1)

lemma OForm.closedAt_range_of_isBounded {φ : OForm} {k : ℕ} (h : φ.isBounded k = true) :
    φ.closedAt (List.range k) := by
  induction φ generalizing k with
  | bot => trivial
  | eq t₁ t₂ | le t₁ t₂ =>
    simp only [isBounded, Bool.and_eq_true] at h
    exact ⟨OTerm.bvarsSub_range_of_isBounded h.1, OTerm.bvarsSub_range_of_isBounded h.2⟩
  | imp φ ψ ih₁ ih₂ =>
    simp only [isBounded, Bool.and_eq_true] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all m φ ih =>
    simp only [isBounded, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hφ⟩
    change φ.closedAt (m :: List.range m)
    refine closedAt_mono (fun x hx => ?_) (ih hφ)
    simp only [List.mem_range, List.mem_cons] at hx ⊢
    omega

def OTerm.eval (M : Type*) [L.Structure M] (ρ σ : ℕ → M) : OTerm → M
  | .fvar v => ρ v
  | .bvar k => σ k
  | .zero => Structure.funMap (L := L) fZero Fin.elim0
  | .one => Structure.funMap (L := L) fOne Fin.elim0
  | .neg t => Structure.funMap (L := L) fNeg ![t.eval M ρ σ]
  | .exp t => Structure.funMap (L := L) fExp ![t.eval M ρ σ]
  | .add t₁ t₂ => Structure.funMap (L := L) fAdd ![t₁.eval M ρ σ, t₂.eval M ρ σ]
  | .mul t₁ t₂ => Structure.funMap (L := L) fMul ![t₁.eval M ρ σ, t₂.eval M ρ σ]

def OForm.Realize (M : Type*) [L.Structure M] (ρ σ : ℕ → M) : OForm → Prop
  | .bot => False
  | .eq t₁ t₂ => t₁.eval M ρ σ = t₂.eval M ρ σ
  | .le t₁ t₂ => Structure.RelMap (L := L) rLe ![t₁.eval M ρ σ, t₂.eval M ρ σ]
  | .imp φ ψ => φ.Realize M ρ σ → ψ.Realize M ρ σ
  | .all k φ => ∀ x : M, φ.Realize M ρ (Function.update σ k x)

lemma OTerm.eval_noBVar {M : Type*} [L.Structure M] (ρ σ₁ σ₂ : ℕ → M) {t : OTerm}
    (ht : t.noBVar = true) : t.eval M ρ σ₁ = t.eval M ρ σ₂ := by
  induction t with
  | fvar _ | zero | one => rfl
  | bvar _ => simp [noBVar] at ht
  | neg t ih | exp t ih => simp [eval, ih ht]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp only [noBVar, Bool.and_eq_true] at ht
    simp [eval, ih₁ ht.1, ih₂ ht.2]

lemma OTerm.eval_substB {M : Type*} [L.Structure M] (ρ σ : ℕ → M) {t u : OTerm} {k : ℕ}
    (_hu : u.noBVar = true) :
    (t.substB k u).eval M ρ σ = t.eval M ρ (Function.update σ k (u.eval M ρ σ)) := by
  induction t with
  | fvar _ | zero | one => rfl
  | bvar j =>
    simp only [substB]
    by_cases hjk : j = k
    · subst hjk; simp [eval]
    · simp [hjk, eval]
  | neg t ih | exp t ih => simp [substB, eval, ih]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ => simp [substB, eval, ih₁, ih₂]

lemma OForm.realize_substB {M : Type*} [L.Structure M] (ρ σ : ℕ → M) {φ : OForm} {u : OTerm}
    {k : ℕ} (hu : u.noBVar = true) :
    (φ.substB k u).Realize M ρ σ ↔ φ.Realize M ρ (Function.update σ k (u.eval M ρ σ)) := by
  induction φ generalizing σ with
  | bot => rfl
  | eq t₁ t₂ => simp [substB, Realize, OTerm.eval_substB _ _ hu]
  | le t₁ t₂ => simp [substB, Realize, OTerm.eval_substB _ _ hu]
  | imp φ ψ ih₁ ih₂ => simp [substB, Realize, ih₁, ih₂]
  | all m φ ih =>
    simp only [substB]
    split_ifs with hmk
    · subst hmk
      simp only [Realize, Function.update_idem]
    · simp only [Realize]
      constructor
      · intro h x
        have hx := (ih (Function.update σ m x)).mp (h x)
        rw [OTerm.eval_noBVar ρ (Function.update σ m x) σ hu,
          Function.update_comm hmk] at hx
        exact hx
      · intro h x
        apply (ih (Function.update σ m x)).mpr
        rw [OTerm.eval_noBVar ρ (Function.update σ m x) σ hu,
          Function.update_comm hmk]
        exact h x

lemma OTerm.eval_update_fvar {M : Type*} [L.Structure M] (ρ σ : ℕ → M) {t : OTerm} {v : ℕ}
    {x : M} (hv : t.hasFVar v = false) :
    t.eval M (Function.update ρ v x) σ = t.eval M ρ σ := by
  induction t with
  | fvar w =>
    simp only [hasFVar, decide_eq_false_iff_not] at hv
    simp [eval, Function.update_of_ne hv]
  | bvar _ | zero | one => rfl
  | neg t ih | exp t ih => simp [eval, ih hv]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp only [hasFVar, Bool.or_eq_false_iff] at hv
    simp [eval, ih₁ hv.1, ih₂ hv.2]

lemma OForm.realize_update_fvar {M : Type*} [L.Structure M] (ρ σ : ℕ → M) {φ : OForm} {v : ℕ}
    {x : M} (hv : φ.hasFVar v = false) :
    φ.Realize M (Function.update ρ v x) σ ↔ φ.Realize M ρ σ := by
  induction φ generalizing σ with
  | bot => rfl
  | eq t₁ t₂ | le t₁ t₂ =>
    simp only [hasFVar, Bool.or_eq_false_iff] at hv
    simp [Realize, OTerm.eval_update_fvar _ _ hv.1, OTerm.eval_update_fvar _ _ hv.2]
  | imp φ ψ ih₁ ih₂ =>
    simp only [hasFVar, Bool.or_eq_false_iff] at hv
    simp [Realize, ih₁ _ hv.1, ih₂ _ hv.2]
  | all m φ ih =>
    simp only [Realize]
    exact forall_congr' fun y => ih (Function.update σ m y) hv

def fromTerm {k : ℕ} : L.Term (Empty ⊕ Fin k) → OTerm
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .bvar i.val
  | .func f ts =>
    match f with
    | Sum.inl ringFunc.add => .add (fromTerm (ts 0)) (fromTerm (ts 1))
    | Sum.inl ringFunc.mul => .mul (fromTerm (ts 0)) (fromTerm (ts 1))
    | Sum.inl ringFunc.neg => .neg (fromTerm (ts 0))
    | Sum.inl ringFunc.zero => .zero
    | Sum.inl ringFunc.one => .one
    | Sum.inr (Sum.inl expFunc.exp) => .exp (fromTerm (ts 0))
    | Sum.inr (Sum.inr r) => Empty.elim r

def fromBF : ∀ {k : ℕ}, L.BoundedFormula Empty k → OForm
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .eq (fromTerm t₁) (fromTerm t₂)
  | _, .rel r ts =>
    match r with
    | Sum.inl r => Empty.elim r
    | Sum.inr (Sum.inl r) => Empty.elim r
    | Sum.inr (Sum.inr r) =>
      match r with
      | orderRel.le => .le (fromTerm (ts 0)) (fromTerm (ts 1))
  | _, .imp φ ψ => .imp (fromBF φ) (fromBF ψ)
  | k, .all φ => .all k (fromBF φ)

lemma fromTerm_isBounded {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    (fromTerm t).isBounded k = true := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · simp [fromTerm, OTerm.isBounded, i.isLt]
  | func f ts ih =>
    rcases f with f | (f | f)
    · cases f <;> simp [fromTerm, OTerm.isBounded, ih]
    · cases f; simp [fromTerm, OTerm.isBounded, ih]
    · exact Empty.elim f

lemma fromBF_isBounded {k : ℕ} (φ : L.BoundedFormula Empty k) :
    (fromBF φ).isBounded k = true := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [fromBF, OForm.isBounded, fromTerm_isBounded]
  | rel r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r; simp [fromBF, OForm.isBounded, fromTerm_isBounded]
  | imp φ ψ ih₁ ih₂ => simp [fromBF, OForm.isBounded, ih₁, ih₂]
  | all φ ih => simp [fromBF, OForm.isBounded, ih]

def toTerm {k : ℕ} : (t : OTerm) → t.isBounded k = true → L.Term (Empty ⊕ Fin k)
  | .fvar _, h => by simp [OTerm.isBounded] at h
  | .bvar i, h => .var (Sum.inr ⟨i, by simpa [OTerm.isBounded] using h⟩)
  | .zero, _ => .func fZero Fin.elim0
  | .one, _ => .func fOne Fin.elim0
  | .neg t, h => .func fNeg ![toTerm t h]
  | .exp t, h => .func fExp ![toTerm t h]
  | .add t₁ t₂, h =>
    .func fAdd ![toTerm t₁ (Bool.and_eq_true _ _ |>.mp h).1,
                 toTerm t₂ (Bool.and_eq_true _ _ |>.mp h).2]
  | .mul t₁ t₂, h =>
    .func fMul ![toTerm t₁ (Bool.and_eq_true _ _ |>.mp h).1,
                 toTerm t₂ (Bool.and_eq_true _ _ |>.mp h).2]

def toBF : ∀ {k : ℕ} (φ : OForm), φ.isBounded k = true → L.BoundedFormula Empty k
  | _, .bot, _ => .falsum
  | _, .eq t₁ t₂, h =>
    .equal (toTerm t₁ (Bool.and_eq_true _ _ |>.mp h).1)
           (toTerm t₂ (Bool.and_eq_true _ _ |>.mp h).2)
  | _, .le t₁ t₂, h =>
    .rel rLe ![toTerm t₁ (Bool.and_eq_true _ _ |>.mp h).1,
               toTerm t₂ (Bool.and_eq_true _ _ |>.mp h).2]
  | _, .imp φ ψ, h =>
    .imp (toBF φ (Bool.and_eq_true _ _ |>.mp h).1)
         (toBF ψ (Bool.and_eq_true _ _ |>.mp h).2)
  | _, .all _ φ, h =>
    .all (toBF φ (Bool.and_eq_true _ _ |>.mp h).2)

lemma fromTerm_toTerm {k : ℕ} (t : OTerm) (h : t.isBounded k = true) :
    fromTerm (toTerm t h) = t := by
  induction t with
  | fvar _ => simp [OTerm.isBounded] at h
  | bvar _ | zero | one => rfl
  | neg t ih => simp only [toTerm, fromTerm, fNeg, Ring.negFunc]; exact congrArg OTerm.neg (ih h)
  | exp t ih => simp only [toTerm, fromTerm, fExp]; exact congrArg OTerm.exp (ih h)
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [toTerm, fromTerm, fAdd, Ring.addFunc]
    exact congrArg₂ OTerm.add (ih₁ _) (ih₂ _)
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [toTerm, fromTerm, fMul, Ring.mulFunc]
    exact congrArg₂ OTerm.mul (ih₁ _) (ih₂ _)

lemma fromBF_toBF {k : ℕ} (φ : OForm) (h : φ.isBounded k = true) :
    fromBF (toBF φ h) = φ := by
  induction φ generalizing k with
  | bot => rfl
  | eq t₁ t₂ => simp [toBF, fromBF, fromTerm_toTerm]
  | le t₁ t₂ => simp [toBF, fromBF, rLe, leSymb, fromTerm_toTerm]
  | imp φ ψ ih₁ ih₂ => simp [toBF, fromBF, ih₁, ih₂]
  | all m φ ih =>
    have hm : m = k := by
      simp only [OForm.isBounded, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    subst hm
    simp [toBF, fromBF, ih]

lemma toTerm_fromTerm {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    toTerm (fromTerm t) (fromTerm_isBounded t) = t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · rfl
  | func f ts ih =>
    rcases f with f | (f | f)
    · cases f
      · simp only [fromTerm, toTerm]; congr 1; funext i; fin_cases i <;> simp [ih]
      · simp only [fromTerm, toTerm]; congr 1; funext i; fin_cases i <;> simp [ih]
      · simp only [fromTerm, toTerm]; congr 1; funext i; fin_cases i; simp [ih]
      · simp only [fromTerm, toTerm]; congr 1; funext i; exact Fin.elim0 i
      · simp only [fromTerm, toTerm]; congr 1; funext i; exact Fin.elim0 i
    · cases f
      simp only [fromTerm, toTerm]; congr 1; funext i; fin_cases i; simp [ih]
    · exact Empty.elim f

lemma toBF_fromBF {k : ℕ} (φ : L.BoundedFormula Empty k) :
    toBF (fromBF φ) (fromBF_isBounded φ) = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [fromBF, toBF, toTerm_fromTerm]
  | rel r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      simp only [fromBF, toBF]
      congr 1; funext i; fin_cases i <;> simp [toTerm_fromTerm]
  | imp φ ψ ih₁ ih₂ => simp [fromBF, toBF, ih₁, ih₂]
  | all φ ih => simp [fromBF, toBF, ih]

lemma fromTerm_eval {M : Type*} [L.Structure M] (ρ σ : ℕ → M) {k : ℕ}
    (xs : Fin k → M) (hσ : ∀ i : Fin k, σ i.val = xs i) (t : L.Term (Empty ⊕ Fin k)) :
    (fromTerm t).eval M ρ σ = t.realize (Sum.elim Empty.elim xs) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · simp [fromTerm, OTerm.eval, hσ i]
  | func f ts ih =>
    rcases f with f | (f | f)
    · cases f
      · simp only [fromTerm, OTerm.eval]
        congr 1; funext i; fin_cases i <;> simp [ih]
      · simp only [fromTerm, OTerm.eval]
        congr 1; funext i; fin_cases i <;> simp [ih]
      · simp only [fromTerm, OTerm.eval]
        congr 1; funext i; fin_cases i; simp [ih]
      · simp only [fromTerm, OTerm.eval]
        congr 1; funext i; exact Fin.elim0 i
      · simp only [fromTerm, OTerm.eval]
        congr 1; funext i; exact Fin.elim0 i
    · cases f
      simp only [fromTerm, OTerm.eval]
      congr 1; funext i; fin_cases i; simp [ih]
    · exact Empty.elim f

lemma fromBF_realize {M : Type*} [L.Structure M] (ρ σ : ℕ → M) {k : ℕ}
    (xs : Fin k → M) (hσ : ∀ i : Fin k, σ i.val = xs i) (φ : L.BoundedFormula Empty k) :
    (fromBF φ).Realize M ρ σ ↔ φ.Realize Empty.elim xs := by
  induction φ generalizing σ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [fromBF, OForm.Realize, BoundedFormula.Realize, fromTerm_eval ρ σ xs hσ]
  | rel r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      simp only [fromBF, OForm.Realize]
      have heq : ![(fromTerm (ts 0)).eval M ρ σ, (fromTerm (ts 1)).eval M ρ σ] =
          fun i => (ts i).realize (Sum.elim Empty.elim xs) := by
        funext i; fin_cases i <;> simp [fromTerm_eval ρ σ xs hσ]
      rw [heq]
      rfl
  | imp φ ψ ih₁ ih₂ =>
    simp [fromBF, OForm.Realize, BoundedFormula.realize_imp, ih₁ σ xs hσ, ih₂ σ xs hσ]
  | @all k φ ih =>
    simp only [fromBF, OForm.Realize, BoundedFormula.realize_all]
    refine forall_congr' fun x => ih (Function.update σ k x) (Fin.snoc xs x) fun i => ?_
    by_cases hi : i.val < k
    · have hne : i.val ≠ k := Nat.ne_of_lt hi
      have hcast : i = (⟨i.val, hi⟩ : Fin k).castSucc := rfl
      rw [Function.update_of_ne hne, hcast, Fin.snoc_castSucc]
      exact hσ ⟨i.val, hi⟩
    · have heq : i.val = k := by omega
      have hlast : i = Fin.last k := Fin.ext heq
      subst hlast
      simp

lemma fromSent_realize {M : Type*} [L.Structure M] (ρ σ : ℕ → M) (φ : L.Sentence) :
    (fromBF φ).Realize M ρ σ ↔ M ⊨ φ := by
  have h1 : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
  have h2 : (default : Fin 0 → M) = Fin.elim0 := funext fun i => Fin.elim0 i
  exact (fromBF_realize ρ σ Fin.elim0 (fun i => Fin.elim0 i) φ).trans (by
    change BoundedFormula.Realize φ Empty.elim Fin.elim0 ↔ BoundedFormula.Realize φ default default
    rw [h1, h2])

lemma toSent_realize {M : Type*} [L.Structure M] (ρ σ : ℕ → M) (φ : OForm)
    (h : φ.isBounded 0 = true) :
    M ⊨ (toBF φ h : L.Sentence) ↔ φ.Realize M ρ σ := by
  have := fromSent_realize (M := M) ρ σ (toBF φ h)
  rw [fromBF_toBF φ h] at this
  exact this.symm

end OMA.TarskiH3
end
