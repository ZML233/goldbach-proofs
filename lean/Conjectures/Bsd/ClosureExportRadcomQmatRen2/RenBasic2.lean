import Mathlib
import Conjectures.Bsd.ClosureExportRadcomQmatRen
import Conjectures.Bsd.ClosureExportRadcomQmatRen2.Ren2

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedC03

namespace QMat

variable {ι κ γ δ : Type}
variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

/-! ### Selector and renaming identities -/

theorem mul_adj_selectOn_apply {t : Finset κ} (A : QMat ι δ) (g : κ → δ) (i) {j : κ}
    (hj : j ∈ t) :
    (A * (selectOn t g).adj) i j = A i (g j) := by
  rw [← adj_adj (A * _), adj_mul, adj_adj, adj_apply, selectOn_mul_apply hj,
    adj_apply, star_star]

theorem diagId_mul_selectOn [DecidableEq ι] (s s' : Finset ι) (f : ι → κ) :
    diagId s * selectOn s' f = selectOn (s ∩ s') f := by
  classical
  apply ext; intro i j
  by_cases hi : i ∈ s <;> simp [diagId_mul_apply, selectOn_apply, hi]

@[simp] theorem renR_select [Finite ι] (f : ι → κ) (g : κ → γ) :
    (select f).renR g = select (g ∘ f) := by
  classical
  apply ext_row
  intro i
  have aux {ε : Type} (h : ι → ε) :
      unitRow i * select h = unitRow (h i) := by
    apply ext; intro u j
    simp [unitRow_mul_apply, select_apply, unitRow_apply, eq_comm]
  rw [← renR_mul, aux, renR_unitRow, aux]
  rfl

@[simp] theorem renR_selectOn (s : Finset ι) (f : ι → κ) (g : κ → γ) :
    (selectOn s f).renR g = selectOn s (g ∘ f) := by
  unfold selectOn
  rw [renR_mul, renR_select]
  rfl

@[simp] theorem renR_diagId (s : Finset ι) (f : ι → κ) :
    (diagId s).renR f = selectOn s f := by
  rw [← selectOn_id, renR_selectOn, Function.comp_id]

@[simp] theorem renL_diagId (s : Finset ι) (f : ι → κ) :
    (diagId s).renL f = (selectOn s f).adj := by
  rw [renL, adj_diagId, renR_diagId]

@[simp] theorem renR_one [Finite ι] (f : ι → κ) :
    (1 : QMat ι ι).renR f = select f := by
  rw [renR_eq_mul_select, one_mul]

@[simp] theorem renL_one [Finite ι] (f : ι → κ) :
    (1 : QMat ι ι).renL f = (select f).adj := by
  rw [renL_eq_adj_select_mul, mul_one]

@[simp] theorem renR_single (i : ι) (j : κ) (q : ℍ) (g : κ → γ) :
    (single i j q).renR g = single i (g j) q := by
  rw [← ren_id_left, ren_single]
  rfl

@[simp] theorem renL_single (i : ι) (j : κ) (q : ℍ) (f : ι → γ) :
    (single i j q).renL f = single (f i) j q := by
  rw [← ren_id_right, ren_single]
  rfl

theorem ren_diagId [DecidableEq γ] {f : ι → γ} (hf : Set.InjOn f s) :
    (diagId s).ren f f = diagId (s.image f) := by
  classical
  rw [diagId_eq_sum_single, ren_sum, diagId_eq_sum_single, Finset.sum_image hf]
  simp only [ren_single]

theorem adj_mul_selectOn [DecidableEq γ] {f : ι → γ} (hf : Set.InjOn f s) :
    (selectOn s f).adj * selectOn s f = diagId (s.image f) := by
  classical
  rw [← ren_diagId (s := s) (f := f) hf, (on_diagId s).ren_eq f, mul_assoc,
    (rows_selectOn s f).diagId_mul]

theorem Cols.renR_mul_adj_selectOn {g : κ → γ} (h : A.Cols t) (hg : Set.InjOn g t) :
    A.renR g * (selectOn t g).adj = A := by
  rw [h.renR_eq, mul_assoc, selectOn_mul_adj hg, h.mul_diagId]

theorem Rows.selectOn_mul_renL {f : ι → γ} (h : A.Rows s) (hf : Set.InjOn f s) :
    selectOn s f * A.renL f = A := by
  rw [h.renL_eq, ← mul_assoc, selectOn_mul_adj hf, h.diagId_mul]

theorem selectOn_mul_ren_mul_adj_selectOn {f : ι → γ} {g : κ → δ}
    (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) :
    selectOn s f * A.ren f g * (selectOn t g).adj = A := by
  rw [mul_assoc, ren, (k.renL f).renR_mul_adj_selectOn hg, h.selectOn_mul_renL hf]

theorem Cols.renR_apply {g : κ → γ} (h : A.Cols t) (hg : Set.InjOn g t) (i) {j} (hj : j ∈ t) :
    A.renR g i (g j) = A i j := by
  rw [← mul_adj_selectOn_apply _ _ i hj, h.renR_mul_adj_selectOn hg]

theorem Rows.renL_apply {f : ι → γ} (h : A.Rows s) (hf : Set.InjOn f s) {i} (hi : i ∈ s) (j) :
    A.renL f (f i) j = A i j := by
  rw [← selectOn_mul_apply hi, h.selectOn_mul_renL hf]

theorem ren_apply_of_injOn {f : ι → γ} {g : κ → δ}
    (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) {i j} (hi : i ∈ s) (hj : j ∈ t) :
    A.ren f g (f i) (g j) = A i j := by
  rw [ren, (k.renL f).renR_apply hg _ hj, h.renL_apply hf hi]

theorem On.ren_apply {A : QMat ι ι} {f : ι → γ} (h : A.On s) (hf : Set.InjOn f s)
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    A.ren f f (f i) (f j) = A i j :=
  ren_apply_of_injOn h.1 h.2 hf hf hi hj

theorem renR_apply (A : QMat ι κ) {g : κ → γ} (hg : Function.Injective g) (i j) :
    A.renR g i (g j) = A i j := by
  classical
  obtain ⟨t, ht⟩ := A.exists_cols
  by_cases hj : j ∈ t
  · exact ht.renR_apply hg.injOn i hj
  · rw [ht.renR_eq, mul_apply_of_cols ht, ht.eq_zero hj i]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : g k ≠ g j := fun h => hj (hg h ▸ hk)
    simp [selectOn_apply, hk, hne]

theorem renL_apply (A : QMat ι κ) {f : ι → γ} (hf : Function.Injective f) (i j) :
    A.renL f (f i) j = A i j := by
  rw [renL, adj_apply, renR_apply _ hf, adj_apply, star_star]

theorem ren_apply (A : QMat ι κ) {f : ι → γ} {g : κ → δ}
    (hf : Function.Injective f) (hg : Function.Injective g) (i j) :
    A.ren f g (f i) (g j) = A i j := by
  rw [ren, renR_apply _ hg, renL_apply _ hf]

theorem Cols.renR_eq_zero {g : κ → γ} (h : A.Cols t) (hg : Set.InjOn g t) :
    A.renR g = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [← h.renR_mul_adj_selectOn hg, h0, zero_mul]
  · rintro rfl; simp

theorem Rows.renL_eq_zero {f : ι → γ} (h : A.Rows s) (hf : Set.InjOn f s) :
    A.renL f = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [← h.selectOn_mul_renL hf, h0, mul_zero]
  · rintro rfl; simp

theorem ren_eq_zero_of_injOn {f : ι → γ} {g : κ → δ}
    (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) :
    A.ren f g = 0 ↔ A = 0 :=
  ((k.renL f).renR_eq_zero hg).trans (h.renL_eq_zero hf)

theorem renR_injective {g : κ → γ} (hg : Function.Injective g) :
    Function.Injective (fun A : QMat ι κ => A.renR g) := by
  intro A B h
  change A.renR g = B.renR g at h
  exact ext fun i j => by rw [← renR_apply _ hg, h, renR_apply _ hg]

theorem renL_injective {f : ι → γ} (hf : Function.Injective f) :
    Function.Injective (fun A : QMat ι κ => A.renL f) := by
  intro A B h
  change A.renL f = B.renL f at h
  exact ext fun i j => by rw [← renL_apply _ hf, h, renL_apply _ hf]

theorem ren_injective {f : ι → γ} {g : κ → δ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun A : QMat ι κ => A.ren f g) :=
  fun _ _ h => renL_injective hf (renR_injective hg h)

theorem renR_eq_zero {A : QMat ι κ} {g : κ → γ} (hg : Function.Injective g) :
    A.renR g = 0 ↔ A = 0 :=
  (renR_injective hg).eq_iff' (renR_zero g)

theorem renL_eq_zero {A : QMat ι κ} {f : ι → γ} (hf : Function.Injective f) :
    A.renL f = 0 ↔ A = 0 :=
  (renL_injective hf).eq_iff' (renL_zero f)

theorem ren_eq_zero {A : QMat ι κ} {f : ι → γ} {g : κ → δ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    A.ren f g = 0 ↔ A = 0 :=
  (ren_injective hf hg).eq_iff' (ren_zero f g)

theorem renR_mul_renL_of_injOn {B : QMat κ γ} {g : κ → δ}
    (h : A.Cols t) (k : B.Rows t) (hg : Set.InjOn g t) :
    A.renR g * B.renL g = A * B := by
  rw [k.renL_eq, ← mul_assoc, h.renR_mul_adj_selectOn hg]

theorem renR_mul_renL (A : QMat ι κ) (B : QMat κ γ) {g : κ → δ}
    (hg : Function.Injective g) :
    A.renR g * B.renL g = A * B := by
  classical
  obtain ⟨t, h⟩ := A.exists_cols
  obtain ⟨u, k⟩ := B.exists_rows
  exact renR_mul_renL_of_injOn (h.mono Finset.subset_union_left)
    (k.mono Finset.subset_union_right) hg.injOn

theorem ren_mul_ren_of_injOn {ζ ε : Type} {B : QMat κ ε}
    {f : ι → γ} {g : κ → δ} {f' : ε → ζ}
    (h : A.Cols t) (k : B.Rows t) (hg : Set.InjOn g t) :
    A.ren f g * B.ren g f' = (A * B).ren f f' := by
  rw [ren, ← renL_renR, ren_mul]
  exact renR_mul_renL_of_injOn (h.renL f) (k.renR f') hg

theorem ren_mul_ren {ζ ε : Type} (A : QMat ι κ) (B : QMat κ ε)
    {g : κ → δ} (hg : Function.Injective g) (f : ι → γ) (f' : ε → ζ) :
    A.ren f g * B.ren g f' = (A * B).ren f f' := by
  rw [ren, ← renL_renR, ren_mul, renR_mul_renL _ _ hg]

theorem ren_equiv_apply (A : QMat ι κ) (f : ι ≃ γ) (g : κ ≃ δ) (i j) :
    A.ren f g i j = A (f.symm i) (g.symm j) := by
  simpa using A.ren_apply f.injective g.injective (f.symm i) (g.symm j)

theorem ren_one [Finite ι] [Finite γ] (f : ι → γ) (hf : Function.Bijective f) :
    (1 : QMat ι ι).ren f f = 1 := by
  classical
  apply ext
  intro i j
  obtain ⟨i, rfl⟩ := hf.surjective i
  obtain ⟨j, rfl⟩ := hf.surjective j
  rw [ren_apply _ hf.injective hf.injective, one_apply, one_apply, hf.injective.eq_iff]

/-! ### Renaming preserves coefficient membership -/

theorem EntriesIn.renR {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}
    {g : κ → δ} (h : A.EntriesIn u) :
    (A.renR g).EntriesIn u := by
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [ht.renR_eq]
  exact h.mul (entriesIn_selectOn (s := t) (f := g) u)

theorem EntriesIn.renL {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}
    {f : ι → γ} (h : A.EntriesIn u) :
    (A.renL f).EntriesIn u := by
  obtain ⟨s, hs⟩ := A.exists_rows
  rw [hs.renL_eq]
  exact (entriesIn_adj_selectOn (s := s) (f := f) u).mul h

theorem EntriesIn.ren {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}
    {f : ι → γ} {g : κ → δ} (h : A.EntriesIn u) :
    (A.ren f g).EntriesIn u :=
  EntriesIn.renR (g := g) (EntriesIn.renL (f := f) h)

end QMat

/-! ### Grading of selectors -/

namespace QMat
namespace Graded

variable {ι κ : Type}
variable {S C : Type} [SetLike S ℍ] [SubringClass S ℍ]
variable {K : C → S} {c : ι → C} {d : κ → C}

lemma selectOn {s : Finset ι} {f : ι → κ} (hf : ∀ i ∈ s, d (f i) = c i) :
    (selectOn s f).Graded K c d := by
  classical
  constructor
  · intro i j nz
    rw [selectOn_apply] at nz
    split at nz
    · next h => rw [← h.2, hf i h.1]
    · exact (nz rfl).elim
  · intro i j
    rw [selectOn_apply]
    split
    · exact one_mem _
    · exact zero_mem _

end Graded
end QMat

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC06.Diagonal

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.QMat

/-- Every pair of disjoint equal-cardinality same-colored axis sets yields a chart. -/
theorem Pairable.chart {l r t : Finset ℕ} (h : Pairable l r)
    (hs : r ⊆ t) (hd : Disjoint l t) :
    ∃ g : Chart, g.l = l ∧ g.r = r ∧ g.env = t := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, Set.MapsTo f r l ∧ Set.InjOn f r := by
    let e : r ≃ l := Fintype.equivOfCardEq (by simpa using h.card.symm)
    refine ⟨fun i => if hi : i ∈ r then e ⟨i,hi⟩ else i, ?_, ?_⟩
    · intro i hi
      change i ∈ r at hi
      simp [hi]
    · intro i hi j hj
      change i ∈ r at hi
      change j ∈ r at hj
      simp [hi, hj]
  refine ⟨⟨l, r, t, hs, hd, selectOn r f, rows_selectOn r f,
      cols_selectOn (s := r) (t := l) hf.1, selectOn_mul_adj hf.2,
      entriesIn_selectOn (s := r) (f := f) (Conjectures.Bsd.SeedC04.qRat),
      QMat.Graded.selectOn (s := r) (f := f) (fun _ hi => h.color (hf.1 hi) hi)⟩,
    rfl, rfl, rfl⟩

end Conjectures.Bsd.SeedC06.Diagonal
