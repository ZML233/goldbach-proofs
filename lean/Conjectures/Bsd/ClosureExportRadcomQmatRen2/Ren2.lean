import Mathlib
import Conjectures.Bsd.ClosureExportRadcomQmatRen

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedC03

namespace QMat

variable {ι κ γ δ : Type}

/-! ### Matrix units and sums -/

@[simp] theorem sum_apply {α : Type} (s : Finset α) (f : α → QMat ι κ) (i j) :
    (∑ a ∈ s, f a) i j = ∑ a ∈ s, f a i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

theorem single_eq [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (q : ℍ) :
    single i j q = unitCol i * scalar q * unitRow j := by
  apply ext; intro k l
  rw [single_apply, mul_apply, finsum_eq_single _ ()]
  · rw [mul_apply, finsum_eq_single _ ()]
    · simp only [unitCol_apply, unitRow_apply, scalar_apply]
      by_cases h : k = i <;> by_cases h' : l = j <;> simp [h, h']
    · intro x hx; exact (hx rfl).elim
  · intro x hx; exact (hx rfl).elim

theorem diagId_eq_sum_single (s : Finset ι) :
    diagId s = ∑ i ∈ s, single i i 1 := by
  classical
  apply ext; intro i j
  rw [diagId_apply, sum_apply]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [single_apply, hi, eq_comm]
    · intro k _ hk; simp [single_apply, hk.symm]
  · rw [ite_eq_right (fun h => hi h.1)]
    refine (Finset.sum_eq_zero ?_).symm
    intro k hk
    have : i ≠ k := by rintro rfl; contradiction
    simp [single_apply, this]

theorem ext_row {A B : QMat ι κ}
    (h : ∀ i : ι, unitRow i * A = unitRow i * B) : A = B :=
  ext fun i j => by
    have := congrArg (fun M : QMat Unit κ => M () j) (h i)
    simpa [unitRow_mul_apply] using this

theorem Cols.smul {A : QMat ι κ} {t : Finset κ} (hA : A.Cols t) (r : ℝ) :
    (r • A).Cols t := by
  intro i j p
  by_contra hj
  exact p (by rw [smul_apply, hA.eq_zero hj i, smul_zero])

/-! ### Renaming coordinates -/

private theorem mul_selectOn_eq {A : QMat γ ι} {s t : Finset ι}
    (h : A.Cols s) (h' : A.Cols t) (f : ι → κ) :
    A * selectOn s f = A * selectOn t f := by
  classical
  refine ext fun i j => ?_
  rw [mul_apply, mul_apply]
  refine congrArg (fun z : ι → ℍ => ∑ᶠ k, z k) (funext fun k => ?_)
  by_cases hik : A i k = 0
  · simp [hik]
  · simp [selectOn_apply, h hik, h' hik]

/-- Rename column coordinates. -/
def renR (A : QMat ι κ) (g : κ → γ) : QMat ι γ :=
  A * selectOn A.exists_cols.choose g

/-- Rename row coordinates. -/
def renL (A : QMat ι κ) (f : ι → γ) : QMat γ κ :=
  (A.adj.renR f).adj

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem Cols.renR_eq (h : A.Cols t) (g : κ → γ) :
    A.renR g = A * selectOn t g :=
  mul_selectOn_eq A.exists_cols.choose_spec h g

theorem Rows.renL_eq (h : A.Rows s) (f : ι → γ) :
    A.renL f = (selectOn s f).adj * A := by
  rw [renL, h.adj.renR_eq, adj_mul, adj_adj]

theorem renR_eq_mul_select [Finite κ] (A : QMat ι κ) (g : κ → γ) :
    A.renR g = A * select g := by
  letI := Fintype.ofFinite κ
  rw [(cols_univ A).renR_eq, selectOn_univ]

theorem renL_eq_adj_select_mul [Finite ι] (A : QMat ι κ) (f : ι → γ) :
    A.renL f = (select f).adj * A := by
  rw [renL, renR_eq_mul_select, adj_mul, adj_adj]

theorem Rows.renR (h : A.Rows s) (g : κ → γ) : (A.renR g).Rows s :=
  h.mul _

theorem Cols.renR_of_mapsTo (h : A.Cols t) {g : κ → γ} {t' : Finset γ}
    (hg : Set.MapsTo g t t') : (A.renR g).Cols t' := by
  rw [h.renR_eq]; exact (cols_selectOn hg).mul _

theorem Cols.renR [DecidableEq γ] (h : A.Cols t) (g : κ → γ) :
    (A.renR g).Cols (t.image g) :=
  h.renR_of_mapsTo fun _ => Finset.mem_image_of_mem _

theorem Cols.renL (h : A.Cols t) (f : ι → γ) : (A.renL f).Cols t :=
  (h.adj.renR f).adj

theorem Rows.renL_of_mapsTo (h : A.Rows s) {f : ι → γ} {s' : Finset γ}
    (hf : Set.MapsTo f s s') : (A.renL f).Rows s' :=
  (h.adj.renR_of_mapsTo hf).adj

theorem Rows.renL [DecidableEq γ] (h : A.Rows s) (f : ι → γ) :
    (A.renL f).Rows (s.image f) :=
  (h.adj.renR f).adj

theorem Cols.renR_congr (h : A.Cols t) {f g : κ → γ} (hf : Set.EqOn f g t) :
    A.renR f = A.renR g := by
  rw [h.renR_eq, h.renR_eq, selectOn_congr hf]

theorem Rows.renL_congr (h : A.Rows s) {f g : ι → γ} (hf : Set.EqOn f g s) :
    A.renL f = A.renL g :=
  congrArg QMat.adj (h.adj.renR_congr hf)

@[simp] theorem adj_renR (A : QMat ι κ) (g : κ → γ) :
    (A.renR g).adj = A.adj.renL g := by rw [renL, adj_adj]

@[simp] theorem adj_renL (A : QMat ι κ) (f : ι → γ) :
    (A.renL f).adj = A.adj.renR f := adj_adj _

@[simp] theorem renR_id (A : QMat ι κ) : A.renR id = A := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [h.renR_eq, selectOn_id, h.mul_diagId]

@[simp] theorem renL_id (A : QMat ι κ) : A.renL id = A := by
  rw [renL, renR_id, adj_adj]

@[simp] theorem renR_renR (A : QMat ι κ) (g : κ → γ) (g' : γ → δ) :
    (A.renR g).renR g' = A.renR (g' ∘ g) := by
  classical
  obtain ⟨s, h⟩ := A.exists_cols
  rw [(h.renR g).renR_eq, h.renR_eq, h.renR_eq, mul_assoc, selectOn_mul]
  exact fun _ => Finset.mem_image_of_mem _

@[simp] theorem renL_renL (A : QMat ι κ) (f : ι → γ) (f' : γ → δ) :
    (A.renL f).renL f' = A.renL (f' ∘ f) := by
  simp only [renL, adj_adj, renR_renR]

theorem renR_mul (A : QMat ι κ) (B : QMat κ γ) (g : γ → δ) :
    (A * B).renR g = A * B.renR g := by
  obtain ⟨t, h⟩ := B.exists_cols
  rw [(h.mul A).renR_eq, h.renR_eq, mul_assoc]

theorem renL_mul (A : QMat ι κ) (B : QMat κ γ) (f : ι → δ) :
    (A * B).renL f = A.renL f * B := by
  simp only [renL, adj_mul, renR_mul, adj_adj]

theorem renR_renL_comm (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renL f).renR g = (A.renR g).renL f := by
  obtain ⟨t, h⟩ := A.exists_cols
  rw [(h.renL f).renR_eq, h.renR_eq, renL_mul]

@[simp] theorem renR_unitRow (i : ι) (g : ι → κ) :
    (unitRow i).renR g = unitRow (g i) := by
  have hi := Finset.mem_singleton_self i
  rw [(cols_unitRow hi).renR_eq, unitRow_mul_selectOn hi]

@[simp] theorem renL_unitCol (i : ι) (f : ι → κ) :
    (unitCol i).renL f = unitCol (f i) := by
  rw [renL, adj_unitCol, renR_unitRow, adj_unitRow]

@[simp] theorem renR_add (A B : QMat ι κ) (g : κ → γ) :
    (A+B).renR g = A.renR g + B.renR g := by
  classical
  obtain ⟨t, hA⟩ := A.exists_cols
  obtain ⟨u, hB⟩ := B.exists_cols
  have hAu : (A + B).Cols (t ∪ u) :=
    (hA.mono Finset.subset_union_left).add (hB.mono Finset.subset_union_right)
  rw [hAu.renR_eq, (hA.mono Finset.subset_union_left).renR_eq,
    (hB.mono Finset.subset_union_right).renR_eq, add_mul]

@[simp] theorem renL_add (A B : QMat ι κ) (f : ι → γ) :
    (A+B).renL f = A.renL f + B.renL f := by
  simp only [renL, adj_add, renR_add]

@[simp] theorem renR_smul (r : ℝ) (A : QMat ι κ) (g : κ → γ) :
    (r • A).renR g = r • A.renR g := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [(h.smul r).renR_eq, h.renR_eq, smul_mul]

@[simp] theorem renL_smul (r : ℝ) (A : QMat ι κ) (f : ι → γ) :
    (r • A).renL f = r • A.renL f := by
  simp only [renL, adj_smul, renR_smul]

/-! ### Two-sided renaming -/

/-- Rename row and column coordinates. -/
def ren (A : QMat ι κ) (f : ι → γ) (g : κ → δ) : QMat γ δ :=
  (A.renL f).renR g

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem ren_eq (h : A.Rows s) (k : A.Cols t) (f : ι → γ) (g : κ → δ) :
    A.ren f g = (selectOn s f).adj * A * selectOn t g := by
  rw [ren, (k.renL f).renR_eq, h.renL_eq]

theorem On.ren_eq {A : QMat ι ι} (h : A.On s) (f : ι → γ) :
    A.ren f f = (selectOn s f).adj * A * selectOn s f :=
  QMat.ren_eq h.1 h.2 f f

theorem ren_eq_select [Finite ι] [Finite κ] (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    A.ren f g = (select f).adj * A * select g := by
  rw [ren, renR_eq_mul_select, renL_eq_adj_select_mul]

theorem renR_renL (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renL f).renR g = A.ren f g := rfl

theorem renL_renR (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renR g).renL f = A.ren f g :=
  (A.renR_renL_comm f g).symm

theorem Rows.ren [DecidableEq γ] (h : A.Rows s) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).Rows (s.image f) :=
  (h.renL f).renR g

theorem Cols.ren [DecidableEq δ] (h : A.Cols t) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).Cols (t.image g) :=
  (h.renL f).renR g

theorem On.ren {A : QMat ι ι} [DecidableEq γ] (h : A.On s) (f : ι → γ) :
    (A.ren f f).On (s.image f) :=
  ⟨h.1.ren f f, h.2.ren f f⟩

theorem ren_congr (h : A.Rows s) (k : A.Cols t) {f f' : ι → γ} {g g' : κ → δ}
    (hf : Set.EqOn f f' s) (hg : Set.EqOn g g' t) : A.ren f g = A.ren f' g' := by
  rw [ren_eq h k, ren_eq h k, selectOn_congr hf, selectOn_congr hg]

theorem On.ren_congr {A : QMat ι ι} (h : A.On s) {f f' : ι → γ}
    (hf : Set.EqOn f f' s) : A.ren f f = A.ren f' f' :=
  QMat.ren_congr h.1 h.2 hf hf

@[simp] theorem adj_ren (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).adj = A.adj.ren g f := by
  rw [ren, adj_renR, adj_renL, renL_renR]

theorem ren_id_left (A : QMat ι κ) (g : κ → γ) :
    A.ren id g = A.renR g := by rw [ren, renL_id]

theorem ren_id_right (A : QMat ι κ) (f : ι → γ) :
    A.ren f id = A.renL f := by rw [ren, renR_id]

@[simp] theorem ren_id (A : QMat ι κ) : A.ren id id = A := by simp [ren]

@[simp] theorem ren_ren {ε ζ : Type} (A : QMat ι κ) (f : ι → γ) (g : κ → δ)
    (f' : γ → ε) (g' : δ → ζ) :
    (A.ren f g).ren f' g' = A.ren (f' ∘ f) (g' ∘ g) := by
  unfold ren
  rw [← renR_renL_comm, renL_renL, renR_renR]

theorem ren_mul {ε : Type} (A : QMat ι κ) (B : QMat κ γ)
    (f : ι → δ) (g : γ → ε) :
    (A * B).ren f g = A.renL f * B.renR g := by rw [ren, renL_mul, renR_mul]

@[simp] theorem ren_single (i : ι) (j : κ) (q : ℍ) (f : ι → γ) (g : κ → δ) :
    (single i j q).ren f g = single (f i) (g j) q := by
  classical
  rw [single_eq, single_eq, ren_mul, renL_mul, renL_unitCol, renR_unitRow]

@[simp] theorem ren_add (A B : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A+B).ren f g = A.ren f g + B.ren f g := by simp [ren]

@[simp] theorem ren_smul (r : ℝ) (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (r • A).ren f g = r • A.ren f g := by simp [ren]

/-! ### Linearity and sums -/

def renRLinear (g : κ → δ) : QMat ι κ →ₗ[ℝ] QMat ι δ where
  toFun A := A.renR g
  map_add' _ _ := renR_add ..
  map_smul' _ _ := renR_smul ..

@[simp] theorem renRLinear_apply (g : κ → δ) (A : QMat ι κ) :
    renRLinear g A = A.renR g := rfl

@[simp] theorem renR_zero (g : κ → δ) :
    (0 : QMat ι κ).renR g = 0 :=
  map_zero (renRLinear g)

@[simp] theorem renR_neg (A : QMat ι κ) (g : κ → δ) :
    (-A).renR g = - A.renR g :=
  map_neg (renRLinear g) A

@[simp] theorem renR_sub (A B : QMat ι κ) (g : κ → δ) :
    (A-B).renR g = A.renR g - B.renR g :=
  map_sub (renRLinear g) A B

@[simp] theorem renR_rat_smul (q : ℚ) (A : QMat ι κ) (g : κ → δ) :
    (q • A).renR g = q • A.renR g :=
  map_rat_smul (renRLinear g) q A

@[simp] theorem renR_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (g : κ → δ) :
    (∑ i ∈ s, A i).renR g = ∑ i ∈ s, (A i).renR g :=
  map_sum (renRLinear g) A s

def renLLinear (f : ι → γ) : QMat ι κ →ₗ[ℝ] QMat γ κ where
  toFun A := A.renL f
  map_add' _ _ := renL_add ..
  map_smul' _ _ := renL_smul ..

@[simp] theorem renLLinear_apply (f : ι → γ) (A : QMat ι κ) :
    renLLinear f A = A.renL f := rfl

@[simp] theorem renL_zero (f : ι → γ) :
    (0 : QMat ι κ).renL f = 0 :=
  map_zero (renLLinear f)

@[simp] theorem renL_neg (A : QMat ι κ) (f : ι → γ) :
    (-A).renL f = - A.renL f :=
  map_neg (renLLinear f) A

@[simp] theorem renL_sub (A B : QMat ι κ) (f : ι → γ) :
    (A-B).renL f = A.renL f - B.renL f :=
  map_sub (renLLinear f) A B

@[simp] theorem renL_rat_smul (q : ℚ) (A : QMat ι κ) (f : ι → γ) :
    (q • A).renL f = q • A.renL f :=
  map_rat_smul (renLLinear f) q A

@[simp] theorem renL_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (f : ι → γ) :
    (∑ i ∈ s, A i).renL f = ∑ i ∈ s, (A i).renL f :=
  map_sum (renLLinear f) A s

def renLinear (f : ι → γ) (g : κ → δ) : QMat ι κ →ₗ[ℝ] QMat γ δ where
  toFun A := A.ren f g
  map_add' _ _ := ren_add ..
  map_smul' _ _ := ren_smul ..

@[simp] theorem renLinear_apply (f : ι → γ) (g : κ → δ) (A : QMat ι κ) :
    renLinear f g A = A.ren f g := rfl

@[simp] theorem ren_zero (f : ι → γ) (g : κ → δ) :
    (0 : QMat ι κ).ren f g = 0 := by simp [ren]

@[simp] theorem ren_neg (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (-A).ren f g = - A.ren f g := by simp [ren]

@[simp] theorem ren_sub (A B : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A-B).ren f g = A.ren f g - B.ren f g := by simp [ren]

@[simp] theorem ren_rat_smul (q : ℚ) (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (q • A).ren f g = q • A.ren f g := by simp [ren]

@[simp] theorem ren_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (f : ι → γ) (g : κ → δ) :
    (∑ i ∈ s, A i).ren f g = ∑ i ∈ s, (A i).ren f g := by
  simp only [ren, renR_sum, renL_sum]

end QMat

end Conjectures.Bsd.SeedC03
