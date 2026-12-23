import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedC03

namespace QMat

variable {ι κ γ δ : Type}

/-! ### Unit rows and unit columns -/

theorem unitRow_apply [DecidableEq ι] (j : ι) (k l) :
    unitRow j k l = if l = j then 1 else 0 := by
  cases k; simp [unitRow, single_apply]

theorem unitCol_apply [DecidableEq ι] (i : ι) (k l) :
    unitCol i k l = if k = i then 1 else 0 := by
  cases l; simp [unitCol, single_apply]

@[simp] theorem adj_unitRow (i : ι) : (unitRow i).adj = unitCol i := by
  classical
  apply ext; intro k l
  rw [adj_apply, unitRow_apply, unitCol_apply]
  by_cases h : k = i <;> simp [h]

@[simp] theorem adj_unitCol (i : ι) : (unitCol i).adj = unitRow i := by
  rw [← adj_adj (unitRow i), adj_unitRow]

theorem rows_single {s : Finset ι} {i : ι} (hi : i ∈ s) (j : κ) (q : ℍ) :
    (single i j q).Rows s := by
  classical
  intro k l h
  rw [single_apply] at h
  split at h
  · next e => exact e.1.symm ▸ hi
  · contradiction

theorem cols_single {t : Finset κ} (i : ι) {j : κ} (hj : j ∈ t) (q : ℍ) :
    (single i j q).Cols t := by
  classical
  intro a b p
  rw [single_apply] at p
  split at p
  · next e => exact e.2 ▸ hj
  · contradiction

theorem rows_unitCol {s : Finset ι} {i : ι} (hi : i ∈ s) : (unitCol i).Rows s :=
  rows_single hi () 1

theorem cols_unitRow {s : Finset ι} {i : ι} (hi : i ∈ s) : (unitRow i).Cols s :=
  cols_single () hi 1

@[simp] theorem unitRow_mul_apply (i : ι) (A : QMat ι κ) (k j) :
    (unitRow i * A) k j = A i j := by
  classical
  rw [mul_apply, finsum_eq_single _ i]
  · simp [unitRow_apply]
  · intro l hl; simp [unitRow_apply, hl]

@[simp] theorem mul_unitCol_apply (A : QMat ι κ) (j : κ) (i k) :
    (A * unitCol j) i k = A i j := by
  classical
  rw [mul_apply, finsum_eq_single _ j]
  · simp [unitCol_apply]
  · intro l hl; simp [unitCol_apply, hl]

/-! ### Selection matrices -/

@[simp] theorem select_mul_apply [Finite ι] (f : ι → κ)
    (A : QMat κ γ) (i j) :
    (select f * A) i j = A (f i) j := by
  classical
  rw [mul_apply, finsum_eq_single _ (f i)]
  · simp [select_apply]
  · intro k hk
    simp [select_apply, hk.symm]

@[simp] theorem mul_adj_select_apply [Finite κ] (A : QMat ι γ)
    (f : κ → γ) (i j) :
    (A * (select f).adj) i j = A i (f j) := by
  rw [← adj_adj (A * _), adj_mul, adj_adj, adj_apply,
    select_mul_apply, adj_apply, star_star]

@[simp] theorem select_mul [Finite ι] [Finite κ] (f : ι → κ) (g : κ → γ) :
    select f * select g = select (g ∘ f) := by
  apply ext; intro i j
  rw [select_mul_apply]; rfl

@[simp] theorem select_id [Finite ι] :
    select (id : ι → ι) = 1 := rfl

theorem select_mul_adj [Finite ι] {f : ι → κ} (hf : Function.Injective f) :
    select f * (select f).adj = 1 := by
  classical
  apply ext; intro i j
  rw [mul_adj_select_apply, select_apply, one_apply, hf.eq_iff]

theorem cols_select [Finite ι] {f : ι → κ} {t : Finset κ} (h : ∀ i, f i ∈ t) :
    (select f).Cols t := by
  classical
  intro i j p
  have H : f i = j := by
    by_contra hij
    exact p (by simp [select_apply, hij])
  exact H ▸ h i

theorem adj_mul_select [Finite ι] {f : ι → κ} {t : Finset κ} (hf : Function.Injective f)
    (ht : Set.range f = t) :
    (select f).adj * select f = diagId t := by
  classical
  have hs : (select f).Cols t :=
    cols_select fun i => show f i ∈ (t : Set κ) from ht ▸ Set.mem_range_self (f := f) i
  apply ext; intro i j
  by_cases hi : i ∈ t
  · obtain ⟨k, rfl⟩ : i ∈ Set.range f := ht.symm ▸ hi
    rw [← select_mul_apply, ← mul_assoc, select_mul_adj hf, one_mul,
      diagId_apply, select_apply]
    simp [hi]
  · rw [diagId_apply, ite_eq_right (fun h => hi h.1)]
    exact (hs.adj.mul _).eq_zero hi _

/-- Restriction to a finite subset of axes. -/
def pick (s : Finset ι) : QMat (↑s) ι := select Subtype.val

@[simp] theorem pick_mul_apply (s : Finset ι) (A : QMat ι κ) (i j) :
    (pick s * A) i j = A i j :=
  select_mul_apply _ _ _ _

@[simp] theorem mul_adj_pick_apply (A : QMat ι κ) (t : Finset κ) (i j) :
    (A * (pick t).adj) i j = A i j :=
  mul_adj_select_apply _ _ _ _

@[simp] theorem rows_pick (s : Finset ι) : (pick s).Rows Finset.univ :=
  rows_univ _

@[simp] theorem cols_pick (s : Finset ι) : (pick s).Cols s := by
  classical
  intro i j p
  have H : (i : ι) = j := by
    by_contra h
    exact p (by simp [pick, select_apply, h])
  rw [← H]
  exact i.2

@[simp] theorem pick_mul_adj (s : Finset ι) :
    pick s * (pick s).adj = 1 :=
  select_mul_adj Subtype.val_injective

@[simp] theorem adj_mul_pick (s : Finset ι) :
    (pick s).adj * pick s = diagId s :=
  adj_mul_select Subtype.val_injective Subtype.range_val

/-! ### Diagonal identities and disjoint supports -/

theorem diagId_mul_apply [DecidableEq ι] (s : Finset ι) (A : QMat ι κ) (i j) :
    (diagId s * A) i j = if i ∈ s then A i j else 0 := by
  rw [mul_apply, finsum_eq_single _ i]
  · simp [diagId_apply]
  · intro k hk
    simp [diagId_apply, hk.symm]

theorem mul_diagId_apply [DecidableEq κ] (A : QMat ι κ) (t : Finset κ) (i j) :
    (A * diagId t) i j = if j ∈ t then A i j else 0 := by
  rw [mul_apply, finsum_eq_single _ j]
  · simp [diagId_apply]
  · intro k hk
    simp [diagId_apply, hk]

@[simp] theorem adj_diagId (s : Finset ι) : (diagId s).adj = diagId s := by
  classical
  apply ext; intro i j
  by_cases h : i = j
  · subst j; by_cases hi : i ∈ s <;> simp [diagId_apply, hi]
  · simp [diagId_apply, h, Ne.symm h]

@[simp] theorem rows_diagId (s : Finset ι) : (diagId s).Rows s := by
  classical
  intro i j p
  by_contra hi
  exact p (by simp [diagId_apply, hi])

@[simp] theorem cols_diagId (s : Finset ι) : (diagId s).Cols s := by
  rw [← adj_diagId]
  exact (rows_diagId s).adj

@[simp] theorem on_diagId (s : Finset ι) : (diagId s).On s :=
  ⟨rows_diagId s, cols_diagId s⟩

theorem Rows.diagId_mul {A : QMat ι κ} {s : Finset ι} (hA : A.Rows s) :
    diagId s * A = A := by
  classical
  apply ext; intro i j
  rw [diagId_mul_apply]
  split
  · rfl
  · next hi => exact (hA.eq_zero hi j).symm

theorem Cols.mul_diagId {A : QMat ι κ} {t : Finset κ} (hA : A.Cols t) :
    A * diagId t = A := by
  classical
  apply ext; intro i j
  rw [mul_diagId_apply]
  split
  · rfl
  · next hj => exact (hA.eq_zero hj i).symm

theorem diagId_mul_diagId [DecidableEq ι] (s t : Finset ι) :
    diagId s * diagId t = diagId (s ∩ t) := by
  apply ext; intro i j
  by_cases h : i ∈ s <;> simp [diagId_mul_apply, diagId_apply, h]

@[simp] theorem diagId_self (s : Finset ι) : diagId s * diagId s = diagId s :=
  (rows_diagId s).diagId_mul

@[simp] theorem diagId_empty : diagId (∅ : Finset ι) = 0 := by
  classical
  apply ext; intro i j
  simp [diagId_apply]

theorem Cols.add {A B : QMat ι κ} {t : Finset κ} (hA : A.Cols t) (hB : B.Cols t) :
    (A + B).Cols t := by
  intro i j p
  by_contra hj
  exact p (by simp [add_apply, hA.eq_zero hj, hB.eq_zero hj])

theorem Rows.sub {A B : QMat ι κ} {s : Finset ι} (hA : A.Rows s) (hB : B.Rows s) :
    (A - B).Rows s := by
  intro i j p
  by_contra hi
  exact p (by simp [sub_apply, hA.eq_zero hi, hB.eq_zero hi])

theorem Cols.sub {A B : QMat ι κ} {t : Finset κ} (hA : A.Cols t) (hB : B.Cols t) :
    (A - B).Cols t := by
  intro i j p
  by_contra hj
  exact p (by simp [sub_apply, hA.eq_zero hj, hB.eq_zero hj])

theorem mul_eq_zero_of_disjoint_support {A : QMat ι κ} {B : QMat κ γ}
    {t u : Finset κ}
    (hA : A.Cols t) (hB : B.Rows u) (hd : Disjoint t u) :
    A * B = 0 := by
  classical
  rw [← hA.mul_diagId, ← hB.diagId_mul, mul_assoc, ← mul_assoc (diagId _),
    diagId_mul_diagId, Finset.disjoint_iff_inter_eq_empty.mp hd, diagId_empty,
    zero_mul, mul_zero]

/-! ### Entries in coefficient subrings -/

theorem EntriesIn.adj {S : Type} [SetLike S ℍ] [StarMemClass S ℍ]
    {s : S} {A : QMat ι κ} (hA : A.EntriesIn s) : A.adj.EntriesIn s := by
  intro i j
  rw [adj_apply]
  exact star_mem (hA j i)

theorem EntriesIn.mul {S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    {s : S} {A : QMat ι κ} {B : QMat κ γ}
    (hA : A.EntriesIn s) (hB : B.EntriesIn s) : (A * B).EntriesIn s := by
  obtain ⟨t, ht⟩ := A.exists_cols
  intro i j
  rw [mul_apply_of_cols ht]
  exact sum_mem (fun k _ => mul_mem (hA i k) (hB k j))

/-! ### Partial selection along a map -/

/-- The selector matrix on a finite set of rows. -/
def selectOn (s : Finset ι) (f : ι → κ) : QMat ι κ :=
  (pick s).adj * select (fun i : s => f i)

variable {s : Finset ι} {f : ι → κ}

@[simp] theorem rows_selectOn (s : Finset ι) (f : ι → κ) :
    (selectOn s f).Rows s :=
  (cols_pick s).adj.mul _

theorem cols_selectOn {f : ι → κ} {t : Finset κ} (h : Set.MapsTo f s t) :
    (selectOn s f).Cols t :=
  (cols_select (f := fun i : s => f i) (fun i => h i.prop)).mul _

@[simp] theorem unitRow_mul_selectOn {i : ι} (hi : i ∈ s) (f : ι → κ) :
    unitRow i * selectOn s f = unitRow (f i) := by
  classical
  apply ext
  intro k j
  rw [unitRow_mul_apply, unitRow_apply]
  show selectOn s f (⟨i, hi⟩ : s) j = _
  rw [← pick_mul_apply, selectOn, ← mul_assoc, pick_mul_adj, one_mul, select_apply]
  simp [eq_comm]

theorem selectOn_mul_apply {i : ι} (hi : i ∈ s) (f : ι → κ) (A : QMat κ γ) (j) :
    (selectOn s f * A) i j = A (f i) j := by
  rw [← unitRow_mul_apply _ _ () j, ← mul_assoc, unitRow_mul_selectOn hi, unitRow_mul_apply]

theorem selectOn_apply [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (i j) :
    selectOn s f i j = if i ∈ s ∧ f i = j then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [← unitRow_mul_apply _ _ () j, unitRow_mul_selectOn hi, unitRow_apply]
    simp [hi, eq_comm]
  · simp [hi, (rows_selectOn s f).eq_zero hi]

@[simp] theorem selectOn_id (s : Finset ι) : selectOn s id = diagId s :=
  adj_mul_pick s

@[simp] theorem selectOn_univ [Fintype ι] (f : ι → κ) :
    selectOn Finset.univ f = select f := by
  classical
  apply ext; intro i j
  simp [selectOn_apply, select_apply]

theorem selectOn_mul {f : ι → κ} {t : Finset κ} (hf : Set.MapsTo f s t) (g : κ → γ) :
    selectOn s f * selectOn t g = selectOn s (g ∘ f) := by
  classical
  apply ext; intro i j
  by_cases hi : i ∈ s
  · have hi' : f i ∈ t := hf hi
    rw [selectOn_mul_apply hi]
    simp [selectOn_apply, hi, hi']
  · rw [((rows_selectOn s f).mul _).eq_zero hi, (rows_selectOn ..).eq_zero hi]

theorem selectOn_congr {f g : ι → κ} (hf : Set.EqOn f g s) :
    selectOn s f = selectOn s g := by
  have : (fun i : s => f i) = (fun i : s => g i) := funext fun i => hf i.prop
  unfold selectOn
  rw [this]

theorem selectOn_mul_adj {f : ι → κ} (hf : Set.InjOn f s) :
    selectOn s f * (selectOn s f).adj = diagId s := by
  have hinj : Function.Injective (fun i : s => f i) :=
    fun i j h => Subtype.ext (hf i.prop j.prop h)
  rw [selectOn, adj_mul, adj_adj, mul_assoc, ← mul_assoc (select _), select_mul_adj hinj,
    one_mul, adj_mul_pick]

theorem entriesIn_selectOn {S : Type} [SetLike S ℍ] [SubringClass S ℍ] (u : S) :
    (selectOn s f).EntriesIn u := by
  classical
  intro i j
  rw [selectOn_apply]
  split
  · exact one_mem u
  · exact zero_mem u

theorem entriesIn_adj_selectOn {S : Type} [SetLike S ℍ] [SubringClass S ℍ] (u : S) :
    (selectOn s f).adj.EntriesIn u := by
  classical
  intro i j
  rw [adj_apply, selectOn_apply]
  split
  · rw [star_one]; exact one_mem u
  · rw [star_zero]; exact zero_mem u

end QMat

namespace HMat

variable {ι κ : Type} {A : HMat ι} {s : Finset ι}

/-- Pulling back a supported form along a matrix whose columns lie in the support. -/
theorem on_pull (A : HMat κ) {M : QMat κ ι} {s : Finset ι} (h : M.Cols s) :
    (A.pull M).On s := by
  have hc : (A.pull M).mat.Cols s := by
    rw [HMat.mat_pull]
    exact h.mul (M.adj * A.mat)
  refine ⟨?_, hc⟩
  have hrows : ((A.pull M).mat).adj.Rows s := hc.adj
  have hadj : ((A.pull M).mat).adj = (A.pull M).mat := by
    rw [HMat.mat_pull]
    simp only [QMat.adj_mul, QMat.adj_adj, HMat.mat_adj, QMat.mul_assoc]
  rwa [hadj] at hrows

theorem EntriesIn.pull {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ]
    {R : S} {A : HMat ι} (ha : A.EntriesIn R) {M : QMat ι κ} (hm : M.EntriesIn R) :
    (A.pull M).EntriesIn R := by
  unfold HMat.EntriesIn
  rw [HMat.mat_pull]
  exact (QMat.EntriesIn.adj hm).mul ha |>.mul hm

end HMat

end Conjectures.Bsd.SeedC03
