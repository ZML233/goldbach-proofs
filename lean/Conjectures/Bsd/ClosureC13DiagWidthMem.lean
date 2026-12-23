import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

/- Helper lemmas for the diagonal width matrices of the C13 slice.
The quadratic form of a diagonal width is the weighted sum of the squared norms
of the marked coordinates. The entries are rational numbers on the diagonal.
All helper lemmas are proved here from the definitions of the imported module. -/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC10C13.C13 (diagWidth mixedDom centerWidth)
open scoped Quaternion

namespace ClosureC13DiagWidthMemAux

theorem quad_sum {ι : Type} {γ : Type*} (s : Finset γ) (f : γ → HMat ι) (x : QCol ι) :
    (∑ i ∈ s, f i).quad x = ∑ i ∈ s, (f i).quad x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HMat.add_quad, ih]

theorem qsum_apply {ι κ : Type} {γ : Type*} (s : Finset γ) (f : γ → QMat ι κ) (i : ι) (j : κ) :
    (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, QMat.add_apply, ih]

theorem rat_smul_eq {ι : Type} (q : ℚ) (A : HMat ι) : q • A = (q : ℝ) • A := by
  apply HMat.ext_apply
  intro i j
  show (q • A.mat) i j = ((q : ℝ) • A.mat) i j
  rw [QMat.rat_smul_apply, QMat.smul_apply]
  exact (Rat.cast_smul_eq_qsmul ℝ q _).symm

theorem rat_smul_quad {ι : Type} (q : ℚ) (A : HMat ι) (x : QCol ι) :
    (q • A).quad x = (q : ℝ) * A.quad x := by
  rw [rat_smul_eq, HMat.smul_quad]

theorem sq_quad {κ : Type} (M : QRow κ) (x : QCol κ) :
    M.sq.quad x = Quaternion.normSq ((M * x) () ()) := by
  unfold HMat.quad
  rw [HMat.mat_sq]
  have e : x.adj * (M.adj * M) * x = (M * x).adj * (M * x) := by
    simp only [QMat.adj_mul, QMat.mul_assoc]
  rw [e, QMat.tr_fintype]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [QMat.mul_apply, finsum_unique, QMat.adj_apply]
  simp [Quaternion.star_mul_self]

theorem unitRow_mul {κ : Type} (j : κ) (x : QCol κ) : (QMat.unitRow j * x) () () = x j () := by
  classical
  rw [QMat.mul_apply, finsum_eq_single _ j]
  · simp [QMat.unitRow, QMat.single_apply]
  · intro k hk
    simp [QMat.unitRow, QMat.single_apply, hk]

theorem unitRow_sq_apply (j k l : ℕ) :
    ((QMat.unitRow j).sq.mat) k l = if k = j ∧ l = j then 1 else 0 := by
  classical
  rw [HMat.mat_sq, QMat.mul_apply, finsum_unique, QMat.adj_apply]
  simp only [QMat.unitRow, QMat.single_apply]
  split_ifs <;> simp_all

variable {ι : Type*} [Fintype ι]

theorem diagWidth_quad (y : ι → ℕ) (a : ι → ℚ) (x : QCol ℕ) :
    (diagWidth y a).quad x = ∑ i, (a i : ℝ) * Quaternion.normSq (x (y i) ()) := by
  unfold diagWidth
  rw [quad_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rat_smul_quad, sq_quad, unitRow_mul]

theorem diagWidth_apply (y : ι → ℕ) (a : ι → ℚ) (k l : ℕ) :
    (diagWidth y a).mat k l = ∑ i, if k = y i ∧ l = y i then ((a i : ℚ) : ℍ) else 0 := by
  unfold diagWidth
  rw [HMat.mat_sum, qsum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HMat.mat_rat_smul, QMat.rat_smul_apply, unitRow_sq_apply]
  split_ifs
  · exact Rat.smul_one_eq_cast _ _
  · simp


theorem unitCol_apply (j k : ℕ) : (QMat.unitCol j : QCol ℕ) k () = if k = j then 1 else 0 := by
  classical
  simp [QMat.unitCol, QMat.single_apply]

theorem diagWidth_quad_unitCol {y : ι → ℕ} (hy : Function.Injective y) (a : ι → ℚ) (i : ι) :
    (diagWidth y a).quad (QMat.unitCol (y i)) = (a i : ℝ) := by
  classical
  rw [diagWidth_quad, Finset.sum_eq_single i]
  · simp [unitCol_apply]
  · intro k _ hk
    have : y k ≠ y i := fun h => hk (hy h)
    simp [unitCol_apply, this]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem unitCol_rows (j : ℕ) (s : Finset ℕ) (hj : j ∈ s) : (QMat.unitCol j : QCol ℕ).Rows s := by
  classical
  intro k l h
  have h' : (QMat.unitCol j : QCol ℕ) k () ≠ 0 := h
  rw [unitCol_apply] at h'
  by_contra hk
  apply h'
  rw [if_neg]
  rintro rfl
  exact hk hj

theorem unitCol_ne_zero (j : ℕ) : (QMat.unitCol j : QCol ℕ) ≠ 0 := by
  intro h
  have := congrArg (fun M : QCol ℕ => M j ()) h
  simp [unitCol_apply] at this

theorem posDefOn_diagWidth {y : ι → ℕ} (hy : Function.Injective y) {a : ι → ℚ} :
    (diagWidth y a).PosDefOn (Finset.univ.image y) ↔ ∀ i, 0 < a i := by
  classical
  constructor
  · intro h i
    have := h (unitCol_rows (y i) _ (Finset.mem_image_of_mem y (Finset.mem_univ i)))
      (unitCol_ne_zero (y i))
    rw [diagWidth_quad_unitCol hy] at this
    exact_mod_cast this
  · intro h x hx hne
    rw [diagWidth_quad]
    obtain ⟨j, hj⟩ : ∃ j, x j () ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hne
      apply QMat.ext
      intro k l
      exact hcon k
    have hjm := hx hj
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hjm
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (by exact_mod_cast (h i).le) (Quaternion.normSq_nonneg)
    · refine ⟨i0, Finset.mem_univ _, mul_pos (by exact_mod_cast h i0) ?_⟩
      exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hj))

theorem diagWidth_le_iff {y : ι → ℕ} (hy : Function.Injective y) {a b : ι → ℚ} :
    diagWidth y a ≤ diagWidth y b ↔ a ≤ b := by
  constructor
  · intro h i
    have := HMat.quad_le h (QMat.unitCol (y i))
    rw [diagWidth_quad_unitCol hy, diagWidth_quad_unitCol hy] at this
    exact_mod_cast this
  · intro h
    rw [HMat.le_iff]
    intro x
    rw [diagWidth_quad, diagWidth_quad]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast h i) Quaternion.normSq_nonneg

theorem diagWidth_width (y : ι → ℕ) (a : ι → ℚ) :
    (diagWidth y a).Width (Finset.univ.image y) := by
  classical
  have hz : ∀ k l : ℕ, (diagWidth y a).mat k l ≠ 0 → ∃ i, k = y i ∧ l = y i := by
    intro k l h
    by_contra hcon
    push_neg at hcon
    apply h
    rw [diagWidth_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hcon i h1 h2
  refine HMat.Width.mk
    (show (diagWidth y a).mat.Graded Color.coeff color color from QMat.Graded.mk ?_ ?_)
    (show (diagWidth y a).mat.Rows _ ∧ (diagWidth y a).mat.Cols _ from ⟨?_, ?_⟩)
  · intro k l h
    obtain ⟨i, rfl, rfl⟩ := hz k l h
    rfl
  · intro k l
    rw [diagWidth_apply]
    apply sum_mem
    intro i _
    split_ifs
    · exact SubfieldClass.ratCast_mem _ _
    · exact zero_mem _
  · intro k l h
    obtain ⟨i, rfl, -⟩ := hz k l h
    exact Finset.mem_image_of_mem y (Finset.mem_univ i)
  · intro k l h
    obtain ⟨i, -, rfl⟩ := hz k l h
    exact Finset.mem_image_of_mem y (Finset.mem_univ i)

theorem diagonal_diagWidth {y : ι → ℕ} (hy : Function.Injective y) (a : ι → ℚ) (i : ι) :
    (diagWidth y a).diagonal (y i) = a i := by
  classical
  unfold HMat.diagonal
  rw [diagWidth_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have : y i ≠ y k := fun h => hk (hy h).symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem diagWidth_const {y : ι → ℕ} (hy : Function.Injective y) (q : ℚ) :
    diagWidth y (fun _ => q) = q • HMat.diagId (Finset.univ.image y) := by
  classical
  apply HMat.ext_apply
  intro k l
  rw [diagWidth_apply]
  show _ = (q • (HMat.diagId (Finset.univ.image y)).mat) k l
  rw [QMat.rat_smul_apply, HMat.mat_diagId, QMat.diagId_apply]
  by_cases hk : k ∈ Finset.univ.image y ∧ k = l
  · obtain ⟨hk1, rfl⟩ := hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk1
    rw [if_pos ⟨hk1, rfl⟩, Finset.sum_eq_single i]
    · simp [Rat.smul_one_eq_cast]
    · intro j _ hj
      have : y i ≠ y j := fun h => hj (hy h).symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hk, smul_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hk ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), rfl⟩

theorem diagWidth_sub (y : ι → ℕ) (a b : ι → ℚ) :
    diagWidth y a - diagWidth y b = diagWidth y (a - b) := by
  simp [diagWidth, sub_smul, Finset.sum_sub_distrib]

theorem width_mono {A : HMat ℕ} {s t : Finset ℕ} (h : A.Width s) (hst : s ⊆ t) : A.Width t :=
  HMat.Width.mk h.allowed
    (show A.mat.Rows t ∧ A.mat.Cols t from
      ⟨fun _ _ hij => hst (h.on.1 hij), fun _ _ hij => hst (h.on.2 hij)⟩)

theorem diagWidth_mem {y : ι → ℕ} (hy : Function.Injective y) {a b : ι → ℚ} {u : Finset ℕ} :
    diagWidth y a ∈ mixedDom (Finset.univ.image y) u (diagWidth y b) ↔ ∀ i, b i < a i := by
  rw [Conjectures.Bsd.SeedC10C13.C13.mem_mixedDom, diagWidth_sub, posDefOn_diagWidth hy]
  constructor
  · intro h i
    have := h.2 i
    simpa using this
  · intro h
    exact ⟨width_mono (diagWidth_width y a) Finset.subset_union_left,
      fun i => by simpa using h i⟩

end ClosureC13DiagWidthMemAux

theorem Conjectures.Bsd.ClosureC13DiagWidthMem : (∀ {ι : Type*} [Fintype ι]
    {y : ι → ℕ} (hy : Function.Injective y) {a b : ι → ℚ} {u : Finset ℕ}, Conjectures.Bsd.SeedC10C13.C13.diagWidth y a ∈
      Conjectures.Bsd.SeedC10C13.C13.mixedDom (Finset.univ.image y) u
        (Conjectures.Bsd.SeedC10C13.C13.diagWidth y b) ↔ ∀ i, b i < a i) := by
  intro ι _ y hy a b u
  exact ClosureC13DiagWidthMemAux.diagWidth_mem hy
