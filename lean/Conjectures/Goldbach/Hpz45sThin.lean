import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz45sThin : (by
  classical
  exact
    ∀ (I : Finset ℕ) (p : ℕ → ℚ) (r : ℚ),
      (∀ i ∈ I, 0 ≤ p i) → (∑ i ∈ I, p i) = 1 →
      0 < r → r ≤ ∑ i ∈ I, (p i)^2 →
      let ok := fun q : ℕ → ℚ =>
        (∀ i ∈ I, 0 ≤ q i ∧ q i ≤ (p i)^2) ∧ (∑ i ∈ I, q i) = r
      let D := fun q : ℕ → ℚ => ∑ i ∈ I, max 0 (r * p i - q i)
      ∃ q : ℕ → ℚ, ok q ∧ D q = D (fun i => (p i)^2) ∧
        ∀ v : ℕ → ℚ, ok v → D q ≤ D v) := by
  classical
  intro I p r hp ht hr hs ok D
  let l := fun i => min (r * p i) ((p i)^2)
  let L := ∑ i ∈ I, l i
  let U := ∑ i ∈ I, (p i)^2
  have hl : L ≤ r := by
    calc
      L ≤ ∑ i ∈ I, r * p i := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = r := by rw [← Finset.mul_sum,ht,mul_one]
  change r ≤ U at hs
  have ex : ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ L + t * (U-L) = r := by
    rcases hl.eq_or_lt with h|h
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    have a : 0 < U-L := by linarith
    exact ⟨(r-L)/(U-L),div_nonneg (by linarith) a.le,
      (div_le_iff₀ a).mpr (by linarith),by rw [div_mul_cancel₀ _ a.ne'];linarith⟩
  obtain ⟨t,h0,h1,he⟩ := ex
  let q := fun i => l i + t * ((p i)^2 - l i)
  have bd (i) : l i ≤ q i ∧ q i ≤ (p i)^2 := by
    have a : 0 ≤ (p i)^2 - l i := sub_nonneg.mpr (min_le_right _ _)
    unfold q
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg h0 a)
    · linarith [mul_le_of_le_one_left a h1]
  have eq : D q = D (fun i => (p i)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    have a := bd i
    unfold l at a
    simp only [max_def]
    rw [min_def] at a
    split_ifs at a ⊢ <;> linarith
  refine ⟨q,⟨fun i hi => ⟨le_trans (le_min (mul_nonneg hr.le (hp i hi)) (sq_nonneg _)) (bd i).1,
    (bd i).2⟩,?_⟩,eq,?_⟩
  · unfold q
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    exact he
  · intro v hv
    rw [eq]
    apply Finset.sum_le_sum
    intro i hi
    exact max_le_max le_rfl (sub_le_sub_left (hv.1 i hi).2 _)
