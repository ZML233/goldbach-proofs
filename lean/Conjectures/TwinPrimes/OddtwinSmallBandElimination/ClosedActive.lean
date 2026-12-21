import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDefs
import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow

open OddCarrier Polynomial Finset
open scoped Classical

namespace SmallBandClosed
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

lemma weighted_le_active (W : Poly → ℝ) (hW : ∀ D, |W D| ≤ 1)
    {d : ℝ} {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (ha : a ≠ 0) (hv : y < v) (huv : u' + v ≤ n) (f : Multiset ℕ → ℝ)
    (A₀ C₀ : Poly × Poly → Poly)
    (hAC : ∀ r ∈ activeA y n v u' a h, (A₀ r, C₀ r) ∈ originA a h r.1 r.2 (n - v) (n - u')) :
    |BoxBase.relaxedCell W d y n a h f v u'| ≤
      ∑ r ∈ activeA y n v u' a h,
        |∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * OddGoldbach.μ C_val else 0| := by
  let inner (r : Poly × Poly) :=
    ∑ x ∈ vectors (n - u' - v),
      let A := A₀ r + r.2 * x
      let C_val := C₀ r + C a * r.1 * x
      if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
      then shareW d n f v A * OddGoldbach.μ C_val else 0
  have h1 : BoxBase.relaxedCell W d y n a h f v u' =
      ∑ r ∈ Slice.outer v h ×ˢ Slice.marks y u' h,
        W r.2 * ∑ p ∈ originA a h r.1 r.2 (n - v) (n - u'),
          if OddGoldbach.rough y (r.1 * p.1) ∧ OddGoldbach.rough y (r.2 * p.2)
          then shareW d n f v p.1 * OddGoldbach.μ p.2 else 0 := by
    rw [BoxBase.relaxedCell, sum_product]
    refine sum_congr rfl fun E _ => sum_congr rfl fun D _ => ?_
    rw [originA, sum_filter, sum_product, mul_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    by_cases he : D * Y = C a * E * X + h
    · have he' : C a * (E * X) + h = D * Y := by linear_combination -he
      simp [he, he', mul_ite, mul_left_comm (W D)]
    · have he' : ¬ C a * (E * X) + h = D * Y := fun h0 => he (by linear_combination -h0)
      simp [he, he']
  have h2 : BoxBase.relaxedCell W d y n a h f v u' =
      ∑ r ∈ activeA y n v u' a h, W r.2 * inner r := by
    rw [h1, activeA, sum_filter]
    refine sum_congr rfl fun r hr => ?_
    by_cases hne : (originA a h r.1 r.2 (n - v) (n - u')).Nonempty
    · rw [ite_eq_left hne]
      have hr_act : r ∈ activeA y n v u' a h := mem_filter.mpr ⟨hr, hne⟩
      obtain ⟨hE, hD⟩ := mem_product.mp hr
      have h0 := hAC r hr_act
      have hcop := coprime_of_originA hE (mem_filter.mp h0).2
      have hrE : OddGoldbach.rough y r.1 := Pick.prime_rough (mem_filter.mp hE).1 hv
      have hrD : OddGoldbach.rough y r.2 := Slice.marks_rough hD
      rw [originA_bij (g := fun X Y =>
        if OddGoldbach.rough y (r.1 * X) ∧ OddGoldbach.rough y (r.2 * Y)
        then shareW d n f v X * OddGoldbach.μ Y else 0)
        ha huv (Slice.outer_monic hE) (Slice.marks_monic hD) hcop h0]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      simp only [Pattern.Degree.rough_mult, hrE, hrD, true_and]
    · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero]
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hW r.2)

end SmallBandClosed
