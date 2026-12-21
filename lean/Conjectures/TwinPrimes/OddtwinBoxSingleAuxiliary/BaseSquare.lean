import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDefs

/- Weighted forms of DswLeastPrimeSignedBand.DoubleRow and
   FfsumOdd.SliceTail from CGandGameEngineLearner/goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical

namespace BoxBase
noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open DswLeastPrime (lineA shareW shareW_abs_le)
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def strandA (W : Poly → ℝ) (a : 𝓚) (y v u' degY : ℕ) (h X : Poly) : ℝ :=
  Slice.strand y v u' degY h W (C (-a) * X)

def pairA (W : Poly → ℝ) (a : 𝓚) (y v w' u' e n : ℕ) (h : Poly) : ℝ :=
  ∑ X ∈ Slice.support y e, strandA W a y v w' (n - w') h X * strandA W a y v u' (n - u') h X

theorem pairA_swap (W : Poly → ℝ) (a : 𝓚) (y v w' u' e n : ℕ) (h : Poly) :
    pairA W a y v w' u' e n h = pairA W a y v u' w' e n h :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem relaxedCell_eq_strandA (W : Poly → ℝ) {d : ℝ} {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (hv : y < v) (f : Multiset ℕ → ℝ) :
    relaxedCell W d y n a h f v u' =
      ∑ X ∈ Slice.support y (n - v), shareW d n f v X * strandA W a y v u' (n - u') h X := by
  have hfixed : ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
      (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
        if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
        then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0) =
      ∑ X ∈ Slice.support y (n - v),
        shareW d n f v X * (W D * Slice.sign y (n - u') h E D (C (-a) * X)) := by
    intro E hE D hD
    have hrE := Pick.prime_rough (mem_filter.mp hE).1 hv
    have hrD := Slice.marks_rough hD
    rw [Slice.support, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : OddGoldbach.rough y X
    · rw [ite_eq_left hx, Slice.sign, mul_sum, mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      have heq_iff : C a * (E * X) + h = D * Y ↔ E * (C (-a) * X) + D * Y = h := by
        rw [C_neg]
        constructor <;> intro hh <;> linear_combination -hh
      simp [heq_iff, rough_mul, hrE, hrD, hx, mul_ite]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun Y _ => ite_eq_right fun hh => hx (rough_mul.mp hh.2.1).2
  unfold relaxedCell
  rw [sum_congr rfl fun E hE => sum_congr rfl fun D hD => hfixed E hE D hD]
  simp_rw [strandA, Slice.strand, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem square_bound_A (W : Poly → ℝ) {d : ℝ} {y n v : ℕ} {a : 𝓚} {h : Poly}
    (hv : y < v) (U_band : Finset ℕ) {f : Multiset ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    |∑ u' ∈ U_band, relaxedCell W d y n a h f v u'| ^ 2 ≤
      ((Slice.support y (n - v)).card : ℝ) *
        ∑ w' ∈ U_band, ∑ u' ∈ U_band, |pairA W a y v w' u' (n - v) n h| := by
  let H (X : Poly) := ∑ u' ∈ U_band, strandA W a y v u' (n - u') h X
  have he : ∑ u' ∈ U_band, relaxedCell W d y n a h f v u' =
      ∑ X ∈ Slice.support y (n - v), shareW d n f v X * H X := by
    simp_rw [relaxedCell_eq_strandA W hv]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have hs : ∑ X ∈ Slice.support y (n - v), (shareW d n f v X) ^ 2 ≤
      ((Slice.support y (n - v)).card : ℝ) := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (shareW_abs_le hf v X)
  have hh : ∑ X ∈ Slice.support y (n - v), (H X) ^ 2 =
      ∑ w' ∈ U_band, ∑ u' ∈ U_band, pairA W a y v w' u' (n - v) n h := by
    simp_rw [H, sq, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he, sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hs ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [hh]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _

theorem pairA_bound (W : Poly → ℝ) (hW : ∀ D, |W D| ≤ 1)
    (a : 𝓚) (y v w' u' e n : ℕ) (h : Poly) :
    |pairA W a y v w' u' e n h| ≤
      ∑ q ∈ Slice.rows y v w' u' h, lineA a y (n - w') (n - u') e h q := by
  have hexp : pairA W a y v w' u' e n h =
      ∑ q ∈ Slice.rows y v w' u' h, (W q.J * W q.M) *
        ∑ X ∈ Slice.support y e, Slice.factor y (n - w') (n - u') h q (C (-a) * X) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    unfold pairA
    refine sum_congr rfl fun X _ => ?_
    rw [Slice.sum_rows, strandA, strandA, Slice.strand, Slice.strand]
    simp_rw [sum_mul, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun D _ => sum_congr rfl fun J _ => sum_congr rfl fun M _ =>
      by dsimp only [Slice.factor]; ring
  rw [hexp]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul
    (hW _) (hW _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

end
end BoxBase
