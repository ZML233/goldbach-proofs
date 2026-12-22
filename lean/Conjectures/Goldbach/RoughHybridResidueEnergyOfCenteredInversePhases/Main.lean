import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Expand
import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Kernel

noncomputable section
open Finset
open scoped Classical
namespace Hybrid


private lemma csw (I : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i ∈ I, u i * Real.sqrt (v i))^2 ≤ (∑ i ∈ I, u i) *
        ∑ i ∈ I, u i * v i := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (u i))
    (fun i => Real.sqrt (u i) * Real.sqrt (v i))
  simp_rw [← mul_assoc,← sq, mul_pow,Real.sq_sqrt (hu _), Real.sq_sqrt (hv _)] at h
  exact h

theorem main (geo : ∀ (q t s L : ℕ) [NeZero (q*t)], 2 ≤ q → 0 < t →
    s < q*t → L ≤ q → ∀ w : ℕ → ℂ,
    ‖∑ j ∈ range L, w j * e (q*t) s j‖ ≤ 2 * q * (t:ℝ) * K q t s * V L w)
    (row : ∀ q t a : ℕ, 2 ≤ q → 0 < t → a < t →
      (∑ h ∈ Ico 1 q, W q t a h) ≤ 2 * (1+Real.log q) / t)
    (q t L : ℕ) [NeZero q] (hq : 2 ≤ q) (ht : 0 < t) (hc : t.Coprime q) (htq : t ≤ q)
    (hL : L ≤ q) (w f : ℕ → ℂ) (d u : ℤ)
    (hf : ∀ j : ℕ, f j = (q:ℂ)⁻¹ * ∑ h ∈ Ico 1 q, cost q d u h * e q h j) :
    energy t L (fun j => w j * f j) ≤
      64 * ((q.divisors.card:ℝ)^4) * q * (1+Real.log q)^2 * V L w^2 := by
  let _ : NeZero t := ⟨by omega⟩
  have hq0 : 0 < (q:ℝ) := by positivity
  have ht0 : 0 < (t:ℝ) := by positivity
  let P := 2 * (t:ℝ) * q.divisors.card * Real.sqrt q * V L w
  have hV : 0 ≤ V L w := by unfold V; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hW (a h : ℕ) : 0 ≤ W q t a h := by unfold W K;positivity
  have per (a : ℕ) (ha : a ∈ range t) :
      ‖twist t L (fun j => w j * f j) a‖ ^ 2 ≤
      (P^2 * (2 * (1+Real.log q) / t)) *
        ∑ h ∈ Ico 1 q, W q t a h * (Nat.gcd h q : ℝ) := by
    have upper : ‖twist t L (fun j => w j * f j) a‖ ≤
        P * ∑ h ∈ Ico 1 q, W q t a h * Real.sqrt (Nat.gcd h q : ℝ) := by
      rw [twisted _ _ _ d u a w f hf,norm_mul,norm_inv,Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans ?_
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun h hh => ?_
      rw [norm_mul]
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (cost_bound q d u h hh) (geo q t (n q t a h) L hq ht
          (Nat.mod_lt _ (by positivity)) hL w) (norm_nonneg _) (by positivity))
        (by positivity : 0 ≤ (q:ℝ)⁻¹))
      unfold P W
      exact le_of_eq (by field_simp)
    refine (pow_le_pow_left₀ (norm_nonneg _) upper 2).trans ?_
    rw [mul_pow,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (csw _ (W q t a) (fun h => (Nat.gcd h q:ℝ)) (hW a) (fun _ => by positivity)).trans
      (mul_le_mul_of_nonneg_right (row q t a hq ht (mem_range.mp ha))
        (sum_nonneg fun h _ => mul_nonneg (hW _ _) (by positivity)))
  have h := sum_le_sum per
  rw [parse,← mul_sum] at h
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast show 1 ≤ q by omega)
  have hn : (1:ℝ) ≤ q.divisors.card := by
    exact_mod_cast card_pos.mpr (show q.divisors.Nonempty from ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩)
  apply le_of_mul_le_mul_left _ ht0
  refine h.trans ((mul_le_mul_of_nonneg_left (total q t hq ht hc htq) (by positivity)).trans ?_)
  calc
    _ = (t:ℝ) * (32 * (q.divisors.card:ℝ)^3 * q * (1+Real.log q)^2 * V L w^2) := by
      unfold P
      simp only [mul_pow,Real.sq_sqrt hq0.le]
      field_simp
      ring
    _ ≤ _ := by gcongr <;> norm_num

end Hybrid
