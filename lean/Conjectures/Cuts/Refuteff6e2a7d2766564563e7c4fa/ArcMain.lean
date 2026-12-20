import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcLift
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcPrimeBase
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcRound
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcUnitBasic

/-! A periodic estimate for prime weights can be compared directly
to the sieve on the prime divisors of the rational denominator.
Both main terms are exactly the same sum over units. -/

namespace GN06.Arc
open Finset GN06.ColumnGraph

noncomputable section
variable {M d J r q X lo hi : ℕ} {β : ℝ} {A : ℕ → ℂ}

set_option maxRecDepth 8192 in
def principal (C : ℝ) (q X : ℕ) (t : ℝ) : ℝ :=
  C * Real.sqrt q * Real.sqrt X * Real.sqrt (1 + 2 * (X:ℝ) * |t|) *
    Real.log (4 * (q:ℝ) * X)^2

set_option maxRecDepth 8192 in
def rounding (q hi : ℕ) (t : ℝ) : ℝ :=
  64 * (2:ℝ)^161 * q * (1 + ((hi:ℝ)+1) * |t|)

set_option maxRecDepth 8192 in
theorem round_unit [NeZero q] (M : ℕ) (hp : Function.Periodic A q)
    (ha : ∀ n, ‖A n‖ ≤ 1) (hl : lo ≤ hi) (β : ℝ)
    (hb : ∀ n, factor M * unitWeight q n ≤ (2:ℝ)^161) :
    factor M * ‖(∑ n ∈ Icc lo hi, (unitWeight q n:ℂ) * A n * phase (n*β)) -
      unitMean q A * (∑ n ∈ Icc lo hi, phase (n*β))‖ ≤ rounding q hi β := by
  let W := (q:ℝ) / q.totient
  let L := fun n => (unitWeight q n:ℂ) * A n
  have hW : 0 ≤ W := by unfold W; positivity
  have h₀ : factor M * W ≤ (2:ℝ)^161 := by
    have he : unitWeight q 1 = W := by
      unfold unitWeight
      rw [ite_eq_left (Nat.coprime_one_left q)]
    rw [← he]
    exact hb 1
  have h₁ : Function.Periodic L q := by
    intro n
    simp only [L,unit_periodic q n,hp n]
  have h₂ (n) : ‖L n‖ ≤ W := by
    unfold L
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (abs_nonneg _) (ha n)).trans
    unfold unitWeight
    split
    · exact (abs_of_nonneg hW).le
    · simpa only [abs_zero] using hW
  have he := round_icc (NeZero.pos q) h₁ h₂ hW hl β
  unfold L at he
  rw [mean_unitWeight] at he
  refine (mul_le_mul_of_nonneg_left he (factor_nonneg M)).trans ?_
  unfold rounding
  rw [← mul_assoc, ← mul_assoc, mul_left_comm (factor M) 64]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by norm_num)) (by positivity))
    (by positivity)

set_option maxRecDepth 8192 in
private theorem combine (hM : 0 < M) {P Q T : ℂ} {E R : ℝ}
    (hp : ‖P - T‖ ≤ E) (hq : factor M * ‖Q - T‖ ≤ R) :
    ‖(factor M:ℂ) * P - (factor M:ℂ) * Q‖ ≤ E + R := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (factor_nonneg M)]
  have ht := norm_sub_le_norm_sub_add_norm_sub P T Q
  rw [norm_sub_rev T Q] at ht
  refine (mul_le_mul_of_nonneg_left ht (factor_nonneg M)).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (factor_le hM)).trans hp) hq

set_option maxRecDepth 8192 in
/-- All the analytic error terms here have explicit exponents.
The interval on the right can use any right endpoint in the band. -/
def PrimeArc : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {M d J r X : ℕ}, 0 < M → 0 < d → 0 < J → r.Coprime M →
    3 ≤ r → M*d < r → r+M*(J-1) ≤ 2*X →
    (∀ n, factor M * unitWeight (M*d) n ≤ (2:ℝ)^161) →
    ∀ (a : ℤ) (β : ℝ), |β/(M:ℝ)| ≤ 1/2 →
      ‖series J M r (PrimeWeights.F M) (a/(d:ℝ)+β) -
        series J M r (PrimeWeights.G (extra M d)) (a/(d:ℝ)+β)‖ ≤
        principal C (M*d) X (β/M) + rounding (M*d) (r+M*(J-1)) (β/M)

set_option maxRecDepth 8192 in
theorem primeArc_of_periodic (h : PeriodicPrime) : PrimeArc := by
  obtain ⟨C,hC,hp⟩ := h
  refine ⟨C,hC,?_⟩
  intro M d J r X hM hd hJ hr hlo hq hhi hW a β hb
  have : NeZero (M*d) := ⟨(Nat.mul_pos hM hd).ne'⟩
  have hs := select_periodic hM hd r a
  have hn := select_bound M d r a
  have h₀ := hp (M*d) r (r+M*(J-1)) X (β/M) (select M d r a) hlo (Nat.le_add_right ..)
    hhi hq hb hs hn
  have h₁ := round_unit M hs hn (Nat.le_add_right r (M*(J-1))) (β/M) hW
  have he := combine hM h₀ h₁
  rw [selected_sum hM hd hJ _ _ _ _ _ (factor_log M r),
    selected_sum hM hd hJ _ _ (factor M) _ _ (unitWeight_progression hM hd hr),
    ← mul_sub,norm_mul,phase_norm,one_mul] at he
  exact he

end
end GN06.Arc
