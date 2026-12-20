import Conjectures.Erdos.P114.M0072
import Conjectures.Erdos.P114.M0075
import Conjectures.Erdos.P114.M0104
noncomputable section
open Polynomial
namespace EHP
def IsMaximizer (n : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p
theorem isExtremalForm_of_single_unit_critical_value (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    IsExtremalForm p.natDegree p := by
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hn v hc
  refine ⟨z₀, -v, by simpa using hv, ?_⟩
  simpa [extremalPolynomial] using hz₀
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
theorem comparison_of_dominating_single_critical_value
    (n : ℕ) (hn : 0 < n) (p q : ℂ[X])
    (hq : q.Monic) (hqn : q.natDegree = n) (hdom : length p ≤ length q)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint q ζ → q.eval ζ = v) :
    length p ≤ length (model n) := by
  have hform := isExtremalForm_of_single_unit_critical_value q hq (by omega) v hv hc
  rw [hqn] at hform
  exact hdom.trans_eq (length_eq_model_of_isExtremalForm hn hform)
theorem isMaximizer_of_model_equality
    (hmain : MainInequality) (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hpn : p.natDegree = n) (heq : length p = length (model n)) :
    IsMaximizer n p := by
  refine ⟨hp, hpn, fun q hq hqn => ?_⟩
  rw [heq]
  exact hmain n q hn hq hqn
end EHP
