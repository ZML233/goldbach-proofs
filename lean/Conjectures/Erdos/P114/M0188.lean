import Conjectures.Erdos.P114.M0100
import Conjectures.Erdos.P114.M0178
import Mathlib.RingTheory.EuclideanDomain
noncomputable section
open Polynomial
namespace EHP
theorem exists_reduced_polynomial_fraction (A B : ℂ[X]) (hB : B ≠ 0) :
    ∃ N D d : ℂ[X], N * d = A ∧ D * d = B ∧ IsCoprime N D ∧
      D ≠ 0 ∧ d ≠ 0 := by
  let d := GCDMonoid.gcd A B
  have hd : d ≠ 0 := gcd_ne_zero_of_right hB
  refine ⟨A / d, B / d, d, ?_, ?_, isCoprime_div_gcd_div_gcd hB,
    right_div_gcd_ne_zero hB, hd⟩
  · simpa only [mul_comm] using EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left A B)
  · simpa only [mul_comm] using EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right A B)
theorem reduced_denominator_ne_zero (A B N D d : ℂ[X])
    (hA : A ≠ 0) (hB : B ≠ 0) (hN : N * d = A) (hD : D * d = B)
    (hc : IsCoprime N D) (ζ : ℂ)
    (hm : B.rootMultiplicity ζ ≤ A.rootMultiplicity ζ) : D.eval ζ ≠ 0 := by
  intro hz
  have hNz : N.eval ζ ≠ 0 := by
    intro hNz
    obtain ⟨a, b, hab⟩ := hc
    have H := congrArg (fun F : ℂ[X] => F.eval ζ) hab
    simp only [eval_add, eval_mul, hNz, hz, mul_zero, zero_add, eval_one,
      zero_ne_one] at H
  have hDN : D ≠ 0 := left_ne_zero_of_mul (hD ▸ hB)
  have hpos := (rootMultiplicity_pos hDN).mpr (show D.IsRoot ζ from hz)
  have hmN := rootMultiplicity_mul (x := ζ) (show N * d ≠ 0 from hN ▸ hA)
  have hmD := rootMultiplicity_mul (x := ζ) (show D * d ≠ 0 from hD ▸ hB)
  rw [hN, rootMultiplicity_eq_zero hNz, zero_add] at hmN
  rw [hD] at hmD
  omega
def equalityTarget (S : Finset ℂ) : ℂ[X] := ∏ v ∈ S, (X - C v)
theorem equalityTarget_eval_zero_iff (S : Finset ℂ) (w : ℂ) :
    (equalityTarget S).eval w = 0 ↔ w ∈ S := by
  classical
  simp [equalityTarget, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
theorem equalityTarget_comp_ne_zero (S : Finset ℂ) (p : ℂ[X])
    (hn : 0 < p.natDegree) : (equalityTarget S).comp p ≠ 0 := by
  classical
  simp only [equalityTarget, prod_comp, sub_comp, X_comp, C_comp]
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => fiber_polynomial_ne_zero p hn v)
theorem fiber_dvd_equalityTarget_comp (S : Finset ℂ) (p : ℂ[X]) (v : ℂ)
    (hv : v ∈ S) : p - C v ∣ (equalityTarget S).comp p := by
  classical
  simp only [equalityTarget, prod_comp, sub_comp, X_comp, C_comp]
  exact Finset.dvd_prod_of_mem (fun w => p - C w) hv
theorem equality_reduced_denominator_on_lemniscate
    (p : ℂ[X]) (hn : 0 < p.natDegree) (S : Finset ℂ)
    (hS : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1 → p.eval ζ ∈ S)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : ζ ∈ lemniscate p) : D.eval ζ ≠ 0 := by
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply reduced_denominator_ne_zero ((equalityTarget S).comp p) p.derivative N D d
    (equalityTarget_comp_ne_zero S p hn) hp' hN hD hc ζ
  by_cases hz : p.derivative.eval ζ = 0
  · have hmem := hS ζ hz hζ
    have hf : (p - C (p.eval ζ)).IsRoot ζ := by simp [IsRoot]
    have hm := derivative_rootMultiplicity_of_root hf
    simp only [derivative_sub, derivative_C, sub_zero] at hm
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd
      (equalityTarget_comp_ne_zero S p hn)
      (fiber_dvd_equalityTarget_comp S p (p.eval ζ) hmem) ζ
    omega
  · simp only [rootMultiplicity_eq_zero hz, Nat.zero_le]
theorem equality_reduced_field_identity (p : ℂ[X]) (S : Finset ℂ)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (z : ℂ) (hDz : D.eval z ≠ 0) :
    p.derivative.eval z * (N.eval z / D.eval z) =
      (equalityTarget S).eval (p.eval z) := by
  have hNe := congrArg (fun F : ℂ[X] => F.eval z) hN
  have hDe := congrArg (fun F : ℂ[X] => F.eval z) hD
  simp only [eval_mul, eval_comp] at hNe hDe
  rw [← hDe, ← hNe]
  field_simp
theorem equality_reduced_field_analytic (N D : ℂ[X]) :
    AnalyticOnNhd ℂ (fun z => N.eval z / D.eval z) {z | D.eval z ≠ 0} := by
  intro z hz
  exact ((AnalyticOnNhd.eval_polynomial N) z (Set.mem_univ _)).div
    ((AnalyticOnNhd.eval_polynomial D) z (Set.mem_univ _)) hz
theorem equality_reduced_field_eq_quotient (p : ℂ[X]) (S : Finset ℂ)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (z : ℂ)
    (hz : p.derivative.eval z ≠ 0) :
    N.eval z / D.eval z = (equalityTarget S).eval (p.eval z) / p.derivative.eval z := by
  have hDz : D.eval z ≠ 0 := by
    have H := congrArg (fun F : ℂ[X] => F.eval z) hD
    rw [eval_mul] at H
    exact (mul_ne_zero_iff.mp (H ▸ hz)).1
  exact (eq_div_iff hz).mpr (by
    simpa only [mul_comm] using equality_reduced_field_identity p S N D d hN hD z hDz)
theorem exists_equality_target (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∃ S : Finset ℂ, ∀ v : ℂ, v ∈ S ↔ v ∈ criticalValues p ∧ ‖v‖ = 1 := by
  classical
  let T := criticalValues p ∩ {v : ℂ | ‖v‖ = 1}
  have hT : T.Finite := (criticalValues_finite p hn).inter_of_left _
  exact ⟨hT.toFinset, fun v => hT.mem_toFinset⟩
theorem equality_remainder_at_off_circle_critical (p : ℂ[X]) (S : Finset ℂ)
    (hS : ∀ v ∈ S, ‖v‖ = 1) (ζ : ℂ) (hζ : IsCriticalPoint p ζ)
    (hoff : ‖p.eval ζ‖ ≠ 1) :
    (targetRemainder (equalityTarget S) p).eval ζ ≠ 0 := by
  have hG : (equalityTarget S).eval (p.eval ζ) ≠ 0 := by
    rw [ne_eq, equalityTarget_eval_zero_iff]
    exact fun h => hoff (hS _ h)
  have H := EuclideanDomain.div_add_mod ((equalityTarget S).comp p) p.derivative
  have He := congrArg (fun F : ℂ[X] => F.eval ζ) H
  change p.derivative.eval ζ = 0 at hζ
  simp only [eval_add, eval_mul, eval_comp, hζ, zero_mul, zero_add] at He
  simpa only [targetRemainder, He] using hG
end EHP
