import Conjectures.Goldbach.DswStepRoughFourthMoment.MainAssembly
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedElementary

section
-- MixedK4
open Finset Polynomial
noncomputable section
namespace Seat6Mixed
open scoped Classical
theorem four_mixed {Ω : Type*} (S : Finset Ω) (f₀ f₁ f₂ f₃ : Ω → ℂ) (T : ℝ)
    (hT : 0≤T) (h₀ : ∑ x∈S, ‖f₀ x‖^4 ≤ T) (h₁ : ∑ x∈S, ‖f₁ x‖^4 ≤ T)
    (h₂ : ∑ x∈S, ‖f₂ x‖^4 ≤ T) (h₃ : ∑ x∈S, ‖f₃ x‖^4 ≤ T) :
    ‖∑ x∈S, f₀ x * f₁ x * star (f₂ x * f₃ x)‖ ≤ T := by
  classical
  have h := Score4DSW.four_row S ({()} : Finset Unit) (fun _ => 1) (fun x _ => f₀ x) (fun x _ => f₁ x)
      f₂ f₃ (by intro; intros; norm_num)
  simp only [Score4DSW.avg,sum_singleton,one_mul,← pow_mul,Nat.reduceMul] at h
  have m₀ : 0 ≤ ∑ x∈S, ‖f₀ x‖^4 := sum_nonneg fun _ _ => by positivity
  have m₁ : 0 ≤ ∑ x∈S, ‖f₁ x‖^4 := sum_nonneg fun _ _ => by positivity
  have m₂ : 0 ≤ ∑ x∈S, ‖f₂ x‖^4 := sum_nonneg fun _ _ => by positivity
  have m₃ : 0 ≤ ∑ x∈S, ‖f₃ x‖^4 := sum_nonneg fun _ _ => by positivity
  have hS := mul_le_mul (mul_le_mul h₀ h₁ m₁ hT) (mul_le_mul h₂ h₃ m₃ hT)
     (mul_nonneg m₂ m₃) (mul_nonneg hT hT)
  have hu : (∑ x∈S, ‖f₀ x‖ * ‖f₁ x‖ * (‖f₂ x‖ * ‖f₃ x‖)) ≤ T := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hT
    exact h.trans (hS.trans_eq (by ring))
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,norm_star] using hu

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Obs (K : Type) [Semiring K] := Polynomial K × Polynomial K × Polynomial K
def valR (ψ:K→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (f:K[X]→ℂ) (x:Obs K) :=
    Seat6ExactRow.prim ψ f b a H r ds x.1 x.2.1 x.2.2
theorem mixedK4 (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ) (f₀ f₁ f₂ f₃ : K[X]→ℂ) (M:ℝ)
    (hm₀ : DSWMain.K4 ψ f₀ b a H ds r j ≤ M) (hm₁ : DSWMain.K4 ψ f₁ b a H ds r j ≤ M)
    (hm₂ : DSWMain.K4 ψ f₂ b a H ds r j ≤ M) (hm₃ : DSWMain.K4 ψ f₃ b a H ds r j ≤ M) :
    let R := valR ψ b a H r ds
    ‖∑ x ∈ Seat6Conclude.sample K r j, R f₀ x * R f₁ x * star (R f₂ x * R f₃ x)‖ /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤ M := by
  intro R
  let D : ℝ := (Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hD : 0<D := by dsimp [D]; positivity
  have hM := (DSWMain.K4_nonneg ψ f₀ b a H ds r j).trans hm₀
  have h (f:K[X]→ℂ) (hf:DSWMain.K4 ψ f b a H ds r j ≤ M) :
      ∑ x ∈ Seat6Conclude.sample K r j, ‖R f x‖^4 ≤ M*D := by
    have hs := (div_le_iff₀ hD).mp hf
    simpa only [Seat6Conclude.sample,sum_product,sum_filter,R,valR] using hs
  apply (div_le_iff₀ hD).mpr
  exact four_mixed _ _ _ _ _ (M*D) (mul_nonneg hM hD.le) (h _ hm₀) (h _ hm₁) (h _ hm₂) (h _ hm₃)
end Seat6Mixed
end
end
