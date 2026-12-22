import Conjectures.Goldbach.DswStepRoughFourthMoment.MixedK4
import Conjectures.Goldbach.DswStepRoughFourthMoment.Seat6ScaleMarks

section
-- MixedMarkedK4
open Finset Polynomial
noncomputable section
namespace Seat6Mixed
open Seat6Marks
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem signed_markedK4 {C : ℝ} (hC : 0<C) (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (f g : K[X]→ℂ) (hf : ∀P,‖f P‖≤1) (hg : ∀P,‖g P‖≤C) (M:ℝ)
    (hK : ∀F:K[X]→ℂ, (∀P,‖F P‖≤1) → DSWMain.K4 ψ F b a H ds r j ≤ M) :
    let R := valR ψ b a H r ds
    let G := fun P=>f P*g P
    let J := fun P=>f P*star (g P)
    ‖∑ x∈Seat6Conclude.sample K r j, R G x * R G x * star (R J x * R J x)‖ /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤ C^(4*ds.card)*M := by
  intro R G J
  let gs := fun P : K[X] => star (g P)
  let U := marked C f g
  let V := marked C f gs
  have hU := hK U (marked_bound hC f g hf hg)
  have hV := hK V (marked_bound hC f gs hf (by intro P; simpa only [gs,norm_star] using hg P))
  have hh := mixedK4 ψ b a H r j ds U U V V M hU hU hV hV
  let α : ℂ := (C:ℂ)^ds.card
  have hgR (x) : R G x = α * R U x := mark_row hC ψ f g b a H r ds x.1 x.2.1 x.2.2
  have hjR (x) : R J x = α * R V x := mark_row hC ψ f gs b a H r ds x.1 x.2.1 x.2.2
  have hα : star α=α := by simp [α]
  have hprod :
      (∑ x ∈ Seat6Conclude.sample K r j, R G x * R G x * star (R J x * R J x)) =
      α^4 * ∑ x ∈ Seat6Conclude.sample K r j, R U x * R U x * star (R V x * R V x) := by
    rw [mul_sum]; apply sum_congr rfl;intro x hx
    rw [hgR,hjR];simp only [star_mul,hα];ring
  rw [hprod,norm_mul,norm_pow]
  have hnorm : ‖α‖^4 = C^(4*ds.card) := by
    simp only [α,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,←pow_mul,Nat.mul_comm ds.card 4]
  rw [hnorm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hC.le _)
end Seat6Mixed
end
end
