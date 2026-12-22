import Mathlib.Analysis.Complex.Basic
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore

section
-- Seat6ScaleMarks
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Marks
open Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma W_scale (f : K[X] → ℂ) (s : ℂ) (A : K[X]) :
    W (fun P=>s*f P) A = s^(normalizedFactors A).card * W f A := by
  unfold W
  induction normalizedFactors A using Multiset.induction_on with
  | empty => simp
  | cons P T ih => simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,ih];ring
lemma term_scale (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (s:ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w A t : K[X]) :
    term ψ (fun P=>s*f P) b a H r ds u c w A t = s^ds.card * term ψ f b a H r ds u c w A t := by
  classical
  by_cases hd : Squarefree A ∧ dt A=ds
  · have hn : (normalizedFactors A).card = ds.card := by
      simpa only [dt,Multiset.card_map] using congrArg Multiset.card hd.2
    simp only [term,if_pos hd,W_scale,hn];ring
  · simp [term,hd]
theorem prim_scale (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (s:ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) :
    prim ψ (fun P=>s*f P) b a H r ds u c w = s^ds.card * prim ψ f b a H r ds u c w := by
  classical
  simp only [prim,mul_sum]
  apply sum_congr rfl; intro A hA
  apply sum_congr rfl; intro t ht
  by_cases h : IsCoprime t A
  · simp only [if_pos h,term_scale]
  · simp [h]
def marked (C : ℝ) (f g : K[X]→ℂ) (P : K[X]) : ℂ := f P*g P/(C:ℂ)
lemma marked_bound {C : ℝ} (hC : 0<C) (f g : K[X]→ℂ)
    (hf : ∀ P, ‖f P‖≤1) (hg : ∀ P, ‖g P‖≤C) (P : K[X]) : ‖marked C f g P‖≤1 := by
  simp only [marked,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  apply (div_le_iff₀ hC).mpr
  exact mul_le_mul (hf P) (hg P) (norm_nonneg _) zero_le_one
theorem mark_row {C : ℝ} (hC : 0<C) (ψ : K → ℂ) (f g : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) :
    prim ψ (fun P=>f P*g P) b a H r ds u c w = (C:ℂ)^ds.card * prim ψ (marked C f g) b a H r ds u c w := by
  rw [←prim_scale]
  congr 1
  funext P
  have hn : (C:ℂ)≠0 := by exact_mod_cast hC.ne'
  simp only [marked];field_simp
end Seat6Marks
end
end
