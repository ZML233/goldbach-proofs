import Conjectures.Erdos.P114.M4477
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
open Polynomial Complex MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem large_slice_arctan_lower :
    (19/25:ℝ) < (2/Real.pi)*Real.arctan ((1/6:ℝ)/(1/16)) := by
  have ha := Real.arctan_lt_self (by norm_num : (0:ℝ)<3/8)
  rw [show (1/6:ℝ)/(1/16)=(3/8:ℝ)⁻¹ by norm_num,
    Real.arctan_inv_of_pos (by norm_num)]
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ Real.pi_pos).mpr
  linarith only [ha,Real.pi_gt_d2]
theorem large_parallel_slices_many_roots (F : ℂ[X]) (hF : F.Monic)
    (hn : 256≤F.natDegree) (k : ℕ) (hkn : 256*k≤33*F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hS : (∑ i, ‖ξ i‖)<(229/100:ℝ)) (hD : lineDeficit F≤(4/5:ℝ)) :
    ∃ θ ∈ Icc (0:ℝ) (2*Real.pi), (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0 ∧
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 (1/16:ℝ) ∧
        ENNReal.ofReal (1/256:ℝ) ≤ volume E ∧ ∀ h∈E,
        9*F.natDegree < 25*realRootCountIn (realSlice F (Complex.exp ((θ:ℂ)*I)) h)
          (Icc (-(1/6:ℝ)) (1/6)) := by
  let B : ℝ := (269/50)/Real.pi
  have hB : 0<B := by dsimp [B]; positivity
  have hbudget : 2*(2*(∑ i,‖ξ i‖)+lineDeficit F)≤2*Real.pi*B := by
    have hcancel : 2*Real.pi*B=2*(269/50:ℝ) := by dsimp [B]; field_simp
    rw [hcancel]
    linarith only [hS,hD]
  obtain ⟨θ,hθ,hdir,E,hEm,hEs,hvol,hroots⟩ :=
    exists_parallel_slices_root_lower_bound F hF (by omega) k (by omega)
      ξ hξ (1/6) (1/16) (1/16) B (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hB hbudget
  refine ⟨θ,hθ,hdir,E,hEm,hEs,?_,?_⟩
  · norm_num at hvol ⊢
    exact hvol
  · intro h hh
    have hcount := hroots h hh
    have hm := mul_le_mul_of_nonneg_left large_slice_arctan_lower.le
      (Nat.cast_nonneg (α:=ℝ) (F.natDegree-k))
    rw [← mul_assoc] at hm
    have hpenalty : B/((1-(1/16:ℝ))*(1/16))<59/2 := by
      dsimp only [B]
      rw [div_div]
      apply (div_lt_iff₀ (mul_pos Real.pi_pos (by norm_num))).mpr
      linarith only [Real.pi_gt_d2]
    have hratio : 256*(k:ℝ)≤33*(F.natDegree:ℝ) := by exact_mod_cast hkn
    have hnR : (256:ℝ)≤F.natDegree := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : k≤F.natDegree)] at hm hcount
    have hfinal : (9:ℝ)*F.natDegree < 25*(realRootCountIn
        (realSlice F (Complex.exp ((θ:ℂ)*I)) h) (Icc (-(1/6:ℝ)) (1/6)) : ℝ) := by
      linarith only [hcount,hm,hpenalty,hS,hratio,hnR]
    exact_mod_cast hfinal
end EHP
