import Conjectures.Erdos.P114.M4322
import Conjectures.Erdos.P114.M4511
import Conjectures.Erdos.P114.M0711
open Finset Polynomial Metric EHP
namespace EHP.Certificates
private theorem root_bound_cast (m : ℕ) (A : ℚ) (j : ℕ) :
    ((interpolationRootCoefficient (𝕜:=ℚ) m A j):ℝ) = interpolationRootCoefficient m (A:ℝ) j := by
  match j with
  | 0 | 1 | 2 | 3 | _+4 => simp [interpolationRootCoefficient]
private theorem slice_bound_cast (n k : ℕ) (A s H v : ℚ) (j : ℕ) :
    ((interpolationSliceBound (𝕜:=ℚ) n k A s H v j):ℝ)=interpolationSliceBound n k (A:ℝ) s H v j := by
  simp [interpolationSliceBound]
private theorem coefficient_bound_cast (n k : ℕ) (A : ℚ) (U : ℕ → ℚ) (j : ℕ) :
    ((interpolationCoefficientBound (𝕜:=ℚ) n k A U j):ℝ)=
      interpolationCoefficientBound n k (A:ℝ) (fun i => (U i:ℝ)) j := by
  by_cases h : j<k <;> simp [interpolationCoefficientBound,h,root_bound_cast]
private theorem interpolation_tail_cast (w : InterpolationRow) (j : ℕ) :
    (w.tail j:ℝ)=higherCoefficientTail w.k j (w.H:ℝ) (fun i => (w.low i:ℝ)) := by
  simp [InterpolationRow.tail,higherCoefficientTail,←Nat.choose_eq_fast_choose]
theorem InterpolationRow.line_deficit (w : InterpolationRow) (n : ℕ) (h : w.valid n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hD : diam (criticalValues F)=2) : 4/5<lineDeficit F := by
  obtain ⟨hn,hk,hkn,hA,hH,hHs,hγ,hγ₁,hr,hv,hcap,hang,hdisk,hrec,hdom,hval⟩ := h
  have hcapR := (Rat.cast_le (K:=ℝ)).mpr hcap
  push_cast at hcapR
  apply normalized_line_deficit_of_interpolation_bounds n w.k hn hk hkn
    (w.A:ℝ) w.s w.H w.γ w.r w.v (by exact_mod_cast hA) (by exact_mod_cast hH)
    (by exact_mod_cast hHs) (by exact_mod_cast hγ) (by exact_mod_cast hγ₁)
    (by exact_mod_cast hr) (by exact_mod_cast hv) hcapR
    (fun j => (w.low j:ℝ)) ?_ ?_ ?_ ?_ ?_ F hF hd hc hD
  · have hR := (Rat.cast_lt (K:=ℝ)).mpr hang
    push_cast [Rat.cast_max] at hR
    exact hR
  · have hR := (Rat.cast_le (K:=ℝ)).mpr hdisk
    push_cast at hR
    exact hR
  · intro j hj
    have hq := hrec (⟨j,by omega⟩ : Fin (w.k-1))
    have hR := Rat.cast_le (K:=ℝ) |>.mpr hq
    push_cast [slice_bound_cast,interpolation_tail_cast] at hR
    simpa only [Nat.cast_succ] using hR
  · have hR := Rat.cast_lt (K:=ℝ) |>.mpr hdom
    push_cast [coefficient_bound_cast] at hR
    simpa only [Nat.cast_succ] using hR
  · have hR := Rat.cast_lt (K:=ℝ) |>.mpr hval
    push_cast [coefficient_bound_cast] at hR
    simpa only [Nat.cast_succ] using hR
theorem InterpolationRow.comparison (w : InterpolationRow) (n : ℕ) (h : w.valid n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  have hn : 28≤n := h.1
  apply uniform_circle_comparison_of_collinear_line_bound n hn _ p hp hd
  intro F hF hdeg hc hD w₀ u hu _
  have hb := affine_line_deficit_of_normalized_diameter F hF (by omega) (by rw [hD]; norm_num) (4/5)
    (fun G hG hdG hcG hDG => w.line_deficit n h G hG (hdG.trans hdeg) hcG hDG) w₀ u hu
  simpa only [hD,div_self (by norm_num : (2:ℝ)≠0),Real.one_rpow,mul_one] using hb
end EHP.Certificates
