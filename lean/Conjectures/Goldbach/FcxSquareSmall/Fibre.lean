import Conjectures.Goldbach.FcxSquareSmall.HeightInequality

/-
SPDX-License-Identifier: Apache-2.0
An absolute estimate for the dihedral fibre. Adapted in part from
Conjectures.Erdos.Oai14OrderTriple.Archimedean and Covers by OpenAI.
The interval [1,2) uses only the short flags.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem isolated_comparison : ComparisonIso .first :=
  Completion.SufficesIso.comparison (Realization.suffices_boundIso _)

section
variable {K : Type*} [Field K] [CharZero K] {X Y : ℤ} {x y v w u : K}

/-- In the exceptional square class the dihedral code does not supply
a quadratic subfield. Outside it, both signs of the cube are allowed. -/
lemma avoidIso (hXY : ¬ IsSquare (-3*X*Y))
    (hx : x^2 = X) (hy : y^2 = Y) (hv : v*(x-y) = x+y) : Avoid v := by
  intro ρ hρ r he
  have hv' : (v^2-1)*(x-y)^2 = 4*x*y := by
    rw [sub_mul,← mul_pow,hv]
    ring
  have ht : 4*x*y = ρ*(r:K)*((X:K)-Y) := by
    rw [← hv',he,← hx,← hy,sq_sub_sq, show (x-y)^2 = (x-y)*(x-y) by ring]
    linear_combination ρ*(r:K)*(x-y)*hv
  have hh := congrArg (fun z : K => z^2) ht
  simp only [mul_pow,hx,hy,hρ] at hh
  have hh' : 4^2 * (X:ℚ) * Y = -3 * r^2 * ((X:ℚ)-Y)^2 := by
    apply Rat.cast_injective (α := K)
    push_cast
    exact hh
  apply hXY
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨3*r*((X:ℚ)-Y)/4,?_⟩
  push_cast
  linear_combination -3/16*hh'

namespace Quadratic
lemma dIso (hw : Shape.hex.Root w) (hXY : ¬ IsSquare (-3*X*Y)) (hne : X ≠ Y)
    (hx : x^2 = X) (hy : y^2 = Y) (hv : u^3*(x-y)=x+y) :
    Nonrational w u ∧ Found (slope w u) := by
  have ha := avoidIso hXY hx hy hv
  have hu : u^3 ≠ 0 := by
    intro he
    rw [he,zero_mul] at hv
    have e : x = -y := eq_neg_of_add_eq_zero_left hv.symm
    apply hne
    apply Int.cast_injective (α:=K)
    rw [← hx,← hy,e,neg_sq]
  obtain ⟨hρ,he⟩ := key hw hu ha
  refine ⟨avoid_mark hw ha,?_⟩
  have ht : 4*x*y = (w-w^2)*code (slope w u)*((X:K)-Y) := by
    have h : ((u^3)^2-1)*(x-y)^2 = 4*x*y := by
      rw [sub_mul,← mul_pow,hv]; ring
    rw [← h,he,← hx,← hy,sq_sub_sq,show (x-y)^2=(x-y)*(x-y) by ring]
    linear_combination (w-w^2)*code (slope w u)*(x-y)*hv
  have hh := congrArg (fun z : K => z^2) ht
  simp only [mul_pow,hx,hy,hρ] at hh
  refine found (d:=4^2*(X:ℚ)*Y/(-3*((X:ℚ)-Y)^2)) ?_
    (fun q h => ha _ hρ q (h ▸ he))
  have hd : (X:K)-Y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  push_cast
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))]
  linear_combination -hh

end Quadratic
end

section
private lemma root_bound {z r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hc : z^3 = 3*s^2*z + 2*(2*r^3-s^3)) : z ≤ 2*r := by
  by_contra! hh
  have h₁ : 0 ≤ (r-s)*(2*r^2+2*r*s-s^2) :=
    mul_nonneg (by linarith) (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hsr)])
  have h₂ : 0 < (z-2*r)*(z^2+2*r*z+4*r^2-3*s^2) :=
    mul_pos (by linarith) (by nlinarith [mul_pos hr (show 0 < z by linarith)])
  linarith only [hc,h₁,h₂]

lemma archIso_root {z M a : ℝ} (hz : 0 < z) (hM : 0 < M) (ha : 0 ≤ a)
    (ha' : a ≤ M) (hc : z^3 = 3*a^(2/3:ℝ)*z + 2*(2*M-a)) :
    log z / 2 ≤ log M / 6 + log 2 / 2 := by
  let r := M^(1/3:ℝ)
  let s := a^(1/3:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have he : r^3 = M := by
    rw [show r = M ^ (((3:ℕ):ℝ)⁻¹) by simp [r]]
    exact rpow_inv_natCast_pow hM.le (by decide)
  have he' : s^3 = a := by
    rw [show s = a ^ (((3:ℕ):ℝ)⁻¹) by simp [s]]
    exact rpow_inv_natCast_pow ha (by decide)
  have ha₂ : a^(2/3:ℝ) = s^2 := by
    unfold s
    rw [← rpow_mul_natCast ha]
    norm_num
  have hu : z ≤ 2*r := by
    apply root_bound hr hs (rpow_le_rpow ha ha' (by norm_num))
    rw [he,he',← ha₂]
    exact hc
  have hl := log_le_log hz hu
  rw [log_mul (by norm_num) hr.ne'] at hl
  have hlog : log M = 3*log r := by rw [← he,log_pow,Nat.cast_ofNat]
  linarith only [hl,hlog]

lemma Signed.archIso {t u v : ℕ} {X Y' : ℤ} (h : Signed t u v X Y')
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y') :
    termInfinity (x+y) (x-y) ≤ logHt t u v / 6 + log 2 / 2 := by
  have hpos := h.sum.a_pos
  have hm : 0 < (max t (max u v) : ℕ) := by omega
  have he : v+u+t = 2*max t (max u v) := by rcases h.sum.eqn with he|he|he <;> omega
  have he' : (v:ℝ)+u+t = 2*(max t (max u v) : ℕ) := by exact_mod_cast he
  have hs := Y_cube x y
  rw [h.norm_diff hx hy,h.norm_left hx,h.norm_right hy,eq_sub_of_add_eq he'] at hs
  exact archIso_root (Y_pos (by
    rw [h.norm_left hx,h.norm_right hy]
    have := h.sum.c_pos
    positivity)) (by exact_mod_cast hm) (Nat.cast_nonneg _)
    (by exact_mod_cast le_max_left t (max u v)) hs

end
end OrderTriple
end
