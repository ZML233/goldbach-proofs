import Conjectures.TriangleLogSaving.SI16V2.Detect

/- Remove the harmless integer turns and a twist determined by the left
endpoint. The derivative of the remaining phase in log coordinates is
exactly the displacement of the inverse scan from its constant-speed model. -/

namespace Sixteen
open Real Finset
noncomputable section

def central (X δ : ℝ) := Set.Icc (X+δ*X/4) (X+3*(δ*X)/4)
def baseTwist (X u : ℝ) := u-2*π*X
def leftPhase (X u H : ℝ) (B : ℝ → ℝ) (x : ℝ) :=
  theta u H B x - 2*π*x - baseTwist X u * log x
def velocity (X u H : ℝ) (B : ℝ → ℝ) (x : ℝ) :=
  invY u H B x - 2*π*x - baseTwist X u

variable {D : ℕ → ℝ} {w B : ℝ → ℝ} {X δ u H x r : ℝ} {k K : ℕ} {a : ℕ → ℂ}

lemma Sweep.inner (h : Sweep D X δ u H B) (hx : x ∈ central X δ) :
    x ∈ Set.Ioo (Y B u) (Y B (u+H)) := by
  rw [h.start,h.finish]
  obtain ⟨h₁,h₂⟩ := hx
  constructor <;> linarith only [h₁,h₂,mul_pos h.dp h.xp]

lemma Sweep.interior (h : Sweep D X δ u H B) (hx : x ∈ central X δ) :
    x ∈ spanY u H B := Set.Ioo_subset_Icc_self (h.inner hx)

lemma Sweep.crange (h : Sweep D X δ u H B) (hx : x ∈ central X δ) :
    X ≤ x ∧ x ≤ 2*X := ⟨h.lo.trans (h.inner hx).1.le,(h.inner hx).2.le.trans h.hi⟩

lemma Sweep.mid (h : Sweep D X δ u H B) : X+δ*X/2 ∈ central X δ := by
  constructor <;> linarith only [mul_pos h.dp h.xp]

lemma Sweep.central_wt (h : Sweep D X δ u H B) (hk : (K:ℝ) = 4*X)
    (hx : (k:ℝ) ∈ central X δ) {m : ℝ}
    (hm : ∀ x, δ/64 ≤ x → x ≤ 1-δ/64 → m ≤ w x) :
    k ∈ band u H B K ∧ m ≤ wt w u H B k := by
  have hb := h.interior hx
  obtain ⟨hl,hu⟩ := h.crange hx
  have hh := h.toSlice
  have hx' := h.xp
  have hp : 0 < k := by exact_mod_cast hx'.trans_le hl
  have hk' : k ≤ K := by exact_mod_cast (show (k:ℝ) ≤ K by linarith)
  refine ⟨mem_band.mpr ⟨mem_Icc.mpr ⟨hp,hk'⟩,hb⟩,?_⟩
  obtain ⟨hy,hy'⟩ := hh.inverse hb
  have h₁ := (hh.sec hh.left hy hy.1).1
  have h₂ := (hh.sec hy hh.right hy.2).1
  rw [hy',h.start] at h₁
  rw [hy',h.finish] at h₂
  have ht := mul_le_mul_of_nonneg_left hh.length.2 h.dp.le
  apply hm
  · rw [le_div_iff₀ h.hp]
    linarith only [ht,h₁,hx.1]
  · rw [div_le_iff₀ h.hp]
    linarith only [ht,h₂,hx.2]

lemma Sweep.vel_bd (h : Sweep D X δ u H B) (hx : x ∈ central X δ) (hr : 0 < r)
    (hs : ∀ y ∈ J u H, |speed B y-1| ≤ r) :
    |velocity X u H B x| ≤ 16*r*X := by
  have hh := h.toSlice
  obtain ⟨hy,hy'⟩ := hh.inverse (h.interior hx)
  have hi (y) (hy : y ∈ J u H) : 1-r ≤ speed B y ∧ speed B y ≤ 1+r := by
    have := abs_le.mp (hs _ hy)
    constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := hh.slope hi hh.left hy hy.1
  rw [hy',h.start] at h₁ h₂
  have hyh : invY u H B x - u ≤ 16*X := by linarith [hy.2,hh.length.2]
  unfold velocity baseTwist
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hyh hr.le]

lemma Sweep.phase_deriv (h : Sweep D X δ u H B) (hx : x ∈ central X δ) :
    HasDerivAt (leftPhase X u H B) (velocity X u H B x / x) x := by
  have hh := h.toSlice
  have hi := hh.inv_deriv (h.inner hx)
  have hb := (h.smooth 1).differentiable (by norm_num) (invY u H B x)
  have hp := h.xp.trans_le (h.crange hx).1
  have he : -deriv B (invY u H B x) = log x := by
    have hv := (hh.inverse (h.interior hx)).2
    unfold Y at hv
    exact (log_exp _).symm.trans (congrArg log hv)
  have hl := Real.hasDerivAt_log hp.ne'
  have hd := ((((hb.hasDerivAt.comp x hi).add (hi.fun_mul hl)).sub_const (π/4)).fun_sub
    ((hasDerivAt_id' x).const_mul (2*π))).fun_sub (hl.const_mul (baseTwist X u))
  apply hd.congr_deriv
  unfold velocity
  rw [← he]
  field_simp
  ring

lemma Sweep.vel_deriv (h : Sweep D X δ u H B) (hx : x ∈ central X δ) :
    HasDerivAt (velocity X u H B) (2*π/speed B (invY u H B x) - 2*π) x := by
  have hi := h.toSlice.inv_deriv (h.inner hx)
  simpa only [mul_one] using!
    (hi.fun_sub ((hasDerivAt_id' x).const_mul (2*π))).sub_const (baseTwist X u)

lemma Sweep.vel_slope (h : Sweep D X δ u H B) (hx : x ∈ central X δ)
    (hs : ∀ y ∈ J u H, |speed B y-1| ≤ r) :
    |2*π/speed B (invY u H B x) - 2*π| ≤ 16*r := by
  let s := speed B (invY u H B x)
  have hy := (h.toSlice.inverse (h.interior hx)).1
  have hp : 1/2 ≤ s := by unfold s; linarith [(h.bounds _ hy).1]
  have hsp : 0 < s := by linarith
  have hb : |1-s| ≤ r := by rw [abs_sub_comm]; exact hs _ hy
  change |2*π/s-2*π| ≤ 16*r
  rw [show 2*π/s-2*π = 2*π*(1-s)/s by field_simp,abs_div,abs_of_pos hsp,
    abs_mul,abs_of_pos (show 0 < 2*π by positivity),div_le_iff₀ hsp]
  linarith only [mul_le_mul_of_nonneg_right pi_le_four (abs_nonneg (1-s)),
    mul_le_mul_of_nonneg_right hp ((abs_nonneg _).trans hb),hb]

lemma Sweep.phase_bd (h : Sweep D X δ u H B) (hx : x ∈ central X δ) (hr : 0 < r)
    (hs : ∀ y ∈ J u H, |speed B y-1| ≤ r) :
    |leftPhase X u H B x - leftPhase X u H B (X+δ*X/2)| ≤ 16*r*X := by
  have hx' := h.xp
  have hb (y) (hy : y ∈ central X δ) : ‖deriv (leftPhase X u H B) y‖ ≤ 16*r := by
    have hp := h.xp.trans_le (h.crange hy).1
    rw [(h.phase_deriv hy).deriv,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (h.vel_bd hy hr hs).trans (mul_le_mul_of_nonneg_left (h.crange hy).1 (by positivity))
  have hc : Convex ℝ (central X δ) := convex_Icc _ _
  have hh := hc.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (h.phase_deriv hy).differentiableAt) hb h.mid hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [(h.crange hx).1,(h.crange hx).2,(h.crange h.mid).1,(h.crange h.mid).2]

end
end Sixteen
