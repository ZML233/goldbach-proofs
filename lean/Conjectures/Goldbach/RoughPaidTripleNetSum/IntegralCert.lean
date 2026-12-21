import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace RoughPaidTripleNetSumCert
noncomputable section

def massOfBands (a0 c0 a1 c1 a2 c2 : ℝ) : ℝ :=
  ∫ t in {t : Fin 2 → ℝ | t 0 ∈ Ico a0 c0 ∧ t 1 ∈ Ico a1 c1 ∧ 1 - (t 0 + t 1) ∈ Ico a2 c2},
    (1 / t 0) * (1 / t 1) * (1 / (1 - (t 0 + t 1)))

def sliceVal (a1 c1 a2 c2 x : ℝ) : ℝ :=
  let lo := max a1 (1 - x - c2)
  let hi := min c1 (1 - x - a2)
  if lo < hi then
    (1 / x + 1 / (1 - x)) *
      (Real.log hi + Real.log (1 - x - lo) - Real.log lo - Real.log (1 - x - hi))
  else 0

private lemma log_one_add_le_quartic {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu1 : -r ≤ u) (hu2 : u ≤ r) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / (4 * (1 + r)) := by
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / (4 * (1 + r)) - Real.log (1 + x)
  have h1r : 0 < 1 + r := by linarith
  have hderiv : ∀ x ∈ Icc (-r) r,
      HasDerivAt g (x ^ 3 * (r - x) / ((1 + x) * (1 + r))) x := by
    intro x hx
    have hxpos : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / (4 * (1 + r)))
        (1 - x + x ^ 2 - x ^ 3 / (1 + r)) x := by
      have ha := hasDerivAt_id x
      have hb := ((hasDerivAt_pow 2 x).div_const 2)
      have hc := ((hasDerivAt_pow 3 x).div_const 3)
      have hd := ((hasDerivAt_pow 4 x).div_const (4 * (1 + r)))
      exact (((ha.sub hb).add hc).sub hd).congr_deriv (by norm_num; field_simp)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have := (hasDerivAt_id x).const_add 1
      simpa [one_div] using this.log hxpos.ne'
    exact (hd1.sub hd2).congr_deriv (by field_simp; ring)
  have hcont : ContinuousOn g (Icc (-r) r) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Icc (-r) r, DifferentiableAt ℝ g x :=
    fun x hx => (hderiv x hx).differentiableAt
  have hzero : g 0 = 0 := by simp [g]
  suffices h : 0 ≤ g u by dsimp [g] at h; linarith
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn g (Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · exact hcont.mono (Icc_subset_Icc (by linarith) le_rfl)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x ⟨by linarith [hx.1], hx.2.le⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Icc (-r) r := ⟨by linarith [hx.1], hx.2.le⟩
        rw [(hderiv x hx').deriv]
        have hx0 : 0 ≤ x := hx.1.le
        have hrx : 0 ≤ r - x := by linarith [hx.2]
        have h1x : 0 < 1 + x := by linarith
        exact div_nonneg (mul_nonneg (pow_nonneg hx0 3) hrx) (mul_pos h1x h1r).le
    simpa [hzero] using hmono ⟨le_rfl, hr0⟩ ⟨hu0, hu2⟩ hu0
  · have hanti : AntitoneOn g (Icc (-r) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-r) 0)
      · exact hcont.mono (Icc_subset_Icc le_rfl hr0)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x ⟨hx.1.le, by linarith [hx.2]⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Icc (-r) r := ⟨hx.1.le, by linarith [hx.2]⟩
        rw [(hderiv x hx').deriv]
        have hx0 : x ≤ 0 := hx.2.le
        have hrx : 0 ≤ r - x := by linarith [hx.2]
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hx3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx3 hrx)
          (mul_pos h1x h1r).le
    simpa [hzero] using hanti ⟨hu1, hu0⟩ ⟨by linarith, le_rfl⟩ hu0

private lemma neg_log_one_add_le_quartic {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu1 : -r ≤ u) (hu2 : u ≤ r) :
    -Real.log (1 + u) ≤ -u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / (4 * (1 - r)) := by
  let g : ℝ → ℝ := fun x => -x + x ^ 2 / 2 - x ^ 3 / 3 + x ^ 4 / (4 * (1 - r)) + Real.log (1 + x)
  have h1r : 0 < 1 - r := by linarith
  have hderiv : ∀ x ∈ Icc (-r) r,
      HasDerivAt g (x ^ 3 * (x + r) / ((1 + x) * (1 - r))) x := by
    intro x hx
    have hxpos : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ => -t + t ^ 2 / 2 - t ^ 3 / 3 + t ^ 4 / (4 * (1 - r)))
        (-1 + x - x ^ 2 + x ^ 3 / (1 - r)) x := by
      have ha := (hasDerivAt_id x).neg
      have hb := ((hasDerivAt_pow 2 x).div_const 2)
      have hc := ((hasDerivAt_pow 3 x).div_const 3)
      have hd := ((hasDerivAt_pow 4 x).div_const (4 * (1 - r)))
      exact (((ha.add hb).sub hc).add hd).congr_deriv (by norm_num; field_simp)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have := (hasDerivAt_id x).const_add 1
      simpa [one_div] using this.log hxpos.ne'
    exact (hd1.add hd2).congr_deriv (by field_simp; ring)
  have hcont : ContinuousOn g (Icc (-r) r) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Icc (-r) r, DifferentiableAt ℝ g x :=
    fun x hx => (hderiv x hx).differentiableAt
  have hzero : g 0 = 0 := by simp [g]
  suffices h : 0 ≤ g u by dsimp [g] at h; linarith
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn g (Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · exact hcont.mono (Icc_subset_Icc (by linarith) le_rfl)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x ⟨by linarith [hx.1], hx.2.le⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Icc (-r) r := ⟨by linarith [hx.1], hx.2.le⟩
        rw [(hderiv x hx').deriv]
        have hx0 : 0 ≤ x := hx.1.le
        have hrx : 0 ≤ x + r := by linarith
        have h1x : 0 < 1 + x := by linarith
        exact div_nonneg (mul_nonneg (pow_nonneg hx0 3) hrx) (mul_pos h1x h1r).le
    simpa [hzero] using hmono ⟨le_rfl, hr0⟩ ⟨hu0, hu2⟩ hu0
  · have hanti : AntitoneOn g (Icc (-r) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-r) 0)
      · exact hcont.mono (Icc_subset_Icc le_rfl hr0)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x ⟨hx.1.le, by linarith [hx.2]⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Icc (-r) r := ⟨hx.1.le, by linarith [hx.2]⟩
        rw [(hderiv x hx').deriv]
        have hx0 : x ≤ 0 := hx.2.le
        have hrx : 0 ≤ x + r := by linarith [hx.1]
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hx3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx3 hrx)
          (mul_pos h1x h1r).le
    simpa [hzero] using hanti ⟨hu1, hu0⟩ ⟨by linarith, le_rfl⟩ hu0

private lemma log_sub_le_poly {v h t : ℝ} (hh : 0 ≤ h) (hv : h < v) (ht : t ∈ Icc (-h) h) :
    Real.log (v - t) ≤
      Real.log v - t / v - t ^ 2 / (2 * v ^ 2) - t ^ 3 / (3 * v ^ 3) -
        t ^ 4 / (4 * v ^ 3 * (v + h)) := by
  have hvpos : 0 < v := by linarith
  have h1 : Real.log (v - t) = Real.log v + Real.log (1 + (-t / v)) := by
    rw [← Real.log_mul hvpos.ne' (by
      have : 0 < v - t := by linarith [ht.2]
      have hpos : 1 + -t / v = (v - t) / v := by field_simp; ring
      rw [hpos]
      exact (div_pos this hvpos).ne')]
    congr 1; field_simp; ring
  have hbound := log_one_add_le_quartic (r := h / v) (u := -t / v)
    (div_nonneg hh hvpos.le) ((div_lt_one hvpos).mpr hv)
    (by rw [← neg_div, div_le_div_iff_of_pos_right hvpos]; linarith [ht.2])
    (by rw [div_le_div_iff_of_pos_right hvpos]; linarith [ht.1])
  rw [h1]
  have heq : -t / v - (-t / v) ^ 2 / 2 + (-t / v) ^ 3 / 3 - (-t / v) ^ 4 / (4 * (1 + h / v)) =
      -t / v - t ^ 2 / (2 * v ^ 2) - t ^ 3 / (3 * v ^ 3) - t ^ 4 / (4 * v ^ 3 * (v + h)) := by
    have hvh : 0 < v + h := by linarith
    have hvne : v ≠ 0 := hvpos.ne'
    have hvhne : v + h ≠ 0 := hvh.ne'
    field_simp; ring
  have hneg : -t / v = -(t / v) := neg_div v t
  linarith

private lemma neg_log_sub_le_poly {v h t : ℝ} (hh : 0 ≤ h) (hv : h < v) (ht : t ∈ Icc (-h) h) :
    -Real.log (v - t) ≤
      -Real.log v + t / v + t ^ 2 / (2 * v ^ 2) + t ^ 3 / (3 * v ^ 3) +
        t ^ 4 / (4 * v ^ 3 * (v - h)) := by
  have hvpos : 0 < v := by linarith
  have h1 : Real.log (v - t) = Real.log v + Real.log (1 + (-t / v)) := by
    rw [← Real.log_mul hvpos.ne' (by
      have : 0 < v - t := by linarith [ht.2]
      have hpos : 1 + -t / v = (v - t) / v := by field_simp; ring
      rw [hpos]
      exact (div_pos this hvpos).ne')]
    congr 1; field_simp; ring
  have hbound := neg_log_one_add_le_quartic (r := h / v) (u := -t / v)
    (div_nonneg hh hvpos.le) ((div_lt_one hvpos).mpr hv)
    (by rw [← neg_div, div_le_div_iff_of_pos_right hvpos]; linarith [ht.2])
    (by rw [div_le_div_iff_of_pos_right hvpos]; linarith [ht.1])
  rw [h1]
  have heq : -(-t / v) + (-t / v) ^ 2 / 2 - (-t / v) ^ 3 / 3 + (-t / v) ^ 4 / (4 * (1 - h / v)) =
      t / v + t ^ 2 / (2 * v ^ 2) + t ^ 3 / (3 * v ^ 3) + t ^ 4 / (4 * v ^ 3 * (v - h)) := by
    have hvh : 0 < v - h := by linarith
    field_simp; ring
  linarith

private lemma inv_add_le_quartic {c h t : ℝ} (hc : h < c) (ht : t ∈ Icc (-h) h) (hh : 0 ≤ h) :
    1 / (c + t) ≤ 1 / c - t / c ^ 2 + t ^ 2 / c ^ 3 - t ^ 3 / c ^ 4 + t ^ 4 / (c ^ 4 * (c - h)) := by
  have hcp : 0 < c := by linarith
  have hcmh : 0 < c - h := by linarith
  have hct : c - h ≤ c + t := by linarith [ht.1]
  have hctp : 0 < c + t := lt_of_lt_of_le hcmh hct
  have hid : 1 / (c + t) =
      1 / c - t / c ^ 2 + t ^ 2 / c ^ 3 - t ^ 3 / c ^ 4 + t ^ 4 / (c ^ 4 * (c + t)) := by
    field_simp; ring
  rw [hid]
  gcongr

private lemma inv_sub_le_quartic {c h t : ℝ} (hc : h < c) (ht : t ∈ Icc (-h) h) (hh : 0 ≤ h) :
    1 / (c - t) ≤ 1 / c + t / c ^ 2 + t ^ 2 / c ^ 3 + t ^ 3 / c ^ 4 + t ^ 4 / (c ^ 4 * (c - h)) := by
  have hcp : 0 < c := by linarith
  have hcmh : 0 < c - h := by linarith
  have hct : c - h ≤ c - t := by linarith [ht.2]
  have hctp : 0 < c - t := lt_of_lt_of_le hcmh hct
  have hid : 1 / (c - t) =
      1 / c + t / c ^ 2 + t ^ 2 / c ^ 3 + t ^ 3 / c ^ 4 + t ^ 4 / (c ^ 4 * (c - t)) := by
    field_simp; ring
  rw [hid]
  gcongr

private lemma log_le_atanh8 {r : ℝ} (hr : 1 ≤ r) :
    let z := (r - 1) / (r + 1)
    Real.log r ≤ 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9 +
      z ^ 11 / 11 + z ^ 13 / 13 + z ^ 15 / 15 + z ^ 17 / (17 * (1 - z ^ 2))) := by
  intro z
  have hrp : 0 < r + 1 := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hrp.le
  have hz1 : z < 1 := (div_lt_one hrp).mpr (by linarith)
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 +
      x ^ 11 / 11 + x ^ 13 / 13 + x ^ 15 / 15 + x ^ 17 / (17 * (1 - z ^ 2))) -
    (Real.log (1 + x) - Real.log (1 - x))
  have hderiv : ∀ x ∈ Icc 0 z,
      HasDerivAt g (2 * x ^ 16 * (1 / (1 - z ^ 2) - 1 / (1 - x ^ 2))) x := by
    intro x hx
    have hxp : 0 < 1 + x := by linarith [hx.1]
    have hxm : 0 < 1 - x := by linarith [hx.2]
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hp : HasDerivAt (fun t : ℝ =>
        t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 +
        t ^ 11 / 11 + t ^ 13 / 13 + t ^ 15 / 15 + t ^ 17 / (17 * (1 - z ^ 2)))
        (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8 + x ^ 10 + x ^ 12 + x ^ 14 +
          x ^ 16 / (1 - z ^ 2)) x := by
      have d1 := hasDerivAt_id x
      have d3 := (hasDerivAt_pow 3 x).div_const 3
      have d5 := (hasDerivAt_pow 5 x).div_const 5
      have d7 := (hasDerivAt_pow 7 x).div_const 7
      have d9 := (hasDerivAt_pow 9 x).div_const 9
      have d11 := (hasDerivAt_pow 11 x).div_const 11
      have d13 := (hasDerivAt_pow 13 x).div_const 13
      have d15 := (hasDerivAt_pow 15 x).div_const 15
      have d17 := (hasDerivAt_pow 17 x).div_const (17 * (1 - z ^ 2))
      exact ((((((((d1.add d3).add d5).add d7).add d9).add d11).add d13).add d15).add d17).congr_deriv
        (by norm_num; field_simp)
    have hl1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hxp.ne'
    have hl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have h := ((hasDerivAt_id x).const_sub 1).log hxm.ne'
      exact h.congr_deriv (by dsimp only [id])
    exact ((hp.const_mul 2).sub (hl1.sub hl2)).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn g (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Icc 0 z := ⟨hx.1.le, hx.2.le⟩
      rw [(hderiv x hx').deriv]
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hle : 1 - z ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hd : 0 ≤ 1 / (1 - z ^ 2) - 1 / (1 - x ^ 2) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le h1z2 hle)
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx'.1 16)) hd
  have h0 : g 0 = 0 := by simp [g]
  have hz : 0 ≤ g z := by simpa [h0] using hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  have hlog : Real.log (1 + z) - Real.log (1 - z) = Real.log r := by
    have h1 : 0 < 1 + z := by linarith
    have h2 : 0 < 1 - z := by linarith
    rw [← Real.log_div h1.ne' h2.ne']
    congr 1
    dsimp [z]; field_simp; ring
  dsimp [g] at hz
  linarith

private lemma integral_poly_prod_sym (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h : ℝ) :
    ∫ t in (-h)..h,
      (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) *
      (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 + b4 * t ^ 4) =
      2 * h * (a0 * b0) +
      2 * h ^ 3 / 3 * (a0 * b2 + a1 * b1 + a2 * b0) +
      2 * h ^ 5 / 5 * (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
      2 * h ^ 7 / 7 * (a2 * b4 + a3 * b3 + a4 * b2) +
      2 * h ^ 9 / 9 * (a4 * b4) := by
  let c0 := a0 * b0
  let c1 := a0 * b1 + a1 * b0
  let c2 := a0 * b2 + a1 * b1 + a2 * b0
  let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  let c4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
  let c5 := a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
  let c6 := a2 * b4 + a3 * b3 + a4 * b2
  let c7 := a3 * b4 + a4 * b3
  let c8 := a4 * b4
  let F : ℝ → ℝ := fun t =>
    c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3 + c3 * t ^ 4 / 4 + c4 * t ^ 5 / 5 +
    c5 * t ^ 6 / 6 + c6 * t ^ 7 / 7 + c7 * t ^ 8 / 8 + c8 * t ^ 9 / 9
  have hderiv : ∀ t ∈ uIcc (-h) h,
      HasDerivAt F
        ((a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) *
         (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 + b4 * t ^ 4)) t := by
    intro t _
    have d0 := (hasDerivAt_id t).const_mul c0
    have d1 := ((hasDerivAt_pow 2 t).const_mul c1).div_const 2
    have d2 := ((hasDerivAt_pow 3 t).const_mul c2).div_const 3
    have d3 := ((hasDerivAt_pow 4 t).const_mul c3).div_const 4
    have d4 := ((hasDerivAt_pow 5 t).const_mul c4).div_const 5
    have d5 := ((hasDerivAt_pow 6 t).const_mul c5).div_const 6
    have d6 := ((hasDerivAt_pow 7 t).const_mul c6).div_const 7
    have d7 := ((hasDerivAt_pow 8 t).const_mul c7).div_const 8
    have d8 := ((hasDerivAt_pow 9 t).const_mul c8).div_const 9
    exact ((((((((d0.add d1).add d2).add d3).add d4).add d5).add d6).add d7).add d8).congr_deriv
      (by norm_num; dsimp [c0, c1, c2, c3, c4, c5, c6, c7, c8]; ring)
  have hcont : Continuous (fun t : ℝ =>
      (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) *
      (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 + b4 * t ^ 4)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F, c0, c2, c4, c6, c8]
  ring

private lemma massOfBands_eq_integral_slice {a0 c0 a1 c1 a2 c2 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (hc0 : a0 ≤ c0) :
    massOfBands a0 c0 a1 c1 a2 c2 = ∫ x in Ioc a0 c0, sliceVal a1 c1 a2 c2 x := by
  let S2 : Set (ℝ × ℝ) := {p | p.1 ∈ Ico a0 c0 ∧ p.2 ∈ Ico a1 c1 ∧ 1 - p.1 - p.2 ∈ Ico a2 c2}
  let f2 : ℝ × ℝ → ℝ := fun p => (1 / p.1) * (1 / p.2) * (1 / (1 - p.1 - p.2))
  have hS2_meas : MeasurableSet S2 := by
    change MeasurableSet (Prod.fst ⁻¹' Ico a0 c0 ∩
      (Prod.snd ⁻¹' Ico a1 c1 ∩ (fun p : ℝ × ℝ => 1 - p.1 - p.2) ⁻¹' Ico a2 c2))
    refine ((measurableSet_Ico : MeasurableSet (Ico a0 c0)).preimage measurable_fst).inter ?_
    refine ((measurableSet_Ico : MeasurableSet (Ico a1 c1)).preimage measurable_snd).inter ?_
    exact (measurableSet_Ico : MeasurableSet (Ico a2 c2)).preimage
      ((measurable_const.sub measurable_fst).sub measurable_snd)
  have hS1_eq : MeasurableEquiv.finTwoArrow ⁻¹' S2 =
      {t : Fin 2 → ℝ | t 0 ∈ Ico a0 c0 ∧ t 1 ∈ Ico a1 c1 ∧ 1 - (t 0 + t 1) ∈ Ico a2 c2} := by
    ext t
    simp [S2, MeasurableEquiv.finTwoArrow, sub_sub]
  have hf_eq : ∀ t : Fin 2 → ℝ,
      f2 (MeasurableEquiv.finTwoArrow t) = (1 / t 0) * (1 / t 1) * (1 / (1 - (t 0 + t 1))) := by
    intro t
    simp [f2, MeasurableEquiv.finTwoArrow, sub_sub]
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hstep1 : massOfBands a0 c0 a1 c1 a2 c2 = ∫ p in S2, f2 p := by
    unfold massOfBands
    rw [← hS1_eq]
    rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding f2 S2]
    simp_rw [hf_eq]
  rw [hstep1]
  have hint : Integrable (S2.indicator f2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (S2.indicator f2) (volume.prod volume) := by
      refine AEStronglyMeasurable.indicator ?_ hS2_meas
      have hfm : Measurable f2 :=
        ((measurable_const.div measurable_fst).mul (measurable_const.div measurable_snd)).mul
          (measurable_const.div ((measurable_const.sub measurable_fst).sub measurable_snd))
      exact hfm.aestronglyMeasurable
    have hbox : S2 ⊆ Ico a0 c0 ×ˢ Ico a1 c1 := fun p hp => ⟨hp.1, hp.2.1⟩
    have hbound : ∀ p : ℝ × ℝ, ‖S2.indicator f2 p‖ ≤
        (Ico a0 c0 ×ˢ Ico a1 c1).indicator (fun _ => (1 / a0) * (1 / a1) * (1 / a2)) p := by
      intro p
      by_cases hp : p ∈ S2
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hbox hp)]
        have hp0 : a0 ≤ p.1 := hp.1.1
        have hp1 : a1 ≤ p.2 := hp.2.1.1
        have hp2 : a2 ≤ 1 - p.1 - p.2 := hp.2.2.1
        have hp0p : 0 < p.1 := lt_of_lt_of_le ha0 hp0
        have hp1p : 0 < p.2 := lt_of_lt_of_le ha1 hp1
        have hp2p : 0 < 1 - p.1 - p.2 := lt_of_lt_of_le ha2 hp2
        have hpos : 0 ≤ f2 p := by
          dsimp [f2]
          positivity
        rw [Real.norm_of_nonneg hpos]
        dsimp [f2]
        gcongr
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) p
    have hbox_int : Integrable ((Ico a0 c0 ×ˢ Ico a1 c1).indicator
        (fun _ => (1 / a0) * (1 / a1) * (1 / a2))) (volume.prod volume) := by
      rw [integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ico)]
      exact integrableOn_const (hs := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) (by simp))
    exact hbox_int.mono' hmeas (Filter.Eventually.of_forall hbound)
  rw [← integral_indicator hS2_meas]
  have hfub : ∫ p, S2.indicator f2 p = ∫ x, ∫ y, S2.indicator f2 (x, y) := by
    exact integral_prod (S2.indicator f2) hint
  rw [hfub]
  have hinner : ∀ x : ℝ, ∫ y, S2.indicator f2 (x, y) = (Ico a0 c0).indicator (sliceVal a1 c1 a2 c2) x := by
    intro x
    by_cases hx : x ∈ Ico a0 c0
    · rw [Set.indicator_of_mem hx]
      let lo := max a1 (1 - x - c2)
      let hi := min c1 (1 - x - a2)
      let Tx : Set ℝ := {y | y ∈ Ico a1 c1 ∧ 1 - x - y ∈ Ico a2 c2}
      have hTx_eq : ∀ y, S2.indicator f2 (x, y) = Tx.indicator (fun y => f2 (x, y)) y := by
        intro y
        by_cases hy : y ∈ Tx
        · rw [Set.indicator_of_mem (show (x, y) ∈ S2 from ⟨hx, hy.1, hy.2⟩), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (show (x, y) ∉ S2 from fun h => hy ⟨h.2.1, h.2.2⟩),
              Set.indicator_of_notMem hy]
      simp_rw [hTx_eq]
      have hTx_meas : MeasurableSet Tx :=
        measurableSet_Ico.inter (measurableSet_Ico.preimage (measurable_const.sub measurable_id))
      rw [integral_indicator hTx_meas]
      have hsub1 : Tx ⊆ Icc lo hi := by
        intro y hy
        exact ⟨max_le hy.1.1 (by linarith [hy.2.2]), le_min hy.1.2.le (by linarith [hy.2.1])⟩
      have hsub2 : Ioo lo hi ⊆ Tx := by
        intro y hy
        refine ⟨⟨((le_max_left _ _).trans_lt hy.1).le, hy.2.trans_le (min_le_left _ _)⟩, ?_⟩
        constructor
        · linarith [hy.2.trans_le (min_le_right _ _)]
        · linarith [(le_max_right _ _).trans_lt hy.1]
      have hae : Tx =ᵐ[volume] Ioc lo hi := by
        have h1 : Tx =ᵐ[volume] Ioo lo hi := by
          apply MeasureTheory.ae_eq_set.mpr
          constructor
          · refine measure_mono_null (t := {lo, hi}) (fun y hy => ?_)
              (((Set.toFinite ({lo, hi} : Set ℝ)).measure_zero volume))
            have h1 := hsub1 hy.1
            have h2 := hy.2
            by_contra h
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
            exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩
          · rw [Set.diff_eq_empty.mpr hsub2, measure_empty]
        exact h1.trans Ioo_ae_eq_Ioc
      rw [setIntegral_congr_set hae]
      unfold sliceVal
      dsimp only
      by_cases hlh : lo < hi
      · rw [if_pos hlh]
        have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
        have hlo_pos : 0 < lo := lt_of_lt_of_le ha1 (le_max_left _ _)
        have hhi_lt : hi < 1 - x := by
          have := min_le_right c1 (1 - x - a2)
          linarith
        have h1x_pos : 0 < 1 - x := by linarith
        rw [← intervalIntegral.integral_of_le hlh.le]
        let F : ℝ → ℝ := fun y => (1 / x) * (1 / (1 - x)) * (Real.log y - Real.log (1 - x - y))
        have hderiv : ∀ y ∈ uIcc lo hi, HasDerivAt F (f2 (x, y)) y := by
          intro y hy
          rw [uIcc_of_le hlh.le] at hy
          have hyp : 0 < y := lt_of_lt_of_le hlo_pos hy.1
          have hsyp : 0 < 1 - x - y := by linarith [hy.2]
          have hd1 : HasDerivAt Real.log (1 / y) y := by
            simpa [one_div] using Real.hasDerivAt_log hyp.ne'
          have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - x - t)) (-1 / (1 - x - y)) y := by
            have h := ((hasDerivAt_id y).const_sub (1 - x)).log hsyp.ne'
            exact h.congr_deriv (by dsimp only [id])
          exact ((hd1.sub hd2).const_mul ((1 / x) * (1 / (1 - x)))).congr_deriv
            (by dsimp [f2]; field_simp; ring)
        have hcont : ContinuousOn (fun y => f2 (x, y)) (uIcc lo hi) := by
          rw [uIcc_of_le hlh.le]
          intro y hy
          have hyp : y ≠ 0 := (lt_of_lt_of_le hlo_pos hy.1).ne'
          have hsyp : 1 - x - y ≠ 0 := (by linarith [hy.2] : 0 < 1 - x - y).ne'
          have : ContinuousAt (fun t : ℝ => (1 / x) * (1 / t) * (1 / (1 - x - t))) y := by
            fun_prop (disch := assumption)
          exact this.continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
        dsimp [F]
        have hsplit : (1 / x) * (1 / (1 - x)) = 1 / x + 1 / (1 - x) := by
          field_simp; ring
        rw [hsplit]; ring
      · rw [if_neg hlh]
        have hempty : Ioc lo hi = ∅ := Set.Ioc_eq_empty (by linarith)
        rw [hempty, setIntegral_empty]
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ y, S2.indicator f2 (x, y) = 0 := fun y =>
        Set.indicator_of_notMem (show (x, y) ∉ S2 from fun h => hx h.1) f2
      simp_rw [hzero, integral_zero]
  simp_rw [hinner]
  have hsub_meas : MeasurableSet (Ico a0 c0) := measurableSet_Ico
  have hS1_eq' : Ico a0 c0 =ᵐ[volume] Ioc a0 c0 := Ico_ae_eq_Ioc
  rw [integral_indicator hsub_meas]
  exact setIntegral_congr_set hS1_eq'

private lemma sliceVal_nonneg (a1 c1 a2 c2 x : ℝ) (ha1 : 0 < a1) (ha2 : 0 < a2) (hx : 0 < x) :
    0 ≤ sliceVal a1 c1 a2 c2 x := by
  unfold sliceVal
  dsimp only
  split_ifs with h
  · have hlo : 0 < max a1 (1 - x - c2) := lt_of_lt_of_le ha1 (le_max_left _ _)
    have hhi : max a1 (1 - x - c2) < min c1 (1 - x - a2) := h
    have hs_hi : 0 < 1 - x - min c1 (1 - x - a2) := by
      have := min_le_right c1 (1 - x - a2); linarith
    have hs_lo : 1 - x - min c1 (1 - x - a2) < 1 - x - max a1 (1 - x - c2) := by linarith
    have h1x : 0 < 1 - x := by linarith
    have hl1 : Real.log (max a1 (1 - x - c2)) ≤ Real.log (min c1 (1 - x - a2)) :=
      Real.log_le_log hlo hhi.le
    have hl2 : Real.log (1 - x - min c1 (1 - x - a2)) ≤ Real.log (1 - x - max a1 (1 - x - c2)) :=
      Real.log_le_log hs_hi hs_lo.le
    exact mul_nonneg (by positivity) (by linarith)
  · rfl

private lemma sliceVal_continuousOn_piece {a1 c1 a2 c2 x0 x1 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hx0 : 0 < x0) (hx1 : x1 < 1)
    (hlo_const : (∀ x ∈ Icc x0 x1, max a1 (1 - x - c2) = a1) ∨
                 (∀ x ∈ Icc x0 x1, max a1 (1 - x - c2) = 1 - x - c2))
    (hhi_const : (∀ x ∈ Icc x0 x1, min c1 (1 - x - a2) = c1) ∨
                 (∀ x ∈ Icc x0 x1, min c1 (1 - x - a2) = 1 - x - a2))
    (hle : ∀ x ∈ Icc x0 x1, max a1 (1 - x - c2) ≤ min c1 (1 - x - a2)) :
    ContinuousOn (sliceVal a1 c1 a2 c2) (Icc x0 x1) := by
  have heq : EqOn (sliceVal a1 c1 a2 c2)
      (fun x => (1 / x + 1 / (1 - x)) *
        (Real.log (min c1 (1 - x - a2)) + Real.log (1 - x - max a1 (1 - x - c2)) -
         Real.log (max a1 (1 - x - c2)) - Real.log (1 - x - min c1 (1 - x - a2))))
      (Icc x0 x1) := by
    intro x hx
    unfold sliceVal; dsimp only
    by_cases hlt : max a1 (1 - x - c2) < min c1 (1 - x - a2)
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have he : max a1 (1 - x - c2) = min c1 (1 - x - a2) := le_antisymm (hle x hx) (not_lt.mp hlt)
      rw [he]; ring
  refine ContinuousOn.congr ?_ heq
  intro x hx
  have hxp : 0 < x := lt_of_lt_of_le hx0 hx.1
  have h1xp : 0 < 1 - x := by linarith [hx.2]
  have hlop : 0 < max a1 (1 - x - c2) := lt_of_lt_of_le ha1 (le_max_left _ _)
  have hhip : 0 < min c1 (1 - x - a2) := lt_of_lt_of_le hlop (hle x hx)
  have hsh : 0 < 1 - x - min c1 (1 - x - a2) := by
    have := min_le_right c1 (1 - x - a2); linarith
  have hsl : 0 < 1 - x - max a1 (1 - x - c2) := by linarith [hle x hx]
  have hcf : Continuous (fun t : ℝ => max a1 (1 - t - c2)) := by fun_prop
  have hcg : Continuous (fun t : ℝ => min c1 (1 - t - a2)) := by fun_prop
  have hc1 : ContinuousAt (fun t : ℝ => 1 / t + 1 / (1 - t)) x := by
    have ht1 : ContinuousAt (fun t : ℝ => 1 / t) x := continuousAt_const.div continuousAt_id hxp.ne'
    have ht2 : ContinuousAt (fun t : ℝ => 1 / (1 - t)) x :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1xp.ne'
    exact ht1.add ht2
  have hc2 : ContinuousAt (fun t : ℝ => Real.log (min c1 (1 - t - a2))) x :=
    ContinuousAt.comp (f := fun t : ℝ => min c1 (1 - t - a2)) (Real.continuousAt_log hhip.ne') hcg.continuousAt
  have hc3 : ContinuousAt (fun t : ℝ => Real.log (1 - t - max a1 (1 - t - c2))) x :=
    ContinuousAt.comp (f := fun t : ℝ => 1 - t - max a1 (1 - t - c2))
      (Real.continuousAt_log hsl.ne') ((continuous_const.sub continuous_id).sub hcf).continuousAt
  have hc4 : ContinuousAt (fun t : ℝ => Real.log (max a1 (1 - t - c2))) x :=
    ContinuousAt.comp (f := fun t : ℝ => max a1 (1 - t - c2)) (Real.continuousAt_log hlop.ne') hcf.continuousAt
  have hc5 : ContinuousAt (fun t : ℝ => Real.log (1 - t - min c1 (1 - t - a2))) x :=
    ContinuousAt.comp (f := fun t : ℝ => 1 - t - min c1 (1 - t - a2))
      (Real.continuousAt_log hsh.ne') ((continuous_const.sub continuous_id).sub hcg).continuousAt
  exact (hc1.mul (((hc2.add hc3).sub hc4).sub hc5)).continuousWithinAt

private lemma piece_bound {a1 c1 a2 c2 x0 x1 L ub : ℝ}
    (lo_lin hi_lin : Bool)
    (hx : x0 < x1) (hx0 : 0 < x0) (hx1 : x1 < 1)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hlo_ok : ∀ x ∈ Icc x0 x1, max a1 (1 - x - c2) = if lo_lin then 1 - x - c2 else a1)
    (hhi_ok : ∀ x ∈ Icc x0 x1, min c1 (1 - x - a2) = if hi_lin then 1 - x - a2 else c1)
    (hpos_ok :
      let c := (x0 + x1) / 2
      let h := (x1 - x0) / 2
      let sc := 1 - c
      let p1 := if hi_lin then sc - a2 else c1
      let p2 := if lo_lin then c2 else sc - a1
      let n1 := if lo_lin then sc - c2 else a1
      let n2 := if hi_lin then a2 else sc - c1
      0 < p1 ∧ 0 < p2 ∧ 0 < n1 ∧ 0 < n2 ∧
      (hi_lin = true → h < p1) ∧ (lo_lin = true → h < n1) ∧
      (lo_lin = false → h < p2) ∧ (hi_lin = false → h < n2) ∧
      (if lo_lin then 1 - x0 - c2 else a1) ≤ (if hi_lin then 1 - x0 - a2 else c1) ∧
      (if lo_lin then 1 - x1 - c2 else a1) ≤ (if hi_lin then 1 - x1 - a2 else c1))
    (hL_ok :
      let c := (x0 + x1) / 2
      let sc := 1 - c
      let p1 := if hi_lin then sc - a2 else c1
      let p2 := if lo_lin then c2 else sc - a1
      let n1 := if lo_lin then sc - c2 else a1
      let n2 := if hi_lin then a2 else sc - c1
      let r := (p1 * p2) / (n1 * n2)
      let z := (r - 1) / (r + 1)
      1 ≤ r ∧
      2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9 +
        z ^ 11 / 11 + z ^ 13 / 13 + z ^ 15 / 15 + z ^ 17 / (17 * (1 - z ^ 2))) ≤ L)
    (hub_ok :
      let c := (x0 + x1) / 2
      let h := (x1 - x0) / 2
      let sc := 1 - c
      let p1 := if hi_lin then sc - a2 else c1
      let p2 := if lo_lin then c2 else sc - a1
      let n1 := if lo_lin then sc - c2 else a1
      let n2 := if hi_lin then a2 else sc - c1
      let vp1 := if hi_lin then p1 else 1
      let vp2 := if lo_lin then 1 else p2
      let vn1 := if lo_lin then n1 else 1
      let vn2 := if hi_lin then 1 else n2
      let b0 := L
      let b1 := (if hi_lin then -1 / vp1 else 0) + (if lo_lin then 0 else -1 / vp2) +
                (if lo_lin then 1 / vn1 else 0) + (if hi_lin then 0 else 1 / vn2)
      let b2 := (if hi_lin then -1 / (2 * vp1 ^ 2) else 0) + (if lo_lin then 0 else -1 / (2 * vp2 ^ 2)) +
                (if lo_lin then 1 / (2 * vn1 ^ 2) else 0) + (if hi_lin then 0 else 1 / (2 * vn2 ^ 2))
      let b3 := (if hi_lin then -1 / (3 * vp1 ^ 3) else 0) + (if lo_lin then 0 else -1 / (3 * vp2 ^ 3)) +
                (if lo_lin then 1 / (3 * vn1 ^ 3) else 0) + (if hi_lin then 0 else 1 / (3 * vn2 ^ 3))
      let b4 := (if hi_lin then -1 / (4 * vp1 ^ 3 * (vp1 + h)) else 0) +
                (if lo_lin then 0 else -1 / (4 * vp2 ^ 3 * (vp2 + h))) +
                (if lo_lin then 1 / (4 * vn1 ^ 3 * (vn1 - h)) else 0) +
                (if hi_lin then 0 else 1 / (4 * vn2 ^ 3 * (vn2 - h)))
      let a0 := 1 / c + 1 / sc
      let a1' := -1 / c ^ 2 + 1 / sc ^ 2
      let a2' := 1 / c ^ 3 + 1 / sc ^ 3
      let a3' := -1 / c ^ 4 + 1 / sc ^ 4
      let a4' := 1 / (c ^ 4 * (c - h)) + 1 / (sc ^ 4 * (sc - h))
      2 * h * (a0 * b0) +
      2 * h ^ 3 / 3 * (a0 * b2 + a1' * b1 + a2' * b0) +
      2 * h ^ 5 / 5 * (a0 * b4 + a1' * b3 + a2' * b2 + a3' * b1 + a4' * b0) +
      2 * h ^ 7 / 7 * (a2' * b4 + a3' * b3 + a4' * b2) +
      2 * h ^ 9 / 9 * (a4' * b4) ≤ ub) :
    ∫ x in Ioc x0 x1, sliceVal a1 c1 a2 c2 x ≤ ub := by
  let c := (x0 + x1) / 2
  let h := (x1 - x0) / 2
  let sc := 1 - c
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hc_lt : h < c := by dsimp [h, c]; linarith
  have hsc_lt : h < sc := by dsimp [h, c, sc]; linarith
  let p1 := if hi_lin then sc - a2 else c1
  let p2 := if lo_lin then c2 else sc - a1
  let n1 := if lo_lin then sc - c2 else a1
  let n2 := if hi_lin then a2 else sc - c1
  let vp1 := if hi_lin then p1 else 1
  let vp2 := if lo_lin then 1 else p2
  let vn1 := if lo_lin then n1 else 1
  let vn2 := if hi_lin then 1 else n2
  let b0 := L
  let b1 := (if hi_lin then -1 / vp1 else 0) + (if lo_lin then 0 else -1 / vp2) +
            (if lo_lin then 1 / vn1 else 0) + (if hi_lin then 0 else 1 / vn2)
  let b2 := (if hi_lin then -1 / (2 * vp1 ^ 2) else 0) + (if lo_lin then 0 else -1 / (2 * vp2 ^ 2)) +
            (if lo_lin then 1 / (2 * vn1 ^ 2) else 0) + (if hi_lin then 0 else 1 / (2 * vn2 ^ 2))
  let b3 := (if hi_lin then -1 / (3 * vp1 ^ 3) else 0) + (if lo_lin then 0 else -1 / (3 * vp2 ^ 3)) +
            (if lo_lin then 1 / (3 * vn1 ^ 3) else 0) + (if hi_lin then 0 else 1 / (3 * vn2 ^ 3))
  let b4 := (if hi_lin then -1 / (4 * vp1 ^ 3 * (vp1 + h)) else 0) +
            (if lo_lin then 0 else -1 / (4 * vp2 ^ 3 * (vp2 + h))) +
            (if lo_lin then 1 / (4 * vn1 ^ 3 * (vn1 - h)) else 0) +
            (if hi_lin then 0 else 1 / (4 * vn2 ^ 3 * (vn2 - h)))
  let a0 := 1 / c + 1 / sc
  let a1' := -1 / c ^ 2 + 1 / sc ^ 2
  let a2' := 1 / c ^ 3 + 1 / sc ^ 3
  let a3' := -1 / c ^ 4 + 1 / sc ^ 4
  let a4' := 1 / (c ^ 4 * (c - h)) + 1 / (sc ^ 4 * (sc - h))
  let P : ℝ → ℝ := fun t =>
    (a0 + a1' * t + a2' * t ^ 2 + a3' * t ^ 3 + a4' * t ^ 4) *
    (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 + b4 * t ^ 4)
  have hL_le : Real.log p1 + Real.log p2 - Real.log n1 - Real.log n2 ≤ L := by
    obtain ⟨hp1, hp2, hn1, hn2, _⟩ := hpos_ok
    have hlog_eq : Real.log p1 + Real.log p2 - Real.log n1 - Real.log n2 =
        Real.log ((p1 * p2) / (n1 * n2)) := by
      rw [Real.log_div (mul_pos hp1 hp2).ne' (mul_pos hn1 hn2).ne',
          Real.log_mul hp1.ne' hp2.ne', Real.log_mul hn1.ne' hn2.ne']
      ring
    rw [hlog_eq]
    exact (log_le_atanh8 hL_ok.1).trans hL_ok.2
  have hle : ∀ x ∈ Icc x0 x1, max a1 (1 - x - c2) ≤ min c1 (1 - x - a2) := by
    intro x hx'
    rw [hlo_ok x hx', hhi_ok x hx']
    have h0 := hpos_ok.2.2.2.2.2.2.2.2.1
    have h1 := hpos_ok.2.2.2.2.2.2.2.2.2
    cases lo_lin <;> cases hi_lin <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢ <;>
      linarith [hx'.1, hx'.2]
  have hpt : ∀ x ∈ Icc x0 x1, sliceVal a1 c1 a2 c2 x ≤ P (x - c) := by
    intro x hx'
    let t := x - c
    have ht : t ∈ Icc (-h) h := ⟨by dsimp [t, c, h]; linarith [hx'.1],
                                  by dsimp [t, c, h]; linarith [hx'.2]⟩
    have hx_eq : x = c + t := by dsimp [t]; ring
    have h1x_eq : 1 - x = sc - t := by dsimp [t, sc]; ring
    have hlog_nn : 0 ≤ Real.log (min c1 (1 - x - a2)) + Real.log (1 - x - max a1 (1 - x - c2)) -
        Real.log (max a1 (1 - x - c2)) - Real.log (1 - x - min c1 (1 - x - a2)) := by
      have hl : max a1 (1 - x - c2) ≤ min c1 (1 - x - a2) := hle x hx'
      have hlo_p : 0 < max a1 (1 - x - c2) := lt_of_lt_of_le ha1 (le_max_left _ _)
      have hsh_p : 0 < 1 - x - min c1 (1 - x - a2) := by
        have := min_le_right c1 (1 - x - a2); linarith
      have hl1 := Real.log_le_log hlo_p hl
      have hl2 := Real.log_le_log hsh_p (by linarith : 1 - x - min c1 (1 - x - a2) ≤ 1 - x - max a1 (1 - x - c2))
      linarith
    have hinv_nn : 0 ≤ 1 / x + 1 / (1 - x) := by
      have hxp : 0 < x := lt_of_lt_of_le hx0 hx'.1
      have h1xp : 0 < 1 - x := by linarith [hx'.2]
      positivity
    have hinv_le : 1 / x + 1 / (1 - x) ≤ a0 + a1' * t + a2' * t ^ 2 + a3' * t ^ 3 + a4' * t ^ 4 := by
      have h1 := inv_add_le_quartic hc_lt ht hh
      have h2 := inv_sub_le_quartic hsc_lt ht hh
      have e1 : 1 / x = 1 / (c + t) := by rw [hx_eq]
      have e2 : 1 / (1 - x) = 1 / (sc - t) := by rw [h1x_eq]
      have hcomb : (1 / c - t / c ^ 2 + t ^ 2 / c ^ 3 - t ^ 3 / c ^ 4 + t ^ 4 / (c ^ 4 * (c - h))) +
          (1 / sc + t / sc ^ 2 + t ^ 2 / sc ^ 3 + t ^ 3 / sc ^ 4 + t ^ 4 / (sc ^ 4 * (sc - h))) =
          a0 + a1' * t + a2' * t ^ 2 + a3' * t ^ 3 + a4' * t ^ 4 := by
        dsimp [a0, a1', a2', a3', a4']; ring
      linarith
    have hlog_le : Real.log (min c1 (1 - x - a2)) + Real.log (1 - x - max a1 (1 - x - c2)) -
        Real.log (max a1 (1 - x - c2)) - Real.log (1 - x - min c1 (1 - x - a2)) ≤
        b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 + b4 * t ^ 4 := by
      rw [hlo_ok x hx', hhi_ok x hx', h1x_eq]
      obtain ⟨_, _, _, _, hh_hi, hh_lo, hh_lo_f, hh_hi_f, _⟩ := hpos_ok
      have hterm1 : Real.log (if hi_lin then sc - t - a2 else c1) ≤
          Real.log p1 + (if hi_lin then -1 / vp1 else 0) * t +
          (if hi_lin then -1 / (2 * vp1 ^ 2) else 0) * t ^ 2 +
          (if hi_lin then -1 / (3 * vp1 ^ 3) else 0) * t ^ 3 +
          (if hi_lin then -1 / (4 * vp1 ^ 3 * (vp1 + h)) else 0) * t ^ 4 := by
        cases hhl : hi_lin
        · simp [p1, hhl]
        · simp only [p1, vp1, hhl, ↓reduceIte]
          have hlog := log_sub_le_poly (v := sc - a2) hh (by simpa [p1, hhl] using hh_hi hhl) ht
          have he : sc - t - a2 = (sc - a2) - t := by ring
          have hsub : Real.log (sc - a2) - t / (sc - a2) - t ^ 2 / (2 * (sc - a2) ^ 2) -
              t ^ 3 / (3 * (sc - a2) ^ 3) - t ^ 4 / (4 * (sc - a2) ^ 3 * (sc - a2 + h)) =
              Real.log (sc - a2) + -1 / (sc - a2) * t + -1 / (2 * (sc - a2) ^ 2) * t ^ 2 +
              -1 / (3 * (sc - a2) ^ 3) * t ^ 3 + -1 / (4 * (sc - a2) ^ 3 * (sc - a2 + h)) * t ^ 4 := by
            ring
          rw [he]; exact hlog.trans_eq hsub
      have hterm2 : Real.log (sc - t - if lo_lin then sc - t - c2 else a1) ≤
          Real.log p2 + (if lo_lin then 0 else -1 / vp2) * t +
          (if lo_lin then 0 else -1 / (2 * vp2 ^ 2)) * t ^ 2 +
          (if lo_lin then 0 else -1 / (3 * vp2 ^ 3)) * t ^ 3 +
          (if lo_lin then 0 else -1 / (4 * vp2 ^ 3 * (vp2 + h))) * t ^ 4 := by
        cases hll : lo_lin
        · simp only [p2, vp2, hll, Bool.false_eq_true, ↓reduceIte]
          have hlog := log_sub_le_poly (v := sc - a1) hh (by simpa [p2, hll] using hh_lo_f hll) ht
          have he : sc - t - a1 = (sc - a1) - t := by ring
          have hsub : Real.log (sc - a1) - t / (sc - a1) - t ^ 2 / (2 * (sc - a1) ^ 2) -
              t ^ 3 / (3 * (sc - a1) ^ 3) - t ^ 4 / (4 * (sc - a1) ^ 3 * (sc - a1 + h)) =
              Real.log (sc - a1) + -1 / (sc - a1) * t + -1 / (2 * (sc - a1) ^ 2) * t ^ 2 +
              -1 / (3 * (sc - a1) ^ 3) * t ^ 3 + -1 / (4 * (sc - a1) ^ 3 * (sc - a1 + h)) * t ^ 4 := by
            ring
          rw [he]; exact hlog.trans_eq hsub
        · simp only [p2, hll, ↓reduceIte]
          have he : sc - t - (sc - t - c2) = c2 := by ring
          rw [he]; linarith
      have hterm3 : -Real.log (if lo_lin then sc - t - c2 else a1) ≤
          -Real.log n1 + (if lo_lin then 1 / vn1 else 0) * t +
          (if lo_lin then 1 / (2 * vn1 ^ 2) else 0) * t ^ 2 +
          (if lo_lin then 1 / (3 * vn1 ^ 3) else 0) * t ^ 3 +
          (if lo_lin then 1 / (4 * vn1 ^ 3 * (vn1 - h)) else 0) * t ^ 4 := by
        cases hll : lo_lin
        · simp [n1, hll]
        · simp only [n1, vn1, hll, ↓reduceIte]
          have hlog := neg_log_sub_le_poly (v := sc - c2) hh (by simpa [n1, hll] using hh_lo hll) ht
          have he : sc - t - c2 = (sc - c2) - t := by ring
          have hsub : -Real.log (sc - c2) + t / (sc - c2) + t ^ 2 / (2 * (sc - c2) ^ 2) +
              t ^ 3 / (3 * (sc - c2) ^ 3) + t ^ 4 / (4 * (sc - c2) ^ 3 * (sc - c2 - h)) =
              -Real.log (sc - c2) + 1 / (sc - c2) * t + 1 / (2 * (sc - c2) ^ 2) * t ^ 2 +
              1 / (3 * (sc - c2) ^ 3) * t ^ 3 + 1 / (4 * (sc - c2) ^ 3 * (sc - c2 - h)) * t ^ 4 := by
            ring
          rw [he]; exact hlog.trans_eq hsub
      have hterm4 : -Real.log (sc - t - if hi_lin then sc - t - a2 else c1) ≤
          -Real.log n2 + (if hi_lin then 0 else 1 / vn2) * t +
          (if hi_lin then 0 else 1 / (2 * vn2 ^ 2)) * t ^ 2 +
          (if hi_lin then 0 else 1 / (3 * vn2 ^ 3)) * t ^ 3 +
          (if hi_lin then 0 else 1 / (4 * vn2 ^ 3 * (vn2 - h))) * t ^ 4 := by
        cases hhl : hi_lin
        · simp only [n2, vn2, hhl, Bool.false_eq_true, ↓reduceIte]
          have hlog := neg_log_sub_le_poly (v := sc - c1) hh (by simpa [n2, hhl] using hh_hi_f hhl) ht
          have he : sc - t - c1 = (sc - c1) - t := by ring
          have hsub : -Real.log (sc - c1) + t / (sc - c1) + t ^ 2 / (2 * (sc - c1) ^ 2) +
              t ^ 3 / (3 * (sc - c1) ^ 3) + t ^ 4 / (4 * (sc - c1) ^ 3 * (sc - c1 - h)) =
              -Real.log (sc - c1) + 1 / (sc - c1) * t + 1 / (2 * (sc - c1) ^ 2) * t ^ 2 +
              1 / (3 * (sc - c1) ^ 3) * t ^ 3 + 1 / (4 * (sc - c1) ^ 3 * (sc - c1 - h)) * t ^ 4 := by
            ring
          rw [he]; exact hlog.trans_eq hsub
        · simp only [n2, hhl, ↓reduceIte]
          have he : sc - t - (sc - t - a2) = a2 := by ring
          rw [he]; linarith
      dsimp [b0, b1, b2, b3, b4]
      linarith
    have hsl_eq : sliceVal a1 c1 a2 c2 x = (1 / x + 1 / (1 - x)) *
        (Real.log (min c1 (1 - x - a2)) + Real.log (1 - x - max a1 (1 - x - c2)) -
         Real.log (max a1 (1 - x - c2)) - Real.log (1 - x - min c1 (1 - x - a2))) := by
      unfold sliceVal; dsimp only
      by_cases hlt : max a1 (1 - x - c2) < min c1 (1 - x - a2)
      · rw [if_pos hlt]
      · rw [if_neg hlt, le_antisymm (hle x hx') (not_lt.mp hlt)]; ring
    rw [hsl_eq]
    dsimp [P]
    exact mul_le_mul hinv_le hlog_le hlog_nn (hinv_nn.trans hinv_le)
  have hcont_s : ContinuousOn (sliceVal a1 c1 a2 c2) (Icc x0 x1) :=
    sliceVal_continuousOn_piece ha1 ha2 hx0 hx1
      (by cases hll : lo_lin
          · left; intro x hx'; simpa [hll] using hlo_ok x hx'
          · right; intro x hx'; simpa [hll] using hlo_ok x hx')
      (by cases hhl : hi_lin
          · left; intro x hx'; simpa [hhl] using hhi_ok x hx'
          · right; intro x hx'; simpa [hhl] using hhi_ok x hx')
      hle
  have hcont_p : Continuous (fun x => P (x - c)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hx.le]
  calc ∫ x in x0..x1, sliceVal a1 c1 a2 c2 x
      ≤ ∫ x in x0..x1, P (x - c) := by
        apply intervalIntegral.integral_mono_on hx.le
        · exact (hcont_s.mono (by rw [uIcc_of_le hx.le])).intervalIntegrable
        · exact hcont_p.intervalIntegrable _ _
        · exact hpt
    _ = ∫ t in (x0 - c)..(x1 - c), P t := intervalIntegral.integral_comp_sub_right P c
    _ = ∫ t in (-h)..h, P t := by
        congr 1 <;> dsimp [c, h] <;> ring
    _ = _ := integral_poly_prod_sym a0 a1' a2' a3' a4' b0 b1 b2 b3 b4 h
    _ ≤ ub := hub_ok

private lemma integral_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi1 : IntegrableOn f (Ioc a b)) (hi2 : IntegrableOn f (Ioc b c)) :
    ∫ x in Ioc a c, f x = (∫ x in Ioc a b, f x) + ∫ x in Ioc b c, f x := by
  have hu : Ioc a b ∪ Ioc b c = Ioc a c := Ioc_union_Ioc_eq_Ioc hab hbc
  have hd : Disjoint (Ioc a b) (Ioc b c) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [← hu, setIntegral_union hd measurableSet_Ioc hi1 hi2]

private lemma sliceVal_integrableOn {a1 c1 a2 c2 a b : ℝ}
    (ha1 : 0 < a1) (ha1' : a1 ≤ 2) (ha2 : 0 < a2) (ha2' : a2 ≤ 2) (ha : 0 < a) (hb : b < 1) :
    IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc a b) := by
  have hmeas : Measurable (sliceVal a1 c1 a2 c2) := by
    unfold sliceVal
    have hlo : Measurable (fun x : ℝ => max a1 (1 - x - c2)) := by fun_prop
    have hhi : Measurable (fun x : ℝ => min c1 (1 - x - a2)) := by fun_prop
    refine Measurable.ite (measurableSet_lt hlo hhi) ?_ measurable_const
    exact ((measurable_const.div measurable_id).add
      (measurable_const.div (measurable_const.sub measurable_id))).mul
      ((((Real.measurable_log.comp hhi).add
        (Real.measurable_log.comp ((measurable_const.sub measurable_id).sub hlo))).sub
        (Real.measurable_log.comp hlo)).sub
        (Real.measurable_log.comp ((measurable_const.sub measurable_id).sub hhi)))
  let M : ℝ := (1 / a + 1 / (1 - b)) * (Real.log 2 + Real.log 2 - Real.log a1 - Real.log a2)
  refine IntegrableOn.of_bound (by simp : volume (Ioc a b) < ⊤) hmeas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hxp : 0 < x := lt_trans ha hx.1
  have h1xp : 0 < 1 - x := by linarith [hx.2]
  have hnn : 0 ≤ sliceVal a1 c1 a2 c2 x := sliceVal_nonneg a1 c1 a2 c2 x ha1 ha2 hxp
  rw [Real.norm_of_nonneg hnn]
  unfold sliceVal; dsimp only
  split_ifs with hlt
  · have hlo_ge : a1 ≤ max a1 (1 - x - c2) := le_max_left _ _
    have hhi_le : min c1 (1 - x - a2) ≤ 2 := by
      have := min_le_right c1 (1 - x - a2); linarith
    have hsl_le : 1 - x - max a1 (1 - x - c2) ≤ 2 := by linarith
    have hsh_ge : a2 ≤ 1 - x - min c1 (1 - x - a2) := by
      have := min_le_right c1 (1 - x - a2); linarith
    have hlo_p : 0 < max a1 (1 - x - c2) := lt_of_lt_of_le ha1 hlo_ge
    have hhi_p : 0 < min c1 (1 - x - a2) := lt_trans hlo_p hlt
    have hsl_p : 0 < 1 - x - max a1 (1 - x - c2) := by linarith
    have hsh_p : 0 < 1 - x - min c1 (1 - x - a2) := lt_of_lt_of_le ha2 hsh_ge
    have h1 : 1 / x + 1 / (1 - x) ≤ 1 / a + 1 / (1 - b) := by
      have h1bx : 1 - b ≤ 1 - x := by linarith [hx.2]
      have h1bp : 0 < 1 - b := by linarith
      have ha_x : a ≤ x := hx.1.le
      exact add_le_add (one_div_le_one_div_of_le ha ha_x) (one_div_le_one_div_of_le h1bp h1bx)
    have h2 : Real.log (min c1 (1 - x - a2)) + Real.log (1 - x - max a1 (1 - x - c2)) -
        Real.log (max a1 (1 - x - c2)) - Real.log (1 - x - min c1 (1 - x - a2)) ≤
        Real.log 2 + Real.log 2 - Real.log a1 - Real.log a2 := by
      have := Real.log_le_log hhi_p hhi_le
      have := Real.log_le_log hsl_p hsl_le
      have := Real.log_le_log ha1 hlo_ge
      have := Real.log_le_log ha2 hsh_ge
      linarith
    have hlog_nn : 0 ≤ Real.log (min c1 (1 - x - a2)) + Real.log (1 - x - max a1 (1 - x - c2)) -
        Real.log (max a1 (1 - x - c2)) - Real.log (1 - x - min c1 (1 - x - a2)) := by
      have := Real.log_le_log hlo_p hlt.le
      have := Real.log_le_log hsh_p (by linarith : 1 - x - min c1 (1 - x - a2) ≤ 1 - x - max a1 (1 - x - c2))
      linarith
    exact mul_le_mul h1 h2 hlog_nn (add_nonneg (one_div_nonneg.mpr ha.le) (one_div_nonneg.mpr (by linarith)))
  · have : 0 < 1 - b := by linarith
    exact mul_nonneg (by positivity)
      (by linarith [Real.log_le_log ha1 ha1', Real.log_le_log ha2 ha2'])

private lemma sliceVal_zero_of_le {a1 c1 a2 c2 a b : ℝ}
    (hempty : ∀ x ∈ Ioc a b, min c1 (1 - x - a2) ≤ max a1 (1 - x - c2)) :
    ∫ x in Ioc a b, sliceVal a1 c1 a2 c2 x = 0 := by
  rw [setIntegral_eq_zero_of_forall_eq_zero]
  intro x hx
  unfold sliceVal; dsimp only
  rw [if_neg (not_lt.mpr (hempty x hx))]

private lemma sliceVal_empty_int {a1 c1 a2 c2 a b : ℝ}
    (hempty : ∀ x ∈ Ioc a b, min c1 (1 - x - a2) ≤ max a1 (1 - x - c2)) :
    IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc a b) := by
  refine IntegrableOn.congr_fun (integrableOn_zero) ?_ measurableSet_Ioc
  intro x hx
  unfold sliceVal; dsimp only
  rw [if_neg (not_lt.mpr (hempty x hx))]

private lemma sliceVal_integrableOn_ge {a1 c1 a2 c2 a b : ℝ}
    (ha1 : 0 < a1) (ha1' : a1 ≤ 2) (ha2 : 0 < a2) (ha2' : a2 ≤ 2)
    (ha : 0 < a) (hsplit : ∃ m : ℝ, a ≤ m ∧ m ≤ b ∧ m < 1 ∧
      ∀ x ∈ Ioc m b, min c1 (1 - x - a2) ≤ max a1 (1 - x - c2)) :
    IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc a b) := by
  obtain ⟨m, ham, hmb, hm1, hempty⟩ := hsplit
  have h1 : IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc a m) :=
    sliceVal_integrableOn ha1 ha1' ha2 ha2' ha hm1
  have h2 : IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc m b) := sliceVal_empty_int hempty
  rw [← Ioc_union_Ioc_eq_Ioc ham hmb]
  exact h1.union h2

private lemma sliceVal_le_piece {a1 c1 a2 c2 x0 x1 L ub : ℝ}
    (lo_lin hi_lin : Bool)
    (hx : x0 < x1) (hx0 : 0 < x0) (hx1 : x1 < 1)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hlo_ok : ∀ x ∈ Icc x0 x1, max a1 (1 - x - c2) = if lo_lin then 1 - x - c2 else a1)
    (hhi_ok : ∀ x ∈ Icc x0 x1, min c1 (1 - x - a2) = if hi_lin then 1 - x - a2 else c1)
    (hpos_ok :
      let c := (x0 + x1) / 2
      let h := (x1 - x0) / 2
      let sc := 1 - c
      let p1 := if hi_lin then sc - a2 else c1
      let p2 := if lo_lin then c2 else sc - a1
      let n1 := if lo_lin then sc - c2 else a1
      let n2 := if hi_lin then a2 else sc - c1
      0 < p1 ∧ 0 < p2 ∧ 0 < n1 ∧ 0 < n2 ∧
      (hi_lin = true → h < p1) ∧ (lo_lin = true → h < n1) ∧
      (lo_lin = false → h < p2) ∧ (hi_lin = false → h < n2) ∧
      (if lo_lin then 1 - x0 - c2 else a1) ≤ (if hi_lin then 1 - x0 - a2 else c1) ∧
      (if lo_lin then 1 - x1 - c2 else a1) ≤ (if hi_lin then 1 - x1 - a2 else c1))
    (hL_ok :
      let c := (x0 + x1) / 2
      let sc := 1 - c
      let p1 := if hi_lin then sc - a2 else c1
      let p2 := if lo_lin then c2 else sc - a1
      let n1 := if lo_lin then sc - c2 else a1
      let n2 := if hi_lin then a2 else sc - c1
      let r := (p1 * p2) / (n1 * n2)
      let z := (r - 1) / (r + 1)
      1 ≤ r ∧
      2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9 +
        z ^ 11 / 11 + z ^ 13 / 13 + z ^ 15 / 15 + z ^ 17 / (17 * (1 - z ^ 2))) ≤ L)
    (hub_ok :
      let c := (x0 + x1) / 2
      let h := (x1 - x0) / 2
      let sc := 1 - c
      let p1 := if hi_lin then sc - a2 else c1
      let p2 := if lo_lin then c2 else sc - a1
      let n1 := if lo_lin then sc - c2 else a1
      let n2 := if hi_lin then a2 else sc - c1
      let vp1 := if hi_lin then p1 else 1
      let vp2 := if lo_lin then 1 else p2
      let vn1 := if lo_lin then n1 else 1
      let vn2 := if hi_lin then 1 else n2
      let b0 := L
      let b1 := (if hi_lin then -1 / vp1 else 0) + (if lo_lin then 0 else -1 / vp2) +
                (if lo_lin then 1 / vn1 else 0) + (if hi_lin then 0 else 1 / vn2)
      let b2 := (if hi_lin then -1 / (2 * vp1 ^ 2) else 0) + (if lo_lin then 0 else -1 / (2 * vp2 ^ 2)) +
                (if lo_lin then 1 / (2 * vn1 ^ 2) else 0) + (if hi_lin then 0 else 1 / (2 * vn2 ^ 2))
      let b3 := (if hi_lin then -1 / (3 * vp1 ^ 3) else 0) + (if lo_lin then 0 else -1 / (3 * vp2 ^ 3)) +
                (if lo_lin then 1 / (3 * vn1 ^ 3) else 0) + (if hi_lin then 0 else 1 / (3 * vn2 ^ 3))
      let b4 := (if hi_lin then -1 / (4 * vp1 ^ 3 * (vp1 + h)) else 0) +
                (if lo_lin then 0 else -1 / (4 * vp2 ^ 3 * (vp2 + h))) +
                (if lo_lin then 1 / (4 * vn1 ^ 3 * (vn1 - h)) else 0) +
                (if hi_lin then 0 else 1 / (4 * vn2 ^ 3 * (vn2 - h)))
      let a0 := 1 / c + 1 / sc
      let a1' := -1 / c ^ 2 + 1 / sc ^ 2
      let a2' := 1 / c ^ 3 + 1 / sc ^ 3
      let a3' := -1 / c ^ 4 + 1 / sc ^ 4
      let a4' := 1 / (c ^ 4 * (c - h)) + 1 / (sc ^ 4 * (sc - h))
      2 * h * (a0 * b0) +
      2 * h ^ 3 / 3 * (a0 * b2 + a1' * b1 + a2' * b0) +
      2 * h ^ 5 / 5 * (a0 * b4 + a1' * b3 + a2' * b2 + a3' * b1 + a4' * b0) +
      2 * h ^ 7 / 7 * (a2' * b4 + a3' * b3 + a4' * b2) +
      2 * h ^ 9 / 9 * (a4' * b4) ≤ ub) :
    ∫ x in Ioc x0 x1, sliceVal a1 c1 a2 c2 x ≤ ub :=
  piece_bound lo_lin hi_lin hx hx0 hx1 ha1 ha2 hlo_ok hhi_ok hpos_ok hL_ok hub_ok

private lemma mass_le_of_support {a0 c0 a1 c1 a2 c2 x0 x1 ub : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha1' : a1 ≤ 2) (ha2 : 0 < a2) (ha2' : a2 ≤ 2)
    (hx0 : a0 ≤ x0) (hx01 : x0 ≤ x1) (hx1 : x1 ≤ c0) (hx1_lt : x1 < 1)
    (hlo_empty : ∀ x ∈ Ioc a0 x0, min c1 (1 - x - a2) ≤ max a1 (1 - x - c2))
    (hhi_empty : ∀ x ∈ Ioc x1 c0, min c1 (1 - x - a2) ≤ max a1 (1 - x - c2))
    (hint : ∫ x in Ioc x0 x1, sliceVal a1 c1 a2 c2 x ≤ ub) :
    massOfBands a0 c0 a1 c1 a2 c2 ≤ ub := by
  rw [massOfBands_eq_integral_slice ha0 ha1 ha2 (hx0.trans (hx01.trans hx1))]
  have h1 : IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc a0 x0) := sliceVal_empty_int hlo_empty
  have h2 : IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc x0 x1) :=
    sliceVal_integrableOn_ge ha1 ha1' ha2 ha2' (lt_of_lt_of_le ha0 hx0)
      ⟨x1, hx01, le_rfl, hx1_lt, fun x hx => (by exfalso; linarith [hx.1, hx.2])⟩
  have h3 : IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc x1 c0) := sliceVal_empty_int hhi_empty
  have h23 : IntegrableOn (sliceVal a1 c1 a2 c2) (Ioc x0 c0) := by
    rw [← Ioc_union_Ioc_eq_Ioc hx01 hx1]
    exact h2.union h3
  rw [integral_split hx0 (hx01.trans hx1) h1 h23,
      integral_split hx01 hx1 h2 h3,
      sliceVal_zero_of_le hlo_empty,
      sliceVal_zero_of_le hhi_empty]
  linarith

theorem mass_ABC_le :
    massOfBands (29/100) 1 (29/125) (29/100) (25/128) (29/125) ≤ 14599467/200000000 := by
  apply mass_le_of_support (x0 := 239/500) (x1 := 9163/16000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => le_trans (min_le_left _ _) (le_trans (by linarith [hx.2]) (le_max_right _ _)))
    (fun x hx => le_trans (min_le_right _ _) (le_trans (by linarith [hx.1]) (le_max_left _ _)))
  have hi (a b : ℝ) (ha : 0 < a) (hb : b < 1) :=
    sliceVal_integrableOn (a1 := 29/125) (c1 := 29/100) (a2 := 25/128) (c2 := 29/125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  rw [integral_split (b := 67/125) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num)),
      integral_split (b := 1647/3200) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num))]
  have p1 : ∫ x in Ioc (239/500) (1647/3200),
      sliceVal (29/125) (29/100) (25/128) (29/125) x ≤ 21976318/1000000000 :=
    sliceVal_le_piece true false (L := 1477123993/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/125:ℝ) ≤ 1 - x - 29/125)])
      (fun x hx => by simp [min_eq_left (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 25/128)])
      (by norm_num) (by norm_num) (by norm_num)
  have p2 : ∫ x in Ioc (1647/3200) (67/125),
      sliceVal (29/125) (29/100) (25/128) (29/125) x ≤ 26757536/1000000000 :=
    sliceVal_le_piece true true (L := 3129338013/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/125:ℝ) ≤ 1 - x - 29/125)])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 25/128 ≤ (29/100:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p3 : ∫ x in Ioc (67/125) (9163/16000),
      sliceVal (29/125) (29/100) (25/128) (29/125) x ≤ 24263481/1000000000 :=
    sliceVal_le_piece false true (L := 1658651770/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_left (by linarith [hx.1] : 1 - x - 29/125 ≤ (29/125:ℝ))])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 25/128 ≤ (29/100:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem mass_ACC_le :
    massOfBands (29/100) 1 (29/100) 1 (25/128) (29/125) ≤ 117700279/500000000 := by
  apply mass_le_of_support (x0 := 29/100) (x1 := 1647/3200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by exfalso; linarith [hx.1, hx.2])
    (fun x hx => le_trans (min_le_right _ _) (le_trans (by linarith [hx.1]) (le_max_left _ _)))
  have hi (a b : ℝ) (ha : 0 < a) (hb : b < 1) :=
    sliceVal_integrableOn (a1 := 29/100) (c1 := 1) (a2 := 25/128) (c2 := 29/125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  rw [integral_split (b := 239/500) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num)),
      integral_split (b := 623/1500) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num)),
      integral_split (b := 529/1500) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num))]
  have p1 : ∫ x in Ioc (29/100) (529/1500),
      sliceVal (29/100) 1 (25/128) (29/125) x ≤ 72329098/1000000000 :=
    sliceVal_le_piece true true (L := 2510735768/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 29/125)])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 25/128 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p2 : ∫ x in Ioc (529/1500) (623/1500),
      sliceVal (29/100) 1 (25/128) (29/125) x ≤ 69926268/1000000000 :=
    sliceVal_le_piece true true (L := 2633842570/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 29/125)])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 25/128 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p3 : ∫ x in Ioc (623/1500) (239/500),
      sliceVal (29/100) 1 (25/128) (29/125) x ≤ 71223556/1000000000 :=
    sliceVal_le_piece true true (L := 2802487042/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 29/125)])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 25/128 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p4 : ∫ x in Ioc (239/500) (1647/3200),
      sliceVal (29/100) 1 (25/128) (29/125) x ≤ 21921636/1000000000 :=
    sliceVal_le_piece false true (L := 1511018843/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_left (by linarith [hx.1] : 1 - x - 29/125 ≤ (29/100:ℝ))])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 25/128 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem mass_BBC_le :
    massOfBands (29/100) 1 (29/125) (29/100) (29/125) (29/100) ≤ 51978473/500000000 := by
  apply mass_le_of_support (x0 := 21/50) (x1 := 67/125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => le_trans (min_le_left _ _) (le_trans (by linarith [hx.2]) (le_max_right _ _)))
    (fun x hx => le_trans (min_le_right _ _) (le_trans (by linarith [hx.1]) (le_max_left _ _)))
  have hi (a b : ℝ) (ha : 0 < a) (hb : b < 1) :=
    sliceVal_integrableOn (a1 := 29/125) (c1 := 29/100) (a2 := 29/125) (c2 := 29/100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  rw [integral_split (b := 239/500) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num))]
  have p1 : ∫ x in Ioc (21/50) (239/500),
      sliceVal (29/125) (29/100) (29/125) (29/100) x ≤ 50221563/1000000000 :=
    sliceVal_le_piece true false (L := 2107210314/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/125:ℝ) ≤ 1 - x - 29/100)])
      (fun x hx => by simp [min_eq_left (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 29/125)])
      (by norm_num) (by norm_num) (by norm_num)
  have p2 : ∫ x in Ioc (239/500) (67/125),
      sliceVal (29/125) (29/100) (29/125) (29/100) x ≤ 53735383/1000000000 :=
    sliceVal_le_piece false true (L := 2355660714/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_left (by linarith [hx.1] : 1 - x - 29/100 ≤ (29/125:ℝ))])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 29/125 ≤ (29/100:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem mass_BCC_le :
    massOfBands (29/100) 1 (29/100) 1 (29/125) (29/100) ≤ 66065661/250000000 := by
  apply mass_le_of_support (x0 := 29/100) (x1 := 239/500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by exfalso; linarith [hx.1, hx.2])
    (fun x hx => le_trans (min_le_right _ _) (le_trans (by linarith [hx.1]) (le_max_left _ _)))
  have hi (a b : ℝ) (ha : 0 < a) (hb : b < 1) :=
    sliceVal_integrableOn (a1 := 29/100) (c1 := 1) (a2 := 29/125) (c2 := 29/100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  rw [integral_split (b := 21/50) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num)),
      integral_split (b := 71/200) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num))]
  have p1 : ∫ x in Ioc (29/100) (71/200),
      sliceVal (29/100) 1 (29/125) (29/100) x ≤ 108181493/1000000000 :=
    sliceVal_le_piece true true (L := 3626249495/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 29/100)])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 29/125 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p2 : ∫ x in Ioc (71/200) (21/50),
      sliceVal (29/100) 1 (29/125) (29/100) x ≤ 106684067/1000000000 :=
    sliceVal_le_piece true true (L := 3885265924/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_right (by linarith [hx.2] : (29/100:ℝ) ≤ 1 - x - 29/100)])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 29/125 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p3 : ∫ x in Ioc (21/50) (239/500),
      sliceVal (29/100) 1 (29/125) (29/100) x ≤ 49397084/1000000000 :=
    sliceVal_le_piece false true (L := 2130932155/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp [max_eq_left (by linarith [hx.1] : 1 - x - 29/100 ≤ (29/100:ℝ))])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 29/125 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem mass_CCC_le :
    massOfBands (29/100) 1 (29/100) 1 (29/100) 1 ≤ 115498251/500000000 := by
  apply mass_le_of_support (x0 := 29/100) (x1 := 21/50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by exfalso; linarith [hx.1, hx.2])
    (fun x hx => le_trans (min_le_right _ _) (le_trans (by linarith [hx.1]) (le_max_left _ _)))
  have hi (a b : ℝ) (ha : 0 < a) (hb : b < 1) :=
    sliceVal_integrableOn (a1 := 29/100) (c1 := 1) (a2 := 29/100) (c2 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  rw [integral_split (b := 71/200) (by norm_num) (by norm_num)
        (hi _ _ (by norm_num) (by norm_num)) (hi _ _ (by norm_num) (by norm_num))]
  have p1 : ∫ x in Ioc (29/100) (71/200),
      sliceVal (29/100) 1 (29/100) 1 x ≤ 173071700/1000000000 :=
    sliceVal_le_piece false true (L := 5796698517/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp; linarith [hx.1])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 29/100 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  have p2 : ∫ x in Ioc (71/200) (21/50),
      sliceVal (29/100) 1 (29/100) 1 x ≤ 57924802/1000000000 :=
    sliceVal_le_piece false true (L := 2124444266/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by simp; linarith [hx.1])
      (fun x hx => by simp [min_eq_right (by linarith [hx.1] : 1 - x - 29/100 ≤ (1:ℝ))])
      (by norm_num) (by norm_num) (by norm_num)
  linarith

end
end RoughPaidTripleNetSumCert
