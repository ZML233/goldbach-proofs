import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.GeometryBase

namespace Drift.Geom
open Finset

private def radius (C : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => C j

variable {t : ℕ} {X : ℤ} {C : ℕ → ℤ}

private theorem gap (h : Scale t X C) {i j : ℕ} (hij : i < j) (hj : j ≤ 64*t^2) :
    radius C i + 2^(256*t^2) ≤ radius C j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hk : k ≤ 64*t^2 := by omega
    have hnext : radius C k + 2^(256*t^2) ≤ radius C (k+1) := by
      cases k with
      | zero => simpa [radius] using h.floor 0 hk
      | succ r =>
        have ha := h.floor r (by omega)
        have hb := (h.step r (by omega)).1
        simp only [radius]
        omega
    by_cases he : i = k
    · exact he.symm ▸ hnext
    have := ih (by omega) hk
    have hp : (0 : ℤ) ≤ 2^(256*t^2) := by positivity
    omega

private theorem shell (h : Scale t X C) {i : ℕ} {y : ℤ} (hi : i < 64*t^2)
    (hy : band (2^(t^2)) X C i y) :
    20 * |(|y-X| - radius C i)| ≤ (2:ℤ)^(256*t^2) := by
  have hz := h.zone
  have hw : (100:ℤ) ≤ 2^(t^2) := by exact_mod_cast h.width
  cases i with
  | zero =>
    simp only [band, near, Nat.cast_pow, Nat.cast_ofNat] at hy
    simp only [radius, sub_zero, abs_abs]
    rw [abs_eq_max_neg]
    omega
  | succ j =>
    obtain ⟨s,hs,ha⟩ := hy
    have hj : j ≤ 64*t^2 := by omega
    have hc := h.floor j hj
    have hm := h.small j hj (2^j*s*((2^(t^2):ℕ):ℤ)) (by
      exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨0,by decide,by simp⟩⟩)
    simp only [near, Nat.cast_pow, Nat.cast_ofNat] at ha hm
    rw [abs_eq_max_neg] at hm
    simp only [radius, abs_eq_max_neg]
    rcases ha with ha | ha <;> omega

theorem separate (h : Scale t X C) {i j : ℕ} {y : ℤ} (hi : i < 64*t^2) (hj : j < 64*t^2)
    (ha : band (2^(t^2)) X C i y) (hb : band (2^(t^2)) X C j y) : i = j := by
  have h1 := shell h hi ha
  have h2 := shell h hj hb
  rw [abs_eq_max_neg] at h1 h2
  have hp : (0:ℤ) < 2^(256*t^2) := by positivity
  rcases lt_trichotomy i j with hij | hij | hij
  · have := gap h hij hj.le
    omega
  · exact hij
  · have := gap h hij hi.le
    omega

theorem margins (h : Scale t X C) {i y : ℕ} (hi : i < 64*t^2)
    (hy : band (2^(t^2)) X C i y) :
    X ≤ 2*(y:ℤ) ∧ y ≤ (2^(256*t^2))^2 := by
  have ha := shell h hi hy
  have hb := h.bottom
  have ht := h.top
  have hp : (0:ℤ) < 2^(256*t^2) := by positivity
  have hc : 10 * radius C i ≤ X := by
    cases i with
    | zero => simp only [radius]; omega
    | succ j => exact h.ceiling j (by omega)
  simp only [abs_eq_max_neg] at ha
  refine ⟨by omega, ?_⟩
  have : (y:ℤ) ≤ ((2:ℤ)^(256*t^2))^2 := by omega
  exact_mod_cast this

end Drift.Geom
