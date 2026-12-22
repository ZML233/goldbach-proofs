import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Defs

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

private lemma e_pow (M s j : ℕ) [NeZero M] :
    e M s j = (ZMod.stdAddChar (s : ZMod M)) ^ j := by
  induction j with
  | zero => simp [e]
  | succ j ih =>
    rw [pow_succ, ← ih]
    simp only [e, Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul]

private lemma sin_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  by_cases h : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    have hh := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos])
    calc
      2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := hh
  · rw [min_eq_right (by linarith)]
    have hh := Real.mul_le_sin (x := Real.pi * (1-x)) (by positivity)
      (by nlinarith [Real.pi_pos])
    rw [show Real.pi * (1-x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at hh
    calc
      2 * (1-x) = 2 / Real.pi * (Real.pi - Real.pi * x) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := hh

private lemma chord (M s : ℕ) [NeZero M] (hs : s < M) :
    4 * (min (s:ℝ) ((M:ℝ)-s) / M) ≤ ‖ZMod.stdAddChar (s : ZMod M) - 1‖ := by
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hs' : (s:ℝ) < M := by exact_mod_cast hs
  have hz := ZMod.stdAddChar_coe (N := M) (s : ℤ)
  push_cast at hz
  rw [hz]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (M : ℂ) =
      Complex.I * ((2 * Real.pi * ((s:ℝ)/M) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((s:ℝ)/M) / 2 = Real.pi * ((s:ℝ)/M) by ring]
  have hx : (s:ℝ)/M ≤ 1 := (div_le_one hM).mpr hs'.le
  have h := sin_lower ((s:ℝ)/M) (by positivity) hx
  have hmin : min ((s:ℝ)/M) (1-(s:ℝ)/M) = min (s:ℝ) ((M:ℝ)-s) / M := by
    rw [show 1-(s:ℝ)/M = ((M:ℝ)-s)/M by field_simp, min_div_div_right hM.le]
  rw [hmin] at h
  rw [Real.norm_eq_abs]
  have hh := le_abs_self (2 * Real.sin (Real.pi * ((s:ℝ)/M)))
  linarith

private lemma K_lower (q t s : ℕ) (ht : 0 < t) (hs : s < q*t) :
    ((t:ℝ) + min (s:ℝ) ((q*t:ℕ)-s))⁻¹ ≤ K q t s := by
  have hsub : ((q*t-s:ℕ):ℝ) = ((q*t:ℕ):ℝ)-s := Nat.cast_sub hs.le
  unfold K
  rw [hsub]
  rcases le_total (s:ℝ) (((q*t:ℕ):ℝ)-s) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (by have hh : (s:ℝ) ≤ ((q*t:ℕ):ℝ) := by exact_mod_cast hs.le
                                                     linarith [show 0 ≤ (t:ℝ) by positivity]))
  · rw [min_eq_right h]
    have : 0 ≤ ((t:ℝ)+s)⁻¹ := by positivity
    linarith

private lemma geom_bound (q t s m : ℕ) [NeZero (q*t)] (hq : 2 ≤ q) (ht : 0 < t)
    (hs : s < q*t) (hm : m ≤ q) :
    ‖∑ j ∈ range m, (ZMod.stdAddChar (s : ZMod (q*t))) ^ j‖ ≤ 2 * q * (t:ℝ) * K q t s := by
  let z := ZMod.stdAddChar (s : ZMod (q*t))
  let M : ℝ := (q*t:ℕ)
  let d : ℝ := min (s:ℝ) (M-s)
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hM : 0 < M := by dsimp [M]; positivity
  have hte : (0:ℝ) < t := by exact_mod_cast ht
  have hs' : (s:ℝ) < M := by dsimp [M]; exact_mod_cast hs
  have hd : 0 ≤ d := le_min (by positivity) (by linarith)
  have htd : 0 < (t:ℝ)+d := by positivity
  have hM' : M = (q:ℝ)*t := by dsimp [M]; push_cast; ring
  have hK : ((t:ℝ)+d)⁻¹ ≤ K q t s := by
    simpa only [d, M, Nat.cast_sub hs.le] using K_lower q t s ht hs
  have hB : 2*M / ((t:ℝ)+d) ≤ 2 * q * (t:ℝ) * K q t s := by
    rw [div_eq_mul_inv, hM', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  apply le_trans ?_ hB
  by_cases hdt : d ≤ t
  · calc
      _ ≤ ∑ j ∈ range m, ‖z^j‖ := norm_sum_le _ _
      _ = (m:ℝ) := by simp [norm_pow, hz]
      _ ≤ (q:ℝ) := by exact_mod_cast hm
      _ ≤ 2*M / ((t:ℝ)+d) := by
        apply (le_div_iff₀ htd).2
        rw [hM']
        nlinarith [mul_le_mul_of_nonneg_left hdt (show 0 ≤ (q:ℝ) by positivity)]
  · have hdpos : 0 < d := by linarith
    have hc : 4*(d/M) ≤ ‖z-1‖ := chord (q*t) s hs
    have hgeo : ‖∑ j ∈ range m, z^j‖ * ‖z-1‖ ≤ 2 := by
      rw [← norm_mul, geom_sum_mul]
      calc
        ‖z^m-1‖ ≤ ‖z^m‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow, hz]; norm_num
    have hbound := (mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ j ∈ range m, z^j))).trans hgeo
    have hh : ‖∑ j ∈ range m, z^j‖ ≤ M/(2*d) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*d)).2
      have he : ‖∑ j ∈ range m, z^j‖ * (4*(d/M)) =
          (‖∑ j ∈ range m, z^j‖ * (2*d))*2/M := by ring
      rw [he] at hbound
      have := (div_le_iff₀ hM).mp hbound
      linarith
    refine hh.trans ?_
    apply (div_le_div_iff₀ (by positivity : 0 < 2*d) htd).2
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hdt)) hM.le]

private lemma weighted (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) (w : ℕ → ℂ)
    (B : ℝ) (hb : ∀ m ≤ L, ‖∑ j ∈ range m, z^j‖ ≤ B) :
    ‖∑ j ∈ range L, w j * z^j‖ ≤ B * V L w := by
  let P (m : ℕ) := ∑ j ∈ range m, z^j
  have hsuf (k : ℕ) (hk : k ≤ L) : ‖P L - P k‖ ≤ B := by
    have h : P L - P k = z^k * P (L-k) := by
      dsimp [P]
      rw [← Nat.add_sub_of_le hk, Finset.sum_range_add, add_sub_cancel_left, Nat.add_sub_cancel_left]
      simp_rw [pow_add, ← Finset.mul_sum]
    rw [h, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact hb _ (by omega)
  have hid : (∑ j ∈ range L, w j * z^j) =
      w 0 * P L + ∑ i ∈ range (L-1), (w (i+1)-w i)*(P L-P (i+1)) := by
    have h := Finset.sum_range_by_parts w (fun j => z^j) L
    simp only [smul_eq_mul] at h
    change _ = w (L-1)*P L - ∑ i ∈ range (L-1), (w (i+1)-w i)*P (i+1) at h
    rw [h, Finset.eq_sum_range_sub w (L-1), add_mul, Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hid]
  calc
    _ ≤ ‖w 0 * P L‖ + ‖∑ i ∈ range (L-1), (w (i+1)-w i)*(P L-P (i+1))‖ := norm_add_le _ _
    _ ≤ ‖w 0‖*B + ∑ i ∈ range (L-1), ‖w (i+1)-w i‖*B := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _ le_rfl) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hsuf _ (by have := mem_range.mp hi; omega)) (norm_nonneg _)
    _ = _ := by unfold V; rw [← Finset.sum_mul]; ring

theorem geo (q t s L : ℕ) [NeZero (q*t)] (hq : 2 ≤ q) (ht : 0 < t)
    (hs : s < q*t) (hL : L ≤ q) (w : ℕ → ℂ) :
    ‖∑ j ∈ range L, w j * e (q*t) s j‖ ≤ 2 * q * (t:ℝ) * K q t s * V L w := by
  simp_rw [e_pow]
  exact weighted _ (Circle.norm_coe _) L w _ (fun m hm => geom_bound q t s m hq ht hs (hm.trans hL))

end Hybrid
