import Conjectures.ArxivProblems.TriangularMinusOne.ConvexOler
import Conjectures.ArxivProblems.TriangularMinusOne.DelaunayBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.1 of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1):
- Surplus bounds, saturation, and `δ = k - ℓ ∈ (0, 1/4)` for a putative counterexample.
- Bottom-side chain link inequalities (`link` / (2.2)), trapezoid area loss `F_i ≥ (√3 - 1) H_i`.
- Strict star-shapedness of any boundary link from center `M` (works for both `stdTri ℓ` and `stdRhom ℓ`).
- Reflection across `y = 0` to `stdRhom ℓ` and 6-sector dihedral reflection to `stdHex ℓ`.
- Lemma 2.4 (`counts`): each side list has `k` or `k + 1` points, and at most one has `k`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

private lemma dist_eq_sqrt_distSq (p q : Pt) : dist p q = Real.sqrt (distSq p q) := by
  rw [distSq_eq_dist_sq, Real.sqrt_sq dist_nonneg]

/-! ### Triangular numbers, surplus, and basic counterexample bounds -/

/-- `k`-th triangular number `T_k = (k + 1)(k + 2) / 2` (Wang–Yue–Zeng indexing). -/
def Tnum (k : ℕ) : ℕ := (k + 1) * (k + 2) / 2

lemma two_mul_Tnum (k : ℕ) : 2 * Tnum k = (k + 1) * (k + 2) := by
  unfold Tnum
  have heven : 2 ∣ (k + 1) * (k + 2) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
  exact Nat.mul_div_cancel' heven

/-- Packing surplus `E = ℓ² + 3ℓ + 2 - 2 N` for `N` points in `stdTri ℓ`. -/
def triSurplus (ℓ : ℝ) (N : ℕ) : ℝ := ℓ ^ 2 + 3 * ℓ + 2 - 2 * (N : ℝ)

/-- Packing surplus `E_rhom = 2ℓ² + 4ℓ + 2 - 2 N` for `N` points in `stdRhom ℓ`. -/
def rhomSurplus (ℓ : ℝ) (N : ℕ) : ℝ := 2 * ℓ ^ 2 + 4 * ℓ + 2 - 2 * (N : ℝ)

/-- Basic bounds for a putative counterexample (`k ≥ 3`, `ℓ < k`, `P.card = T_k - 1`, `P ⊆ stdTri ℓ`):
`0 ≤ E < 2`, `0 < δ = k - ℓ < 1/4`, `11/4 < ℓ`, and `P` is saturated inside `stdTri ℓ`. -/
lemma counterexample_basic {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k) {P : Finset Pt}
    (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ) :
    let δ : ℝ := (k : ℝ) - ℓ
    let E : ℝ := triSurplus ℓ P.card
    0 < ℓ ∧ 0 ≤ E ∧ E = 2 - δ * (2 * (k : ℝ) + 3 - δ) ∧ E < 2 ∧
      0 < δ ∧ δ < 1 / 4 ∧ 11 / 4 < ℓ ∧
      (∀ q ∈ stdTri ℓ, ∃ p ∈ P, dist q p < 1) := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_ge : 10 ≤ Tnum k := by
    have h2 := two_mul_Tnum k
    have : 20 ≤ (k + 1) * (k + 2) := by nlinarith
    omega
  have h2N : (2 * (P.card : ℝ)) = ((k : ℝ) + 1) * ((k : ℝ) + 2) - 2 := by
    have h1 : 2 * P.card + 2 = (k + 1) * (k + 2) := by
      have := two_mul_Tnum k; omega
    have h1r : (2 * P.card + 2 : ℕ) = ((k + 1) * (k + 2) : ℕ) := h1
    have h2 : (2 : ℝ) * (P.card : ℝ) + 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by exact_mod_cast h1r
    linarith
  have hℓ_pos : 0 < ℓ := by
    have hc2 : 2 ≤ P.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have hd1 : 1 ≤ dist a b := hsep ha hb hab
    by_contra hle; push Not at hle
    have ha0 := hsub ha
    have hb0 := hsub hb
    rcases ha0 with ⟨ha1, ha2, ha3⟩
    rcases hb0 with ⟨hb1, hb2, hb3⟩
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hℓ0 : ℓ = 0 := by nlinarith
    have ha_eq : a = mkPt 0 0 := pt_ext (by simp only [mkPt_zero]; nlinarith) (by simp only [mkPt_one]; nlinarith)
    have hb_eq : b = mkPt 0 0 := pt_ext (by simp only [mkPt_zero]; nlinarith) (by simp only [mkPt_one]; nlinarith)
    exact hab (ha_eq.trans hb_eq.symm)
  have holer := convex_oler_stdTri hℓ_pos hsep hsub
  have hE0 : 0 ≤ triSurplus ℓ P.card := by unfold triSurplus; linarith
  have hE_eq : triSurplus ℓ P.card = 2 - ((k : ℝ) - ℓ) * (2 * (k : ℝ) + 3 - ((k : ℝ) - ℓ)) := by
    unfold triSurplus; linarith [h2N]
  have hδ0 : 0 < (k : ℝ) - ℓ := by linarith
  have hE_lt2 : triSurplus ℓ P.card < 2 := by
    rw [hE_eq]; nlinarith
  have hδ_lt : (k : ℝ) - ℓ < 1 / 4 := by
    by_contra hge; push Not at hge
    have h1 : (1 / 4 : ℝ) * (2 * (k : ℝ) + 3 - 1 / 4) ≤ ((k : ℝ) - ℓ) * (2 * (k : ℝ) + 3 - ((k : ℝ) - ℓ)) := by
      -- Since δ ≤ k, `(δ - 1/4)(2k + 3 - δ - 1/4) ≥ 0`!
      nlinarith
    have h2 : (2 : ℝ) < (1 / 4 : ℝ) * (2 * (k : ℝ) + 3 - 1 / 4) := by linarith
    linarith
  have hℓ_gt : (11 / 4 : ℝ) < ℓ := by linarith
  have hsat : ∀ q ∈ stdTri ℓ, ∃ p ∈ P, dist q p < 1 := by
    intro q hq
    by_contra hnone; push Not at hnone
    have hq_not : q ∉ P := fun hqP => by
      have := hnone q hqP; rw [dist_self] at this; linarith
    have hsep' : Set.Pairwise ((insert q P : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxP
      · rcases hy with rfl | hyP
        · exact absurd rfl hxy
        · exact hnone y hyP
      · rcases hy with rfl | hyP
        · rw [dist_comm]; exact hnone x hxP
        · exact hsep hxP hyP hxy
    have hsub' : ((insert q P : Finset Pt) : Set Pt) ⊆ stdTri ℓ := by
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxP
      · exact hq
      · exact hsub hxP
    have hol' := convex_oler_stdTri hℓ_pos hsep' hsub'
    rw [Finset.card_insert_of_notMem hq_not, Nat.cast_add, Nat.cast_one] at hol'
    unfold triSurplus at hE_lt2; linarith
  exact ⟨hℓ_pos, hE0, hE_eq, hE_lt2, hδ0, hδ_lt, hℓ_gt, hsat⟩

/-! ### Link geometry and star-shapedness for a horizontal side chain -/

/-- Exact link inequalities (eq. (2.2) / `link`) for two points `A, B` at distance `≥ 1`
with heights `u, v ∈ [0, 1/2)` and `A 0 ≤ B 0`. -/
lemma botLink_bounds {A B : Pt} (hdist : 1 ≤ dist A B)
    (hu0 : 0 ≤ A 1) (hu : A 1 < 1 / 2) (hv0 : 0 ≤ B 1) (hv : B 1 < 1 / 2)
    (horder : A 0 ≤ B 0) :
    let u := A 1
    let v := B 1
    let g := B 0 - A 0
    let z := |u - v|
    let d := dist A B
    z < 1 / 2 ∧
    Real.sqrt (1 - z ^ 2) ≤ g ∧
    Real.sqrt 3 / 2 ≤ g ∧
    d - g ≤ (2 - Real.sqrt 3) * z ∧
    (Real.sqrt 3 - 1) * ((u + v) / 2) ≤ g * (u + v) / Real.sqrt 3 - (d - g) / 2 := by
  dsimp only
  set u := A 1; set v := B 1; set g := B 0 - A 0; set z := |u - v|; set d := dist A B
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz0 : 0 ≤ z := abs_nonneg _
  have hz_lt : z < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpyth : g ^ 2 + z ^ 2 = d ^ 2 := by
    have h := distSq_eq_dist_sq A B
    unfold distSq at h; dsimp only [g, z, d, u, v]
    rw [sq_abs]; linarith
  have hg0 : 0 ≤ g := by dsimp only [g]; linarith
  have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hg_sq : 1 - z ^ 2 ≤ g ^ 2 := by nlinarith
  have hg_ge_rt : Real.sqrt (1 - z ^ 2) ≤ g := by
    rw [← Real.sqrt_sq hg0]; exact Real.sqrt_le_sqrt hg_sq
  have hg_ge_s3 : Real.sqrt 3 / 2 ≤ g := by
    have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ 1 - z ^ 2 := by rw [div_pow, hsq3_sq]; nlinarith
    have h2 : Real.sqrt ((Real.sqrt 3 / 2) ^ 2) ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    exact le_trans h2 hg_ge_rt
  have hdg_le : d - g ≤ (2 - Real.sqrt 3) * z := by
    have hdg_pos : 0 < d + g := by linarith
    have hid : (d - g) * (d + g) = z ^ 2 := by linarith
    have h1 : d - g = z ^ 2 / (d + g) := eq_div_of_mul_eq (ne_of_gt hdg_pos) hid
    have hden : 1 + Real.sqrt 3 / 2 ≤ d + g := by linarith
    have hstep : z ^ 2 / (d + g) ≤ (2 - Real.sqrt 3) * z := by
      rw [div_le_iff₀ hdg_pos]
      -- Since `z ≤ 1/2`, `z^2 ≤ (1/2) z = (2 - √3)(1 + √3/2) * z ≤ (2 - √3)(d + g) z`!
      have hcoef : (2 - Real.sqrt 3) * (1 + Real.sqrt 3 / 2) = 1 / 2 := by nlinarith [hsq3_sq]
      have h2s3 : 0 ≤ 2 - Real.sqrt 3 := by nlinarith [hsq3_sq]
      have hprod : (1 / 2 : ℝ) ≤ (2 - Real.sqrt 3) * (d + g) := by nlinarith only [hcoef, hden, h2s3]
      nlinarith only [hprod, hz0, hz_lt]
    linarith
  have htrap : (Real.sqrt 3 - 1) * ((u + v) / 2) ≤ g * (u + v) / Real.sqrt 3 - (d - g) / 2 := by
    have hz_le_uv : z ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : (u + v) / 2 ≤ g * (u + v) / Real.sqrt 3 := by
      rw [le_div_iff₀ hsq3]
      have h2 : Real.sqrt 3 / 2 * (u + v) ≤ g * (u + v) := by nlinarith only [hg_ge_s3, hu0, hv0]
      linarith
    have h2 : d - g ≤ (2 - Real.sqrt 3) * (u + v) := by
      have h2s3 : 0 ≤ 2 - Real.sqrt 3 := by nlinarith [hsq3_sq]
      nlinarith only [hdg_le, hz_le_uv, h2s3]
    linarith
  exact ⟨hz_lt, hg_ge_rt, hg_ge_s3, hdg_le, htrap⟩

set_option maxHeartbeats 400000 in
/-- Strict star-shapedness of a horizontal boundary link `A → B` from any center `M = (ℓ/2, M_y)`
with `ℓ ≥ 2` and `M_y ≥ ℓ / (2 √3)` (applies identically to both `stdTri ℓ` and `stdRhom ℓ`!). -/
lemma botLink_cross2_pos {ℓ My : ℝ} (hℓ : 2 ≤ ℓ) (hMy : ℓ / (2 * Real.sqrt 3) ≤ My)
    {A B : Pt} (hdist : 1 ≤ dist A B)
    (hAx0 : 0 ≤ A 0) (hABx : A 0 ≤ B 0) (hBxℓ : B 0 ≤ ℓ)
    (hu0 : 0 ≤ A 1) (hu : A 1 < 1 / 2) (hv0 : 0 ≤ B 1) (hv : B 1 < 1 / 2) :
    0 < cross2 (mkPt (ℓ / 2) My) A B := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ⟨hz_lt, hg_rt, hg_s3, _, _⟩ := botLink_bounds hdist hu0 hu hv0 hv hABx
  set u := A 1; set v := B 1; set g := B 0 - A 0; set z := |u - v|
  -- Core algebraic inequality: for `0 ≤ z < 1/2`, `0 ≤ w < 1/2 - z`, `2 ≤ ℓ`,
  -- `(ℓ / (2 √3) - w) * √(1 - z²) > (ℓ / 2) * z`!
  have hcore : ∀ w t : ℝ, 0 ≤ t → t < 1 / 2 → 0 ≤ w → w < 1 / 2 - t →
      (ℓ / 2) * t < (ℓ / (2 * Real.sqrt 3) - w) * Real.sqrt (1 - t ^ 2) := by
    intro w t ht0 ht12 hw0 hwt
    have hrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    -- Step 1: `(ℓ / (2 √3) - w) > (ℓ / (2 √3) - (1/2 - t))`, and `√(1 - t²) > 0`:
    have hstrict : (ℓ / (2 * Real.sqrt 3) - (1 / 2 - t)) * Real.sqrt (1 - t ^ 2) <
        (ℓ / (2 * Real.sqrt 3) - w) * Real.sqrt (1 - t ^ 2) := by
      nlinarith only [hwt, hrt_pos]
    -- Step 2: `(ℓ / 2) * t ≤ (ℓ / (2 √3) - 1/2 + t) * √(1 - t²)`:
    -- Split `ℓ = 2 + (ℓ - 2)`: coefficient of `(ℓ - 2)/2` is `√(1 - t²)/√3 - t ≥ 0`!
    have hcoef_ℓ : t ≤ Real.sqrt (1 - t ^ 2) / Real.sqrt 3 := by
      rw [le_div_iff₀ hsq3]
      have hsq : (t * Real.sqrt 3) ^ 2 ≤ 1 - t ^ 2 := by rw [mul_pow, hsq3_sq]; nlinarith only [ht0, ht12]
      have h2 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at h2; exact h2
    -- At `ℓ = 2`: `t ≤ (1 / √3 - 1/2 + t) * √(1 - t²)` via exact `(1/2 - t)` factorization!
    have hat2 : t ≤ (1 / Real.sqrt 3 - 1 / 2 + t) * Real.sqrt (1 - t ^ 2) := by
      set c := 1 / Real.sqrt 3 - 1 / 2
      have hc_gt : (0 : ℝ) < c := by
        dsimp only [c]; rw [sub_pos, lt_div_iff₀ hsq3]; nlinarith only [hsq3_sq, hsq3]
      have hc_eq : c ^ 2 + c = 1 / 12 := by
        dsimp only [c]; field_simp [ne_of_gt hsq3]; nlinarith only [hsq3_sq]
      have h2c_lt : 2 * c < 1 / 6 := by
        dsimp only [c]
        have h3 := sqrt3_gt
        have hinv : 1 / Real.sqrt 3 < 7 / 12 := by rw [div_lt_iff₀ hsq3]; linarith
        linarith
      have hP_pos : 0 ≤ (c + t) ^ 2 * (1 - t ^ 2) - t ^ 2 := by
        have hfac : (c + t) ^ 2 * (1 - t ^ 2) - t ^ 2 =
            (1 / 2 - t) * ((1 / 2 + t) * (1 / 3 + t ^ 2) - 2 * c * (1 - t ^ 2)) := by
          linear_combination (1 - t ^ 2) * hc_eq
        rw [hfac]
        have hbr : 0 ≤ (1 / 2 + t) * (1 / 3 + t ^ 2) - 2 * c * (1 - t ^ 2) := by
          have h1 : 1 / 6 ≤ (1 / 2 + t) * (1 / 3 + t ^ 2) := by nlinarith only [ht0, sq_nonneg t]
          have h2 : 2 * c * (1 - t ^ 2) ≤ 2 * c := by nlinarith only [sq_nonneg t, hc_gt]
          linarith
        nlinarith only [ht12, hbr]
      have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht12]
      have hsq : t ^ 2 ≤ ((c + t) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mt]; linarith
      have hrhs_nn : 0 ≤ (c + t) * Real.sqrt (1 - t ^ 2) := by positivity
      nlinarith only [hsq, ht0, hrhs_nn]
    have hsplit : (ℓ / (2 * Real.sqrt 3) - (1 / 2 - t)) * Real.sqrt (1 - t ^ 2) - (ℓ / 2) * t =
        ((ℓ - 2) / 2) * (Real.sqrt (1 - t ^ 2) / Real.sqrt 3 - t) +
        ((1 / Real.sqrt 3 - 1 / 2 + t) * Real.sqrt (1 - t ^ 2) - t) := by
      field_simp [ne_of_gt hsq3]; ring
    nlinarith only [hstrict, hsplit, hℓ, hcoef_ℓ, hat2]
  have hMy_gt : 1 / 2 < ℓ / (2 * Real.sqrt 3) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [hsq3_sq]
  -- Expand `cross2 (mkPt (ℓ / 2) My) A B = My * g + (A 0 - ℓ / 2) * v - (B 0 - ℓ / 2) * u`:
  have hexp : cross2 (mkPt (ℓ / 2) My) A B =
      My * g + (A 0 - ℓ / 2) * v - (B 0 - ℓ / 2) * u := by
    unfold cross2; simp only [mkPt_zero, mkPt_one]; dsimp only [g, u, v]; ring
  rw [hexp]
  rcases le_total u v with huv | hvu
  · -- `u ≤ v`: write `= (My - u) * g + (A 0 - ℓ / 2) * (v - u)`!
    have h1 : My * g + (A 0 - ℓ / 2) * v - (B 0 - ℓ / 2) * u =
        (My - u) * g + (A 0 - ℓ / 2) * (v - u) := by dsimp only [g]; ring
    rw [h1]
    have hz_eq : z = v - u := by dsimp only [z]; rw [abs_of_nonpos (by linarith)]; ring
    have hrt : Real.sqrt (1 - (v - u) ^ 2) ≤ g := by rwa [hz_eq] at hg_rt
    have hc := hcore u (v - u) (by linarith) (by linarith) hu0 (by linarith)
    have hMy_u : 0 < ℓ / (2 * Real.sqrt 3) - u := by linarith
    have hterm1 : (ℓ / (2 * Real.sqrt 3) - u) * Real.sqrt (1 - (v - u) ^ 2) ≤ (My - u) * g := by
      have hg0 : 0 ≤ g := by linarith [hsq3]
      nlinarith only [hMy, hrt, hMy_u, hg0]
    have hterm2 : -(ℓ / 2) * (v - u) ≤ (A 0 - ℓ / 2) * (v - u) := by nlinarith only [hAx0, huv]
    linarith
  · -- `v ≤ u`: write `= (My - v) * g + (ℓ / 2 - B 0) * (u - v)`!
    have h1 : My * g + (A 0 - ℓ / 2) * v - (B 0 - ℓ / 2) * u =
        (My - v) * g + (ℓ / 2 - B 0) * (u - v) := by dsimp only [g]; ring
    rw [h1]
    have hz_eq : z = u - v := by dsimp only [z]; rw [abs_of_nonneg (by linarith)]
    have hrt : Real.sqrt (1 - (u - v) ^ 2) ≤ g := by rwa [hz_eq] at hg_rt
    have hc := hcore v (u - v) (by linarith) (by linarith) hv0 (by linarith)
    have hMy_v : 0 < ℓ / (2 * Real.sqrt 3) - v := by linarith
    have hterm1 : (ℓ / (2 * Real.sqrt 3) - v) * Real.sqrt (1 - (u - v) ^ 2) ≤ (My - v) * g := by
      have hg0 : 0 ≤ g := by linarith [hsq3]
      nlinarith only [hMy, hrt, hMy_v, hg0]
    have hterm2 : -(ℓ / 2) * (u - v) ≤ (ℓ / 2 - B 0) * (u - v) := by nlinarith only [hBxℓ, hvu]
    linarith

/-! ### Reflection across `y = 0` (`stdRhom ℓ`) and 6-sector reflection (`stdHex ℓ`) -/

/-- Reflection across the horizontal axis `y = 0`. -/
def reflY (p : Pt) : Pt := mkPt (p 0) (-p 1)

lemma reflY_invol (p : Pt) : reflY (reflY p) = p := by
  apply pt_ext <;> simp [reflY]

lemma reflY_dist (p q : Pt) : dist (reflY p) (reflY q) = dist p q := by
  rw [dist_eq_sqrt_distSq, dist_eq_sqrt_distSq]
  congr 1; unfold distSq reflY; simp only [mkPt_zero, mkPt_one]; ring

lemma reflY_cross_dist_ge {p q : Pt} (hp : 0 ≤ p 1) (hq : 0 ≤ q 1) :
    dist p q ≤ dist (reflY p) q := by
  rw [dist_eq_sqrt_distSq, dist_eq_sqrt_distSq]
  apply Real.sqrt_le_sqrt
  unfold distSq reflY; simp only [mkPt_zero, mkPt_one]
  nlinarith

lemma reflY_self_dist_ge {p : Pt} (hp : 1 / 2 ≤ p 1) : 1 ≤ dist (reflY p) p := by
  rw [distSq_ge_one_iff]; unfold distSq reflY; simp only [mkPt_zero, mkPt_one]; nlinarith

lemma mem_stdRhom_of_mem_stdTri {ℓ : ℝ} (hℓ : 0 < ℓ) {p : Pt} (hp : p ∈ stdTri ℓ) :
    p ∈ stdRhom ℓ ∧ reflY p ∈ stdRhom ℓ := by
  rw [stdTri_eq_convexHull hℓ] at hp
  have hsub1 : ({stdV0 ℓ, stdV1 ℓ, stdV2 ℓ} : Set Pt) ⊆ ((stdRhomPoly ℓ).toFinset : Set Pt) := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Finset.mem_coe, List.mem_toFinset, stdRhomPoly, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl
    · left; rfl
    · right; right; left; rfl
    · right; right; right; unfold stdV2; apply pt_ext <;> (simp; try ring)
  have hp1 : p ∈ stdRhom ℓ := convexHull_mono hsub1 hp
  -- `reflY` maps `{stdV0, stdV1, stdV2}` into `stdRhomPoly ℓ` and is affine!
  have haff : ∀ q ∈ convexHull ℝ ({stdV0 ℓ, stdV1 ℓ, stdV2 ℓ} : Set Pt), reflY q ∈ stdRhom ℓ := by
    have hcvx : Convex ℝ {q : Pt | reflY q ∈ stdRhom ℓ} := by
      intro x hx y hy a b ha hb hab
      change reflY (a • x + b • y) ∈ stdRhom ℓ
      have hlin : reflY (a • x + b • y) = a • reflY x + b • reflY y := by
        apply pt_ext <;> (simp only [reflY, mkPt_zero, mkPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring)
      rw [hlin]
      exact convex_convexHull ℝ _ hx hy ha hb hab
    apply convexHull_min _ hcvx
    intro x hx; change reflY x ∈ stdRhom ℓ
    apply subset_convexHull ℝ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Finset.mem_coe, List.mem_toFinset, stdRhomPoly, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl
    · left; apply pt_ext <;> simp [reflY, stdV0]
    · right; right; left; apply pt_ext <;> simp [reflY, stdV1]
    · right; left; apply pt_ext <;> (simp [reflY, stdV2]; try ring)
  exact ⟨hp1, haff p hp⟩

/-- Rhombus reflection lower bound (Lemma 2.4 part 1): reflecting `P ⊆ stdTri ℓ` across `y = 0`
and keeping only originals for `y < 1/2` gives `2 * P.card - C_0 ≤ ℓ² + 2ℓ + 1`. -/
lemma rhombus_reflection_bound {ℓ : ℝ} (hℓ : 0 < ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ) :
    let Pbot := P.filter (fun p => p 1 < 1 / 2)
    (2 * (P.card : ℝ) - (Pbot.card : ℝ)) ≤ ℓ ^ 2 + 2 * ℓ + 1 := by
  dsimp only
  set Pbot := P.filter (fun p => p 1 < 1 / 2)
  set Pup := P.filter (fun p => 1 / 2 ≤ p 1)
  set S := P ∪ Pup.image reflY
  have hdisj : Disjoint P (Pup.image reflY) := by
    rw [Finset.disjoint_left]; intro x hxP hxI
    rw [Finset.mem_image] at hxI
    rcases hxI with ⟨p, hp, rfl⟩
    have hp1 : 1 / 2 ≤ p 1 := (Finset.mem_filter.mp hp).2
    have hx1 : 0 ≤ (reflY p) 1 := (hsub hxP).1
    simp only [reflY, mkPt_one] at hx1; linarith
  have hinj : Function.Injective reflY := fun a b h => by
    have := congrArg reflY h; rwa [reflY_invol, reflY_invol] at this
  have hcardS : S.card = P.card + Pup.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
  have hpart : Pbot.card + Pup.card = P.card := by
    have hd : Disjoint Pbot Pup := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext x; simp only [Pbot, Pup, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge (x 1) (1 / 2) with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
  have hsepS : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with hxP | ⟨p, hp, rfl⟩
    · rcases hy with hyP | ⟨q, hq, rfl⟩
      · exact hsep hxP hyP hxy
      · have hqP := (Finset.mem_filter.mp hq).1
        have hq1 := (Finset.mem_filter.mp hq).2
        by_cases hxq : x = q
        · subst hxq; rw [dist_comm]; exact reflY_self_dist_ge hq1
        · rw [dist_comm]
          exact le_trans (hsep hqP hxP (Ne.symm hxq)) (reflY_cross_dist_ge (hsub hqP).1 (hsub hxP).1)
    · have hpP := (Finset.mem_filter.mp hp).1
      have hp1 := (Finset.mem_filter.mp hp).2
      rcases hy with hyP | ⟨q, hq, rfl⟩
      · by_cases hpy : p = y
        · subst hpy; exact reflY_self_dist_ge hp1
        · exact le_trans (hsep hpP hyP hpy) (reflY_cross_dist_ge (hsub hpP).1 (hsub hyP).1)
      · have hqP := (Finset.mem_filter.mp hq).1
        have hpq : p ≠ q := fun h => hxy (congrArg reflY h)
        rw [reflY_dist]; exact hsep hpP hqP hpq
  have hsubS : (S : Set Pt) ⊆ stdRhom ℓ := by
    intro x hx
    simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with hxP | ⟨p, hp, rfl⟩
    · exact (mem_stdRhom_of_mem_stdTri hℓ (hsub hxP)).1
    · exact (mem_stdRhom_of_mem_stdTri hℓ (hsub (Finset.mem_filter.mp hp).1)).2
  have hol := convex_oler_stdRhom hℓ hsepS hsubS
  have hcast : (S.card : ℝ) = 2 * (P.card : ℝ) - (Pbot.card : ℝ) := by
    have hnat : S.card + Pbot.card = 2 * P.card := by omega
    have hr : (S.card : ℝ) + (Pbot.card : ℝ) = 2 * (P.card : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

/-- The 6 dihedral isometries `D_6` tiling `stdHex ℓ` from `stdTri ℓ` around the origin `(0, 0)`:
even indices are rotations by `0°, 120°, 240°`, odd indices are reflections across `60°, 180°, 0°`! -/
noncomputable def hexMap (a : Fin 6) (p : Pt) : Pt :=
  let s := Real.sqrt 3 / 2
  match a.val with
  | 0 => mkPt (p 0) (p 1)
  | 1 => mkPt (-p 0 / 2 + s * p 1) (s * p 0 + p 1 / 2)
  | 2 => mkPt (-p 0 / 2 - s * p 1) (s * p 0 - p 1 / 2)
  | 3 => mkPt (-p 0 / 2 - s * p 1) (-s * p 0 + p 1 / 2)
  | 4 => mkPt (-p 0 / 2 + s * p 1) (-s * p 0 - p 1 / 2)
  | _ => mkPt (p 0) (-p 1)

lemma hexMap_origin (a : Fin 6) : hexMap a (mkPt 0 0) = mkPt 0 0 := by
  fin_cases a <;> (apply pt_ext <;> simp [hexMap])

lemma hexMap_normSq (a : Fin 6) (p : Pt) : normSq (hexMap a p) = normSq p := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> (unfold normSq hexMap; simp only [mkPt_zero, mkPt_one]; try (ring_nf; try simp only [h3]; try ring))

lemma hexMap_dist_same (a : Fin 6) (p q : Pt) : dist (hexMap a p) (hexMap a q) = dist p q := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_eq_sqrt_distSq, dist_eq_sqrt_distSq]; congr 1
  fin_cases a <;> (unfold distSq hexMap; simp only [mkPt_zero, mkPt_one]; try (ring_nf; try simp only [h3]; try ring))

/-- Exact folding contraction property of all 36 pairs `(a, b) ∈ Fin 6 × Fin 6`:
for ANY `p, q ∈ stdTri ℓ` (lying in the 60° cone `y ≥ 0, √3 x ≥ y`),
`dist p q ≤ dist (hexMap a p) (hexMap b q)`! -/
lemma hexMap_dist_ge (a b : Fin 6) {p q : Pt}
    (hp1 : 0 ≤ p 1) (hp2 : p 1 ≤ Real.sqrt 3 * p 0)
    (hq1 : 0 ≤ q 1) (hq2 : q 1 ≤ Real.sqrt 3 * q 0) :
    dist p q ≤ dist (hexMap a p) (hexMap b q) := by
  rw [dist_eq_sqrt_distSq, dist_eq_sqrt_distSq]
  apply Real.sqrt_le_sqrt
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Express `p = u • (1, 0) + v • (1/2, √3/2)` and `q = u' • (1, 0) + v' • (1/2, √3/2)` with `u, v, u', v' ≥ 0`!
  set u := p 0 - p 1 / Real.sqrt 3
  set v := 2 * p 1 / Real.sqrt 3
  set u' := q 0 - q 1 / Real.sqrt 3
  set v' := 2 * q 1 / Real.sqrt 3
  have hu : 0 ≤ u := by dsimp only [u]; rw [sub_nonneg, div_le_iff₀ hsq3]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hu' : 0 ≤ u' := by dsimp only [u']; rw [sub_nonneg, div_le_iff₀ hsq3]; linarith
  have hv' : 0 ≤ v' := by dsimp only [v']; positivity
  have hp0_eq : p 0 = u + v / 2 := by dsimp only [u, v]; ring
  have hp1_eq : p 1 = v * (Real.sqrt 3 / 2) := by
    dsimp only [v]; field_simp [ne_of_gt hsq3]
  have hq0_eq : q 0 = u' + v' / 2 := by dsimp only [u', v']; ring
  have hq1_eq : q 1 = v' * (Real.sqrt 3 / 2) := by
    dsimp only [v']; field_simp [ne_of_gt hsq3]
  -- Now `distSq (hexMap a p) (hexMap b q) - distSq p q` is a bilinear form in `(u, v) × (u', v')`
  -- with ALL 4 coefficients nonnegative for all 36 pairs `(a, b)`!
  have hdiff_nn : 0 ≤ distSq (hexMap a p) (hexMap b q) - distSq p q := by
    have hnorm := hexMap_normSq a p
    have hnorm' := hexMap_normSq b q
    have hsub : distSq (hexMap a p) (hexMap b q) - distSq p q =
        2 * ((p 0 * q 0 + p 1 * q 1) - (hexMap a p 0 * hexMap b q 0 + hexMap a p 1 * hexMap b q 1)) := by
      unfold normSq at hnorm hnorm'; unfold distSq; linarith
    rw [hsub]
    have hnn1 : 0 ≤ u * u' := mul_nonneg hu hu'
    have hnn2 : 0 ≤ u * v' := mul_nonneg hu hv'
    have hnn3 : 0 ≤ v * u' := mul_nonneg hv hu'
    have hnn4 : 0 ≤ v * v' := mul_nonneg hv hv'
    ring_nf at hnn1 hnn2 hnn3 hnn4
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3]; norm_num
    fin_cases a <;> fin_cases b <;>
    · unfold hexMap; simp only [mkPt_zero, mkPt_one]
      rw [hp0_eq, hp1_eq, hq0_eq, hq1_eq]
      ring_nf; try simp only [h3, h3_4]
      linarith only [hnn1, hnn2, hnn3, hnn4]
  linarith

/-- Self-separation of copies of the SAME non-origin point `p ∈ stdTri ℓ` (`dist (0,0) p ≥ 1`)
under two distinct sectors `a ≠ b`:
- If `a, b` are both even (`{0, 2, 4}`), `dist (hexMap a p) (hexMap b p) = √3 |p| ≥ 1` ALWAYS!
- If `p` is at distance `≥ 1/2` from BOTH side 0 (`p 1 ≥ 1/2`) and side 2 (`(√3 p 0 - p 1)/2 ≥ 1/2`),
  then `dist (hexMap a p) (hexMap b p) ≥ 1` for ALL `a ≠ b`! -/
lemma hexMap_self_dist_ge {a b : Fin 6} (hab : a ≠ b) {p : Pt}
    (hp_rad : 1 ≤ normSq p)
    (hp1 : 0 ≤ p 1) (hp2 : p 1 ≤ Real.sqrt 3 * p 0)
    (hcond : (a.val % 2 = 0 ∧ b.val % 2 = 0) ∨ (1 / 2 ≤ p 1 ∧ 1 ≤ Real.sqrt 3 * p 0 - p 1)) :
    1 ≤ dist (hexMap a p) (hexMap b p) := by
  rw [distSq_ge_one_iff]
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp0 : 0 ≤ p 0 := by nlinarith
  unfold normSq at hp_rad
  rcases hcond with ⟨haE, hbE⟩ | ⟨hbot, hleft⟩
  · -- Both `a, b ∈ {0, 2, 4}`, so they differ by `120°`, giving `distSq = 3 * normSq p ≥ 3 ≥ 1`!
    ring_nf at hp_rad
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (dsimp only at haE hbE; omega)
      | (unfold distSq hexMap; simp only [mkPt_zero, mkPt_one]; ring_nf; try simp only [h3]; linarith only [hp_rad])
  · -- `p 1 ≥ 1/2` and `√3 p 0 - p 1 ≥ 1`:
    have hbot_sq : 1 ≤ 4 * p 1 ^ 2 := by nlinarith only [hbot]
    have hleft_sq : 1 ≤ (Real.sqrt 3 * p 0 - p 1) ^ 2 := by nlinarith only [hleft]
    have hxy_nn : 0 ≤ Real.sqrt 3 * p 0 * p 1 := by positivity
    have hx_sq : 0 ≤ p 0 ^ 2 := sq_nonneg (p 0)
    have hy_sq : 0 ≤ p 1 ^ 2 := sq_nonneg (p 1)
    ring_nf at hp_rad hbot_sq hleft_sq hxy_nn hx_sq hy_sq
    simp only [h3] at hleft_sq
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (unfold distSq hexMap; simp only [mkPt_zero, mkPt_one]; ring_nf; try simp only [h3];
         linarith only [hp_rad, hbot_sq, hleft_sq, hxy_nn, hx_sq, hy_sq])

lemma mem_stdHex_of_mem_stdTri (a : Fin 6) {ℓ : ℝ} (hℓ : 0 < ℓ) {p : Pt} (hp : p ∈ stdTri ℓ) :
    hexMap a p ∈ stdHex ℓ := by
  rw [stdTri_eq_convexHull hℓ] at hp
  have hcvx : Convex ℝ {q : Pt | hexMap a q ∈ stdHex ℓ} := by
    intro x hx y hy α β hα hβ hαβ
    change hexMap a (α • x + β • y) ∈ stdHex ℓ
    have hlin : hexMap a (α • x + β • y) = α • hexMap a x + β • hexMap a y := by
      fin_cases a <;> (apply pt_ext <;> (simp only [hexMap, mkPt_zero, mkPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring))
    rw [hlin]
    exact convex_convexHull ℝ _ hx hy hα hβ hαβ
  apply convexHull_min _ hcvx hp
  intro x hx; change hexMap a x ∈ stdHex ℓ
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · -- `hexMap a (stdV0 ℓ) = (0, 0) = (1/2) • (ℓ, 0) + (1/2) • (-ℓ, 0) ∈ stdHex ℓ`!
    have hv0 : hexMap a (stdV0 ℓ) = (1 / 2 : ℝ) • mkPt ℓ 0 + (1 / 2 : ℝ) • mkPt (-ℓ) 0 := by
      rw [show stdV0 ℓ = mkPt 0 0 from rfl, hexMap_origin]
      apply pt_ext <;> (simp only [mkPt_zero, mkPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring)
    rw [hv0]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (by simp [stdHexPoly]))
      (subset_convexHull ℝ _ (by simp [stdHexPoly]))
      (by norm_num) (by norm_num) (by norm_num)
  · apply subset_convexHull ℝ _
    simp only [Finset.mem_coe, List.mem_toFinset, stdHexPoly, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases a
    · left; apply pt_ext <;> simp [hexMap, stdV1]
    · right; right; left; apply pt_ext <;> (simp [hexMap, stdV1]; try ring)
    · right; right; left; apply pt_ext <;> (simp [hexMap, stdV1]; try ring)
    · right; right; right; right; left; apply pt_ext <;> (simp [hexMap, stdV1]; try ring)
    · right; right; right; right; left; apply pt_ext <;> (simp [hexMap, stdV1]; try ring)
    · left; apply pt_ext <;> simp [hexMap, stdV1]
  · apply subset_convexHull ℝ _
    simp only [Finset.mem_coe, List.mem_toFinset, stdHexPoly, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases a
    · right; left; apply pt_ext <;> (simp [hexMap, stdV2]; try ring)
    · right; left; apply pt_ext <;> (simp [hexMap, stdV2]; try (ring_nf; try simp only [h3]; try ring))
    · right; right; right; left; apply pt_ext <;> (simp [hexMap, stdV2]; try (ring_nf; try simp only [h3]; try ring))
    · right; right; right; left; apply pt_ext <;> (simp [hexMap, stdV2]; try (ring_nf; try simp only [h3]; try ring))
    · right; right; right; right; right; apply pt_ext <;> (simp [hexMap, stdV2]; try (ring_nf; try simp only [h3]; try ring))
    · right; right; right; right; right; apply pt_ext <;> (simp [hexMap, stdV2]; try ring)

/-- Non-corner points of `P ⊆ stdTri ℓ` cannot lie at distance `< 1/2` from both side 0 (`y = 0`)
and side 2 (`√3 x - y = 0`). -/
lemma disjoint_side0_side2 {ℓ : ℝ} {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ) (hv0 : stdV0 ℓ ∈ P) :
    Disjoint (P.filter (fun p => p ≠ stdV0 ℓ ∧ p 1 < 1 / 2))
             (P.filter (fun p => p ≠ stdV0 ℓ ∧ Real.sqrt 3 * p 0 - p 1 < 1)) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  have ⟨hpP, hpne, hp_bot⟩ := Finset.mem_filter.mp h1
  have ⟨_, _, hp_left⟩ := Finset.mem_filter.mp h2
  have hd : 1 ≤ distSq p (stdV0 ℓ) := distSq_ge_one_iff.mp (hsep hpP hv0 hpne)
  unfold distSq stdV0 at hd; simp only [mkPt_zero, mkPt_one, sub_zero] at hd
  have ⟨hp1_nn, hp_slope, _⟩ := hsub hpP
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp0_nn : 0 ≤ p 0 := by nlinarith
  have hlt : Real.sqrt 3 * p 0 < 3 / 2 := by linarith
  have hsq_x : 3 * p 0 ^ 2 < 9 / 4 := by
    have h : (Real.sqrt 3 * p 0) ^ 2 < (3 / 2) ^ 2 := by nlinarith
    rw [mul_pow, h3] at h; linarith
  have hsq_y : p 1 ^ 2 < 1 / 4 := by nlinarith
  linarith

/-- Hexagon 6-sector reflection lower bound (Lemma 2.4 part 2):
for `P ⊆ stdTri ℓ` with `stdV0 ℓ ∈ P`, writing `C_0 = |{p ∈ P | p 1 < 1/2}|` and
`C_2 = |{p ∈ P | √3 p 0 - p 1 < 1}|`, we have `6 * P.card - 3 * (C_0 + C_2) + 1 ≤ 3 * ℓ² + 3 * ℓ + 1`. -/
lemma hexagon_reflection_bound {ℓ : ℝ} (hℓ : 0 < ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ) (hv0 : stdV0 ℓ ∈ P) :
    let C0 := (P.filter (fun p => p 1 < 1 / 2)).card
    let C2 := (P.filter (fun p => Real.sqrt 3 * p 0 - p 1 < 1)).card
    6 * (P.card : ℝ) - 3 * ((C0 : ℝ) + (C2 : ℝ)) + 1 ≤ 3 * ℓ ^ 2 + 3 * ℓ + 1 := by
  dsimp only
  set S0 := P.filter (fun p => p 1 < 1 / 2)
  set S2 := P.filter (fun p => Real.sqrt 3 * p 0 - p 1 < 1)
  set P0 := P.filter (fun p => p ≠ stdV0 ℓ ∧ p 1 < 1 / 2)
  set P2 := P.filter (fun p => p ≠ stdV0 ℓ ∧ Real.sqrt 3 * p 0 - p 1 < 1)
  set Pmid := P.filter (fun p => p ≠ stdV0 ℓ ∧ 1 / 2 ≤ p 1 ∧ 1 ≤ Real.sqrt 3 * p 0 - p 1)
  have hv0_S0 : stdV0 ℓ ∈ S0 := Finset.mem_filter.mpr ⟨hv0, by simp [stdV0]⟩
  have hv0_S2 : stdV0 ℓ ∈ S2 := Finset.mem_filter.mpr ⟨hv0, by simp [stdV0]⟩
  have hP0_eq : P0 = S0.erase (stdV0 ℓ) := by
    ext p; simp only [P0, S0, Finset.mem_filter, Finset.mem_erase]; tauto
  have hP2_eq : P2 = S2.erase (stdV0 ℓ) := by
    ext p; simp only [P2, S2, Finset.mem_filter, Finset.mem_erase]; tauto
  have hC0 : P0.card + 1 = S0.card := by rw [hP0_eq]; exact Finset.card_erase_add_one hv0_S0
  have hC2 : P2.card + 1 = S2.card := by rw [hP2_eq]; exact Finset.card_erase_add_one hv0_S2
  have hdisj02 : Disjoint P0 P2 := disjoint_side0_side2 hsep hsub hv0
  have hP_part : 1 + P0.card + P2.card + Pmid.card = P.card := by
    have hd1 : Disjoint ({stdV0 ℓ} : Finset Pt) (P0 ∪ P2) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union]; push Not
      exact ⟨fun h => (Finset.mem_filter.mp h).2.1 rfl, fun h => (Finset.mem_filter.mp h).2.1 rfl⟩
    have hd2 : Disjoint ({stdV0 ℓ} ∪ (P0 ∪ P2)) Pmid := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have ⟨_, hne, hge1, hge2⟩ := Finset.mem_filter.mp h2
      simp only [Finset.mem_union, Finset.mem_singleton, P0, P2, Finset.mem_filter] at h1
      rcases h1 with rfl | ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
      · exact hne rfl
      · linarith
      · linarith
    have hu : ({stdV0 ℓ} ∪ (P0 ∪ P2)) ∪ Pmid = P := by
      ext p; simp only [Finset.mem_union, Finset.mem_singleton, P0, P2, Pmid, Finset.mem_filter]
      constructor
      · rintro ((rfl | ⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
        · exact hv0
        · exact h
        · exact h
        · exact h
      · intro hp
        by_cases h0 : p = stdV0 ℓ
        · left; left; exact h0
        · by_cases h1 : p 1 < 1 / 2
          · left; right; left; exact ⟨hp, h0, h1⟩
          · by_cases h2 : Real.sqrt 3 * p 0 - p 1 < 1
            · left; right; right; exact ⟨hp, h0, h2⟩
            · push Not at h1 h2; right; exact ⟨hp, h0, h1, h2⟩
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hdisj02, Finset.card_singleton] at hc
    omega
  -- Index set `I ⊆ Fin 6 × Pt`:
  let evens : Finset (Fin 6) := {0, 2, 4}
  have hevens_card : evens.card = 3 := by decide
  let I : Finset (Fin 6 × Pt) :=
    ({(0, stdV0 ℓ)} ∪ (evens ×ˢ (P0 ∪ P2))) ∪ (Finset.univ ×ˢ Pmid)
  have hI_card : I.card = 1 + 3 * (P0.card + P2.card) + 6 * Pmid.card := by
    have hd1 : Disjoint ({(0, stdV0 ℓ)} : Finset (Fin 6 × Pt)) (evens ×ˢ (P0 ∪ P2)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_product, Finset.mem_union]
      rintro ⟨_, h | h⟩ <;> exact (Finset.mem_filter.mp h).2.1 rfl
    have hd2 : Disjoint ({(0, stdV0 ℓ)} ∪ (evens ×ˢ (P0 ∪ P2))) (Finset.univ ×ˢ Pmid) := by
      rw [Finset.disjoint_left]; intro ⟨a, p⟩ h1 h2
      have ⟨_, hne, hge1, hge2⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h2).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq,
                 P0, P2, Finset.mem_filter] at h1
      rcases h1 with ⟨_, rfl⟩ | ⟨_, ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩⟩
      · exact hne rfl
      · linarith
      · linarith
    dsimp only [I]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, Finset.card_product, Finset.card_product,
        Finset.card_union_of_disjoint hdisj02, hevens_card, Finset.card_univ, Fintype.card_fin]
  have hI_mem_P : ∀ x ∈ I, x.2 ∈ P := by
    intro ⟨a, p⟩ hx
    simp only [I, Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq,
               P0, P2, Pmid, Finset.mem_filter] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩) | ⟨_, h, _⟩ <;> first | exact hv0 | exact h
  -- Pairwise unit separation of `f(a, p) = hexMap a p` on `I`!
  let f : Fin 6 × Pt → Pt := fun x => hexMap x.1 x.2
  have hf_sep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → 1 ≤ dist (f x) (f y) := by
    intro ⟨a, p⟩ hx ⟨b, q⟩ hy hxy
    have hpP := hI_mem_P (a, p) hx
    have hqP := hI_mem_P (b, q) hy
    have hpT := hsub hpP
    have hqT := hsub hqP
    by_cases hpq : p = q
    · subst hpq
      have hab : a ≠ b := fun h => hxy (Prod.ext h rfl)
      simp only [I, Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at hx hy
      have hne0 : p ≠ stdV0 ℓ := by
        rcases hx with (⟨rfl, rfl⟩ | ⟨_, h⟩) | ⟨_, h⟩
        · rcases hy with (⟨rfl, _⟩ | ⟨_, h'⟩) | ⟨_, h'⟩
          · exact absurd rfl hab
          · rcases h' with h' | h' <;> exact absurd rfl (Finset.mem_filter.mp h').2.1
          · exact absurd rfl (Finset.mem_filter.mp h').2.1
        · rcases h with h | h <;> exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      have hrad : 1 ≤ normSq p := by
        have hd := distSq_ge_one_iff.mp (hsep hpP hv0 hne0)
        unfold distSq stdV0 at hd; unfold normSq; simp only [mkPt_zero, mkPt_one, sub_zero] at hd; exact hd
      apply hexMap_self_dist_ge hab hrad hpT.1 hpT.2.1
      rcases hx with (⟨_, rfl⟩ | ⟨haE, h02⟩) | ⟨_, hpm⟩
      · exact absurd rfl hne0
      · left
        have hbE : b ∈ evens := by
          rcases hy with (⟨_, rfl⟩ | ⟨hb, _⟩) | ⟨_, hqm⟩
          · exact absurd rfl hne0
          · exact hb
          · exfalso
            have ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hqm
            rcases h02 with h0 | h2'
            · linarith [(Finset.mem_filter.mp h0).2.2]
            · linarith [(Finset.mem_filter.mp h2').2.2]
        have hev : ∀ c : Fin 6, c ∈ evens → c.val % 2 = 0 := by intro c hc; fin_cases c <;> simp [evens] at hc ⊢
        exact ⟨hev a haE, hev b hbE⟩
      · right
        have ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hpm
        exact ⟨h1, h2⟩
    · exact le_trans (hsep hpP hqP hpq) (hexMap_dist_ge a b hpT.1 hpT.2.1 hqT.1 hqT.2.1)
  have hf_inj : Set.InjOn f (I : Set (Fin 6 × Pt)) := by
    intro x hx y hy hfeq
    by_contra hne
    have hd := hf_sep x hx y hy hne
    rw [hfeq, dist_self] at hd; linarith
  have hS_sep : Set.Pairwise ((I.image f : Finset Pt) : Set Pt) (fun u v => 1 ≤ dist u v) := by
    intro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    exact hf_sep x hx y hy (fun h => huv (congrArg f h))
  have hS_sub : ((I.image f : Finset Pt) : Set Pt) ⊆ stdHex ℓ := by
    intro u hu
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu
    rcases hu with ⟨⟨a, p⟩, hx, rfl⟩
    exact mem_stdHex_of_mem_stdTri a hℓ (hsub (hI_mem_P (a, p) hx))
  have hol := convex_oler_stdHex hℓ hS_sep hS_sub
  rw [Finset.card_image_of_injOn hf_inj, hI_card] at hol
  have hnat : 1 + 3 * (P0.card + P2.card) + 6 * Pmid.card + 3 * (S0.card + S2.card) = 6 * P.card + 1 := by
    omega
  have hr : ((1 + 3 * (P0.card + P2.card) + 6 * Pmid.card : ℕ) : ℝ) + 3 * ((S0.card : ℝ) + (S2.card : ℝ)) =
      6 * (P.card : ℝ) + 1 := by exact_mod_cast hnat
  linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
