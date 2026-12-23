import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.LocalAngleObtuse
import Conjectures.ArxivProblems.TriangularMinusOne.PlaneGeom

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Case 3 (γ ≤ 90°, y ≥ 2: eq:W7, Case 3a x ≥ 2, Case 3b 1 ≤ x ≤ 2 ≤ y ≤ z via eq:W8..W10 and
endpoint comparisons) and the unified Lemma 3.2 (`facebound`) for the Erdős–Oler conjecture proof,
following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Nonobtuse bound `(eq:W7)` and Case 3a (`2 ≤ x ≤ y ≤ z < 4`) -/

/-- `(eq:W7)`: for nonobtuse triangles with `y, z ≥ 2` and `α > 30°`,
`L ≤ H_Σ + max 0 (10 - 2 (90 - γ) / 3)`. -/
lemma eq_W7_bound {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : 2 ≤ y) (hyz : y ≤ z) (hnonobt : z ≤ x + y)
    (hh : 0 < heronExpr x y z) (hα30 : 30 < angTri x y z)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L ≤ Hfun x + Hfun y + Hfun z + max 0 (10 - 2 * (90 - γ) / 3) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hαβ : α ≤ β := angTri_le_of_le hx hy hz (le_of_lt hh) hxy
  have hβγ : β ≤ γ := angTri_le_of_le hy hz hx (by rw [← heronExpr_cyc]; exact le_of_lt hh) hyz
  have hγ90 : γ ≤ 90 := (angTri_le_90_iff hx hy (le_of_lt hh)).mpr hnonobt
  have hβ45 : 45 ≤ β := by linarith
  have hHx0 : 0 ≤ Hfun x := Hfun_nonneg hx1
  have hHy : Hfun y = 15 := Hfun_of_ge_two hy2
  have hHz : Hfun z = 15 := Hfun_of_ge_two (by linarith)
  set M := max 0 (10 - 2 * (90 - γ) / 3)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM1 : 10 - 2 * (90 - γ) / 3 ≤ M := le_max_right _ _
  have hW5 := face_weight_vertex_bound α β γ (Hfun x) (Hfun y) (Hfun z) a₀ a₁ a₂ M
    hsum hq0 hq1 hq2 hM0
    (by linarith)
    (by linarith)
    (by rw [hHy]; linarith)
    (by rw [hHy]; linarith)
    (by rw [hHz]; linarith)
    (by rw [hHz]; linarith)
    (by rw [hHy, hHz]; linarith)
    (by rw [hHz]; linarith)
    (by rw [hHy]; linarith)
  dsimp only at hW5
  linarith

/-- Separate concavity of `Btri` in the first variable on `[2, 3]` for fixed `b, c ∈ [2, 3]`. -/
private lemma concave_Btri_cube23 {b c : ℝ} (hb2 : 2 ≤ b) (hb3 : b ≤ 3) (hc2 : 2 ≤ c) (hc3 : c ≤ 3) :
    ConcaveOn ℝ (Set.Icc (2 : ℝ) 3) (fun a => Btri a b c) := by
  refine ⟨convex_Icc 2 3, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
  have hquad : t₁ * heronExpr u b c + t₂ * heronExpr v b c ≤ heronExpr (t₁ * u + t₂ * v) b c := by
    unfold heronExpr
    have h1 : heronExpr (t₁ * u + t₂ * v) b c - (t₁ * heronExpr u b c + t₂ * heronExpr v b c) =
        t₁ * t₂ * (u - v) ^ 2 := by
      unfold heronExpr
      have ht1' : t₁ = 1 - t₂ := by linarith
      rw [ht1']; ring
    unfold heronExpr at h1
    nlinarith [mul_nonneg ht₁ ht₂, sq_nonneg (u - v)]
  have hu0 : 0 ≤ heronExpr u b c := by
    have : heronExpr u b c = 4 * b * c - (b + c - u) ^ 2 := by unfold heronExpr; ring
    rw [this]; nlinarith [hu.1, hu.2]
  have hv0 : 0 ≤ heronExpr v b c := by
    have : heronExpr v b c = 4 * b * c - (b + c - v) ^ 2 := by unfold heronExpr; ring
    rw [this]; nlinarith [hv.1, hv.2]
  -- √ is concave on [0, ∞): t₁ √A + t₂ √B ≤ √(t₁ A + t₂ B)
  have hrt_conc : t₁ * Real.sqrt (heronExpr u b c) + t₂ * Real.sqrt (heronExpr v b c) ≤
      Real.sqrt (t₁ * heronExpr u b c + t₂ * heronExpr v b c) := by
    have hnn : 0 ≤ t₁ * Real.sqrt (heronExpr u b c) + t₂ * Real.sqrt (heronExpr v b c) := by positivity
    have hsq : (t₁ * Real.sqrt (heronExpr u b c) + t₂ * Real.sqrt (heronExpr v b c)) ^ 2 ≤
        t₁ * heronExpr u b c + t₂ * heronExpr v b c := by
      set rA := Real.sqrt (heronExpr u b c)
      set rB := Real.sqrt (heronExpr v b c)
      have hA : rA ^ 2 = heronExpr u b c := Real.sq_sqrt hu0
      have hB : rB ^ 2 = heronExpr v b c := Real.sq_sqrt hv0
      have hdiff : (t₁ * heronExpr u b c + t₂ * heronExpr v b c) -
          (t₁ * rA + t₂ * rB) ^ 2 =
          t₁ * t₂ * (rA - rB) ^ 2 := by
        have ht1' : t₁ = 1 - t₂ := by linarith
        rw [← hA, ← hB, ht1']; ring
      nlinarith only [hdiff, mul_nonneg ht₁ ht₂, sq_nonneg (rA - rB)]
    have hsum0 : 0 ≤ t₁ * heronExpr u b c + t₂ * heronExpr v b c := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hmono : Real.sqrt (t₁ * heronExpr u b c + t₂ * heronExpr v b c) ≤
      Real.sqrt (heronExpr (t₁ * u + t₂ * v) b c) := Real.sqrt_le_sqrt hquad
  unfold Btri
  simp only [smul_eq_mul]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  calc t₁ * (Real.sqrt (heronExpr u b c) / Real.sqrt 3) +
        t₂ * (Real.sqrt (heronExpr v b c) / Real.sqrt 3)
      = (t₁ * Real.sqrt (heronExpr u b c) + t₂ * Real.sqrt (heronExpr v b c)) / Real.sqrt 3 := by ring
    _ ≤ Real.sqrt (heronExpr (t₁ * u + t₂ * v) b c) / Real.sqrt 3 :=
        div_le_div_of_nonneg_right (le_trans hrt_conc hmono) (le_of_lt h3)

/-- Case 3a: `2 ≤ x ≤ y ≤ z < 4` and `γ ≤ 90°`. -/
lemma facebound_nonobtuse_ge2_xge2 {x y z a₀ a₁ a₂ : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz4 : z < 4) (hnonobt : z ≤ x + y)
    (hh : 0 < heronExpr x y z) (hα30 : 30 < angTri x y z)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hαβ : α ≤ β := angTri_le_of_le hx hy hz (le_of_lt hh) hxy
  have hβγ : β ≤ γ := angTri_le_of_le hy hz hx (by rw [← heronExpr_cyc]; exact le_of_lt hh) hyz
  have hγ90 : γ ≤ 90 := (angTri_le_90_iff hx hy (le_of_lt hh)).mpr hnonobt
  have hW7 := eq_W7_bound (by linarith) hxy (by linarith) hyz hnonobt hh hα30 hq0 hq1 hq2
  dsimp only at hW7
  have hL55 : a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ) +
      (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
      (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z ≤ 55 := by
    rw [Hfun_of_ge_two hx2, Hfun_of_ge_two (by linarith), Hfun_of_ge_two (by linarith)] at hW7 ⊢
    have hm : max 0 (10 - 2 * (90 - γ) / 3) ≤ 10 := max_le (by norm_num) (by linarith)
    dsimp only [α, β, γ] at hm ⊢
    linarith
  set x' := min 3 x
  set y' := min 3 y
  set z' := min 3 z
  have hx'2 : 2 ≤ x' := le_min (by norm_num) hx2
  have hx'3 : x' ≤ 3 := min_le_left _ _
  have hy'2 : 2 ≤ y' := le_min (by norm_num) (by linarith)
  have hy'3 : y' ≤ 3 := min_le_left _ _
  have hz'2 : 2 ≤ z' := le_min (by norm_num) (by linarith)
  have hz'3 : z' ≤ 3 := min_le_left _ _
  -- Bound p terms by 45 * (t' - 2):
  have hp_le : ∀ {t θ : ℝ}, 2 ≤ t → 30 ≤ θ → θ ≤ 90 → pFun t θ ≤ 45 * (min 3 t - 2) := by
    intro t θ ht2 hθ30 hθ90
    have habs := abs_pFun_le (x := t) (θ := θ) hθ30 (by linarith) (fun h => by linarith)
    have hmin_eq : min 1 (max 0 (t - 2)) = min 3 t - 2 := by
      rw [max_eq_right (by linarith)]
      by_cases ht3 : t ≤ 3
      · rw [min_eq_right (by linarith), min_eq_right ht3]
      · push Not at ht3; rw [min_eq_left (by linarith), min_eq_left (le_of_lt ht3)]; ring
    rw [hmin_eq] at habs
    exact le_trans (le_abs_self _) habs
  have hpx := hp_le (t := x) (θ := α) hx2 (le_of_lt hα30) (by linarith)
  have hpy := hp_le (t := y) (θ := β) (by linarith) (by linarith) (by linarith)
  have hpz := hp_le (t := z) (θ := γ) (by linarith) (by linarith) hγ90
  -- Area monotonicity under capping (x, y, z) -> (x', y', z'):
  have hB_mono : Btri x' y' z' ≤ Btri x y z := by
    unfold Btri
    apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg 3)
    have h1 : heronExpr x y z' ≤ heronExpr x y z := by
      unfold heronExpr
      have hdiff : (4 * x * y - (x + y - z) ^ 2) - (4 * x * y - (x + y - z') ^ 2) =
          (z - z') * (2 * (x + y) - (z + z')) := by ring
      have hge : 0 ≤ (z - z') * (2 * (x + y) - (z + z')) :=
        mul_nonneg (by linarith [min_le_right (3 : ℝ) z]) (by linarith [min_le_right (3 : ℝ) z])
      linarith
    have h2 : heronExpr x y' z' ≤ heronExpr x y z' := by
      have hdiff : heronExpr x y z' - heronExpr x y' z' = (y - y') * (2 * (x + z') - (y + y')) := by
        unfold heronExpr; ring
      have hge : 0 ≤ (y - y') * (2 * (x + z') - (y + y')) :=
        mul_nonneg (by linarith [min_le_right (3 : ℝ) y]) (by linarith [min_le_right (3 : ℝ) y])
      linarith
    have h3 : heronExpr x' y' z' ≤ heronExpr x y' z' := by
      have hdiff : heronExpr x y' z' - heronExpr x' y' z' = (x - x') * (2 * (y' + z') - (x + x')) := by
        unfold heronExpr; ring
      have hge : 0 ≤ (x - x') * (2 * (y' + z') - (x + x')) :=
        mul_nonneg (by linarith [min_le_right (3 : ℝ) x]) (by linarith [min_le_right (3 : ℝ) x])
      linarith
    linarith
  -- Separate concavity of G(a, b, c) = 100(Btri a b c - 1) - 55 - 45(a + b + c - 6) on [2, 3]^3:
  have hcube : 55 + 45 * (x' - 2) + 45 * (y' - 2) + 45 * (z' - 2) ≤ 100 * (Btri x' y' z' - 1) := by
    let G := fun a b c => 100 * (Btri a b c - 1) - (55 + 45 * (a - 2) + 45 * (b - 2) + 45 * (c - 2))
    have hcorner : ∀ a b c, (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) → (c = 2 ∨ c = 3) → 0 ≤ G a b c := by
      intro a b c ha hb hc
      dsimp only [G]
      have hB_ge : ∀ n m : ℝ, (4 * a * b - (a + b - c) ^ 2 = n) →
          (m ^ 2 ≤ n / 3) → (0 ≤ m) → m ≤ Btri a b c := by
        intro n m hn hsq hm0
        unfold Btri heronExpr
        rw [hn, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ m * Real.sqrt 3)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · have := hB_ge 12 2 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 15 2.2 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 15 2.2 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 20 2.5 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 15 2.2 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 20 2.5 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 20 2.5 (by norm_num) (by norm_num) (by norm_num); linarith
      · have := hB_ge 27 3 (by norm_num) (by norm_num) (by norm_num); linarith
    have hGx : ∀ b c, 2 ≤ b → b ≤ 3 → 2 ≤ c → c ≤ 3 → ConcaveOn ℝ (Set.Icc (2 : ℝ) 3) (fun a => G a b c) := by
      intro b c hb2 hb3 hc2 hc3
      have h1 := concave_Btri_cube23 hb2 hb3 hc2 hc3
      refine ⟨convex_Icc 2 3, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have h := h1.2 hu hv ht₁ ht₂ ht12
      dsimp only [G]; simp only [smul_eq_mul] at h ⊢
      have hlin : t₁ * (100 + 55 + 45 * (u - 2) + 45 * (b - 2) + 45 * (c - 2)) +
          t₂ * (100 + 55 + 45 * (v - 2) + 45 * (b - 2) + 45 * (c - 2)) =
          100 + 55 + 45 * (t₁ * u + t₂ * v - 2) + 45 * (b - 2) + 45 * (c - 2) := by
        linear_combination (100 + 55 - 90 + 45 * (b - 2) + 45 * (c - 2)) * ht12
      linarith
    have hGy : ∀ a c, 2 ≤ a → a ≤ 3 → 2 ≤ c → c ≤ 3 → ConcaveOn ℝ (Set.Icc (2 : ℝ) 3) (fun b => G a b c) := by
      intro a c ha2 ha3 hc2 hc3
      have h1 := concave_Btri_cube23 hc2 hc3 ha2 ha3
      refine ⟨convex_Icc 2 3, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have h := h1.2 hu hv ht₁ ht₂ ht12
      dsimp only [G]; simp only [smul_eq_mul] at h ⊢
      rw [Btri_cyc a (t₁ * u + t₂ * v) c, Btri_cyc a u c, Btri_cyc a v c]
      have hlin : t₁ * (100 + 55 + 45 * (a - 2) + 45 * (u - 2) + 45 * (c - 2)) +
          t₂ * (100 + 55 + 45 * (a - 2) + 45 * (v - 2) + 45 * (c - 2)) =
          100 + 55 + 45 * (a - 2) + 45 * (t₁ * u + t₂ * v - 2) + 45 * (c - 2) := by
        linear_combination (100 + 55 - 90 + 45 * (a - 2) + 45 * (c - 2)) * ht12
      linarith
    have hGz : ∀ a b, 2 ≤ a → a ≤ 3 → 2 ≤ b → b ≤ 3 → ConcaveOn ℝ (Set.Icc (2 : ℝ) 3) (fun c => G a b c) := by
      intro a b ha2 ha3 hb2 hb3
      have h1 := concave_Btri_cube23 ha2 ha3 hb2 hb3
      refine ⟨convex_Icc 2 3, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have h := h1.2 hu hv ht₁ ht₂ ht12
      dsimp only [G]; simp only [smul_eq_mul] at h ⊢
      rw [Btri_cyc a b (t₁ * u + t₂ * v), Btri_cyc b (t₁ * u + t₂ * v) a,
        Btri_cyc a b u, Btri_cyc b u a, Btri_cyc a b v, Btri_cyc b v a]
      have hlin : t₁ * (100 + 55 + 45 * (a - 2) + 45 * (b - 2) + 45 * (u - 2)) +
          t₂ * (100 + 55 + 45 * (a - 2) + 45 * (b - 2) + 45 * (v - 2)) =
          100 + 55 + 45 * (a - 2) + 45 * (b - 2) + 45 * (t₁ * u + t₂ * v - 2) := by
        linear_combination (100 + 55 - 90 + 45 * (a - 2) + 45 * (b - 2)) * ht12
      linarith
    have hres : 0 ≤ G x' y' z' := by
      apply concaveOn_ge_of_endpoints (hGx y' z' hy'2 hy'3 hz'2 hz'3) ⟨hx'2, hx'3⟩
      · apply concaveOn_ge_of_endpoints (hGy 2 z' le_rfl (by norm_num) hz'2 hz'3) ⟨hy'2, hy'3⟩
        · exact concaveOn_ge_of_endpoints (hGz 2 2 le_rfl (by norm_num) le_rfl (by norm_num)) ⟨hz'2, hz'3⟩
            (hcorner 2 2 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
            (hcorner 2 2 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
        · exact concaveOn_ge_of_endpoints (hGz 2 3 le_rfl (by norm_num) (by norm_num) le_rfl) ⟨hz'2, hz'3⟩
            (hcorner 2 3 2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
            (hcorner 2 3 3 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
      · apply concaveOn_ge_of_endpoints (hGy 3 z' (by norm_num) le_rfl hz'2 hz'3) ⟨hy'2, hy'3⟩
        · exact concaveOn_ge_of_endpoints (hGz 3 2 (by norm_num) le_rfl le_rfl (by norm_num)) ⟨hz'2, hz'3⟩
            (hcorner 3 2 2 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
            (hcorner 3 2 3 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
        · exact concaveOn_ge_of_endpoints (hGz 3 3 (by norm_num) le_rfl (by norm_num) le_rfl) ⟨hz'2, hz'3⟩
            (hcorner 3 3 2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
            (hcorner 3 3 3 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
    dsimp only [G] at hres; linarith
  linarith

/-! ### Case 3b (`1 ≤ x ≤ 2 ≤ y ≤ z < 4`, nonobtuse): `Mfun`, `Ffun`, `(eq:W8..W10)` -/

noncomputable def Mfun (v : ℝ) : ℝ := max 10 (gPlus v + max 0 (10 - 2 * v / 3))

noncomputable def Ffun (x u : ℝ) : ℝ :=
  100 * (Real.sqrt (x * (4 * (2 + u) - x) / 3) - 1) - 15 * (1 + x)

lemma Mfun_zero : Mfun 0 = 10 := by
  unfold Mfun; rw [gPlus_zero]; norm_num

lemma Mfun_convex_Icc : ConvexOn ℝ (Set.Icc 0 30) Mfun := by
  refine ⟨convex_Icc 0 30, fun x hx y hy a b ha hb hab => ?_⟩
  unfold Mfun
  apply max_le
  · have h1 : a * 10 ≤ a * max 10 (gPlus x + max 0 (10 - 2 * x / 3)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * 10 ≤ b * max 10 (gPlus y + max 0 (10 - 2 * y / 3)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hb
    have hsum : a * 10 + b * 10 = 10 := by linear_combination 10 * hab
    simp only [smul_eq_mul]; linarith
  · have hg := gPlus_convex_Icc.2 hx hy ha hb hab
    have hl : max 0 (10 - 2 * (a • x + b • y) / 3) ≤
        a * max 0 (10 - 2 * x / 3) + b * max 0 (10 - 2 * y / 3) := by
      simp only [smul_eq_mul]
      apply max_le
      · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
      · have h1 : a * (10 - 2 * x / 3) ≤ a * max 0 (10 - 2 * x / 3) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ha
        have h2 : b * (10 - 2 * y / 3) ≤ b * max 0 (10 - 2 * y / 3) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hb
        have hlin : a * (10 - 2 * x / 3) + b * (10 - 2 * y / 3) = 10 - 2 * (a * x + b * y) / 3 := by
          linear_combination 10 * hab
        linarith
    have h1 : a * (gPlus x + max 0 (10 - 2 * x / 3)) ≤
        a * max 10 (gPlus x + max 0 (10 - 2 * x / 3)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) ha
    have h2 : b * (gPlus y + max 0 (10 - 2 * y / 3)) ≤
        b * max 10 (gPlus y + max 0 (10 - 2 * y / 3)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    simp only [smul_eq_mul] at hg hl ⊢
    linarith

lemma Mfun_monotone_Icc : MonotoneOn Mfun (Set.Icc 0 30) := by
  intro x hx y hy hxy
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := le_antisymm (by linarith [hx.1]) hx.1
    rw [hx0, hy0]
  · have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hcvx : Mfun (((y - x) / y) • (0 : ℝ) + (x / y) • y) ≤
        ((y - x) / y) • Mfun 0 + (x / y) • Mfun y :=
      Mfun_convex_Icc.2 ⟨le_rfl, by norm_num⟩ hy
        (div_nonneg (by linarith) (le_of_lt hypos)) (div_nonneg hx.1 (le_of_lt hypos))
        (by field_simp [hy0]; ring)
    have hcomb : ((y - x) / y) • (0 : ℝ) + (x / y) • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hy0]
    rw [hcomb, Mfun_zero] at hcvx
    have h10 : 10 ≤ Mfun y := le_max_left _ _
    simp only [smul_eq_mul] at hcvx
    have hcoef : 0 ≤ (y - x) / y := div_nonneg (by linarith) (le_of_lt hypos)
    have hsum : (y - x) / y + x / y = 1 := by field_simp [hy0]; ring
    have hmul : (y - x) / y * 10 ≤ (y - x) / y * Mfun y := mul_le_mul_of_nonneg_left h10 hcoef
    have hlin : (y - x) / y * Mfun y + x / y * Mfun y = Mfun y := by
      linear_combination Mfun y * hsum
    linarith

lemma Mfun_le_45 {v : ℝ} (hv0 : 0 ≤ v) (hv30 : v ≤ 30) : Mfun v ≤ 45 := by
  have h1 := Mfun_monotone_Icc ⟨hv0, hv30⟩ ⟨by norm_num, le_rfl⟩ hv30
  have h30 : Mfun 30 = 45 := by unfold Mfun; rw [gPlus_thirty]; norm_num
  linarith

lemma gFun_16_gt_10 : (10 : ℝ) < gFun 16 := by
  unfold gFun
  have hcos : cosd 16 ≤ cosTaylor 2 (16 * 3.14159 / 180) := by
    have h1 := (deg_bounds (t := 16) (by norm_num)).1
    have hm : Real.cos (deg 16) ≤ Real.cos (16 * 3.14159 / 180) :=
      cos_antitone_Icc (by norm_num) (by linarith [deg_le_pi_div_two (t := 16) (by norm_num), Real.pi_pos])
        (le_of_lt h1)
    have ht := (cos_sin_taylor_alternating 1).1 (16 * 3.14159 / 180) (by norm_num)
    unfold cosd; linarith
  have hval : cosTaylor 2 (16 * 3.14159 / 180) < 0.962 := by norm_num [cosTaylor, Nat.factorial]
  have hb := bConst_bounds.2
  nlinarith only [bConst_pos, hb, hcos, hval]

lemma Mfun_eq_gFun_of_ge_16 {v : ℝ} (hv16 : 16 ≤ v) (hv30 : v ≤ 30) :
    Mfun v = gFun v := by
  have hgv : 10 < gFun v := lt_of_lt_of_le gFun_16_gt_10
    (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by linarith, hv30⟩ hv16)
  have hgp : gPlus v = gFun v := max_eq_right (by linarith)
  have hlin : max 0 (10 - 2 * v / 3) = 0 := max_eq_left (by linarith)
  unfold Mfun
  rw [hgp, hlin, add_zero, max_eq_right (le_of_lt hgv)]

/-- `(eq:W8)`: `100(B - 1) - H_Σ ≥ F(x, u) + 8(w - u)` for `1 ≤ x ≤ 2 ≤ y ≤ z < 4`, nonobtuse. -/
lemma eq_W8_bound {x y z : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (hy2 : 2 ≤ y) (hyz : y ≤ z)
    (hz4 : z < 4) (hnonobt : z ≤ x + y) :
    let u := min 1 (y - 2)
    let w := min 1 (z - 2)
    Ffun x u + 8 * (w - u) ≤ 100 * (Btri x y z - 1) - (Hfun x + Hfun y + Hfun z) := by
  dsimp only
  set u := min 1 (y - 2)
  set w := min 1 (z - 2)
  set Y := 2 + u
  set Z := 2 + w
  have hu0 : 0 ≤ u := le_min (by norm_num) (by linarith)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hw0 : 0 ≤ w := le_min (by norm_num) (by linarith)
  have hw1 : w ≤ 1 := min_le_left _ _
  have huw : u ≤ w := min_le_min le_rfl (by linarith)
  have hY_eq : Y = min 3 y := by
    dsimp only [Y, u]
    by_cases h : y ≤ 3
    · rw [min_eq_right (by linarith), min_eq_right h]; ring
    · push Not at h; rw [min_eq_left (by linarith), min_eq_left (le_of_lt h)]; norm_num
  have hZ_eq : Z = min 3 z := by
    dsimp only [Z, w]
    by_cases h : z ≤ 3
    · rw [min_eq_right (by linarith), min_eq_right h]; ring
    · push Not at h; rw [min_eq_left (by linarith), min_eq_left (le_of_lt h)]; norm_num
  have hHx : Hfun x = 15 * (x - 1) := Hfun_of_le_two hx2
  have hHy : Hfun y = 15 := Hfun_of_ge_two hy2
  have hHz : Hfun z = 15 := Hfun_of_ge_two (by linarith)
  have hHsum : Hfun x + Hfun y + Hfun z = 15 * (1 + x) := by rw [hHx, hHy, hHz]; ring
  -- Capping (x, y, z) -> (x, Y, Z) does not increase Btri:
  have hB_cap : Btri x Y Z ≤ Btri x y z := by
    unfold Btri
    apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg 3)
    have hZle : Z ≤ z := by rw [hZ_eq]; exact min_le_right _ _
    have hYle : Y ≤ y := by rw [hY_eq]; exact min_le_right _ _
    have h1 : heronExpr x y Z ≤ heronExpr x y z := by
      have hd : heronExpr x y z - heronExpr x y Z = (z - Z) * (2 * (x + y) - (z + Z)) := by
        unfold heronExpr; ring
      have hnn : 0 ≤ (z - Z) * (2 * (x + y) - (z + Z)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have h2 : heronExpr x Y Z ≤ heronExpr x y Z := by
      by_cases hy3 : y ≤ 3
      · have hYy : Y = y := by rw [hY_eq, min_eq_right hy3]
        rw [hYy]
      · push Not at hy3
        have hZ3 : Z = 3 := by rw [hZ_eq, min_eq_left (by linarith)]
        have hd : heronExpr x y Z - heronExpr x Y Z = (y - Y) * (2 * (x + Z) - (y + Y)) := by
          unfold heronExpr; ring
        have hnn : 0 ≤ (y - Y) * (2 * (x + Z) - (y + Y)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    linarith
  -- Compare B1 = Btri x Y Z with B0 = √(x(4Y - x)/3):
  set B1 := Btri x Y Z
  set B0 := Real.sqrt (x * (4 * Y - x) / 3)
  have hB0_eq : B0 = Real.sqrt (x * (4 * Y - x)) / Real.sqrt 3 := by
    dsimp only [B0]; rw [Real.sqrt_div (by dsimp only [Y]; nlinarith only [hx1, hx2, hu0])]
  have hB1_sq : B1 ^ 2 = heronExpr x Y Z / 3 := by
    dsimp only [B1]; unfold Btri
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hnn : 0 ≤ heronExpr x Y Z := by
      have : heronExpr x Y Z = x * (4 * Y - x) + (w - u) * (2 * x - (w - u)) := by
        unfold heronExpr; dsimp only [Y, Z]; ring
      rw [this]; dsimp only [Y]
      nlinarith only [hx1, hx2, hu0, huw, hw1]
    rw [Real.sq_sqrt hnn]
  have hB0_sq : B0 ^ 2 = x * (4 * Y - x) / 3 := by
    dsimp only [B0]; exact Real.sq_sqrt (by dsimp only [Y]; nlinarith only [hx1, hx2, hu0])
  have hdiff_sq : B1 ^ 2 - B0 ^ 2 = (w - u) * (2 * x - (w - u)) / 3 := by
    rw [hB1_sq, hB0_sq]; unfold heronExpr; dsimp only [Y, Z]; ring
  have hB0_pos : 0 < B0 := Real.sqrt_pos.mpr (by dsimp only [Y]; nlinarith only [hx1, hx2, hu0])
  have hB1_ge_B0 : B0 ≤ B1 := by
    have hnn : 0 ≤ B1 ^ 2 - B0 ^ 2 := by rw [hdiff_sq]; nlinarith only [hx1, huw, hw1, hu0]
    have hB1_nn : 0 ≤ B1 := by unfold B1 Btri; positivity
    nlinarith only [hnn, hB1_nn, hB0_pos]
  -- Upper bound B1 ≤ √(x(12 - x)/3):
  set U0 := Real.sqrt (x * (12 - x) / 3)
  have hB1_le_U0 : B1 ≤ U0 := by
    have hsq : B1 ^ 2 ≤ U0 ^ 2 := by
      rw [hB1_sq, Real.sq_sqrt (by nlinarith only [hx1, hx2] : 0 ≤ x * (12 - x) / 3)]
      have hheq : heronExpr x Y Z = 2 * x * (Y + Z) - x ^ 2 - (Z - Y) ^ 2 := by
        unfold heronExpr; ring
      rw [hheq]
      have hYZ : Y + Z ≤ 6 := by dsimp only [Y, Z]; linarith
      nlinarith only [hx1, hYZ, sq_nonneg (Z - Y)]
    have hB1_nn : 0 ≤ B1 := by unfold B1 Btri; positivity
    have hU0_nn : 0 ≤ U0 := Real.sqrt_nonneg _
    nlinarith only [hsq, hB1_nn, hU0_nn]
  have hsum_le : B1 + B0 ≤ 2 * U0 := by linarith
  -- Key polynomial bound: 48 * U0 ≤ 100 * (2 x - 1) on [1, 2]!
  have h48 : 48 * U0 ≤ 100 * (2 * x - 1) := by
    have hU0_sq : U0 ^ 2 = x * (12 - x) / 3 := Real.sq_sqrt (by nlinarith only [hx1, hx2])
    have hsq : (48 * U0) ^ 2 ≤ (100 * (2 * x - 1)) ^ 2 := by
      rw [mul_pow, hU0_sq]
      nlinarith only [hx1, hx2]
    have h1 : 0 ≤ 48 * U0 := by positivity
    have h2 : 0 ≤ 100 * (2 * x - 1) := by linarith
    nlinarith only [hsq, h1, h2]
  have hstep : 8 * (w - u) ≤ 100 * (B1 - B0) := by
    have h1 : 100 * (B1 - B0) * (B1 + B0) = 100 * (w - u) * (2 * x - (w - u)) / 3 := by
      linear_combination 100 * hdiff_sq
    have h2 : (w - u) * (2 * x - 1) ≤ (w - u) * (2 * x - (w - u)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : 8 * (w - u) * (B1 + B0) ≤ 8 * (w - u) * (2 * U0) :=
      mul_le_mul_of_nonneg_left hsum_le (by linarith)
    have h4 : 8 * (w - u) * (2 * U0) = (w - u) * (48 * U0) / 3 := by ring
    have h5 : (w - u) * (48 * U0) / 3 ≤ (w - u) * (100 * (2 * x - 1)) / 3 := by
      have := mul_le_mul_of_nonneg_left h48 (by linarith : 0 ≤ w - u)
      linarith
    have hpos : 0 < B1 + B0 := by linarith
    have h6 : 8 * (w - u) * (B1 + B0) ≤ 100 * (B1 - B0) * (B1 + B0) := by linarith
    nlinarith only [h6, hpos]
  unfold Ffun
  rw [hHsum]
  linarith

/-- Concavity of `T ↦ Ffun (4 * Y * (sind T)^2) u` on `[16, 30]` for fixed `u ∈ [0, 1]`. -/
private lemma concave_Ffun_of_T {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    ConcaveOn ℝ (Set.Icc (16 : ℝ) 30) (fun T => Ffun (4 * (2 + u) * (sind T) ^ 2) u) := by
  set Y := 2 + u
  have hYpos : 0 < Y := by dsimp only [Y]; linarith
  -- Rewrite Ffun (4 Y sin^2 T) u = (200 Y / √3) sind (2 T) + 30 Y cosd (2 T) - 30 Y - 115 on [16, 30]!
  set g := fun T => (200 * Y / Real.sqrt 3) * sind (2 * T) + 30 * Y * cosd (2 * T) - 30 * Y - 115
  have heq : ∀ T ∈ Set.Icc (16 : ℝ) 30, Ffun (4 * Y * (sind T) ^ 2) u = g T := by
    intro T hT
    unfold Ffun
    have hs0 : 0 ≤ sind T := by
      unfold sind deg
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith [hT.1])
        (by have := Real.pi_pos; nlinarith [hT.2])
    have hc0 : 0 ≤ cosd T := by
      unfold cosd deg
      exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith [hT.1],
        by have := Real.pi_pos; nlinarith [hT.2]⟩
    have hpyth : 1 - (sind T) ^ 2 = (cosd T) ^ 2 := by
      unfold sind cosd; linarith [Real.sin_sq_add_cos_sq (deg T)]
    have hsin2 : sind (2 * T) = 2 * sind T * cosd T := by
      unfold sind deg
      rw [show (2 * T) * Real.pi / 180 = 2 * (T * Real.pi / 180) by ring, Real.sin_two_mul]
      rfl
    have hcos2 : cosd (2 * T) = 1 - 2 * (sind T) ^ 2 := by
      unfold cosd sind deg
      rw [show (2 * T) * Real.pi / 180 = 2 * (T * Real.pi / 180) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (T * Real.pi / 180)]
    have hrad : Real.sqrt (4 * Y * (sind T) ^ 2 * (4 * Y - 4 * Y * (sind T) ^ 2) / 3) =
        (2 * Y / Real.sqrt 3) * sind (2 * T) := by
      have h1 : 4 * Y * (sind T) ^ 2 * (4 * Y - 4 * Y * (sind T) ^ 2) / 3 =
          ((2 * Y / Real.sqrt 3) * sind (2 * T)) ^ 2 := by
        rw [hsin2, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have : 4 * Y - 4 * Y * (sind T) ^ 2 = 4 * Y * (cosd T) ^ 2 := by linear_combination 4 * Y * hpyth
        rw [this]; ring
      rw [h1, Real.sqrt_sq]
      rw [hsin2]; positivity
    rw [hrad]
    dsimp only [g]
    have hx_eq : 4 * Y * (sind T) ^ 2 = 2 * Y * (1 - cosd (2 * T)) := by linear_combination 2 * Y * hcos2
    rw [hx_eq]; ring
  have hconc_g : ConcaveOn ℝ (Set.Icc (16 : ℝ) 30) g := by
    have hpi_pos := Real.pi_pos
    set lam := Real.pi / 180
    have hd1 : ∀ T, HasDerivAt g
        (2 * lam * ((200 * Y / Real.sqrt 3) * cosd (2 * T) - 30 * Y * sind (2 * T))) T := by
      intro T
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 T := by convert (hasDerivAt_id' T).const_mul 2 using 1; norm_num
      have hs := ((hasDerivAt_sind (2 * T)).comp T h2).const_mul (200 * Y / Real.sqrt 3)
      have hc := ((hasDerivAt_cosd (2 * T)).comp T h2).const_mul (30 * Y)
      have hfull := ((hs.add hc).sub (hasDerivAt_const T (30 * Y))).sub (hasDerivAt_const T 115)
      convert hfull using 1
      · ext t; dsimp only [g, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
      · dsimp only [lam]; ring
    have hd2 : ∀ T, HasDerivAt
        (fun t => 2 * lam * ((200 * Y / Real.sqrt 3) * cosd (2 * t) - 30 * Y * sind (2 * t)))
        (-4 * lam ^ 2 * ((200 * Y / Real.sqrt 3) * sind (2 * T) + 30 * Y * cosd (2 * T))) T := by
      intro T
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 T := by convert (hasDerivAt_id' T).const_mul 2 using 1; norm_num
      have hc := ((hasDerivAt_cosd (2 * T)).comp T h2).const_mul (200 * Y / Real.sqrt 3)
      have hs := ((hasDerivAt_sind (2 * T)).comp T h2).const_mul (30 * Y)
      have hfull := (hc.sub hs).const_mul (2 * lam)
      convert hfull using 1
      · ext t; dsimp only [Function.comp_apply, Pi.sub_apply]
      · dsimp only [lam]; ring
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 16 30)
      (fun T _ => (hd1 T).continuousAt.continuousWithinAt)
      (fun T _ => (hd1 T).hasDerivWithinAt)
      (fun T _ => (hd2 T).hasDerivWithinAt)
    intro T hT
    rw [interior_Icc] at hT
    have hs0 : 0 ≤ sind (2 * T) := by
      unfold sind deg
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hT.1]) (by nlinarith [hT.2])
    have hc0 : 0 ≤ cosd (2 * T) := by
      unfold cosd deg
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hT.1], by nlinarith [hT.2]⟩
    have hpos : 0 ≤ (200 * Y / Real.sqrt 3) * sind (2 * T) + 30 * Y * cosd (2 * T) := by positivity
    nlinarith [sq_nonneg lam]
  refine ⟨convex_Icc 16 30, fun x hx y hy a b ha hb hab => ?_⟩
  have hmid := convex_Icc (16 : ℝ) 30 hx hy ha hb hab
  dsimp only
  rw [heq x hx, heq y hy, heq _ hmid]
  exact hconc_g.2 hx hy ha hb hab

/-- `T ↦ gFun T - 16 * sind T` is strictly increasing and convex on `[16, 30]`. -/
private lemma gFun_sub_16_sind_mono_convex :
    MonotoneOn (fun T => gFun T - 16 * sind T) (Set.Icc 16 30) ∧
    ConvexOn ℝ (Set.Icc 16 30) (fun T => gFun T - 16 * sind T) := by
  set lam := Real.pi / 180
  have hd : ∀ T, HasDerivAt (fun t => gFun t - 16 * sind t)
      (1 + lam * (100 * bConst * sind T - 16 * cosd T)) T := by
    intro T
    have h1 := hasDerivAt_gFun T
    have h2 := (hasDerivAt_sind T).const_mul 16
    convert h1.sub h2 using 1; dsimp only [lam]; ring
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 16 30)
      (fun T _ => (hd T).continuousAt.continuousWithinAt)
      (fun T _ => (hd T).hasDerivWithinAt)
    intro T hT
    rw [interior_Icc] at hT
    have hs16 : (0.27 : ℝ) < sind 16 := by
      have h1 := (deg_bounds (t := 16) (by norm_num)).1
      have h2 := sin_ge_S3 (x := 16 * 3.14159 / 180) (by norm_num)
      have hm := sin_monotone_Icc (a := 16 * 3.14159 / 180) (b := deg 16)
        (by linarith [Real.pi_pos]) (deg_le_pi_div_two (t := 16) (by norm_num)) (le_of_lt h1)
      unfold sind; linarith
    have hsT : sind 16 ≤ sind T := by
      unfold sind
      exact sin_monotone_Icc (by linarith [deg_nonneg (t := 16) (by norm_num), Real.pi_pos])
        (deg_le_pi_div_two (by linarith [hT.2])) (by unfold deg; nlinarith only [Real.pi_pos, hT.1])
    have hcT : cosd T ≤ 1 := Real.cos_le_one _
    have hb := bConst_bounds.1
    have hlam : 0 < lam := by dsimp only [lam]; have := Real.pi_pos; positivity
    have h1 : 16 < 100 * bConst * sind T := by nlinarith only [hs16, hsT, hb]
    nlinarith only [h1, hcT, hlam]
  · apply convexOn_of_hasDerivWithinAt_mono (convex_Icc 16 30)
      (fun T _ => (hd T).continuousAt.continuousWithinAt)
      (fun T _ => (hd T).hasDerivWithinAt)
    intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    have hlam : 0 < lam := by dsimp only [lam]; have := Real.pi_pos; positivity
    have hs : sind x ≤ sind y := by
      unfold sind
      exact sin_monotone_Icc (a := deg x) (b := deg y)
        (by linarith [deg_nonneg (t := x) (by linarith [hx.1]), Real.pi_pos])
        (deg_le_pi_div_two (t := y) (by linarith [hy.2])) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
    have hc : cosd y ≤ cosd x := by
      unfold cosd
      exact cos_antitone_Icc (a := deg x) (b := deg y)
        (deg_nonneg (t := x) (by linarith [hx.1]))
        (by linarith [deg_le_pi_div_two (t := y) (by linarith [hy.2]), Real.pi_pos])
        (by unfold deg; nlinarith only [Real.pi_pos, hxy])
    have hb := bConst_pos
    dsimp only
    have h1 : 100 * bConst * sind x - 16 * cosd x ≤ 100 * bConst * sind y - 16 * cosd y := by
      nlinarith only [hs, hc, hb]
    nlinarith only [h1, hlam]

/-- Endpoint `x = 2`: `45 + 45 u ≤ Ffun 2 u` for all `u ∈ [0, 1]`. -/
private lemma endpoint_x2 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    45 + 45 * u ≤ Ffun 2 u := by
  unfold Ffun
  have hsq : (190 + 45 * u) ^ 2 ≤ (100 * Real.sqrt (2 * (4 * (2 + u) - 2) / 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have h1 : 0 ≤ 190 + 45 * u := by linarith
  have h2 : 0 ≤ 100 * Real.sqrt (2 * (4 * (2 + u) - 2) / 3) := by positivity
  nlinarith

/-- Numerical values at `u₀ = (√5 - 1) / 2` (`U = T = 18°`). -/
private lemma two_gFun_18_lt_F1_u0 :
    let u0 := (Real.sqrt 5 - 1) / 2
    2 * gFun 18 < Ffun 1 u0 := by
  dsimp only
  have h5gt := sqrt5_gt
  have hb := bConst_bounds.1
  have hc18 := cosd_18_gt
  have hg18 : 2 * gFun 18 < 47 := by
    unfold gFun; nlinarith
  have hF : (47 : ℝ) < Ffun 1 ((Real.sqrt 5 - 1) / 2) := by
    unfold Ffun
    have hrt : (1.77 : ℝ) < Real.sqrt (1 * (4 * (2 + (Real.sqrt 5 - 1) / 2) - 1) / 3) :=
      sqrt_gt_of_sq_lt (by norm_num) (by linarith)
    linarith
  linarith

/-- Endpoint `x = 1`, left half `u ∈ [0, u₀]`: `gPlus U + Mfun U ≤ Ffun 1 u` and
`gPlus U + gFun T - 16 sind T + 8 u ≤ Ffun 1 u` where `T = arcsind(1 / (2 √(2 + u)))`. -/
private lemma endpoint_x1_left {u : ℝ} (hu0 : 0 ≤ u) (hu_le : u ≤ (Real.sqrt 5 - 1) / 2) :
    let U := arcsind (u / 2)
    let T := arcsind (1 / (2 * Real.sqrt (2 + u)))
    gPlus U + Mfun U ≤ Ffun 1 u ∧
    gPlus U + gFun T - 16 * sind T + 8 * u ≤ Ffun 1 u := by
  dsimp only
  set u0 := (Real.sqrt 5 - 1) / 2
  have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith [sqrt5_gt]
  have hu0_lt1 : u0 < 1 := by dsimp only [u0]; linarith [sqrt5_lt]
  have hu1 : u ≤ 1 := by linarith
  -- At u0, U = 18 and T = 18:
  have hU_u0 : arcsind (u0 / 2) = 18 := by
    have h1 : u0 / 2 = sind 18 := by dsimp only [u0]; rw [sind_18_eq]; ring
    rw [h1]; unfold arcsind sind deg
    rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
  have hT_u0 : arcsind (1 / (2 * Real.sqrt (2 + u0))) = 18 := by
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hprod : (2 + u0) * u0 ^ 2 = 1 := by dsimp only [u0]; nlinarith [hsq5]
    have hrt : 1 / (2 * Real.sqrt (2 + u0)) = u0 / 2 := by
      have hpos : 0 < Real.sqrt (2 + u0) := Real.sqrt_pos.mpr (by linarith)
      have h1 : u0 * Real.sqrt (2 + u0) = 1 := by
        have hsq : (u0 * Real.sqrt (2 + u0)) ^ 2 = 1 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
        nlinarith [mul_pos hu0_pos hpos]
      rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith [h1]
    rw [hrt]; exact hU_u0
  -- Concavity of f(v) = Ffun 1 v = 100 √((7 + 4 v) / 3) - 130 on [0, 1]:
  have hf_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => Ffun 1 v) := by
    refine ⟨convex_Icc 0 1, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    unfold Ffun; simp only [smul_eq_mul]
    have hlin : 1 * (4 * (2 + (t₁ * a + t₂ * b)) - 1) / 3 =
        t₁ * (1 * (4 * (2 + a) - 1) / 3) + t₂ * (1 * (4 * (2 + b) - 1) / 3) := by
      have ht1' : t₁ = 1 - t₂ := by linarith
      rw [ht1']; ring
    set A := 1 * (4 * (2 + a) - 1) / 3
    set B := 1 * (4 * (2 + b) - 1) / 3
    have hA : 0 ≤ A := by dsimp only [A]; linarith [ha.1]
    have hB : 0 ≤ B := by dsimp only [B]; linarith [hb.1]
    have hrt : t₁ * Real.sqrt A + t₂ * Real.sqrt B ≤ Real.sqrt (t₁ * A + t₂ * B) := by
      have hnn : 0 ≤ t₁ * Real.sqrt A + t₂ * Real.sqrt B := by positivity
      rw [← Real.sqrt_sq hnn]
      apply Real.sqrt_le_sqrt
      set rA := Real.sqrt A
      set rB := Real.sqrt B
      have hdiff : (t₁ * A + t₂ * B) - (t₁ * rA + t₂ * rB) ^ 2 =
          t₁ * t₂ * (rA - rB) ^ 2 := by
        have ht1' : t₁ = 1 - t₂ := by linarith
        rw [← Real.sq_sqrt hA, ← Real.sq_sqrt hB, ht1']; ring
      nlinarith only [hdiff, mul_nonneg ht₁ ht₂, sq_nonneg (rA - rB)]
    rw [hlin]; nlinarith
  -- Convexity of v ↦ Mfun (arcsind (v / 2)) on [0, 1]:
  have hMU_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => Mfun (arcsind (v / 2))) := by
    refine ⟨convex_Icc 0 1, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have h1 := arcsind_half_convex_Icc.2 ha hb ht₁ ht₂ ht12
    have hax := arcsind_half_bounds ha.1 ha.2
    have hay := arcsind_half_bounds hb.1 hb.2
    have hmid := convex_Icc (0 : ℝ) 1 ha hb ht₁ ht₂ ht12
    have ham := arcsind_half_bounds hmid.1 hmid.2
    have hlin := convex_Icc (0 : ℝ) 30 hax hay ht₁ ht₂ ht12
    calc Mfun (arcsind ((t₁ • a + t₂ • b) / 2))
        ≤ Mfun (t₁ • arcsind (a / 2) + t₂ • arcsind (b / 2)) := Mfun_monotone_Icc ham hlin h1
      _ ≤ t₁ • Mfun (arcsind (a / 2)) + t₂ • Mfun (arcsind (b / 2)) := Mfun_convex_Icc.2 hax hay ht₁ ht₂ ht12
  -- First inequality: Ffun 1 v - (gPlus (arcsind(v/2)) + Mfun (arcsind(v/2))) is concave on [0, u0]
  have h1_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) u0)
      (fun v => Ffun 1 v - (gPlus (arcsind (v / 2)) + Mfun (arcsind (v / 2)))) := by
    have hf1 := hf_conc.subset (Set.Icc_subset_Icc le_rfl (le_of_lt hu0_lt1)) (convex_Icc 0 u0)
    have hg1 := gPlus_arcsind_half_convex_Icc.subset (Set.Icc_subset_Icc le_rfl (le_of_lt hu0_lt1)) (convex_Icc 0 u0)
    have hm1 := hMU_conv.subset (Set.Icc_subset_Icc le_rfl (le_of_lt hu0_lt1)) (convex_Icc 0 u0)
    exact hf1.sub (hg1.add hm1)
  have h1_at0 : 0 ≤ Ffun 1 0 - (gPlus (arcsind (0 / 2)) + Mfun (arcsind (0 / 2))) := by
    rw [zero_div, arcsind_zero, gPlus_zero, Mfun_zero]
    unfold Ffun
    have hrt : (1.52 : ℝ) < Real.sqrt (1 * (4 * (2 + 0) - 1) / 3) :=
      sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
    linarith
  have h1_atu0 : 0 ≤ Ffun 1 u0 - (gPlus (arcsind (u0 / 2)) + Mfun (arcsind (u0 / 2))) := by
    rw [hU_u0, Mfun_eq_gFun_of_ge_16 (by norm_num) (by norm_num)]
    have hg18_pos : 0 < gFun 18 := lt_trans (by norm_num)
      (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)))
    rw [show gPlus 18 = gFun 18 from max_eq_right (le_of_lt hg18_pos)]
    linarith [two_gFun_18_lt_F1_u0]
  have hres1 : gPlus (arcsind (u / 2)) + Mfun (arcsind (u / 2)) ≤ Ffun 1 u := by
    have := concaveOn_ge_of_endpoints h1_conc ⟨hu0, hu_le⟩ h1_at0 h1_atu0
    linarith
  -- Second inequality: T(v) = arcsind(1 / (2 √(2 + v))) is convex on [0, u0] and maps into [16, 30]
  set Tf := fun v : ℝ => arcsind (1 / (2 * Real.sqrt (2 + v)))
  have hTf_bounds : ∀ v ∈ Set.Icc (0 : ℝ) 1, 16 ≤ Tf v ∧ Tf v ≤ 30 := by
    intro v hv
    dsimp only [Tf]
    have h2v : 0 < 2 + v := by linarith [hv.1]
    have hlo : sind 16 < 1 / (2 * Real.sqrt (2 + v)) := by
      have h1 : sind 16 ≤ deg 16 := by
        unfold sind; exact Real.sin_le (deg_nonneg (by norm_num))
      have h2 : deg 16 < 16 * 3.14160 / 180 := (deg_bounds (t := 16) (by norm_num)).2
      have h3 : Real.sqrt (2 + v) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith [hv.2])
      have h4 : (0.28 : ℝ) < 1 / (2 * Real.sqrt (2 + v)) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (2 + v))]
        linarith [sqrt3_lt]
      linarith
    have hge16 : 16 ≤ arcsind (1 / (2 * Real.sqrt (2 + v))) := by
      have h16_eq : (16 : ℝ) = arcsind (sind 16) := by
        unfold arcsind sind deg
        rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
      rw [h16_eq]; unfold arcsind
      apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
      have := Real.arcsin_le_arcsin (le_of_lt hlo); linarith
    have hle30 : arcsind (1 / (2 * Real.sqrt (2 + v))) ≤ 30 := by
      rw [← arcsind_half]; unfold arcsind
      apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
      have hle : 1 / (2 * Real.sqrt (2 + v)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (2 + v)) (by norm_num)]
        have : 1 ≤ Real.sqrt (2 + v) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hv.1])
        linarith
      have := Real.arcsin_le_arcsin hle; linarith
    exact ⟨hge16, hle30⟩
  have hTf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Tf := by
    have hd : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Tf
        (-(45 / Real.pi) / ((2 + v) * Real.sqrt (7 / 4 + v))) v := by
      intro v hv
      dsimp only [Tf]; unfold arcsind
      have h2v : 0 < 2 + v := by linarith [hv.1]
      have h7v : 0 < 7 / 4 + v := by linarith [hv.1]
      have h1 : HasDerivAt (fun t : ℝ => 2 + t) 1 v := by
        convert (hasDerivAt_const v (2 : ℝ)).add (hasDerivAt_id' v) using 1; norm_num
      have h2 : HasDerivAt (fun t => 2 * Real.sqrt (2 + t)) (1 / Real.sqrt (2 + v)) v := by
        have h := (h1.sqrt (ne_of_gt h2v)).const_mul 2
        convert h using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr h2v)]
      have h3 : HasDerivAt (fun t => 1 / (2 * Real.sqrt (2 + t)))
          (-(1 / (4 * (2 + v) * Real.sqrt (2 + v)))) v := by
        have hne : 2 * Real.sqrt (2 + v) ≠ 0 := by positivity
        have h := (hasDerivAt_const v (1 : ℝ)).div h2 hne
        convert h using 1
        have hsq : (Real.sqrt (2 + v)) ^ 2 = 2 + v := Real.sq_sqrt (le_of_lt h2v)
        have hrne : Real.sqrt (2 + v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2v)
        field_simp [hrne, ne_of_gt h2v]; nlinarith [hsq]
      have harg_gt : -1 < 1 / (2 * Real.sqrt (2 + v)) := by
        have : 0 < 1 / (2 * Real.sqrt (2 + v)) := by positivity
        linarith
      have harg_lt : 1 / (2 * Real.sqrt (2 + v)) < 1 := by
        rw [div_lt_one (by positivity : 0 < 2 * Real.sqrt (2 + v))]
        have : 1 < Real.sqrt (2 + v) := sqrt_gt_of_sq_lt zero_le_one (by linarith [hv.1])
        linarith
      have hrt_arg : Real.sqrt (1 - (1 / (2 * Real.sqrt (2 + v))) ^ 2) =
          Real.sqrt (7 / 4 + v) / Real.sqrt (2 + v) := by
        have h1' : 1 - (1 / (2 * Real.sqrt (2 + v))) ^ 2 = (7 / 4 + v) / (2 + v) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt h2v)]
          field_simp [ne_of_gt h2v]; ring
        rw [h1', Real.sqrt_div (le_of_lt h7v)]
      have h4 := ((Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp v h3).mul_const 180
      have h5 : HasDerivAt (fun t => Real.arcsin (1 / (2 * Real.sqrt (2 + t))) * 180 / Real.pi) _ v :=
        h4.div_const Real.pi
      convert h5 using 1
      rw [hrt_arg]
      have hr1 : Real.sqrt (2 + v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2v)
      have hr2 : Real.sqrt (7 / 4 + v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h7v)
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hr1, hr2, ne_of_gt h2v, hpi]
      ring
    apply convexOn_of_hasDerivWithinAt_mono (convex_Icc 0 1)
    · intro v hv
      have hcont : ContinuousOn (fun t => 1 / (2 * Real.sqrt (2 + t))) (Set.Icc 0 1) := by
        apply ContinuousOn.div continuousOn_const
        · exact continuousOn_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn
        · intro t ht
          have h2t : 0 < 2 + t := by linarith [ht.1]
          exact ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr h2t))
      exact (((Real.continuous_arcsin.comp_continuousOn hcont).mul continuousOn_const).div_const Real.pi) v hv
    · intro v hv; rw [interior_Icc] at hv; exact (hd v hv).hasDerivWithinAt
    · intro a ha b hb hab
      rw [interior_Icc] at ha hb
      have hden_le : (2 + a) * Real.sqrt (7 / 4 + a) ≤ (2 + b) * Real.sqrt (7 / 4 + b) :=
        mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
          (Real.sqrt_nonneg _) (by linarith [hb.1])
      have hdiv_le : (45 / Real.pi) / ((2 + b) * Real.sqrt (7 / 4 + b)) ≤
          (45 / Real.pi) / ((2 + a) * Real.sqrt (7 / 4 + a)) :=
        div_le_div_of_nonneg_left (by have := Real.pi_pos; positivity)
          (mul_pos (by linarith [ha.1]) (Real.sqrt_pos.mpr (by linarith [ha.1]))) hden_le
      have hneg : ∀ c d : ℝ, -c / d = -(c / d) := fun c d => neg_div d c
      dsimp only
      rw [hneg, hneg]; linarith
  -- Composition (gFun (Tf v) - 16 sind (Tf v)) is convex on [0, 1]
  have hcomp_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => gFun (Tf v) - 16 * sind (Tf v)) := by
    refine ⟨convex_Icc 0 1, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have h1 := hTf_conv.2 ha hb ht₁ ht₂ ht12
    have hmid := convex_Icc (0 : ℝ) 1 ha hb ht₁ ht₂ ht12
    have hTa := hTf_bounds a ha
    have hTb := hTf_bounds b hb
    have hTm := hTf_bounds _ hmid
    have hlin := convex_Icc (16 : ℝ) 30 hTa hTb ht₁ ht₂ ht12
    have ⟨hmono, hcvx⟩ := gFun_sub_16_sind_mono_convex
    calc gFun (Tf (t₁ • a + t₂ • b)) - 16 * sind (Tf (t₁ • a + t₂ • b))
        ≤ gFun (t₁ • Tf a + t₂ • Tf b) - 16 * sind (t₁ • Tf a + t₂ • Tf b) := hmono hTm hlin h1
      _ ≤ t₁ • (gFun (Tf a) - 16 * sind (Tf a)) + t₂ • (gFun (Tf b) - 16 * sind (Tf b)) :=
          hcvx.2 hTa hTb ht₁ ht₂ ht12
  have h2_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) u0)
      (fun v => Ffun 1 v - (gPlus (arcsind (v / 2)) + gFun (Tf v) - 16 * sind (Tf v) + 8 * v)) := by
    have hf1 := hf_conc.subset (Set.Icc_subset_Icc le_rfl (le_of_lt hu0_lt1)) (convex_Icc 0 u0)
    have hg1 := gPlus_arcsind_half_convex_Icc.subset (Set.Icc_subset_Icc le_rfl (le_of_lt hu0_lt1)) (convex_Icc 0 u0)
    have hc1 := hcomp_conv.subset (Set.Icc_subset_Icc le_rfl (le_of_lt hu0_lt1)) (convex_Icc 0 u0)
    refine ⟨convex_Icc 0 u0, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have hA := hf1.2 ha hb ht₁ ht₂ ht12
    have hB := hg1.2 ha hb ht₁ ht₂ ht12
    have hC := hc1.2 ha hb ht₁ ht₂ ht12
    simp only [smul_eq_mul] at hA hB hC ⊢
    have hlin : t₁ * (8 * a) + t₂ * (8 * b) = 8 * (t₁ * a + t₂ * b) := by ring
    linarith
  have h2_at0 : 0 ≤ Ffun 1 0 - (gPlus (arcsind (0 / 2)) + gFun (Tf 0) - 16 * sind (Tf 0) + 8 * 0) := by
    rw [zero_div, arcsind_zero, gPlus_zero]
    have hTf0_eq : Tf 0 = arcsind (1 / Real.sqrt 8) := by
      dsimp only [Tf]
      have h8 : 2 * Real.sqrt (2 + 0) = Real.sqrt 8 := by
        have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [add_zero, show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), h4]
      rw [h8]
    have hTf0_lt : Tf 0 < 21 := by rw [hTf0_eq]; exact arcsind_inv_sqrt8_lt
    have hs_Tf0 : sind (Tf 0) = 1 / Real.sqrt 8 := by
      rw [hTf0_eq]; unfold sind arcsind deg
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      rw [show Real.arcsin (1 / Real.sqrt 8) * 180 / Real.pi * Real.pi / 180 =
        Real.arcsin (1 / Real.sqrt 8) by field_simp [hpi]]
      apply Real.sin_arcsin
      · have : (0 : ℝ) ≤ 1 / Real.sqrt 8 := by positivity
        linarith
      · rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) ≤ Real.sqrt 8 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        exact this
    have hc_Tf0 : cosd (Tf 0) = Real.sqrt (7 / 8) := by
      have hpyth : (cosd (Tf 0)) ^ 2 = 7 / 8 := by
        have h := Real.sin_sq_add_cos_sq (deg (Tf 0))
        change (sind (Tf 0)) ^ 2 + (cosd (Tf 0)) ^ 2 = 1 at h
        rw [hs_Tf0, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h
        linarith
      have hTf0_b := hTf_bounds 0 ⟨le_rfl, by norm_num⟩
      have hc0 : 0 ≤ cosd (Tf 0) := by
        unfold cosd deg
        exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hTf0_b.1],
          by nlinarith [Real.pi_pos, hTf0_b.2]⟩
      rw [← Real.sqrt_sq hc0, hpyth]
    have hbc_gt : (108 : ℝ) < 100 * bConst * cosd (Tf 0) := by
      rw [hc_Tf0]; unfold bConst
      have h1 : (2 / Real.sqrt 3) * Real.sqrt (7 / 8) = Real.sqrt (7 / 6) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by norm_num),
          ← Real.sqrt_mul (by norm_num)]
        congr 1; norm_num
      have h2 : 100 * (2 / Real.sqrt 3) * Real.sqrt (7 / 8) = 100 * Real.sqrt (7 / 6) := by
        rw [mul_assoc, h1]
      rw [h2]
      have hrt : (1.08 : ℝ) < Real.sqrt (7 / 6) := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
      linarith
    have h16s_gt : (5.6 : ℝ) < 16 * sind (Tf 0) := by
      rw [hs_Tf0]
      have h8 : Real.sqrt 8 < 2.85 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
      rw [mul_one_div, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    have hF0 : (22.7 : ℝ) < Ffun 1 0 := by
      unfold Ffun
      have hrt : (1.527 : ℝ) < Real.sqrt (1 * (4 * (2 + 0) - 1) / 3) :=
        sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
      linarith
    unfold gFun
    linarith
  have h2_atu0 : 0 ≤ Ffun 1 u0 - (gPlus (arcsind (u0 / 2)) + gFun (Tf u0) - 16 * sind (Tf u0) + 8 * u0) := by
    dsimp only [Tf]
    rw [hU_u0, hT_u0]
    have h2s : 2 * sind 18 = u0 := by rw [sind_18_eq]; dsimp only [u0]; ring
    have hg18_pos : 0 < gFun 18 := lt_trans (by norm_num)
      (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)))
    rw [show gPlus 18 = gFun 18 from max_eq_right (le_of_lt hg18_pos)]
    linarith [two_gFun_18_lt_F1_u0]
  have hres2 : gPlus (arcsind (u / 2)) + gFun (Tf u) - 16 * sind (Tf u) + 8 * u ≤ Ffun 1 u := by
    have := concaveOn_ge_of_endpoints h2_conc ⟨hu0, hu_le⟩ h2_at0 h2_atu0
    linarith
  exact ⟨hres1, hres2⟩

/-- Endpoint `x = 1`, right half `u ∈ [u₀, 1]`: `2 gFun T ≤ Ffun 1 u` and
`gPlus U + Mfun (2 T - U) ≤ Ffun 1 u`. -/
private lemma endpoint_x1_right {u : ℝ} (hu_ge : (Real.sqrt 5 - 1) / 2 ≤ u) (hu1 : u ≤ 1) :
    let U := arcsind (u / 2)
    let T := arcsind (1 / (2 * Real.sqrt (2 + u)))
    2 * gFun T ≤ Ffun 1 u ∧ gPlus U + Mfun (2 * T - U) ≤ Ffun 1 u := by
  dsimp only
  set u0 := (Real.sqrt 5 - 1) / 2
  have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith [sqrt5_gt]
  have hu0 : 0 ≤ u := by linarith
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hT_le18 : arcsind (1 / (2 * Real.sqrt (2 + u))) ≤ 18 := by
    have hT_u0 : arcsind (1 / (2 * Real.sqrt (2 + u0))) = 18 := by
      have hprod : (2 + u0) * u0 ^ 2 = 1 := by dsimp only [u0]; nlinarith [hsq5]
      have hrt : 1 / (2 * Real.sqrt (2 + u0)) = sind 18 := by
        rw [sind_18_eq]
        have hpos : 0 < Real.sqrt (2 + u0) := Real.sqrt_pos.mpr (by linarith)
        have h1 : u0 * Real.sqrt (2 + u0) = 1 := by
          have hsq : (u0 * Real.sqrt (2 + u0)) ^ 2 = 1 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
          nlinarith [mul_pos hu0_pos hpos]
        dsimp only [u0] at h1 ⊢
        rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith [h1]
      rw [hrt]; unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [← hT_u0]; unfold arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have hle : 1 / (2 * Real.sqrt (2 + u)) ≤ 1 / (2 * Real.sqrt (2 + u0)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
    have := Real.arcsin_le_arcsin hle; linarith
  have hT_ge16 : 16 ≤ arcsind (1 / (2 * Real.sqrt (2 + u))) := by
    have hlo : sind 16 < 1 / (2 * Real.sqrt (2 + u)) := by
      have h1 : sind 16 ≤ deg 16 := by unfold sind; exact Real.sin_le (deg_nonneg (by norm_num))
      have h2 : deg 16 < 16 * 3.14160 / 180 := (deg_bounds (t := 16) (by norm_num)).2
      have h3 : Real.sqrt (2 + u) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith)
      have h4 : (0.28 : ℝ) < 1 / (2 * Real.sqrt (2 + u)) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (2 + u))]; linarith [sqrt3_lt]
      linarith
    have h16_eq : (16 : ℝ) = arcsind (sind 16) := by
      unfold arcsind sind deg
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [h16_eq]; unfold arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have := Real.arcsin_le_arcsin (le_of_lt hlo); linarith
  -- First inequality: 2 gFun T ≤ 2 gFun 18 < Ffun 1 u0 ≤ Ffun 1 u!
  have hF_mono : Ffun 1 u0 ≤ Ffun 1 u := by
    unfold Ffun
    have := Real.sqrt_le_sqrt (by linarith : 1 * (4 * (2 + u0) - 1) / 3 ≤ 1 * (4 * (2 + u) - 1) / 3)
    linarith
  have hres1 : 2 * gFun (arcsind (1 / (2 * Real.sqrt (2 + u)))) ≤ Ffun 1 u := by
    have hm := gFun_monotone_Icc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hT_le18
    linarith [two_gFun_18_lt_F1_u0]
  -- Second inequality: Mfun (2 T - U) ≤ Mfun (36 - U), then compare gPlus U + Mfun (36 - U) ≤ Ffun 1 (2 sind U) on U ∈ [18, 30]!
  set U := arcsind (u / 2)
  have hU_ge18 : 18 ≤ U := by
    have h18 : 18 = arcsind (u0 / 2) := by
      have h1 : u0 / 2 = sind 18 := by dsimp only [u0]; rw [sind_18_eq]; ring
      rw [h1]; unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [h18]; unfold U arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have := Real.arcsin_le_arcsin (by linarith : u0 / 2 ≤ u / 2); linarith
  have hU_le30 : U ≤ 30 := (arcsind_half_bounds hu0 hu1).2
  have hM_step : Mfun (2 * arcsind (1 / (2 * Real.sqrt (2 + u))) - U) ≤ Mfun (36 - U) :=
    Mfun_monotone_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hu_eq_sin : u = 2 * sind U := by
    unfold U sind arcsind deg
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
    rw [Real.sin_arcsin (by linarith) (by linarith)]; ring
  -- Concavity of U ↦ Ffun 1 (2 sind U) - (gPlus U + Mfun (36 - U)) on [18, 30]:
  have hFsin_conc : ConcaveOn ℝ (Set.Icc (18 : ℝ) 30) (fun V => Ffun 1 (2 * sind V)) := by
    have hsin_conc : ConcaveOn ℝ (Set.Icc (18 : ℝ) 30) sind := by
      apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 18 30)
        (fun V _ => (hasDerivAt_sind V).continuousAt.continuousWithinAt)
        (fun V _ => (hasDerivAt_sind V).hasDerivWithinAt)
      intro a ha b hb hab
      rw [interior_Icc] at ha hb
      have hc := cos_antitone_Icc (a := deg a) (b := deg b) (deg_nonneg (by linarith [ha.1]))
        (by linarith [deg_le_pi_div_two (by linarith [hb.2]), Real.pi_pos])
        (by unfold deg; nlinarith only [Real.pi_pos, hab])
      dsimp only; unfold cosd; nlinarith only [hc, Real.pi_pos]
    refine ⟨convex_Icc 18 30, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have hs := hsin_conc.2 ha hb ht₁ ht₂ ht12
    simp only [smul_eq_mul] at hs ⊢
    unfold Ffun
    have hA : 0 ≤ 1 * (4 * (2 + 2 * sind a) - 1) / 3 := by
      have : 0 ≤ sind a := by
        unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith [ha.1])
          (by have := Real.pi_pos; nlinarith [ha.2])
      linarith
    have hB : 0 ≤ 1 * (4 * (2 + 2 * sind b) - 1) / 3 := by
      have : 0 ≤ sind b := by
        unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith [hb.1])
          (by have := Real.pi_pos; nlinarith [hb.2])
      linarith
    have hrt1 : t₁ * Real.sqrt (1 * (4 * (2 + 2 * sind a) - 1) / 3) +
        t₂ * Real.sqrt (1 * (4 * (2 + 2 * sind b) - 1) / 3) ≤
        Real.sqrt (t₁ * (1 * (4 * (2 + 2 * sind a) - 1) / 3) + t₂ * (1 * (4 * (2 + 2 * sind b) - 1) / 3)) := by
      have hnn : 0 ≤ t₁ * Real.sqrt (1 * (4 * (2 + 2 * sind a) - 1) / 3) +
          t₂ * Real.sqrt (1 * (4 * (2 + 2 * sind b) - 1) / 3) := by positivity
      rw [← Real.sqrt_sq hnn]; apply Real.sqrt_le_sqrt
      set A := 1 * (4 * (2 + 2 * sind a) - 1) / 3
      set B := 1 * (4 * (2 + 2 * sind b) - 1) / 3
      set rA := Real.sqrt A
      set rB := Real.sqrt B
      have hdiff : (t₁ * A + t₂ * B) - (t₁ * rA + t₂ * rB) ^ 2 =
          t₁ * t₂ * (rA - rB) ^ 2 := by
        have ht1' : t₁ = 1 - t₂ := by linarith
        rw [← Real.sq_sqrt hA, ← Real.sq_sqrt hB, ht1']; ring
      nlinarith only [hdiff, mul_nonneg ht₁ ht₂, sq_nonneg (rA - rB)]
    have hrt2 : Real.sqrt (t₁ * (1 * (4 * (2 + 2 * sind a) - 1) / 3) +
        t₂ * (1 * (4 * (2 + 2 * sind b) - 1) / 3)) ≤
        Real.sqrt (1 * (4 * (2 + 2 * sind (t₁ * a + t₂ * b)) - 1) / 3) :=
      Real.sqrt_le_sqrt (by
        have ht1' : t₁ = 1 - t₂ := by linarith
        nlinarith)
    nlinarith
  have hM36_conv : ConvexOn ℝ (Set.Icc (18 : ℝ) 30) (fun V => Mfun (36 - V)) := by
    refine ⟨convex_Icc 18 30, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have h : Mfun (t₁ • (36 - a) + t₂ • (36 - b)) ≤ t₁ • Mfun (36 - a) + t₂ • Mfun (36 - b) :=
      Mfun_convex_Icc.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
        ⟨by linarith [hb.2], by linarith [hb.1]⟩ ht₁ ht₂ ht12
    have hcomb : t₁ • (36 - a) + t₂ • (36 - b) = 36 - (t₁ • a + t₂ • b) := by
      simp only [smul_eq_mul]; linear_combination 36 * ht12
    rw [hcomb] at h; exact h
  have hdiff_conc : ConcaveOn ℝ (Set.Icc (18 : ℝ) 30)
      (fun V => Ffun 1 (2 * sind V) - (gPlus V + Mfun (36 - V))) :=
    hFsin_conc.sub ((gPlus_convex_Icc.subset (Set.Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc 18 30)).add hM36_conv)
  have hat18 : 0 ≤ Ffun 1 (2 * sind 18) - (gPlus 18 + Mfun (36 - 18)) := by
    have h2s : 2 * sind 18 = u0 := by rw [sind_18_eq]; dsimp only [u0]; ring
    rw [h2s, show (36 : ℝ) - 18 = 18 by norm_num, Mfun_eq_gFun_of_ge_16 (by norm_num) (by norm_num)]
    have hg18_pos : 0 < gFun 18 := lt_trans (by norm_num)
      (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)))
    rw [show gPlus 18 = gFun 18 from max_eq_right (le_of_lt hg18_pos)]
    linarith [two_gFun_18_lt_F1_u0]
  have hat30 : 0 ≤ Ffun 1 (2 * sind 30) - (gPlus 30 + Mfun (36 - 30)) := by
    have h2s : 2 * sind 30 = 1 := by
      unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]; ring
    rw [h2s, gPlus_thirty, show (36 : ℝ) - 30 = 6 by norm_num]
    have hM6 : Mfun 6 < 13 := by
      unfold Mfun gPlus gFun
      have hc6 := cosd_6_gt
      have hb := bConst_bounds.1
      have hg6 : 115 + 6 - 100 * bConst * cosd 6 < 7 := by nlinarith
      apply max_lt (by norm_num)
      have hmax1 : max 0 (115 + 6 - 100 * bConst * cosd 6) < 7 := max_lt (by norm_num) hg6
      have hmax2 : max 0 (10 - 2 * 6 / 3) = (6 : ℝ) := by norm_num
      rw [hmax2]; linarith
    have hF1 : (61 : ℝ) < Ffun 1 1 := by
      unfold Ffun
      have hrt : (1.91 : ℝ) < Real.sqrt (1 * (4 * (2 + 1) - 1) / 3) :=
        sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
      linarith
    linarith
  have hres2 : gPlus U + Mfun (36 - U) ≤ Ffun 1 (2 * sind U) := by
    have := concaveOn_ge_of_endpoints hdiff_conc ⟨hU_ge18, hU_le30⟩ hat18 hat30
    linarith
  rw [← hu_eq_sin] at hres2
  exact ⟨hres1, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Endpoint `T = U` (`x = (2 + u) u^2`, `u ∈ [u₀, 0.85]`): `2 gFun (arcsind (u/2)) ≤ Ffun ((2 + u) u^2) u`. -/
private lemma endpoint_T_eq_U {u : ℝ} (hu_ge : (Real.sqrt 5 - 1) / 2 ≤ u) (hu_le : u ≤ 0.85) :
    2 * gFun (arcsind (u / 2)) ≤ Ffun ((2 + u) * u ^ 2) u := by
  set u0 := (Real.sqrt 5 - 1) / 2
  have hu0_gt : (0.618 : ℝ) < u0 := by dsimp only [u0]; linarith [sqrt5_gt]
  set phi := fun v : ℝ =>
    (100 / Real.sqrt 3) * ((2 * v + v ^ 2) * Real.sqrt (4 - v ^ 2)) - 100 -
    15 * (1 + (2 + v) * v ^ 2) - 2 * gFun (arcsind (v / 2))
  have hphi_eq : ∀ v ∈ Set.Icc u0 0.85, phi v = Ffun ((2 + v) * v ^ 2) v - 2 * gFun (arcsind (v / 2)) := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [hv.1]
    unfold Ffun; dsimp only [phi]
    have hrt : Real.sqrt ((2 + v) * v ^ 2 * (4 * (2 + v) - (2 + v) * v ^ 2) / 3) =
        ((2 * v + v ^ 2) * Real.sqrt (4 - v ^ 2)) / Real.sqrt 3 := by
      have h1 : (2 + v) * v ^ 2 * (4 * (2 + v) - (2 + v) * v ^ 2) / 3 =
          ((2 * v + v ^ 2) * Real.sqrt (4 - v ^ 2) / Real.sqrt 3) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith [hv.2] : 0 ≤ 4 - v ^ 2),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      rw [h1, Real.sqrt_sq]
      positivity
    rw [hrt]; ring
  have hd : ∀ v ∈ Set.Ioo u0 0.85, HasDerivAt phi
      ((100 / Real.sqrt 3) * (8 + 8 * v - 4 * v ^ 2 - 3 * v ^ 3) / Real.sqrt (4 - v ^ 2) -
        15 * (4 * v + 3 * v ^ 2) -
        (180 / Real.pi + 100 * bConst * (v / 2)) / Real.sqrt (1 - (v / 2) ^ 2)) v := by
    intro v hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have h4v : 0 < 4 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have h1v : 0 < 1 - (v / 2) ^ 2 := by nlinarith [hv.1, hv.2]
    have hpoly : HasDerivAt (fun t : ℝ => 2 * t + t ^ 2) (2 + 2 * v) v := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 v := by convert (hasDerivAt_id' v).const_mul 2 using 1; norm_num
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
        convert hasDerivAt_pow 2 v using 1; ring
      exact h1.add h2
    have hrt4 : HasDerivAt (fun t : ℝ => Real.sqrt (4 - t ^ 2)) (-v / Real.sqrt (4 - v ^ 2)) v := by
      have h1 : HasDerivAt (fun t : ℝ => 4 - t ^ 2) (-2 * v) v := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
          convert hasDerivAt_pow 2 v using 1; ring
        convert (hasDerivAt_const v (4 : ℝ)).sub hp using 1; ring
      have h2 := h1.sqrt (ne_of_gt h4v)
      convert h2 using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr h4v)]
    have hterm1 : HasDerivAt (fun t => (100 / Real.sqrt 3) * ((2 * t + t ^ 2) * Real.sqrt (4 - t ^ 2)))
        ((100 / Real.sqrt 3) * (8 + 8 * v - 4 * v ^ 2 - 3 * v ^ 3) / Real.sqrt (4 - v ^ 2)) v := by
      have h := (hpoly.mul hrt4).const_mul (100 / Real.sqrt 3)
      convert h using 1
      have hsq : (Real.sqrt (4 - v ^ 2)) ^ 2 = 4 - v ^ 2 := Real.sq_sqrt (le_of_lt h4v)
      have hrne : Real.sqrt (4 - v ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h4v)
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hrne, h3ne]; rw [hsq]; ring
    have hterm2 : HasDerivAt (fun t : ℝ => 15 * (1 + (2 + t) * t ^ 2)) (15 * (4 * v + 3 * v ^ 2)) v := by
      have heq : (fun t : ℝ => 15 * (1 + (2 + t) * t ^ 2)) = (fun t : ℝ => 15 + 30 * t ^ 2 + 15 * t ^ 3) := by
        ext t; ring
      rw [heq]
      have h2 : HasDerivAt (fun t : ℝ => 30 * t ^ 2) (60 * v) v := by
        convert (hasDerivAt_pow 2 v).const_mul 30 using 1; ring
      have h3 : HasDerivAt (fun t : ℝ => 15 * t ^ 3) (45 * v ^ 2) v := by
        convert (hasDerivAt_pow 3 v).const_mul 15 using 1; ring
      convert ((hasDerivAt_const v (15 : ℝ)).add h2).add h3 using 1; ring
    have harc : HasDerivAt (fun t => arcsind (t / 2))
        ((90 / Real.pi) / Real.sqrt (1 - (v / 2) ^ 2)) v := by
      unfold arcsind
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) v := by convert (hasDerivAt_id' v).div_const 2 using 1
      have harg_gt : (-1 : ℝ) < v / 2 := by linarith [hv.1]
      have harg_lt : v / 2 < 1 := by linarith [hv.2]
      have h2 := Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)
      have h3 := ((h2.comp v h1).mul_const 180).div_const Real.pi
      convert h3 using 1
      · ext t; dsimp only [Function.comp_apply]
      · ring
    have hterm3 : HasDerivAt (fun t => 2 * gFun (arcsind (t / 2)))
        ((180 / Real.pi + 100 * bConst * (v / 2)) / Real.sqrt (1 - (v / 2) ^ 2)) v := by
      have h := ((hasDerivAt_gFun (arcsind (v / 2))).comp v harc).const_mul 2
      have hs : sind (arcsind (v / 2)) = v / 2 := by
        unfold sind arcsind deg
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        rw [show Real.arcsin (v / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (v / 2) by field_simp [hpi]]
        exact Real.sin_arcsin (by linarith [hv.1]) (by linarith [hv.2])
      rw [hs] at h
      convert h using 1
      · ext t; dsimp only [Function.comp_apply]
      · have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hrne : Real.sqrt (1 - (v / 2) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1v)
        field_simp [hpi, hrne]; ring
    convert ((hterm1.sub (hasDerivAt_const v 100)).sub hterm2).sub hterm3 using 1; ring
  have hmono : MonotoneOn phi (Set.Icc u0 0.85) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 0.85)
    · intro v _
      dsimp only [phi]
      have h1 : Continuous (fun t : ℝ => (100 / Real.sqrt 3) * ((2 * t + t ^ 2) * Real.sqrt (4 - t ^ 2)) -
          100 - 15 * (1 + (2 + t) * t ^ 2)) := by fun_prop
      have h2 : Continuous (fun t : ℝ => 2 * gFun (arcsind (t / 2))) := by
        unfold gFun cosd deg arcsind; fun_prop
      exact (h1.sub h2).continuousAt.continuousWithinAt
    · intro v hv; rw [interior_Icc] at hv; exact (hd v hv).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hnum_ge : (8 : ℝ) ≤ 8 + 8 * v - 4 * v ^ 2 - 3 * v ^ 3 := by
        have hv1 : v ≤ 0.85 := le_of_lt hv.2
        have hv0 : 0 < v := by linarith [hv.1]
        have hquad : 0 ≤ 8 - 4 * v - 3 * v ^ 2 := by nlinarith only [hv0, hv1]
        nlinarith only [hv0, hquad]
      have hrt4_le : Real.sqrt (4 - v ^ 2) ≤ 2 := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
        exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v])
      have hrt4_pos : 0 < Real.sqrt (4 - v ^ 2) := Real.sqrt_pos.mpr (by nlinarith only [hv.1, hv.2, hu0_gt])
      have hterm1_ge : (230 : ℝ) ≤
          (100 / Real.sqrt 3) * (8 + 8 * v - 4 * v ^ 2 - 3 * v ^ 3) / Real.sqrt (4 - v ^ 2) := by
        have h3lt := sqrt3_lt
        have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have h57 : (57.7 : ℝ) ≤ 100 / Real.sqrt 3 := by rw [le_div_iff₀ h3p]; linarith
        have h8 : (230 : ℝ) ≤ (100 / Real.sqrt 3) * 8 / 2 := by linarith
        calc (230 : ℝ) ≤ (100 / Real.sqrt 3) * 8 / 2 := h8
          _ ≤ (100 / Real.sqrt 3) * (8 + 8 * v - 4 * v ^ 2 - 3 * v ^ 3) / 2 := by nlinarith only [h57, hnum_ge]
          _ ≤ (100 / Real.sqrt 3) * (8 + 8 * v - 4 * v ^ 2 - 3 * v ^ 3) / Real.sqrt (4 - v ^ 2) :=
              div_le_div_of_nonneg_left (by nlinarith only [h57, hnum_ge]) hrt4_pos hrt4_le
      have hterm2_le : 15 * (4 * v + 3 * v ^ 2) ≤ 85 := by nlinarith only [hv.1, hv.2, hu0_gt]
      have hrt1_ge : (0.9 : ℝ) ≤ Real.sqrt (1 - (v / 2) ^ 2) :=
        le_of_lt (sqrt_gt_of_sq_lt (by norm_num) (by nlinarith only [hv.1, hv.2, hu0_gt]))
      have hterm3_le : (180 / Real.pi + 100 * bConst * (v / 2)) / Real.sqrt (1 - (v / 2) ^ 2) ≤ 120 := by
        have hpi := pi_gt_314159
        have hb := bConst_bounds.2
        have h180 : 180 / Real.pi < 57.3 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith only [hv.1, hv.2, hu0_gt, h180, hb, bConst_pos, hrt1_ge]
      linarith
  have hat_u0 : 0 ≤ phi u0 := by
    rw [hphi_eq u0 ⟨le_rfl, by linarith [sqrt5_lt]⟩]
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hprod : (2 + u0) * u0 ^ 2 = 1 := by dsimp only [u0]; nlinarith [hsq5]
    have hU_u0 : arcsind (u0 / 2) = 18 := by
      have h1 : u0 / 2 = sind 18 := by dsimp only [u0]; rw [sind_18_eq]; ring
      rw [h1]; unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [hprod, hU_u0]
    linarith [two_gFun_18_lt_F1_u0]
  have hval := hmono ⟨le_rfl, by linarith [sqrt5_lt]⟩ ⟨hu_ge, hu_le⟩ hu_ge
  rw [hphi_eq u ⟨hu_ge, hu_le⟩] at hval
  linarith

set_option maxHeartbeats 800000 in
/-- Case 3b (`1 ≤ x ≤ 2 ≤ y ≤ z < 4`, nonobtuse): full proof via `(eq:W8..W10)` and endpoints. -/
lemma facebound_nonobtuse_ge2_xle2 {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (hy2 : 2 ≤ y) (hyz : y ≤ z) (hz4 : z < 4) (hnonobt : z ≤ x + y)
    (hh : 0 < heronExpr x y z) (hα30 : 30 < angTri x y z)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hαβ : α ≤ β := angTri_le_of_le hx hy hz (le_of_lt hh) (by linarith)
  have hβγ : β ≤ γ := angTri_le_of_le hy hz hx (by rw [← heronExpr_cyc]; exact le_of_lt hh) hyz
  have hγ90 : γ ≤ 90 := (angTri_le_90_iff hx hy (le_of_lt hh)).mpr hnonobt
  have hW7 := eq_W7_bound hx1 (by linarith) hy2 hyz hnonobt hh hα30 hq0 hq1 hq2
  have hW8 := eq_W8_bound hx1 hx2 hy2 hyz hz4 hnonobt
  dsimp only at hW7 hW8
  set u := min 1 (y - 2)
  set w := min 1 (z - 2)
  set Y := 2 + u
  set U := arcsind (u / 2)
  set T := arcsind (Real.sqrt (x / (4 * Y)))
  set r := 90 - γ
  set s := min (90 - β) U
  set t := min r (arcsind (w / 2))
  have hu0 : 0 ≤ u := le_min (by norm_num) (by linarith)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hw0 : 0 ≤ w := le_min (by norm_num) (by linarith)
  have hw1 : w ≤ 1 := min_le_left _ _
  have huw : u ≤ w := min_le_min le_rfl (by linarith)
  have hYpos : 0 < Y := by dsimp only [Y]; linarith
  have hY_le_y : Y ≤ y := by
    dsimp only [Y, u]; linarith [min_le_right (1 : ℝ) (y - 2)]
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- Basic bounds: 16 < T ≤ 30, α ≤ 2 T, r ≤ T, s + t ≤ 2 T
  have hT_ge16 : 16 < T := by
    have hlo : sind 16 < Real.sqrt (x / (4 * Y)) := by
      have h1 : sind 16 ≤ deg 16 := by unfold sind; exact Real.sin_le (deg_nonneg (by norm_num))
      have h2 : deg 16 < 16 * 3.14160 / 180 := (deg_bounds (t := 16) (by norm_num)).2
      have h3 : (0.28 : ℝ) < Real.sqrt (x / (4 * Y)) :=
        sqrt_gt_of_sq_lt (by norm_num) (by rw [lt_div_iff₀ (by positivity)]; linarith)
      linarith
    have h16_eq : (16 : ℝ) = arcsind (sind 16) := by
      unfold arcsind sind deg
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [h16_eq]; unfold T arcsind
    apply div_lt_div_of_pos_right _ Real.pi_pos
    have hlt := Real.arcsin_lt_arcsin (by
      have : 0 ≤ sind 16 := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      linarith) hlo (by
        have hsq : x / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have := Real.sqrt_le_sqrt hsq
        rw [hsqrt_quarter] at this; linarith)
    linarith
  have hT_le30 : T ≤ 30 := by
    rw [← arcsind_half]; unfold T arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have hsq : x / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrt : Real.sqrt (x / (4 * Y)) ≤ 1 / 2 := by
      have := Real.sqrt_le_sqrt hsq; rw [hsqrt_quarter] at this; exact this
    have := Real.arcsin_le_arcsin hrt; linarith
  have hsT : sind T = Real.sqrt (x / (4 * Y)) := by
    unfold T sind arcsind deg
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    rw [show Real.arcsin (Real.sqrt (x / (4 * Y))) * 180 / Real.pi * Real.pi / 180 =
      Real.arcsin (Real.sqrt (x / (4 * Y))) by field_simp [hpi]]
    apply Real.sin_arcsin (by have := Real.sqrt_nonneg (x / (4 * Y)); linarith)
    have hsq : x / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have := Real.sqrt_le_sqrt hsq; rw [hsqrt_quarter] at this; linarith
  have hx_eq_T : x = 4 * Y * (sind T) ^ 2 := by
    rw [hsT, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hYpos]
  have hα_le_2T : α ≤ 2 * T := by
    -- x = y + z - 2 √(yz) cosd α = (√z - √y)^2 + 4 √(yz) (sind (α/2))^2 ≥ 4 Y (sind (α/2))^2!
    have hcos := cosd_angTri hy hz (le_of_lt hh)
    have hcos_half : cosd α = 1 - 2 * (sind (α / 2)) ^ 2 := by
      unfold cosd sind deg
      rw [show α * Real.pi / 180 = 2 * (α / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (α / 2 * Real.pi / 180)]
    have hx_id : x = (Real.sqrt z - Real.sqrt y) ^ 2 + 4 * Real.sqrt (y * z) * (sind (α / 2)) ^ 2 := by
      have hden : 2 * Real.sqrt (y * z) ≠ 0 := by positivity
      have h1 : y + z - x = 2 * Real.sqrt (y * z) * cosd α := by
        change y + z - x = 2 * Real.sqrt (y * z) * cosd (angTri x y z)
        rw [hcos]; field_simp [hden]
      rw [hcos_half] at h1
      have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
      have hsqz : (Real.sqrt z) ^ 2 = z := Real.sq_sqrt (le_of_lt hz)
      have hmul : Real.sqrt (y * z) = Real.sqrt y * Real.sqrt z := Real.sqrt_mul (le_of_lt hy) z
      nlinarith only [h1, hsqy, hsqz, hmul]
    have hY_le_rt : Y ≤ Real.sqrt (y * z) := by
      rw [← Real.sqrt_sq (le_of_lt hYpos)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hY_le_y, hyz, hYpos])
    have hs_sq : (sind (α / 2)) ^ 2 ≤ x / (4 * Y) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hx_id, hY_le_rt, sq_nonneg (Real.sqrt z - Real.sqrt y), sq_nonneg (sind (α / 2))]
    have hs_le : sind (α / 2) ≤ Real.sqrt (x / (4 * Y)) := by
      have h0 : 0 ≤ sind (α / 2) := by
        unfold sind deg
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hα30])
          (by nlinarith only [Real.pi_pos, hαβ, hβγ, hsum])
      rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt hs_sq
    have hα_half : α / 2 = arcsind (sind (α / 2)) := by
      unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos, hα30])
        (by nlinarith only [Real.pi_pos, hαβ, hβγ, hsum])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    have hle_T : α / 2 ≤ T := by
      rw [hα_half]; unfold T arcsind
      apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
      have := Real.arcsin_le_arcsin hs_le; linarith
    linarith
  have hr_le_T : r ≤ T := by dsimp only [r]; linarith
  have hst_le_2T : s + t ≤ 2 * T := by
    have hs1 : s ≤ 90 - β := min_le_left _ _
    have ht1 : t ≤ r := min_le_left _ _
    dsimp only [r] at ht1; linarith
  have ht_le_T : t ≤ T := le_trans (min_le_left _ _) hr_le_T
  -- Reduce LHS to gPlus s + Mfun t ≤ Ffun x u + 8 (w - u):
  have hpx : pFun x α = 0 := pFun_eq_zero_of_le_two hx2 (by linarith)
  have hpy : pFun y β = gPlus s := by
    unfold pFun; simp only [not_lt.mpr (by linarith : β ≤ 90), ↓reduceIte]
    have : min 1 (max 0 (y - 2)) = u := by dsimp only [u]; rw [max_eq_right (by linarith)]
    rw [this]
  have hpz : pFun z γ = gPlus t := by
    unfold pFun; simp only [not_lt.mpr hγ90, ↓reduceIte]
    have : min 1 (max 0 (z - 2)) = w := by dsimp only [w]; rw [max_eq_right (by linarith)]
    rw [this]
  have hpzM : pFun z γ + max 0 (10 - 2 * r / 3) ≤ Mfun t := by
    rw [hpz]; unfold Mfun
    apply le_trans _ (le_max_right _ _)
    have : max 0 (10 - 2 * r / 3) ≤ max 0 (10 - 2 * t / 3) :=
      max_le_max le_rfl (by linarith [min_le_left r (arcsind (w / 2))])
    linarith
  -- It suffices to prove gPlus s + Mfun t ≤ Ffun x u + 8 * (w - u)!
  suffices hmain : gPlus s + Mfun t ≤ Ffun x u + 8 * (w - u) by
    rw [hpx, hpy]
    linarith
  -- Endpoints for fixed u: Tmin (at x = 1) and Tmax (at x = 2)
  set Tmin := arcsind (1 / (2 * Real.sqrt Y))
  set Tmax := arcsind (Real.sqrt (2 / (4 * Y)))
  have hTmin_le_T : Tmin ≤ T := by
    unfold Tmin T arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have h1 : 1 / (2 * Real.sqrt Y) = Real.sqrt (1 / (4 * Y)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), hsqrt_four]
    rw [h1]
    have hdiv : 1 / (4 * Y) ≤ x / (4 * Y) := div_le_div_of_nonneg_right hx1 (by positivity)
    have := Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hdiv)
    linarith
  have hT_le_Tmax : T ≤ Tmax := by
    unfold T Tmax arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have hdiv : x / (4 * Y) ≤ 2 / (4 * Y) := div_le_div_of_nonneg_right hx2 (by positivity)
    have := Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hdiv)
    linarith
  have hTmin_ge16 : 16 ≤ Tmin := by
    have hlo : sind 16 < 1 / (2 * Real.sqrt Y) := by
      have h1 : sind 16 ≤ deg 16 := by unfold sind; exact Real.sin_le (deg_nonneg (by norm_num))
      have h2 : deg 16 < 16 * 3.14160 / 180 := (deg_bounds (t := 16) (by norm_num)).2
      have h3 : Real.sqrt Y ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by dsimp only [Y]; linarith)
      have h4 : (0.28 : ℝ) < 1 / (2 * Real.sqrt Y) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt Y)]; linarith [sqrt3_lt]
      linarith
    have h16_eq : (16 : ℝ) = arcsind (sind 16) := by
      unfold arcsind sind deg
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [h16_eq]; unfold Tmin arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have := Real.arcsin_le_arcsin (le_of_lt hlo); linarith
  have hTmax_le30 : Tmax ≤ 30 := by
    rw [← arcsind_half]; unfold Tmax arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have hsq : 2 / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [Y]; linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [hsqrt_quarter] at hrt
    have := Real.arcsin_le_arcsin hrt; linarith
  have hF_at_Tmin : Ffun (4 * Y * (sind Tmin) ^ 2) u = Ffun 1 u := by
    have h1 : sind Tmin = 1 / (2 * Real.sqrt Y) := by
      unfold Tmin sind arcsind deg
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      rw [show Real.arcsin (1 / (2 * Real.sqrt Y)) * 180 / Real.pi * Real.pi / 180 =
        Real.arcsin (1 / (2 * Real.sqrt Y)) by field_simp [hpi]]
      apply Real.sin_arcsin
      · have : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Y) := by positivity
        linarith
      · rw [div_le_one (by positivity)]
        have : 1 ≤ Real.sqrt Y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [Y]; linarith)
        linarith
    rw [h1, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hYpos)]
    have : 4 * Y * (1 / (2 ^ 2 * Y)) = 1 := by field_simp [ne_of_gt hYpos]; ring
    rw [this]
  have hF_at_Tmax : Ffun (4 * Y * (sind Tmax) ^ 2) u = Ffun 2 u := by
    have h1 : sind Tmax = Real.sqrt (2 / (4 * Y)) := by
      unfold Tmax sind arcsind deg
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      rw [show Real.arcsin (Real.sqrt (2 / (4 * Y))) * 180 / Real.pi * Real.pi / 180 =
        Real.arcsin (Real.sqrt (2 / (4 * Y))) by field_simp [hpi]]
      apply Real.sin_arcsin (by have := Real.sqrt_nonneg (2 / (4 * Y)); linarith)
      have hsq : 2 / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [Y]; linarith
      have := Real.sqrt_le_sqrt hsq; rw [hsqrt_quarter] at this; linarith
    rw [h1, Real.sq_sqrt (by positivity)]
    have : 4 * Y * (2 / (4 * Y)) = 2 := by field_simp [ne_of_gt hYpos]
    rw [this]
  have hF_at_U : Ffun (4 * Y * (sind U) ^ 2) u = Ffun ((2 + u) * u ^ 2) u := by
    have h1 : sind U = u / 2 := by
      unfold U sind arcsind deg
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
      exact Real.sin_arcsin (by linarith) (by linarith)
    rw [h1]; dsimp only [Y]; ring_nf
  have hU_b := arcsind_half_bounds hu0 hu1
  have hF_conc := concave_Ffun_of_T hu0 hu1
  -- Split into U ≤ T (eq:W9) and T ≤ U (eq:W10)!
  by_cases hUT : U ≤ T
  · -- Case U ≤ T: reduce gPlus s + Mfun t - 8(w - u) to max of W9a and W9b!
    have hs_le : gPlus s ≤ gPlus U :=
      gPlus_monotone_Icc ⟨le_min (by linarith) hU_b.1, le_trans (min_le_right _ _) hU_b.2⟩ hU_b (min_le_right _ _)
    have hW9_red : Mfun t - 8 * (w - u) ≤ max (Mfun U) (gFun T - 16 * sind T + 8 * u) := by
      by_cases hw_big : 2 * sind T ≤ w
      · apply le_trans _ (le_max_right _ _)
        have hm := Mfun_monotone_Icc ⟨le_min (by dsimp only [r]; linarith) (arcsind_half_bounds hw0 hw1).1,
          le_trans ht_le_T hT_le30⟩ ⟨by linarith, hT_le30⟩ ht_le_T
        rw [Mfun_eq_gFun_of_ge_16 (le_of_lt hT_ge16) hT_le30] at hm
        linarith
      · push Not at hw_big
        have hM_le : Mfun t ≤ Mfun (arcsind (w / 2)) :=
          Mfun_monotone_Icc ⟨le_min (by dsimp only [r]; linarith) (arcsind_half_bounds hw0 hw1).1,
            le_trans (min_le_right _ _) (arcsind_half_bounds hw0 hw1).2⟩
            (arcsind_half_bounds hw0 hw1) (min_le_right _ _)
        -- Convexity of v ↦ Mfun (arcsind (v / 2)) - 8 (v - u) on [u, 2 sind T]:
        have h2s_le1 : 2 * sind T ≤ 1 := by
          rw [hsT]
          have hsq : x / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have := Real.sqrt_le_sqrt hsq; rw [hsqrt_quarter] at this; linarith
        have h2s_ge_u : u ≤ 2 * sind T := by
          have : u / 2 = sind U := by
            unfold U sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
            exact (Real.sin_arcsin (by linarith) (by linarith)).symm
          have hsm : sind U ≤ sind T := by
            unfold sind
            exact sin_monotone_Icc (by linarith [deg_nonneg hU_b.1, Real.pi_pos])
              (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hUT])
          linarith
        have hconv_w : ConvexOn ℝ (Set.Icc u (2 * sind T)) (fun v => Mfun (arcsind (v / 2)) - 8 * (v - u)) := by
          refine ⟨convex_Icc _ _, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
          have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
          have hb01 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
          have h1 := arcsind_half_convex_Icc.2 ha01 hb01 ht₁ ht₂ ht12
          have hax := arcsind_half_bounds ha01.1 ha01.2
          have hay := arcsind_half_bounds hb01.1 hb01.2
          have hmid01 := convex_Icc (0 : ℝ) 1 ha01 hb01 ht₁ ht₂ ht12
          have ham := arcsind_half_bounds hmid01.1 hmid01.2
          have hlin := convex_Icc (0 : ℝ) 30 hax hay ht₁ ht₂ ht12
          have hm1 : Mfun (arcsind ((t₁ • a + t₂ • b) / 2)) ≤
              t₁ • Mfun (arcsind (a / 2)) + t₂ • Mfun (arcsind (b / 2)) :=
            le_trans (Mfun_monotone_Icc ham hlin h1) (Mfun_convex_Icc.2 hax hay ht₁ ht₂ ht12)
          simp only [smul_eq_mul] at hm1 ⊢
          have hlin : t₁ * (8 * (a - u)) + t₂ * (8 * (b - u)) = 8 * (t₁ * a + t₂ * b - u) := by
            linear_combination (-8 * u) * ht12
          linarith
        -- Evaluate convex function at endpoints u and 2 sind T:
        have hconc_neg : ConcaveOn ℝ (Set.Icc u (2 * sind T))
            (fun v => -(Mfun (arcsind (v / 2)) - 8 * (v - u))) := hconv_w.neg
        have hend1 : -max (Mfun U) (gFun T - 16 * sind T + 8 * u) ≤ -(Mfun (arcsind (u / 2)) - 8 * (u - u)) := by
          have := le_max_left (Mfun U) (gFun T - 16 * sind T + 8 * u); linarith
        have hend2 : -max (Mfun U) (gFun T - 16 * sind T + 8 * u) ≤
            -(Mfun (arcsind (2 * sind T / 2)) - 8 * (2 * sind T - u)) := by
          have hT_arc : arcsind (2 * sind T / 2) = T := by
            rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
            unfold arcsind sind deg
            rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos, hT_ge16]) (by nlinarith only [Real.pi_pos, hT_le30])]
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
          rw [hT_arc, Mfun_eq_gFun_of_ge_16 (le_of_lt hT_ge16) hT_le30]
          have := le_max_right (Mfun U) (gFun T - 16 * sind T + 8 * u); linarith
        have hval := concaveOn_ge_of_endpoints hconc_neg ⟨huw, le_of_lt hw_big⟩ hend1 hend2
        linarith
    -- Now prove both W9a and W9b are ≤ Ffun (4 Y sin^2 T) u by concavity in T on [max Tmin U, Tmax]!
    set Tlo := max Tmin U
    have hTlo_ge16 : 16 ≤ Tlo := le_trans hTmin_ge16 (le_max_left _ _)
    have hTlo_le_T : Tlo ≤ T := max_le hTmin_le_T hUT
    have hTlo_le_Tmax : Tlo ≤ Tmax := le_trans hTlo_le_T hT_le_Tmax
    have hW9_at_Tmax : gPlus U + Mfun U ≤ Ffun 2 u ∧
        gPlus U + gFun Tmax - 16 * sind Tmax + 8 * u ≤ Ffun 2 u := by
      have h45 := endpoint_x2 hu0 hu1
      have hgU : gPlus U ≤ 45 * u := gPlus_arcsind_half_le_45_mul hu0 hu1
      have hMU : Mfun U ≤ 45 := Mfun_le_45 hU_b.1 hU_b.2
      have hgT : gFun Tmax ≤ 45 := by
        have h1 := gFun_monotone_Icc ⟨by linarith, hTmax_le30⟩ ⟨by norm_num, le_rfl⟩ hTmax_le30
        rw [gFun_thirty] at h1; exact h1
      have h2s_ge_u : u ≤ 2 * sind Tmax := by
        have h1 : u / 2 = sind U := by
          unfold U sind arcsind deg
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
          exact (Real.sin_arcsin (by linarith) (by linarith)).symm
        have hm : sind U ≤ sind Tmax := by
          unfold sind
          have hU_le_Tmax : U ≤ Tmax := le_trans (le_max_right Tmin U) hTlo_le_Tmax
          exact sin_monotone_Icc (by linarith [deg_nonneg hU_b.1, Real.pi_pos])
            (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hU_le_Tmax])
        linarith
      exact ⟨by linarith, by linarith⟩
    have hW9_at_Tlo : gPlus U + Mfun U ≤ Ffun (4 * Y * (sind Tlo) ^ 2) u ∧
        gPlus U + gFun Tlo - 16 * sind Tlo + 8 * u ≤ Ffun (4 * Y * (sind Tlo) ^ 2) u := by
      by_cases hTU : Tmin ≤ U
      · -- Tlo = U, so we are at endpoint T = U!
        have hTlo_eq : Tlo = U := max_eq_right hTU
        rw [hTlo_eq, hF_at_U]
        have hU16 : 16 ≤ U := le_trans hTmin_ge16 hTU
        have hu_ge_u0 : (Real.sqrt 5 - 1) / 2 ≤ u := by
          -- Tmin ≤ U means 1 / (2 √(2+u)) ≤ u / 2, i.e., 1 ≤ u^2 (2 + u) = (2 + u) u^2!
          have hsin_le : sind Tmin ≤ sind U := by
            unfold sind
            exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ Tmin), Real.pi_pos])
              (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hTU])
          have h1 : sind Tmin = 1 / (2 * Real.sqrt Y) := by
            unfold Tmin sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (1 / (2 * Real.sqrt Y)) * 180 / Real.pi * Real.pi / 180 =
              Real.arcsin (1 / (2 * Real.sqrt Y)) by field_simp [hpi]]
            apply Real.sin_arcsin
            · have : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Y) := by positivity
              linarith
            · rw [div_le_one (by positivity)]
              have : 1 ≤ Real.sqrt Y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [Y]; linarith)
              linarith
          have h2 : sind U = u / 2 := by
            unfold U sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
            exact Real.sin_arcsin (by linarith) (by linarith)
          rw [h1, h2] at hsin_le
          have hprod : 1 ≤ (2 + u) * u ^ 2 := by
            have h3 : 1 ≤ u * Real.sqrt Y := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hsin_le; linarith
            have hsq : 1 ≤ (u * Real.sqrt Y) ^ 2 := by nlinarith only [h3]
            rw [mul_pow, Real.sq_sqrt (le_of_lt hYpos)] at hsq; dsimp only [Y] at hsq; linarith
          set u0 := (Real.sqrt 5 - 1) / 2
          have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith [sqrt5_gt]
          have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          have hprod0 : (2 + u0) * u0 ^ 2 = 1 := by dsimp only [u0]; nlinarith only [hsq5]
          by_contra hlt; push Not at hlt
          have hu2 : u ^ 2 < u0 ^ 2 := by nlinarith only [hlt, hu0, hu0_pos]
          have : (2 + u) * u ^ 2 < (2 + u0) * u0 ^ 2 := by nlinarith only [hlt, hu2, hu0]
          linarith
        have hu_le_85 : u ≤ 0.85 := by
          -- U ≤ Tmax means u / 2 ≤ √(2 / (4 Y)), so (2 + u) u^2 ≤ 2!
          have hsin_le : sind U ≤ sind Tmax := by
            unfold sind
            have hU_le_Tmax : U ≤ Tmax := le_trans (le_max_right Tmin U) hTlo_le_Tmax
            exact sin_monotone_Icc (by linarith [deg_nonneg hU_b.1, Real.pi_pos])
              (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hU_le_Tmax])
          have h2 : sind U = u / 2 := by
            unfold U sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
            exact Real.sin_arcsin (by linarith) (by linarith)
          have h3 : sind Tmax = Real.sqrt (2 / (4 * Y)) := by
            unfold Tmax sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (Real.sqrt (2 / (4 * Y))) * 180 / Real.pi * Real.pi / 180 =
              Real.arcsin (Real.sqrt (2 / (4 * Y))) by field_simp [hpi]]
            apply Real.sin_arcsin (by have := Real.sqrt_nonneg (2 / (4 * Y)); linarith)
            have hsq : 2 / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [Y]; linarith
            have := Real.sqrt_le_sqrt hsq; rw [hsqrt_quarter] at this; linarith
          rw [h2, h3] at hsin_le
          have hsq : (u / 2) ^ 2 ≤ 2 / (4 * Y) := by
            have := pow_le_pow_left₀ (by linarith) hsin_le 2
            rw [Real.sq_sqrt (by positivity)] at this; exact this
          have hprod : (2 + u) * u ^ 2 ≤ 2 := by
            rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)] at hsq
            dsimp only [Y] at hsq; linarith
          by_contra hgt; push Not at hgt
          have : (2 + 0.85) * (0.85 : ℝ) ^ 2 < (2 + u) * u ^ 2 := by nlinarith only [hgt]
          norm_num at this; linarith
        have hend := endpoint_T_eq_U hu_ge_u0 hu_le_85
        have hM_eq : Mfun U = gFun U := Mfun_eq_gFun_of_ge_16 hU16 hU_b.2
        have hgU_eq : gPlus U = gFun U := max_eq_right (le_of_lt (lt_trans (by norm_num)
          (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by linarith, hU_b.2⟩ hU16))))
        have hsU : sind U = u / 2 := by
          unfold U sind arcsind deg
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
          exact Real.sin_arcsin (by linarith) (by linarith)
        rw [hM_eq, hgU_eq, hsU]
        exact ⟨by linarith, by linarith⟩
      · -- U < Tmin, so Tlo = Tmin and u ≤ u0!
        push Not at hTU
        have hTlo_eq : Tlo = Tmin := max_eq_left (le_of_lt hTU)
        rw [hTlo_eq, hF_at_Tmin]
        have hu_le_u0 : u ≤ (Real.sqrt 5 - 1) / 2 := by
          have hsin_le : sind U ≤ sind Tmin := by
            unfold sind
            exact sin_monotone_Icc (by linarith [deg_nonneg hU_b.1, Real.pi_pos])
              (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hTU])
          have h1 : sind Tmin = 1 / (2 * Real.sqrt Y) := by
            unfold Tmin sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (1 / (2 * Real.sqrt Y)) * 180 / Real.pi * Real.pi / 180 =
              Real.arcsin (1 / (2 * Real.sqrt Y)) by field_simp [hpi]]
            apply Real.sin_arcsin
            · have : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Y) := by positivity
              linarith
            · rw [div_le_one (by positivity)]
              have : 1 ≤ Real.sqrt Y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [Y]; linarith)
              linarith
          have h2 : sind U = u / 2 := by
            unfold U sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
            exact Real.sin_arcsin (by linarith) (by linarith)
          rw [h1, h2] at hsin_le
          have hprod : (2 + u) * u ^ 2 ≤ 1 := by
            have h3 : u * Real.sqrt Y ≤ 1 := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hsin_le; linarith
            have hsq : (u * Real.sqrt Y) ^ 2 ≤ 1 := by nlinarith only [h3, mul_nonneg hu0 (Real.sqrt_nonneg Y)]
            rw [mul_pow, Real.sq_sqrt (le_of_lt hYpos)] at hsq; dsimp only [Y] at hsq; linarith
          set u0 := (Real.sqrt 5 - 1) / 2
          have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith [sqrt5_gt]
          have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          have hprod0 : (2 + u0) * u0 ^ 2 = 1 := by dsimp only [u0]; nlinarith only [hsq5]
          by_contra hgt; push Not at hgt
          have hu2 : u0 ^ 2 < u ^ 2 := by nlinarith only [hgt, hu0_pos]
          have : (2 + u0) * u0 ^ 2 < (2 + u) * u ^ 2 := by nlinarith only [hgt, hu2, hu0_pos]
          linarith
        exact endpoint_x1_left hu0 hu_le_u0
    -- Interpolate W9a and W9b on [Tlo, Tmax] ⊆ [16, 30]:
    have hI : Set.Icc Tlo Tmax ⊆ Set.Icc (16 : ℝ) 30 := Set.Icc_subset_Icc hTlo_ge16 hTmax_le30
    have hconc1 : ConcaveOn ℝ (Set.Icc Tlo Tmax)
        (fun V => Ffun (4 * Y * (sind V) ^ 2) u - (gPlus U + Mfun U)) := by
      have hf := hF_conc.subset hI (convex_Icc _ _)
      refine ⟨convex_Icc _ _, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have hA := hf.2 ha hb ht₁ ht₂ ht12
      simp only [smul_eq_mul] at hA ⊢
      have hlin : t₁ * (gPlus U + Mfun U) + t₂ * (gPlus U + Mfun U) = gPlus U + Mfun U := by
        linear_combination (gPlus U + Mfun U) * ht12
      linarith
    have hconc2 : ConcaveOn ℝ (Set.Icc Tlo Tmax)
        (fun V => Ffun (4 * Y * (sind V) ^ 2) u - (gPlus U + gFun V - 16 * sind V + 8 * u)) := by
      have hc := (gFun_sub_16_sind_mono_convex.2).subset hI (convex_Icc _ _)
      have hf := hF_conc.subset hI (convex_Icc _ _)
      refine ⟨convex_Icc _ _, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have hA := hf.2 ha hb ht₁ ht₂ ht12
      have hB := hc.2 ha hb ht₁ ht₂ ht12
      simp only [smul_eq_mul] at hA hB ⊢
      have hlin : t₁ * (gPlus U + 8 * u) + t₂ * (gPlus U + 8 * u) = gPlus U + 8 * u := by
        linear_combination (gPlus U + 8 * u) * ht12
      linarith
    have hb1 : 0 ≤ Ffun (4 * Y * (sind T) ^ 2) u - (gPlus U + Mfun U) :=
      concaveOn_ge_of_endpoints (f := fun V => Ffun (4 * Y * (sind V) ^ 2) u - (gPlus U + Mfun U))
        hconc1 ⟨hTlo_le_T, hT_le_Tmax⟩
        (by linarith [hW9_at_Tlo.1]) (by rw [hF_at_Tmax]; linarith [hW9_at_Tmax.1])
    have hb2 : 0 ≤ Ffun (4 * Y * (sind T) ^ 2) u - (gPlus U + gFun T - 16 * sind T + 8 * u) :=
      concaveOn_ge_of_endpoints (f := fun V => Ffun (4 * Y * (sind V) ^ 2) u - (gPlus U + gFun V - 16 * sind V + 8 * u))
        hconc2 ⟨hTlo_le_T, hT_le_Tmax⟩
        (by linarith [hW9_at_Tlo.2]) (by rw [hF_at_Tmax]; linarith [hW9_at_Tmax.2])
    rw [← hx_eq_T] at hb1 hb2
    have hmax_le : max (Mfun U) (gFun T - 16 * sind T + 8 * u) ≤ Ffun x u - gPlus U :=
      max_le (by linarith) (by linarith)
    linarith
  · -- Case T < U: drop 8(w - u) ≥ 0 and prove gPlus s + Mfun t ≤ Ffun x u via (eq:W10)!
    push Not at hUT
    have hW10_red : gPlus s + Mfun t ≤ max (2 * gFun T) (gPlus U + Mfun (2 * T - U)) := by
      by_cases hsT_le : s ≤ T
      · apply le_trans _ (le_max_left _ _)
        have hgs : gPlus s ≤ gPlus T :=
          gPlus_monotone_Icc ⟨le_min (by linarith) hU_b.1, le_trans hsT_le hT_le30⟩ ⟨by linarith, hT_le30⟩ hsT_le
        have hmt : Mfun t ≤ Mfun T :=
          Mfun_monotone_Icc ⟨le_min (by dsimp only [r]; linarith) (arcsind_half_bounds hw0 hw1).1,
            le_trans ht_le_T hT_le30⟩ ⟨by linarith, hT_le30⟩ ht_le_T
        have hgT_pos : 0 < gFun T := lt_trans (by norm_num)
          (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by linarith, hT_le30⟩ (le_of_lt hT_ge16)))
        rw [show gPlus T = gFun T from max_eq_right (le_of_lt hgT_pos)] at hgs
        rw [Mfun_eq_gFun_of_ge_16 (le_of_lt hT_ge16) hT_le30] at hmt
        linarith
      · push Not at hsT_le
        have hs_le_U : s ≤ U := min_le_right _ _
        have ht_le_2Ts : t ≤ 2 * T - s := by linarith
        have hmt : Mfun t ≤ Mfun (2 * T - s) :=
          Mfun_monotone_Icc ⟨le_min (by dsimp only [r]; linarith) (arcsind_half_bounds hw0 hw1).1,
            le_trans ht_le_T hT_le30⟩ ⟨by linarith [hU_b.2], by linarith⟩ ht_le_2Ts
        -- Convexity of v ↦ gPlus v + Mfun (2 T - v) on [T, U]:
        have hconv_s : ConvexOn ℝ (Set.Icc T U) (fun v => gPlus v + Mfun (2 * T - v)) := by
          refine ⟨convex_Icc _ _, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
          have hg : gPlus (t₁ • a + t₂ • b) ≤ t₁ • gPlus a + t₂ • gPlus b :=
            gPlus_convex_Icc.2
              ⟨by linarith [ha.1], by linarith [ha.2, hU_b.2]⟩
              ⟨by linarith [hb.1], by linarith [hb.2, hU_b.2]⟩ ht₁ ht₂ ht12
          have hm : Mfun (t₁ • (2 * T - a) + t₂ • (2 * T - b)) ≤
              t₁ • Mfun (2 * T - a) + t₂ • Mfun (2 * T - b) :=
            Mfun_convex_Icc.2
              ⟨by linarith [ha.2, hU_b.2, hT_ge16], by linarith [ha.1, hT_le30]⟩
              ⟨by linarith [hb.2, hU_b.2, hT_ge16], by linarith [hb.1, hT_le30]⟩ ht₁ ht₂ ht12
          have hcomb : t₁ • (2 * T - a) + t₂ • (2 * T - b) = 2 * T - (t₁ • a + t₂ • b) := by
            simp only [smul_eq_mul]; linear_combination (2 * T) * ht12
          rw [hcomb] at hm
          simp only [smul_eq_mul] at hg hm ⊢; linarith
        have hend1 : -max (2 * gFun T) (gPlus U + Mfun (2 * T - U)) ≤ -(gPlus T + Mfun (2 * T - T)) := by
          rw [show 2 * T - T = T by ring]
          have hgT_pos : 0 < gFun T := lt_trans (by norm_num)
            (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by linarith, hT_le30⟩ (le_of_lt hT_ge16)))
          rw [show gPlus T = gFun T from max_eq_right (le_of_lt hgT_pos),
            Mfun_eq_gFun_of_ge_16 (le_of_lt hT_ge16) hT_le30]
          have := le_max_left (2 * gFun T) (gPlus U + Mfun (2 * T - U)); linarith
        have hend2 : -max (2 * gFun T) (gPlus U + Mfun (2 * T - U)) ≤ -(gPlus U + Mfun (2 * T - U)) := by
          have := le_max_right (2 * gFun T) (gPlus U + Mfun (2 * T - U)); linarith
        have hval := concaveOn_ge_of_endpoints hconv_s.neg ⟨le_of_lt hsT_le, hs_le_U⟩ hend1 hend2
        simp only [Pi.neg_apply] at hval
        linarith
    -- Now interpolate W10a and W10b on [Tmin, min Tmax U] ⊆ [16, 30]!
    set Thi := min Tmax U
    have hTmin_le_Thi : Tmin ≤ Thi := le_min (le_trans hTmin_le_T hT_le_Tmax) (le_trans hTmin_le_T (le_of_lt hUT))
    have hT_le_Thi : T ≤ Thi := le_min hT_le_Tmax (le_of_lt hUT)
    have hThi_le30 : Thi ≤ 30 := le_trans (min_le_left _ _) hTmax_le30
    -- Left endpoint Tmin (x = 1): here Tmin < U so u ≥ u0!
    have hu_ge_u0 : (Real.sqrt 5 - 1) / 2 ≤ u := by
      have hsin_le : sind Tmin ≤ sind U := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ Tmin), Real.pi_pos])
          (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hTmin_le_T, hUT])
      have h1 : sind Tmin = 1 / (2 * Real.sqrt Y) := by
        unfold Tmin sind arcsind deg
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        rw [show Real.arcsin (1 / (2 * Real.sqrt Y)) * 180 / Real.pi * Real.pi / 180 =
          Real.arcsin (1 / (2 * Real.sqrt Y)) by field_simp [hpi]]
        apply Real.sin_arcsin
        · have : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Y) := by positivity
          linarith
        · rw [div_le_one (by positivity)]
          have : 1 ≤ Real.sqrt Y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [Y]; linarith)
          linarith
      have h2 : sind U = u / 2 := by
        unfold U sind arcsind deg
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
        exact Real.sin_arcsin (by linarith) (by linarith)
      rw [h1, h2] at hsin_le
      have hprod : 1 ≤ (2 + u) * u ^ 2 := by
        have h3 : 1 ≤ u * Real.sqrt Y := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hsin_le; linarith
        have hsq : 1 ≤ (u * Real.sqrt Y) ^ 2 := by nlinarith only [h3]
        rw [mul_pow, Real.sq_sqrt (le_of_lt hYpos)] at hsq; dsimp only [Y] at hsq; linarith
      set u0 := (Real.sqrt 5 - 1) / 2
      have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith [sqrt5_gt]
      have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hprod0 : (2 + u0) * u0 ^ 2 = 1 := by dsimp only [u0]; nlinarith only [hsq5]
      by_contra hlt; push Not at hlt
      have hu2 : u ^ 2 < u0 ^ 2 := by nlinarith only [hlt, hu0, hu0_pos]
      have : (2 + u) * u ^ 2 < (2 + u0) * u0 ^ 2 := by nlinarith only [hlt, hu2, hu0]
      linarith
    have hW10_at_Tmin : 2 * gFun Tmin ≤ Ffun 1 u ∧ gPlus U + Mfun (2 * Tmin - U) ≤ Ffun 1 u :=
      endpoint_x1_right hu_ge_u0 hu1
    have hW10_at_Thi : 2 * gFun Thi ≤ Ffun (4 * Y * (sind Thi) ^ 2) u ∧
        gPlus U + Mfun (2 * Thi - U) ≤ Ffun (4 * Y * (sind Thi) ^ 2) u := by
      by_cases hTUmax : Tmax ≤ U
      · -- Thi = Tmax (x = 2):
        have hThi_eq : Thi = Tmax := min_eq_left hTUmax
        rw [hThi_eq, hF_at_Tmax]
        have h45 := endpoint_x2 hu0 hu1
        have hgU : gPlus U ≤ 45 * u := gPlus_arcsind_half_le_45_mul hu0 hu1
        have hgT : gFun Tmax ≤ gPlus U :=
          le_trans (gFun_monotone_Icc ⟨by linarith, hTmax_le30⟩ hU_b hTUmax) (le_max_right _ _)
        have hgT45 : gFun Tmax ≤ 45 := by
          have h1 := gFun_monotone_Icc ⟨by linarith, hTmax_le30⟩ ⟨by norm_num, le_rfl⟩ hTmax_le30
          rw [gFun_thirty] at h1; exact h1
        have hM45 : Mfun (2 * Tmax - U) ≤ 45 :=
          Mfun_le_45 (by linarith [hU_b.2, hTmin_ge16, hTmin_le_T, hT_le_Tmax]) (by linarith [hTmax_le30, hTUmax])
        exact ⟨by linarith, by linarith⟩
      · -- Thi = U (endpoint T = U!):
        push Not at hTUmax
        have hThi_eq : Thi = U := min_eq_right (le_of_lt hTUmax)
        rw [hThi_eq, hF_at_U, show 2 * U - U = U by ring]
        have hu_le_85 : u ≤ 0.85 := by
          have hsin_le : sind U ≤ sind Tmax := by
            unfold sind
            exact sin_monotone_Icc (by linarith [deg_nonneg hU_b.1, Real.pi_pos])
              (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, hTUmax])
          have h2 : sind U = u / 2 := by
            unfold U sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
            exact Real.sin_arcsin (by linarith) (by linarith)
          have h3 : sind Tmax = Real.sqrt (2 / (4 * Y)) := by
            unfold Tmax sind arcsind deg
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            rw [show Real.arcsin (Real.sqrt (2 / (4 * Y))) * 180 / Real.pi * Real.pi / 180 =
              Real.arcsin (Real.sqrt (2 / (4 * Y))) by field_simp [hpi]]
            apply Real.sin_arcsin (by have := Real.sqrt_nonneg (2 / (4 * Y)); linarith)
            have hsq : 2 / (4 * Y) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [Y]; linarith
            have := Real.sqrt_le_sqrt hsq; rw [hsqrt_quarter] at this; linarith
          rw [h2, h3] at hsin_le
          have hsq : (u / 2) ^ 2 ≤ 2 / (4 * Y) := by
            have := pow_le_pow_left₀ (by linarith) hsin_le 2
            rw [Real.sq_sqrt (by positivity)] at this; exact this
          have hprod : (2 + u) * u ^ 2 ≤ 2 := by
            rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)] at hsq
            dsimp only [Y] at hsq; linarith
          by_contra hgt; push Not at hgt
          have : (2 + 0.85) * (0.85 : ℝ) ^ 2 < (2 + u) * u ^ 2 := by nlinarith only [hgt]
          norm_num at this; linarith
        have hend := endpoint_T_eq_U hu_ge_u0 hu_le_85
        have hU16 : 16 ≤ U := by linarith
        have hgU_pos : 0 < gFun U := lt_trans (by norm_num)
          (lt_of_lt_of_le gFun_16_gt_10 (gFun_monotone_Icc ⟨by norm_num, by norm_num⟩ ⟨by linarith, hU_b.2⟩ hU16))
        rw [show gPlus U = gFun U from max_eq_right (le_of_lt hgU_pos),
          Mfun_eq_gFun_of_ge_16 hU16 hU_b.2]
        exact ⟨hend, by linarith⟩
    -- Interpolate W10a and W10b on [Tmin, Thi] ⊆ [16, 30]:
    have hI : Set.Icc Tmin Thi ⊆ Set.Icc (16 : ℝ) 30 := Set.Icc_subset_Icc hTmin_ge16 hThi_le30
    have hconc1 : ConcaveOn ℝ (Set.Icc Tmin Thi)
        (fun V => Ffun (4 * Y * (sind V) ^ 2) u - 2 * gFun V) := by
      have hf := hF_conc.subset hI (convex_Icc _ _)
      have hI0 : Set.Icc Tmin Thi ⊆ Set.Icc (0 : ℝ) 30 :=
        Set.Icc_subset_Icc (by linarith [hTmin_ge16]) hThi_le30
      have hg := gFun_convex_Icc.subset hI0 (convex_Icc _ _)
      refine ⟨convex_Icc _ _, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have hA := hf.2 ha hb ht₁ ht₂ ht12
      have hB := hg.2 ha hb ht₁ ht₂ ht12
      simp only [smul_eq_mul] at hA hB ⊢
      linarith
    have hconc2 : ConcaveOn ℝ (Set.Icc Tmin Thi)
        (fun V => Ffun (4 * Y * (sind V) ^ 2) u - (gPlus U + Mfun (2 * V - U))) := by
      have hf := hF_conc.subset hI (convex_Icc _ _)
      refine ⟨convex_Icc _ _, fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
      have hA := hf.2 ha hb ht₁ ht₂ ht12
      have hM : Mfun (t₁ • (2 * a - U) + t₂ • (2 * b - U)) ≤
          t₁ • Mfun (2 * a - U) + t₂ • Mfun (2 * b - U) :=
        Mfun_convex_Icc.2
          ⟨by linarith [ha.1, hTmin_ge16, hU_b.2], by linarith [ha.2, min_le_right Tmax U, hU_b.2]⟩
          ⟨by linarith [hb.1, hTmin_ge16, hU_b.2], by linarith [hb.2, min_le_right Tmax U, hU_b.2]⟩ ht₁ ht₂ ht12
      have hcomb : t₁ • (2 * a - U) + t₂ • (2 * b - U) = 2 * (t₁ • a + t₂ • b) - U := by
        simp only [smul_eq_mul]; linear_combination -U * ht12
      rw [hcomb] at hM
      simp only [smul_eq_mul] at hA hM ⊢
      have hlin : t₁ * gPlus U + t₂ * gPlus U = gPlus U := by linear_combination gPlus U * ht12
      linarith
    have hb1 : 0 ≤ Ffun (4 * Y * (sind T) ^ 2) u - 2 * gFun T :=
      concaveOn_ge_of_endpoints (f := fun V => Ffun (4 * Y * (sind V) ^ 2) u - 2 * gFun V)
        hconc1 ⟨hTmin_le_T, hT_le_Thi⟩
        (by rw [hF_at_Tmin]; linarith [hW10_at_Tmin.1]) (by linarith [hW10_at_Thi.1])
    have hb2 : 0 ≤ Ffun (4 * Y * (sind T) ^ 2) u - (gPlus U + Mfun (2 * T - U)) :=
      concaveOn_ge_of_endpoints (f := fun V => Ffun (4 * Y * (sind V) ^ 2) u - (gPlus U + Mfun (2 * V - U)))
        hconc2 ⟨hTmin_le_T, hT_le_Thi⟩
        (by rw [hF_at_Tmin]; linarith [hW10_at_Tmin.2]) (by linarith [hW10_at_Thi.2])
    rw [← hx_eq_T] at hb1 hb2
    have hmax_le : max (2 * gFun T) (gPlus U + Mfun (2 * T - U)) ≤ Ffun x u :=
      max_le (by linarith) (by linarith)
    linarith

/-! ### Unified Lemma 3.2 (`facebound`) — abstract and geometric forms -/

/-- Ordered abstract Lemma 3.2 (`facebound`): `1 ≤ x ≤ y ≤ z < 4`, `30 < α`, `γ < 120`. -/
theorem facebound_ordered {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz4 : z < 4)
    (hh : 0 < heronExpr x y z) (hα30 : 30 < angTri x y z) (hγ120 : angTri z x y < 120)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  by_cases hobt : x + y ≤ z
  · by_cases hy2 : y ≤ 2
    · exact facebound_obtuse_le2 hx1 hxy hy2 hobt hh hγ120 hq0 hq1 hq2
    · push Not at hy2
      exact facebound_obtuse_ge2 hx1 hxy (le_of_lt hy2) hz4 hobt hh hα30 hγ120 hq0 hq1 hq2
  · push Not at hobt
    by_cases hy2 : y ≤ 2
    · exact facebound_nonobtuse_le2 hx1 hxy hy2 hyz (le_of_lt hobt) hh hq0 hq1 hq2
    · push Not at hy2
      by_cases hx2 : 2 ≤ x
      · exact facebound_nonobtuse_ge2_xge2 hx2 hxy hyz hz4 (le_of_lt hobt) hh hα30 hq0 hq1 hq2
      · push Not at hx2
        exact facebound_nonobtuse_ge2_xle2 hx1 (le_of_lt hx2) (le_of_lt hy2) hyz hz4 (le_of_lt hobt)
          hh hα30 hq0 hq1 hq2

/-- Symmetric abstract Lemma 3.2 (`facebound`) without ordering assumption on `(x, y, z)`. -/
theorem facebound_abstract {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) (hx4 : x < 4) (hy4 : y < 4) (hz4 : z < 4)
    (hh : 0 < heronExpr x y z)
    (hα30 : 30 < angTri x y z) (hβ30 : 30 < angTri y z x) (hγ30 : 30 < angTri z x y)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  have hsum := angTri_sum_eq_180 (by linarith) (by linarith) (by linarith) hh
  have h120a : angTri x y z < 120 := by linarith
  have h120b : angTri y z x < 120 := by linarith
  have h120c : angTri z x y < 120 := by linarith
  -- Helper lemmas for cyclic shift and adjacent swap:
  have hcyc : ∀ u v w b₀ b₁ b₂ : ℝ,
      (let α := angTri v w u; let β := angTri w u v; let γ := angTri u v w
       let Q := b₁ * (60 - α) + b₂ * (60 - β) + b₀ * (60 - γ)
       let L := Q + (1 - max 0 (b₂ + b₀ - 2 * b₁)) * Hfun v +
         (1 - max 0 (b₀ + b₁ - 2 * b₂)) * Hfun w + (1 - max 0 (b₁ + b₂ - 2 * b₀)) * Hfun u
       L + pFun v α + pFun w β + pFun u γ ≤ 100 * (Btri v w u - 1)) →
      (let α := angTri u v w; let β := angTri v w u; let γ := angTri w u v
       let Q := b₀ * (60 - α) + b₁ * (60 - β) + b₂ * (60 - γ)
       let L := Q + (1 - max 0 (b₁ + b₂ - 2 * b₀)) * Hfun u +
         (1 - max 0 (b₂ + b₀ - 2 * b₁)) * Hfun v + (1 - max 0 (b₀ + b₁ - 2 * b₂)) * Hfun w
       L + pFun u α + pFun v β + pFun w γ ≤ 100 * (Btri u v w - 1)) := by
    intro u v w b₀ b₁ b₂ h; dsimp only at h ⊢; rw [Btri_cyc u v w]; linarith
  have hsw : ∀ u v w b₀ b₁ b₂ : ℝ,
      (let α := angTri v u w; let β := angTri u w v; let γ := angTri w v u
       let Q := b₁ * (60 - α) + b₀ * (60 - β) + b₂ * (60 - γ)
       let L := Q + (1 - max 0 (b₀ + b₂ - 2 * b₁)) * Hfun v +
         (1 - max 0 (b₂ + b₁ - 2 * b₀)) * Hfun u + (1 - max 0 (b₁ + b₀ - 2 * b₂)) * Hfun w
       L + pFun v α + pFun u β + pFun w γ ≤ 100 * (Btri v u w - 1)) →
      (let α := angTri u v w; let β := angTri v w u; let γ := angTri w u v
       let Q := b₀ * (60 - α) + b₁ * (60 - β) + b₂ * (60 - γ)
       let L := Q + (1 - max 0 (b₁ + b₂ - 2 * b₀)) * Hfun u +
         (1 - max 0 (b₂ + b₀ - 2 * b₁)) * Hfun v + (1 - max 0 (b₀ + b₁ - 2 * b₂)) * Hfun w
       L + pFun u α + pFun v β + pFun w γ ≤ 100 * (Btri u v w - 1)) := by
    intro u v w b₀ b₁ b₂ h; dsimp only at h ⊢
    rw [Btri_swap v u w, angTri_swap v u w, angTri_swap u w v, angTri_swap w v u] at h
    have hq0' : b₀ + b₂ - 2 * b₁ = b₂ + b₀ - 2 * b₁ := by ring
    have hq1' : b₂ + b₁ - 2 * b₀ = b₁ + b₂ - 2 * b₀ := by ring
    have hq2' : b₁ + b₀ - 2 * b₂ = b₀ + b₁ - 2 * b₂ := by ring
    rw [hq0', hq1', hq2'] at h; linarith
  have hh_yzx : 0 < heronExpr y z x := by rw [← heronExpr_cyc]; exact hh
  have hh_zxy : 0 < heronExpr z x y := by rw [heronExpr_cyc]; exact hh
  have hh_yxz : 0 < heronExpr y x z := by rw [heronExpr_swap]; exact hh
  have hh_xzy : 0 < heronExpr x z y := by rw [heronExpr_cyc, heronExpr_swap, ← heronExpr_cyc]; exact hh
  have hh_zyx : 0 < heronExpr z y x := by rw [heronExpr_swap, ← heronExpr_cyc]; exact hh
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact facebound_ordered hx1 hxy hyz hz4 hh hα30 h120c hq0 hq1 hq2
    · rcases le_total x z with hxz | hzx
      · -- x ≤ z ≤ y
        apply hcyc x y z a₀ a₁ a₂; apply hcyc y z x a₁ a₂ a₀; apply hsw z x y a₂ a₀ a₁
        exact facebound_ordered hx1 hxz hzy hy4 hh_xzy (by rw [angTri_swap]; exact hα30)
          (by rw [angTri_swap]; exact h120b) (by linarith) (by linarith) (by linarith)
      · -- z ≤ x ≤ y
        apply hcyc x y z a₀ a₁ a₂; apply hcyc y z x a₁ a₂ a₀
        exact facebound_ordered hz1 hzx hxy hy4 hh_zxy hγ30 h120b hq2 hq0 hq1
  · rcases le_total x z with hxz | hzx
    · -- y ≤ x ≤ z
      apply hsw x y z a₀ a₁ a₂
      exact facebound_ordered hy1 hyx hxz hz4 hh_yxz (by rw [angTri_swap]; exact hβ30)
        (by rw [angTri_swap]; exact h120c) (by linarith) (by linarith) (by linarith)
    · rcases le_total y z with hyz | hzy
      · -- y ≤ z ≤ x
        apply hcyc x y z a₀ a₁ a₂
        exact facebound_ordered hy1 hyz hzx hx4 hh_yzx hβ30 h120a hq1 hq2 hq0
      · -- z ≤ y ≤ x
        apply hcyc x y z a₀ a₁ a₂; apply hsw y z x a₁ a₂ a₀
        exact facebound_ordered hz1 hzy hyx hx4 hh_zyx (by rw [angTri_swap]; exact hγ30)
          (by rw [angTri_swap]; exact h120a) (by linarith) (by linarith) (by linarith)

/-- Geometric Lemma 3.2 (`facebound`): for any nondegenerate triangle `a, b, c : Pt` with all
side lengths `≥ 1` and circumradius `< 1`, and any face-admissible vertex weights `a₀, a₁, a₂`,
`L + p(bc, ∠bac) + p(ca, ∠abc) + p(ab, ∠acb) ≤ 100 * (normArea a b c - 1)`. -/
theorem facebound_geom {a b c : Pt} {a₀ a₁ a₂ : ℝ}
    (harea : cross2 a b c ≠ 0)
    (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) (hab : 1 ≤ dist a b)
    (hR : circumradius a b c < 1)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let x := distSq b c
    let y := distSq c a
    let z := distSq a b
    let α := angleDeg b a c
    let β := angleDeg a b c
    let γ := angleDeg a c b
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (normArea a b c - 1) := by
  dsimp only
  set x := distSq b c
  set y := distSq c a
  set z := distSq a b
  have hx1 : 1 ≤ x := distSq_ge_one_iff.mp hbc
  have hy1 : 1 ≤ y := distSq_ge_one_iff.mp hca
  have hz1 : 1 ≤ z := distSq_ge_one_iff.mp hab
  have hx_eq : x = (dist b c) ^ 2 := distSq_eq_dist_sq b c
  have hy_eq : y = (dist c a) ^ 2 := distSq_eq_dist_sq c a
  have hz_eq : z = (dist a b) ^ 2 := distSq_eq_dist_sq a b
  -- Connect heronExpr, Btri, angTri with triArea, normArea, angleDeg:
  have hheron_eq : heronExpr x y z = 16 * (triArea a b c) ^ 2 := by
    have h := heron_sq a b c
    have h1 : distSq b a = z := distSq_symm b a
    have h2 : distSq b c = x := rfl
    have h3 : distSq a c = y := distSq_symm a c
    rw [h1, h2, h3] at h
    have hsym : heronExpr x y z = 4 * z * x - (z + x - y) ^ 2 := by unfold heronExpr; ring
    linarith
  have hA_pos : 0 < triArea a b c := by
    unfold triArea; exact div_pos (abs_pos.mpr harea) (by norm_num)
  have hh_pos : 0 < heronExpr x y z := by rw [hheron_eq]; positivity
  have hB_eq : Btri x y z = normArea a b c := by
    unfold Btri normArea
    rw [hheron_eq, show 16 * (triArea a b c) ^ 2 = (4 * triArea a b c) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hα_eq : angTri x y z = angleDeg b a c := by
    unfold angTri angleDeg
    have hdot := two_dotAt_eq b a c
    have h1 : distSq a b = z := rfl
    have h2 : distSq a c = y := distSq_symm a c
    have h3 : distSq b c = x := rfl
    rw [h1, h2, h3] at hdot
    have hrt : Real.sqrt (y * z) = dist a b * dist a c := by
      rw [hy_eq, hz_eq, dist_comm c a, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, mul_comm]
    rw [hrt, show y + z - x = 2 * dotAt b a c by linarith]
    have hne : dist a b * dist a c ≠ 0 := by linarith [mul_pos (by linarith : 0 < dist a b) (by linarith [dist_comm c a] : 0 < dist a c)]
    congr 2; field_simp [hne]
  have hβ_eq : angTri y z x = angleDeg a b c := by
    unfold angTri angleDeg
    have hdot := two_dotAt_eq a b c
    have h1 : distSq b a = z := distSq_symm b a
    have h2 : distSq b c = x := rfl
    have h3 : distSq a c = y := distSq_symm a c
    rw [h1, h2, h3] at hdot
    have hrt : Real.sqrt (z * x) = dist b a * dist b c := by
      rw [hz_eq, hx_eq, dist_comm a b, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]
    rw [hrt, show z + x - y = 2 * dotAt a b c by linarith]
    have hne : dist b a * dist b c ≠ 0 := by linarith [mul_pos (by linarith [dist_comm a b] : 0 < dist b a) (by linarith : 0 < dist b c)]
    congr 2; field_simp [hne]
  have hγ_eq : angTri z x y = angleDeg a c b := by
    unfold angTri angleDeg
    have hdot := two_dotAt_eq a c b
    have h1 : distSq c a = y := rfl
    have h2 : distSq c b = x := distSq_symm c b
    have h3 : distSq a b = z := rfl
    rw [h1, h2, h3] at hdot
    have hrt : Real.sqrt (x * y) = dist c a * dist c b := by
      rw [hx_eq, hy_eq, dist_comm b c, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, mul_comm]
    rw [hrt, show x + y - z = 2 * dotAt a c b by linarith]
    have hne : dist c a * dist c b ≠ 0 := by linarith [mul_pos (by linarith : 0 < dist c a) (by linarith [dist_comm b c] : 0 < dist c b)]
    congr 2; field_simp [hne]
  -- Law of sines + R < 1 gives x, y, z < 4 and all angles > 30:
  have hside_lt2 : ∀ u v w : Pt, cross2 u v w ≠ 0 → 1 ≤ dist u w → circumradius u v w < 1 →
      distSq u w < 4 ∧ 30 < angleDeg u v w := by
    intro u v w hcr hd1 hRu
    have hsin := law_of_sines hcr
    have hR0 : 0 < circumradius u v w := by
      unfold circumradius triArea
      have h1 : 0 < dist u v := dist_pos.mpr (fun h => hcr (by subst h; unfold cross2; ring))
      have h2 : 0 < dist v w := dist_pos.mpr (fun h => hcr (by subst h; unfold cross2; ring))
      have h3 : 0 < dist w u := dist_pos.mpr (fun h => hcr (by subst h; unfold cross2; ring))
      have h4 : 0 < |cross2 u v w| := abs_pos.mpr hcr
      positivity
    have hs_le1 : sind (angleDeg u v w) ≤ 1 := Real.sin_le_one _
    have hd_lt2 : dist u w < 2 := by nlinarith
    have hsq4 : distSq u w < 4 := by rw [distSq_eq_dist_sq]; nlinarith [dist_nonneg (x := u) (y := w)]
    have hs_gt : (1 / 2 : ℝ) < sind (angleDeg u v w) := by nlinarith
    have h30 : 30 < angleDeg u v w := by
      by_contra hle; push Not at hle
      have hm : sind (angleDeg u v w) ≤ sind 30 := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (angleDeg_bounds u v w).1, Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      have hs30 : sind 30 = 1 / 2 := by
        unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      linarith
    exact ⟨hsq4, h30⟩
  have hcr_bac : cross2 b a c ≠ 0 := fun h => harea (by
    have h1 : cross2 a b c = -cross2 b a c := by unfold cross2; ring
    linarith)
  have hcr_acb : cross2 a c b ≠ 0 := fun h => harea (by
    have h1 : cross2 a b c = -cross2 a c b := by unfold cross2; ring
    linarith)
  have hR_bac : circumradius b a c = circumradius a b c := by
    unfold circumradius triArea
    have hc : |cross2 b a c| = |cross2 a b c| := by
      have h1 : cross2 b a c = -cross2 a b c := by unfold cross2; ring
      rw [h1, abs_neg]
    rw [hc, dist_comm b a, dist_comm a c, dist_comm c b]; ring
  have hR_acb : circumradius a c b = circumradius a b c := by
    unfold circumradius triArea
    have hc : |cross2 a c b| = |cross2 a b c| := by
      have h1 : cross2 a c b = -cross2 a b c := by unfold cross2; ring
      rw [h1, abs_neg]
    rw [hc, dist_comm a c, dist_comm c b, dist_comm b a]; ring
  have ⟨hx4, hα30⟩ := hside_lt2 b a c hcr_bac hbc (by rw [hR_bac]; exact hR)
  have ⟨hy4, hβ30⟩ := hside_lt2 a b c harea (by rw [dist_comm]; exact hca) hR
  have ⟨hz4, hγ30⟩ := hside_lt2 a c b hcr_acb hab (by rw [hR_acb]; exact hR)
  have hy4' : y < 4 := by dsimp only [y]; rw [distSq_symm]; exact hy4
  have hres := facebound_abstract hx1 hy1 hz1 hx4 hy4' hz4 hh_pos
    (by rw [hα_eq]; exact hα30) (by rw [hβ_eq]; exact hβ30) (by rw [hγ_eq]; exact hγ30)
    hq0 hq1 hq2
  dsimp only at hres
  rw [hα_eq, hβ_eq, hγ_eq, hB_eq] at hres
  exact hres

end Conjectures.ArxivProblems.TriangularMinusOneAux
