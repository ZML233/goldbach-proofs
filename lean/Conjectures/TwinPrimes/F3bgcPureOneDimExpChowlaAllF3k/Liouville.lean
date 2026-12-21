import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Sieve

/-
SPDX-License-Identifier: Apache-2.0
Transfer of the two-point bound to the Liouville and mixed correlations.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaLiouvilleSquareSieveAndTauSquaredTail proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Square
open Polynomial Finset
open scoped Classical
noncomputable section

def SmallSlopeBound (ε₀ δ₀ C₀ : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial 𝕂)),
      (∀ X : (Polynomial 𝕂), X ∈ MN ↔ X.Monic ∧ X.natDegree = N) →
    ∀ (mu : (Polynomial 𝕂) → ℤ),
      (∀ f : (Polynomial 𝕂),
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : (Polynomial 𝕂)),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : (Polynomial 𝕂) → ℂ),
      ψ 0 = 1 → (∀ u v : (Polynomial 𝕂), ψ (u + v) = ψ u * ψ v) →
      (∀ u : (Polynomial 𝕂), ‖ψ u‖ = 1) →
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₀ * (N : ℝ)))

lemma polyLcm_sq_dvd_mul_lcm {a c D₁ D₂ : (Polynomial 𝕂)}
    (ha : a ≠ 0) (hc : c ≠ 0) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) :
    let g₁ := polyGcd a (D₁ ^ 2)
    let g₂ := polyGcd c (D₂ ^ 2)
    let q₁ := D₁ ^ 2 / g₁
    let q₂ := D₂ ^ 2 / g₂
    (polyLcm D₁ D₂) ^ 2 ∣ g₁ * g₂ * polyLcm q₁ q₂ := by
  intro g₁ g₂ q₁ q₂
  have hg₁ : g₁.Monic := polyGcd_monic (Or.inl ha)
  have hg₂ : g₂.Monic := polyGcd_monic (Or.inl hc)
  have hq₁ : q₁.Monic := monic_div_of_dvd (hD₁.pow 2) hg₁ (polyGcd_dvd_right a (D₁ ^ 2))
  have hq₂ : q₂.Monic := monic_div_of_dvd (hD₂.pow 2) hg₂ (polyGcd_dvd_right c (D₂ ^ 2))
  have hD₁_eq : g₁ * q₁ = D₁ ^ 2 := poly_mul_div_of_dvd hg₁.ne_zero (polyGcd_dvd_right a (D₁ ^ 2))
  have hD₂_eq : g₂ * q₂ = D₂ ^ 2 := poly_mul_div_of_dvd hg₂.ne_zero (polyGcd_dvd_right c (D₂ ^ 2))
  let L := polyLcm q₁ q₂
  have hD1_dvd : D₁ ^ 2 ∣ g₁ * g₂ * L := by
    rw [← hD₁_eq]
    have hq1L : q₁ ∣ L := dvd_polyLcm_left hq₁.ne_zero
    obtain ⟨t, ht⟩ := hq1L
    refine ⟨g₂ * t, ?_⟩
    rw [ht]; ring
  have hD2_dvd : D₂ ^ 2 ∣ g₁ * g₂ * L := by
    rw [← hD₂_eq]
    have hq2L : q₂ ∣ L := dvd_polyLcm_right hq₂.ne_zero
    obtain ⟨t, ht⟩ := hq2L
    refine ⟨g₁ * t, ?_⟩
    rw [ht]; ring
  let g := polyGcd D₁ D₂
  let v := D₁ / g
  let w := D₂ / g
  have hg : g.Monic := polyGcd_monic (Or.inl hD₁.ne_zero)
  have hgv : g * v = D₁ := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_left D₁ D₂)
  have hgw : g * w = D₂ := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_right D₁ D₂)
  have hcop : IsCoprime (v ^ 2) (w ^ 2) := (coprime_div_polyGcd (Or.inl hD₁.ne_zero)).pow
  have hg2_dvd : g ^ 2 ∣ g₁ * g₂ * L := by
    have : g ^ 2 ∣ D₁ ^ 2 := pow_dvd_pow_of_dvd (polyGcd_dvd_left D₁ D₂) 2
    exact this.trans hD1_dvd
  obtain ⟨T, hT⟩ := hg2_dvd
  have hv2_dvd : v ^ 2 ∣ T := by
    obtain ⟨s, hs⟩ := hD1_dvd
    refine ⟨s, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne_zero)
    calc
      g ^ 2 * T = g₁ * g₂ * L := hT.symm
      _ = D₁ ^ 2 * s := hs
      _ = (g * v) ^ 2 * s := by rw [hgv]
      _ = g ^ 2 * (v ^ 2 * s) := by ring
  have hw2_dvd : w ^ 2 ∣ T := by
    obtain ⟨s, hs⟩ := hD2_dvd
    refine ⟨s, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne_zero)
    calc
      g ^ 2 * T = g₁ * g₂ * L := hT.symm
      _ = D₂ ^ 2 * s := hs
      _ = (g * w) ^ 2 * s := by rw [hgw]
      _ = g ^ 2 * (w ^ 2 * s) := by ring
  have hvw_dvd : v ^ 2 * w ^ 2 ∣ T := hcop.mul_dvd hv2_dvd hw2_dvd
  obtain ⟨s, hs⟩ := hvw_dvd
  refine ⟨s, ?_⟩
  have hM : polyLcm D₁ D₂ = g * v * w := rfl
  rw [hT, hs, hM]
  ring

lemma inner_pair_bound {ε₀ δ₀ δ₀' C₀ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀' : 0 < δ₀') (hδ₀'_le : δ₀' ≤ δ₀) (hδ₀'_lt : δ₀' ≤ 1 / 4) (hC₀ : 0 < C₀)
    (hSS : SmallSlopeBound (𝕂 := 𝕂) ε₀ δ₀ C₀)
    {N u : ℕ} (hN : 1 ≤ N) (hu : 4 * u ≤ N / 2)
    {mu : (Polynomial 𝕂) → ℤ}
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    {a b c d : (Polynomial 𝕂)}
    (ha : a ≠ 0) (hc : c ≠ 0) (hdet : a * d - c * b ≠ 0)
    (hdeg_a : (a.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hdeg_c : (c.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hrow_a : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hrow_c : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    {ψ : (Polynomial 𝕂) → ℂ} (hψ0 : ψ 0 = 1) (hψadd : ∀ x y : (Polynomial 𝕂), ψ (x + y) = ψ x * ψ y)
    (hψnorm : ∀ x : (Polynomial 𝕂), ‖ψ x‖ = 1)
    {D₁ D₂ : (Polynomial 𝕂)} (hD₁ : D₁ ∈ monicLe (𝕂 := 𝕂) u) (hD₂ : D₂ ∈ monicLe (𝕂 := 𝕂) u) :
    let m := (polyLcm D₁ D₂).natDegree
    ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D₁ ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D₁ ^ 2) : ℂ) *
          (mu ((c * X + d) / D₂ ^ 2) : ℂ))‖ ≤
      (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ))) *
        (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))) := by
  intro m
  let S := (monicDeg (𝕂 := 𝕂) N).filter (fun X => D₁ ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)
  by_cases hemp : S.Nonempty
  · obtain ⟨X₀, hX₀⟩ := hemp
    rw [Finset.mem_filter] at hX₀
    rw [mem_monicLe] at hD₁ hD₂
    let g₁ := polyGcd a (D₁ ^ 2)
    let g₂ := polyGcd c (D₂ ^ 2)
    let q₁ := D₁ ^ 2 / g₁
    let q₂ := D₂ ^ 2 / g₂
    let L := polyLcm q₁ q₂
    have hD1_2 : (D₁ ^ 2).Monic := hD₁.1.pow 2
    have hD2_2 : (D₂ ^ 2).Monic := hD₂.1.pow 2
    have hg₁ : g₁.Monic := polyGcd_monic (Or.inl ha)
    have hg₂ : g₂.Monic := polyGcd_monic (Or.inl hc)
    have hq₁ : q₁.Monic := monic_div_of_dvd hD1_2 hg₁ (polyGcd_dvd_right a (D₁ ^ 2))
    have hq₂ : q₂.Monic := monic_div_of_dvd hD2_2 hg₂ (polyGcd_dvd_right c (D₂ ^ 2))
    have hL : L.Monic := polyLcm_monic hq₁ hq₂
    have hq₁_le : q₁.natDegree ≤ 2 * D₁.natDegree := by
      have hmul : g₁ * q₁ = D₁ ^ 2 := poly_mul_div_of_dvd hg₁.ne_zero (polyGcd_dvd_right a (D₁ ^ 2))
      have h1 : g₁.natDegree + q₁.natDegree = 2 * D₁.natDegree := by
        rw [← Polynomial.natDegree_mul hg₁.ne_zero hq₁.ne_zero, hmul, Polynomial.natDegree_pow]
      omega
    have hq₂_le : q₂.natDegree ≤ 2 * D₂.natDegree := by
      have hmul : g₂ * q₂ = D₂ ^ 2 := poly_mul_div_of_dvd hg₂.ne_zero (polyGcd_dvd_right c (D₂ ^ 2))
      have h1 : g₂.natDegree + q₂.natDegree = 2 * D₂.natDegree := by
        rw [← Polynomial.natDegree_mul hg₂.ne_zero hq₂.ne_zero, hmul, Polynomial.natDegree_pow]
      omega
    have hℓ_le_4u : L.natDegree ≤ 4 * u := by
      have h1 : L.natDegree ≤ q₁.natDegree + q₂.natDegree := polyLcm_natDegree_le hq₁ hq₂
      omega
    have hℓ_lt : L.natDegree < N := by omega
    let ℓ := L.natDegree
    let N' := N - ℓ
    have hN'1 : 1 ≤ N' := by omega
    have hN'half : (N : ℝ) / 2 ≤ (N' : ℝ) := by
      have h2ℓ : 2 * ℓ ≤ N := by omega
      have h2ℓr : 2 * (ℓ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2ℓ
      have hN'r : (N' : ℝ) = (N : ℝ) - (ℓ : ℝ) := by
        exact Nat.cast_sub (by omega)
      linarith
    have hS_eq : S = (monicDeg (𝕂 := 𝕂) N).filter (fun X => L ∣ X - X₀) := by
      ext X
      simp only [S, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      rw [dvd_linear_iff_dvd_diff ha hD1_2 hX₀.2.1,
          dvd_linear_iff_dvd_diff hc hD2_2 hX₀.2.2]
      exact ⟨fun h => polyLcm_dvd hq₁.ne_zero hq₂.ne_zero h.1 h.2,
             fun h => ⟨(dvd_polyLcm_left hq₁.ne_zero).trans h,
                       (dvd_polyLcm_right hq₂.ne_zero).trans h⟩⟩
    let R₀ := X₀ %ₘ L
    let Q₀ := X₀ /ₘ L
    have hdivX₀ : R₀ + L * Q₀ = X₀ := Polynomial.modByMonic_add_div X₀ L
    have hS_img : S = (monicDeg (𝕂 := 𝕂) N').image (fun Y => L * Y + R₀) := by
      rw [hS_eq]
      exact residue_class_eq_image hL hℓ_lt hX₀.1
    have hinj : Set.InjOn (fun Y => L * Y + R₀) (monicDeg (𝕂 := 𝕂) N') := by
      intro Y₁ _ Y₂ _ heq
      exact mul_left_cancel₀ hL.ne_zero (add_right_cancel heq)
    
    have hD1_aL : D₁ ^ 2 ∣ a * L := by
      have hmul : g₁ * q₁ = D₁ ^ 2 := poly_mul_div_of_dvd hg₁.ne_zero (polyGcd_dvd_right a (D₁ ^ 2))
      rw [← hmul]
      exact mul_dvd_mul (polyGcd_dvd_left a (D₁ ^ 2)) (dvd_polyLcm_left hq₁.ne_zero)
    have hD2_cL : D₂ ^ 2 ∣ c * L := by
      have hmul : g₂ * q₂ = D₂ ^ 2 := poly_mul_div_of_dvd hg₂.ne_zero (polyGcd_dvd_right c (D₂ ^ 2))
      rw [← hmul]
      exact mul_dvd_mul (polyGcd_dvd_left c (D₂ ^ 2)) (dvd_polyLcm_right hq₂.ne_zero)
    have hD1_aR : D₁ ^ 2 ∣ a * R₀ + b := by
      have heq : a * R₀ + b = (a * X₀ + b) - (a * L) * Q₀ := by
        rw [← hdivX₀]; ring
      rw [heq]
      exact dvd_sub hX₀.2.1 (dvd_mul_of_dvd_left hD1_aL Q₀)
    have hD2_cR : D₂ ^ 2 ∣ c * R₀ + d := by
      have heq : c * R₀ + d = (c * X₀ + d) - (c * L) * Q₀ := by
        rw [← hdivX₀]; ring
      rw [heq]
      exact dvd_sub hX₀.2.2 (dvd_mul_of_dvd_left hD2_cL Q₀)
    let a' := (a * L) / D₁ ^ 2
    let b' := (a * R₀ + b) / D₁ ^ 2
    let c' := (c * L) / D₂ ^ 2
    let d' := (c * R₀ + d) / D₂ ^ 2
    have ha'_mul : D₁ ^ 2 * a' = a * L := poly_mul_div_of_dvd hD1_2.ne_zero hD1_aL
    have hb'_mul : D₁ ^ 2 * b' = a * R₀ + b := poly_mul_div_of_dvd hD1_2.ne_zero hD1_aR
    have hc'_mul : D₂ ^ 2 * c' = c * L := poly_mul_div_of_dvd hD2_2.ne_zero hD2_cL
    have hd'_mul : D₂ ^ 2 * d' = c * R₀ + d := poly_mul_div_of_dvd hD2_2.ne_zero hD2_cR
    have ha'0 : a' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha'_mul; exact mul_ne_zero ha hL.ne_zero ha'_mul.symm
    have hc'0 : c' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc'_mul; exact mul_ne_zero hc hL.ne_zero hc'_mul.symm
    have hdet' : a' * d' - c' * b' ≠ 0 := by
      intro h0
      have h1 : D₁ ^ 2 * D₂ ^ 2 * (a' * d' - c' * b') = L * (a * d - c * b) := by
        calc
          D₁ ^ 2 * D₂ ^ 2 * (a' * d' - c' * b')
            = (D₁ ^ 2 * a') * (D₂ ^ 2 * d') - (D₂ ^ 2 * c') * (D₁ ^ 2 * b') := by ring
          _ = (a * L) * (c * R₀ + d) - (c * L) * (a * R₀ + b) := by
              rw [ha'_mul, hd'_mul, hc'_mul, hb'_mul]
          _ = L * (a * d - c * b) := by ring
      rw [h0, mul_zero] at h1
      exact mul_ne_zero hL.ne_zero hdet h1.symm
    have ha'_deg_eq : 2 * D₁.natDegree + a'.natDegree = a.natDegree + ℓ := by
      have h1 := congrArg Polynomial.natDegree ha'_mul
      rw [Polynomial.natDegree_mul hD1_2.ne_zero ha'0, Polynomial.natDegree_pow,
          Polynomial.natDegree_mul ha hL.ne_zero] at h1
      exact h1
    have hc'_deg_eq : 2 * D₂.natDegree + c'.natDegree = c.natDegree + ℓ := by
      have h1 := congrArg Polynomial.natDegree hc'_mul
      rw [Polynomial.natDegree_mul hD2_2.ne_zero hc'0, Polynomial.natDegree_pow,
          Polynomial.natDegree_mul hc hL.ne_zero] at h1
      exact h1
    have ha'_small : (a'.natDegree : ℝ) ≤ ε₀ * (N' : ℝ) := by
      have h1 : a'.natDegree ≤ a.natDegree + 4 * u := by omega
      have h1r : (a'.natDegree : ℝ) ≤ (a.natDegree : ℝ) + 4 * (u : ℝ) := by exact_mod_cast h1
      exact h1r.trans (hdeg_a.trans (mul_le_mul_of_nonneg_left hN'half hε₀.le))
    have hc'_small : (c'.natDegree : ℝ) ≤ ε₀ * (N' : ℝ) := by
      have h1 : c'.natDegree ≤ c.natDegree + 4 * u := by omega
      have h1r : (c'.natDegree : ℝ) ≤ (c.natDegree : ℝ) + 4 * (u : ℝ) := by exact_mod_cast h1
      exact h1r.trans (hdeg_c.trans (mul_le_mul_of_nonneg_left hN'half hε₀.le))
    have hlin_a : ∀ Y : (Polynomial 𝕂), a * (L * Y + R₀) + b = D₁ ^ 2 * (a' * Y + b') := by
      intro Y
      calc
        a * (L * Y + R₀) + b = (a * L) * Y + (a * R₀ + b) := by ring
        _ = (D₁ ^ 2 * a') * Y + (D₁ ^ 2 * b') := by rw [ha'_mul, hb'_mul]
        _ = D₁ ^ 2 * (a' * Y + b') := by ring
    have hlin_c : ∀ Y : (Polynomial 𝕂), c * (L * Y + R₀) + d = D₂ ^ 2 * (c' * Y + d') := by
      intro Y
      calc
        c * (L * Y + R₀) + d = (c * L) * Y + (c * R₀ + d) := by ring
        _ = (D₂ ^ 2 * c') * Y + (D₂ ^ 2 * d') := by rw [hc'_mul, hd'_mul]
        _ = D₂ ^ 2 * (c' * Y + d') := by ring
    have hrow_a' : ∀ Y ∈ monicDeg (𝕂 := 𝕂) N', (a' * Y + b').Monic ∧ (a' * Y + b').natDegree = N' + a'.natDegree := by
      intro Y hY
      have hX : L * Y + R₀ ∈ monicDeg (𝕂 := 𝕂) N :=
        (monic_linear_shift_iff hL hℓ_lt (Polynomial.degree_modByMonic_lt X₀ hL)).mpr hY
      have hFX := hrow_a (L * Y + R₀) hX
      rw [hlin_a Y] at hFX
      have hm' : (a' * Y + b').Monic := monic_of_monic_mul_left hD1_2 hFX.1
      have hdeg' : 2 * D₁.natDegree + (a' * Y + b').natDegree = N + a.natDegree := by
        rw [← Polynomial.natDegree_pow D₁ 2, ← Polynomial.natDegree_mul hD1_2.ne_zero hm'.ne_zero]
        exact hFX.2
      exact ⟨hm', by omega⟩
    have hrow_c' : ∀ Y ∈ monicDeg (𝕂 := 𝕂) N', (c' * Y + d').Monic ∧ (c' * Y + d').natDegree = N' + c'.natDegree := by
      intro Y hY
      have hX : L * Y + R₀ ∈ monicDeg (𝕂 := 𝕂) N :=
        (monic_linear_shift_iff hL hℓ_lt (Polynomial.degree_modByMonic_lt X₀ hL)).mpr hY
      have hFX := hrow_c (L * Y + R₀) hX
      rw [hlin_c Y] at hFX
      have hm' : (c' * Y + d').Monic := monic_of_monic_mul_left hD2_2 hFX.1
      have hdeg' : 2 * D₂.natDegree + (c' * Y + d').natDegree = N + c.natDegree := by
        rw [← Polynomial.natDegree_pow D₂ 2, ← Polynomial.natDegree_mul hD2_2.ne_zero hm'.ne_zero]
        exact hFX.2
      exact ⟨hm', by omega⟩
    let ψ' : (Polynomial 𝕂) → ℂ := fun x => ψ (L * x)
    have hψ'0 : ψ' 0 = 1 := by simp [ψ', hψ0]
    have hψ'add : ∀ x y : (Polynomial 𝕂), ψ' (x + y) = ψ' x * ψ' y := by
      intro x y; simp only [ψ', mul_add, hψadd]
    have hψ'norm : ∀ x : (Polynomial 𝕂), ‖ψ' x‖ = 1 := fun x => hψnorm (L * x)
    have hSS_app := hSS N' hN'1 (monicDeg (𝕂 := 𝕂) N') (fun _ => mem_monicDeg) mu hmu
      a' b' c' d' ha'0 hc'0 hdet' ha'_small hc'_small hrow_a' hrow_c'
      ψ' hψ'0 hψ'add hψ'norm
    let Cphase : (Polynomial 𝕂) := L * Polynomial.X ^ N' + R₀ - Polynomial.X ^ N
    have hsum_eq :
        ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
          S.sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D₁ ^ 2) : ℂ) *
              (mu ((c * X + d) / D₂ ^ 2) : ℂ)) =
        ((Fintype.card 𝕂 : ℂ) ^ ℓ)⁻¹ * ψ Cphase *
          (((Fintype.card 𝕂 : ℂ) ^ N')⁻¹ *
            (monicDeg (𝕂 := 𝕂) N').sum (fun Y =>
              ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ))) := by
      rw [hS_img, Finset.sum_image hinj]
      have hpowN : ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ = ((Fintype.card 𝕂 : ℂ) ^ ℓ)⁻¹ * ((Fintype.card 𝕂 : ℂ) ^ N')⁻¹ := by
        have hN_eq : N = ℓ + N' := by omega
        rw [hN_eq, pow_add, mul_inv]
      rw [hpowN]
      have hpull :
          (monicDeg (𝕂 := 𝕂) N').sum (fun Y =>
            ψ (L * Y + R₀ - Polynomial.X ^ N) *
              (mu ((a * (L * Y + R₀) + b) / D₁ ^ 2) : ℂ) *
              (mu ((c * (L * Y + R₀) + d) / D₂ ^ 2) : ℂ)) =
          ψ Cphase *
            (monicDeg (𝕂 := 𝕂) N').sum (fun Y =>
              ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        have harg : L * Y + R₀ - Polynomial.X ^ N = Cphase + L * (Y - Polynomial.X ^ N') := by
          unfold Cphase; ring
        rw [harg, hψadd, hlin_a Y, hlin_c Y,
            poly_mul_div_cancel_left hD1_2.ne_zero, poly_mul_div_cancel_left hD2_2.ne_zero]
        dsimp only [ψ']
        ring
      rw [hpull]
      ring
    rw [hsum_eq, norm_mul, norm_mul, hψnorm Cphase, mul_one, norm_inv, norm_pow]
    have hnorm3 : ‖(Fintype.card 𝕂 : ℂ)‖ = (Fintype.card 𝕂 : ℝ) := Complex.norm_natCast _
    rw [hnorm3]
    have hSS_le :
        ‖((Fintype.card 𝕂 : ℂ) ^ N')⁻¹ *
          (monicDeg (𝕂 := 𝕂) N').sum (fun Y =>
            ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ))‖ ≤
        C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * (N' : ℝ))) := by
      refine hSS_app.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      exact Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le
        (neg_le_neg (mul_le_mul_of_nonneg_right hδ₀'_le (Nat.cast_nonneg N')))
    have hprod_le :
        ((Fintype.card 𝕂 : ℝ) ^ ℓ)⁻¹ *
          ‖((Fintype.card 𝕂 : ℂ) ^ N')⁻¹ *
            (monicDeg (𝕂 := 𝕂) N').sum (fun Y =>
              ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ))‖ ≤
        C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(ℓ : ℝ) - δ₀' * ((N : ℝ) - (ℓ : ℝ))) := by
      refine (mul_le_mul_of_nonneg_left hSS_le (by positivity)).trans (le_of_eq ?_)
      have hN'r : (N' : ℝ) = (N : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
      rw [hN'r, ← mul_assoc, mul_comm ((Fintype.card 𝕂 : ℝ) ^ ℓ)⁻¹ C₀, mul_assoc]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _),
          ← Real.rpow_add (by positivity)]
      congr 1
    refine hprod_le.trans ?_
    
    have h2m_le : 2 * m ≤ a.natDegree + c.natDegree + ℓ := by
      have hdvd := polyLcm_sq_dvd_mul_lcm ha hc hD₁.1 hD₂.1
      have hne : g₁ * g₂ * L ≠ 0 :=
        mul_ne_zero (mul_ne_zero hg₁.ne_zero hg₂.ne_zero) hL.ne_zero
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_pow,
          Polynomial.natDegree_mul (mul_ne_zero hg₁.ne_zero hg₂.ne_zero) hL.ne_zero,
          Polynomial.natDegree_mul hg₁.ne_zero hg₂.ne_zero] at hdeg_le
      have hg₁_le : g₁.natDegree ≤ a.natDegree :=
        Polynomial.natDegree_le_of_dvd (polyGcd_dvd_left a (D₁ ^ 2)) ha
      have hg₂_le : g₂.natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (polyGcd_dvd_left c (D₂ ^ 2)) hc
      omega
    have h2m_real : 2 * (m : ℝ) ≤ (a.natDegree + c.natDegree : ℕ) + (ℓ : ℝ) := by
      exact_mod_cast h2m_le
    have hexp :
        -(ℓ : ℝ) - δ₀' * ((N : ℝ) - (ℓ : ℝ)) ≤
          ((a.natDegree + c.natDegree : ℕ) : ℝ) - 2 * (m : ℝ) - δ₀' * ((N : ℝ) - 2 * (m : ℝ)) := by
      have h1 : 0 ≤ 1 - δ₀' := by linarith
      have h2 : 0 ≤ ((a.natDegree + c.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_le :
        (Fintype.card 𝕂 : ℝ) ^ (-(ℓ : ℝ) - δ₀' * ((N : ℝ) - (ℓ : ℝ))) ≤
          (Fintype.card 𝕂 : ℝ) ^ (((a.natDegree + c.natDegree : ℕ) : ℝ) - 2 * (m : ℝ) -
            δ₀' * ((N : ℝ) - 2 * (m : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le hexp
    refine (mul_le_mul_of_nonneg_left hpow_le hC₀.le).trans (le_of_eq ?_)
    have hrhs :
        (Fintype.card 𝕂 : ℝ) ^ (((a.natDegree + c.natDegree : ℕ) : ℝ) - 2 * (m : ℝ) -
          δ₀' * ((N : ℝ) - 2 * (m : ℝ))) =
        (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ))) *
          (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))) := by
      rw [← Real.rpow_add (by positivity),
          ← Real.rpow_add (by positivity)]
      congr 1
    rw [hrhs]
    ring
  · have hSemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    change ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ * S.sum _‖ ≤ _
    rw [hSemp, Finset.sum_empty, mul_zero, norm_zero]
    positivity

lemma main_range_sum_bound {ε₀ δ₀ δ₀' C₀ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀' : 0 < δ₀') (hδ₀'_le : δ₀' ≤ δ₀) (hδ₀'_lt : δ₀' ≤ 1 / 4) (hC₀ : 0 < C₀)
    (hSS : SmallSlopeBound (𝕂 := 𝕂) ε₀ δ₀ C₀)
    {N u : ℕ} (hN : 1 ≤ N) (hu : 4 * u ≤ N / 2)
    {mu : (Polynomial 𝕂) → ℤ}
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    {a b c d : (Polynomial 𝕂)}
    (ha : a ≠ 0) (hc : c ≠ 0) (hdet : a * d - c * b ≠ 0)
    (hdeg_a : (a.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hdeg_c : (c.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hrow_a : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hrow_c : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    {ψ : (Polynomial 𝕂) → ℂ} (hψ0 : ψ 0 = 1) (hψadd : ∀ x y : (Polynomial 𝕂), ψ (x + y) = ψ x * ψ y)
    (hψnorm : ∀ x : (Polynomial 𝕂), ‖ψ x‖ = 1) :
    ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤
      (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        (Fintype.card 𝕂 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ))) := by
  let P := (monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)
  let f : (Polynomial 𝕂) × (Polynomial 𝕂) → ℝ := fun D =>
    (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
      C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(2 * ((polyLcm D.1 D.2).natDegree : ℝ))) *
      (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * ((polyLcm D.1 D.2).natDegree : ℝ))))
  have hle1 : P.sum (fun D =>
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤ P.sum f := by
    refine Finset.sum_le_sum fun D hD => ?_
    rw [Finset.mem_product] at hD
    exact inner_pair_bound hε₀ hδ₀' hδ₀'_le hδ₀'_lt hC₀ hSS hN hu hmu
      ha hc hdet hdeg_a hdeg_c hrow_a hrow_c hψ0 hψadd hψnorm hD.1 hD.2
  have hmaps : ∀ D ∈ P, (polyLcm D.1 D.2).natDegree ∈ Finset.range (2 * u + 1) := by
    intro D hD
    rw [Finset.mem_product, mem_monicLe, mem_monicLe] at hD
    rw [Finset.mem_range]
    have h1 := polyLcm_natDegree_le hD.1.1 hD.2.1
    omega
  have hgroup : P.sum f =
      (Finset.range (2 * u + 1)).sum (fun m =>
        (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f) :=
    (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  have hfiber : ∀ m ∈ Finset.range (2 * u + 1),
      (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f ≤
        (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
            (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by
    intro m _
    have hconst : (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f =
        ((P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).card : ℝ) *
          ((Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ))) *
            (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [Finset.mem_filter] at hD
      dsimp only [f]
      rw [hD.2]
    rw [hconst]
    have hcard : ((P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).card : ℝ) ≤
        ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (m : ℝ) := by
      have hnat := card_pairs_polyLcm_deg_le (𝕂 := 𝕂) u m
      have hreal : ((P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).card : ℝ) ≤
          (((m + 1) ^ 2 * (Fintype.card 𝕂) ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      refine hreal.trans (le_of_eq ?_)
      push_cast
      rw [Real.rpow_natCast]
    have hnn : 0 ≤ (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ))) *
        (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))) := by positivity
    refine (mul_le_mul_of_nonneg_right hcard hnn).trans (le_of_eq ?_)
    have h3m : (Fintype.card 𝕂 : ℝ) ^ (m : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ))) = (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    calc
      ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (m : ℝ) *
          ((Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ))) *
            (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))))
        = (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            (C₀ * ((m + 1 : ℝ) ^ 2) * ((Fintype.card 𝕂 : ℝ) ^ (m : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(2 * (m : ℝ)))) *
              (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by ring
      _ = (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            (C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
              (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by rw [h3m]
  calc
    P.sum (fun D =>
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖)
      ≤ P.sum f := hle1
    _ = (Finset.range (2 * u + 1)).sum (fun m =>
          (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f) := hgroup
    _ ≤ (Finset.range (2 * u + 1)).sum (fun m =>
          (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            (C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
              (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))))) := Finset.sum_le_sum hfiber
    _ = (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (Finset.range (2 * u + 1)).sum (fun m =>
            C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
              (Fintype.card 𝕂 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by rw [← Finset.mul_sum]
    _ ≤ (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          ((9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (conjunct2b N u C₀ δ₀' hC₀.le hδ₀' hu) (by positivity)
    _ = (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (Fintype.card 𝕂 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ))) := by ring

omit [CharP 𝕂 3] in
lemma lamLe_mul_lamLe_eq (mu : (Polynomial 𝕂) → ℤ) (u : ℕ) (w : ℂ) (F₁ F₂ : (Polynomial 𝕂)) :
    w * (lamLe mu u F₁ : ℂ) * (lamLe mu u F₂ : ℂ) =
      ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
        if D.1 ^ 2 ∣ F₁ ∧ D.2 ^ 2 ∣ F₂ then
          w * (mu (F₁ / D.1 ^ 2) : ℂ) * (mu (F₂ / D.2 ^ 2) : ℂ)
        else 0) := by
  calc
    w * (lamLe mu u F₁ : ℂ) * (lamLe mu u F₂ : ℂ)
      = ((monicLe (𝕂 := 𝕂) u).filter (fun D₁ => D₁ ^ 2 ∣ F₁)).sum (fun D₁ => w * (mu (F₁ / D₁ ^ 2) : ℂ)) *
          ((monicLe (𝕂 := 𝕂) u).filter (fun D₂ => D₂ ^ 2 ∣ F₂)).sum (fun D₂ => (mu (F₂ / D₂ ^ 2) : ℂ)) := by
        unfold lamLe; push_cast; congr 1; exact Finset.mul_sum _ _ _
    _ = ((monicLe (𝕂 := 𝕂) u).filter (fun D₁ => D₁ ^ 2 ∣ F₁)).sum (fun D₁ =>
          ((monicLe (𝕂 := 𝕂) u).filter (fun D₂ => D₂ ^ 2 ∣ F₂)).sum (fun D₂ =>
            w * (mu (F₁ / D₁ ^ 2) : ℂ) * (mu (F₂ / D₂ ^ 2) : ℂ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D₁ _ => Finset.mul_sum _ _ _
    _ = ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
          if D.1 ^ 2 ∣ F₁ ∧ D.2 ^ 2 ∣ F₂ then
            w * (mu (F₁ / D.1 ^ 2) : ℂ) * (mu (F₂ / D.2 ^ 2) : ℂ)
          else 0) := by
        rw [Finset.sum_product, Finset.sum_filter]
        refine Finset.sum_congr rfl fun D₁ _ => ?_
        by_cases h1 : D₁ ^ 2 ∣ F₁
        · simp only [h1, true_and, ↓reduceIte, Finset.sum_filter]
        · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]

lemma mu_mul_lamLe_eq (mu : (Polynomial 𝕂) → ℤ) (u : ℕ) (w : ℂ) (F₁ F₂ : (Polynomial 𝕂)) :
    w * (mu F₁ : ℂ) * (lamLe mu u F₂ : ℂ) =
      (monicLe (𝕂 := 𝕂) u).sum (fun D₂ =>
        if (1 : (Polynomial 𝕂)) ^ 2 ∣ F₁ ∧ D₂ ^ 2 ∣ F₂ then
          w * (mu (F₁ / (1 : (Polynomial 𝕂)) ^ 2) : ℂ) * (mu (F₂ / D₂ ^ 2) : ℂ)
        else 0) := by
  have hdiv1 : F₁ / (1 : (Polynomial 𝕂)) = F₁ := by
    simpa only [one_mul] using poly_mul_div_cancel_left (d := (1 : (Polynomial 𝕂))) (q := F₁) one_ne_zero
  unfold lamLe
  push_cast
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D₂ _ => ?_
  simp only [one_pow, one_dvd, true_and, hdiv1]

omit [CharP 𝕂 3] in
lemma tail_norm_bound {N u : ℕ} {a b : (Polynomial 𝕂)} {f g : (Polynomial 𝕂) → ℤ} {ψ : (Polynomial 𝕂) → ℂ} {δ₁ : ℝ}
    (hψnorm : ∀ x : (Polynomial 𝕂), ‖ψ x‖ = 1)
    (hf : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, ‖(f X : ℂ)‖ ≤
      if ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0)
    (hg : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, ‖(g X : ℂ)‖ ≤ 1)
    (htail : ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
      (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
      (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X => ψ (X - Polynomial.X ^ N) * (f X : ℂ) * (g X : ℂ))‖ ≤
      (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  have hnorm_inv3N : ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹‖ = ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [norm_mul, hnorm_inv3N]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hsum_le :
      (monicDeg (𝕂 := 𝕂) N).sum (fun X => ‖ψ (X - Polynomial.X ^ N) * (f X : ℂ) * (g X : ℂ)‖) ≤
      (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [norm_mul, norm_mul, hψnorm, one_mul]
    calc
      ‖(f X : ℂ)‖ * ‖(g X : ℂ)‖ ≤ ‖(f X : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg X hX) (norm_nonneg _)
      _ = ‖(f X : ℂ)‖ := mul_one _
      _ ≤ if ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0 := hf X hX
      _ = ((if ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0 : ℕ) : ℝ) := by
          split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans htail

lemma lamGt_norm_bound {N u : ℕ} {mu lam : (Polynomial 𝕂) → ℤ} {a b : (Polynomial 𝕂)}
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : (Polynomial 𝕂),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (hrow : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) :
    ∀ X ∈ monicDeg (𝕂 := 𝕂) N, ‖((lam (a * X + b) - lamLe mu u (a * X + b) : ℤ) : ℂ)‖ ≤
      if ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0 := by
  intro X hX
  have hF0 : a * X + b ≠ 0 := (hrow X hX).1.ne_zero
  have hspec := lamLe_spec mu lam hmu hlam u hF0
  by_cases heq : lam (a * X + b) = lamLe mu u (a * X + b)
  · rw [heq, sub_self]; simp; split_ifs <;> norm_num
  · simp only [hspec.2 heq, ↓reduceIte]
    rcases hspec.1 with h | h
    · exact absurd h.symm heq
    · rw [h, sub_zero]; exact norm_int_le_one_of_sq_eq_one (lam_vals lam hlam _)

lemma Smain_lam_lam_eq (N u : ℕ) (mu : (Polynomial 𝕂) → ℤ) (a b c d : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ) :
    ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ)) =
    ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
      ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))) := by
  rw [← Finset.mul_sum]
  congr 1
  have h1 :
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ)) =
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
          if D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d then
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
              (mu ((c * X + d) / D.2 ^ 2) : ℂ)
          else 0)) :=
    Finset.sum_congr rfl fun X _ => lamLe_mul_lamLe_eq mu u _ _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => (Finset.sum_filter _ _).symm

lemma split_lam_lam_term (w a1 a0 c1 c0 : ℂ) :
    w * a1 * c1 = w * a0 * c0 + w * (a1 - a0) * c1 + w * a0 * (c1 - c0) := by
  ring

omit [CharP 𝕂 3] in
lemma split_lam_lam_sum (N u : ℕ) (mu lam : (Polynomial 𝕂) → ℤ) (a b c d : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ) :
    ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ)) =
    ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ)) +
    ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - lamLe mu u (a * X + b) : ℤ) : ℂ) *
          (lam (c * X + d) : ℂ)) +
    ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) *
          ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ)) := by
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Int.cast_sub, Int.cast_sub]
  exact split_lam_lam_term _ _ _ _ _

lemma norm_three_split {x y z : ℂ} {A B C : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ C) :
    ‖x + y + z‖ ≤ A + B + C :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) hz)

lemma conjunct3_lam_lam {N u : ℕ} {C₀ δ₁ : ℝ} {mu lam : (Polynomial 𝕂) → ℤ} {a b c d : (Polynomial 𝕂)} {ψ : (Polynomial 𝕂) → ℂ}
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : (Polynomial 𝕂),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (hrow_a : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hrow_c : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    (hψnorm : ∀ x : (Polynomial 𝕂), ‖ψ x‖ = 1)
    (hmain_le :
      ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
        ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
          ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
              (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤
        (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))))
    (htail_a :
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
        (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
        (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))))
    (htail_c :
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
        (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ) ≤
        (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
      ((9 / 2) * C₀ + 2 * Fintype.card 𝕂) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  have hnorm_main :
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ))‖ ≤
      (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    rw [Smain_lam_lam_eq N u mu a b c d ψ]
    exact (norm_sum_le _ _).trans hmain_le
  have hnorm_t1 :
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - lamLe mu u (a * X + b) : ℤ) : ℂ) *
            (lam (c * X + d) : ℂ))‖ ≤
      (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) :=
    tail_norm_bound
      (f := fun X => lam (a * X + b) - lamLe mu u (a * X + b))
      (g := fun X => lam (c * X + d))
      hψnorm (lamGt_norm_bound hmu hlam hrow_a)
      (fun X _ => norm_int_le_one_of_sq_eq_one (lam_vals lam hlam _)) htail_a
  have hle_norm : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, ‖(lamLe mu u (a * X + b) : ℂ)‖ ≤ 1 := by
    intro X hX
    rcases (lamLe_spec mu lam hmu hlam u (hrow_a X hX).1.ne_zero).1 with h | h
    · rw [h]; exact norm_int_le_one_of_sq_eq_one (lam_vals lam hlam _)
    · rw [h]; simp
  have hnorm_t2 :
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) *
            ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ))‖ ≤
      (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have heq :
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) *
            ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ)) =
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ) *
            (lamLe mu u (a * X + b) : ℂ)) :=
      Finset.sum_congr rfl fun X _ => mul_right_comm _ _ _
    rw [heq]
    exact tail_norm_bound
      (f := fun X => lam (c * X + d) - lamLe mu u (c * X + d))
      (g := fun X => lamLe mu u (a * X + b))
      hψnorm (lamGt_norm_bound hmu hlam hrow_c) hle_norm htail_c
  rw [split_lam_lam_sum N u mu lam a b c d ψ]
  refine (norm_three_split hnorm_main hnorm_t1 hnorm_t2).trans (le_of_eq ?_)
  ring

lemma conjunct3_mu_lam {N u : ℕ} {C₀ δ₁ : ℝ} {mu lam : (Polynomial 𝕂) → ℤ} {a b c d : (Polynomial 𝕂)} {ψ : (Polynomial 𝕂) → ℂ}
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : (Polynomial 𝕂),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (hrow_c : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    (hψnorm : ∀ x : (Polynomial 𝕂), ‖ψ x‖ = 1)
    (hmain_le :
      ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
        ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
          ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
              (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤
        (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))))
    (htail_c :
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
        (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ) ≤
        (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
      ((9 / 2) * C₀ + 2 * Fintype.card 𝕂) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  let S_main := ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
    (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
      ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ))
  let S_tail := ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
    (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
      ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) *
        ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ))
  have hsplit :
      ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ)) =
      S_main + S_tail := by
    dsimp only [S_main, S_tail]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Int.cast_sub]
    ring
  have h1_mem : (1 : (Polynomial 𝕂)) ∈ monicLe (𝕂 := 𝕂) u := by
    rw [mem_monicLe]
    exact ⟨Polynomial.monic_one, by simp⟩
  have hSmain_eq :
      S_main =
        (monicLe (𝕂 := 𝕂) u).sum (fun D₂ =>
          ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
            ((monicDeg (𝕂 := 𝕂) N).filter (fun X => (1 : (Polynomial 𝕂)) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : (Polynomial 𝕂)) ^ 2) : ℂ) *
                (mu ((c * X + d) / D₂ ^ 2) : ℂ))) := by
    dsimp only [S_main]
    rw [← Finset.mul_sum]
    congr 1
    calc
      (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ))
        = (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
            (monicLe (𝕂 := 𝕂) u).sum (fun D₂ =>
              if (1 : (Polynomial 𝕂)) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d then
                ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : (Polynomial 𝕂)) ^ 2) : ℂ) *
                  (mu ((c * X + d) / D₂ ^ 2) : ℂ)
              else 0)) := Finset.sum_congr rfl fun X _ => mu_mul_lamLe_eq mu u _ _ _
      _ = (monicLe (𝕂 := 𝕂) u).sum (fun D₂ =>
            (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
              if (1 : (Polynomial 𝕂)) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d then
                ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : (Polynomial 𝕂)) ^ 2) : ℂ) *
                  (mu ((c * X + d) / D₂ ^ 2) : ℂ)
              else 0)) := Finset.sum_comm
      _ = (monicLe (𝕂 := 𝕂) u).sum (fun D₂ =>
            ((monicDeg (𝕂 := 𝕂) N).filter (fun X => (1 : (Polynomial 𝕂)) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : (Polynomial 𝕂)) ^ 2) : ℂ) *
                (mu ((c * X + d) / D₂ ^ 2) : ℂ))) :=
          Finset.sum_congr rfl fun D₂ _ => (Finset.sum_filter _ _).symm
  have hnorm_main : ‖S_main‖ ≤ (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    rw [hSmain_eq]
    refine (norm_sum_le _ _).trans ?_
    have hslice :
        (monicLe (𝕂 := 𝕂) u).sum (fun D₂ =>
          ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
            ((monicDeg (𝕂 := 𝕂) N).filter (fun X => (1 : (Polynomial 𝕂)) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : (Polynomial 𝕂)) ^ 2) : ℂ) *
                (mu ((c * X + d) / D₂ ^ 2) : ℂ))‖) ≤
        ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).sum (fun D =>
          ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
            ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
                (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) := by
      rw [Finset.sum_product]
      exact Finset.single_le_sum (fun D₁ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) h1_mem
    exact hslice.trans hmain_le
  have hnorm_tail : ‖S_tail‖ ≤ (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have heq : S_tail = ((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        (monicDeg (𝕂 := 𝕂) N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ) *
            (mu (a * X + b) : ℂ)) := by
      dsimp only [S_tail]
      congr 1
      refine Finset.sum_congr rfl fun X _ => by ring
    rw [heq]
    exact tail_norm_bound
      (f := fun X => lam (c * X + d) - lamLe mu u (c * X + d))
      (g := fun X => mu (a * X + b))
      hψnorm (lamGt_norm_bound hmu hlam hrow_c)
      (fun X _ => norm_int_le_one_of_sq_eq_one (mu_vals mu hmu _)) htail_c
  rw [hsplit]
  calc
    ‖S_main + S_tail‖ ≤ ‖S_main‖ + ‖S_tail‖ := norm_add_le _ _
    _ ≤ (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) +
        (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := add_le_add hnorm_main hnorm_tail
    _ ≤ ((9 / 2) * C₀ + 2 * Fintype.card 𝕂) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
        have hpos : 0 ≤ (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by positivity
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card 𝕂)) hpos]

lemma conjunct3_of_smallSlope
    (hSS_ex : ∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧ SmallSlopeBound (𝕂 := 𝕂) ε₀ δ₀ C₀) :
    ∃ (ε₁ δ₁ C₁ : ℝ), 0 < ε₁ ∧ 0 < δ₁ ∧ 0 < C₁ ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (MN : Finset (Polynomial 𝕂)),
          (∀ X : (Polynomial 𝕂), X ∈ MN ↔ X.Monic ∧ X.natDegree = N) →
        ∀ (mu lam : (Polynomial 𝕂) → ℤ),
          (∀ f : (Polynomial 𝕂),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
          (∀ f : (Polynomial 𝕂),
            (f = 0 → lam f = 0) ∧
            (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
        ∀ (a b c d : (Polynomial 𝕂)),
          a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
          (a.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
          (c.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
          (∀ X ∈ MN, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) →
          (∀ X ∈ MN, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree) →
        ∀ (ψ : (Polynomial 𝕂) → ℂ),
          ψ 0 = 1 → (∀ u v : (Polynomial 𝕂), ψ (u + v) = ψ u * ψ v) →
          (∀ u : (Polynomial 𝕂), ‖ψ u‖ = 1) →
          ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
            MN.sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
            C₁ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) ∧
          ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
            MN.sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
            C₁ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  obtain ⟨ε₀, δ₀, C₀, hε₀, hδ₀, hC₀, hSS⟩ := hSS_ex
  let δ₀' : ℝ := min δ₀ (1 / 4)
  let ε₀' : ℝ := min ε₀ 1
  let α : ℝ := min (1 / 8) (ε₀' / 16)
  let ε₁ : ℝ := min (α / 2) (min (ε₀' / 4) (δ₀' / 8))
  let δ₁ : ℝ := min (δ₀' / 4) (α / 2)
  let C₁ : ℝ := (9 / 2) * C₀ + 2 * Fintype.card 𝕂
  have hδ₀' : 0 < δ₀' := lt_min hδ₀ (by norm_num)
  have hδ₀'_le : δ₀' ≤ δ₀ := min_le_left _ _
  have hδ₀'_lt : δ₀' ≤ 1 / 4 := min_le_right _ _
  have hε₀' : 0 < ε₀' := lt_min hε₀ (by norm_num)
  have hε₀'_le : ε₀' ≤ ε₀ := min_le_left _ _
  have hα : 0 < α := lt_min (by norm_num) (by linarith)
  have hα_le8 : α ≤ 1 / 8 := min_le_left _ _
  have hα_leε : α ≤ ε₀' / 16 := min_le_right _ _
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε₁_leα : ε₁ ≤ α / 2 := min_le_left _ _
  have hε₁_leε : ε₁ ≤ ε₀' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_leδ : ε₁ ≤ δ₀' / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₁_leδ : δ₁ ≤ δ₀' / 4 := min_le_left _ _
  have hδ₁_leα : δ₁ ≤ α / 2 := min_le_right _ _
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  refine ⟨ε₁, δ₁, C₁, hε₁, hδ₁, hC₁, ?_⟩
  intro N hN MN hMN mu lam hmu hlam a b c d ha hc hdet hda hdc hrow_a hrow_c ψ hψ0 hψadd hψnorm
  have hMN_eq : MN = monicDeg (𝕂 := 𝕂) N := by
    ext X; rw [hMN X, mem_monicDeg]
  subst hMN_eq
  let u : ℕ := Nat.floor (α * (N : ℝ))
  have hu_le : (u : ℝ) ≤ α * (N : ℝ) := Nat.floor_le (by positivity)
  have hu_gt : α * (N : ℝ) - 1 < (u : ℝ) := by
    have := Nat.lt_floor_add_one (α * (N : ℝ))
    linarith
  have h4u : 4 * u ≤ N / 2 := by
    have h8ur : (8 * u : ℝ) ≤ (N : ℝ) := by
      have : 8 * (u : ℝ) ≤ 8 * (α * (N : ℝ)) := by linarith
      have : 8 * (α * (N : ℝ)) ≤ (N : ℝ) := by nlinarith
      linarith
    have h8u : 8 * u ≤ N := by exact_mod_cast h8ur
    omega
  have hdeg_a' : (a.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hdeg_c' : (c.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hmain_all := main_range_sum_bound hε₀ hδ₀' hδ₀'_le hδ₀'_lt hC₀ hSS hN h4u hmu
    ha hc hdet hdeg_a' hdeg_c' hrow_a hrow_c hψ0 hψadd hψnorm
  have hmain_exp :
      (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        (Fintype.card 𝕂 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ))) ≤
      (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    rw [mul_assoc, ← Real.rpow_add (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le ?_) (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hmain_le := hmain_all.trans hmain_exp
  have htail_a :
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
        (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
      (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have htb := tail_count_bound (u := u) ha hrow_a
    calc
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
          (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ)
        ≤ ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ * ((Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ))) :=
            mul_le_mul_of_nonneg_left htb (by positivity)
      _ = (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
            rw [Real.rpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ (Fintype.card 𝕂 : ℝ) ^ (1 - δ₁ * (N : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ = (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  have htail_c :
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
        (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ) ≤
      (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have htb := tail_count_bound (u := u) hc hrow_c
    calc
      ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ *
          (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ)
        ≤ ((Fintype.card 𝕂 : ℝ) ^ N)⁻¹ * ((Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ ((c.natDegree : ℝ) - (u : ℝ))) :=
            mul_le_mul_of_nonneg_left htb (by positivity)
      _ = (Fintype.card 𝕂 : ℝ) ^ ((c.natDegree : ℝ) - (u : ℝ)) := by
            rw [Real.rpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ (Fintype.card 𝕂 : ℝ) ^ (1 - δ₁ * (N : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ = (Fintype.card 𝕂 : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  exact ⟨conjunct3_lam_lam hmu hlam hrow_a hrow_c hψnorm hmain_le htail_a htail_c,
         conjunct3_mu_lam hmu hlam hrow_c hψnorm hmain_le htail_c⟩


end
end Square

end PureThree
