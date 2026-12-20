import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCert
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerAlgCore
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerIdeals
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCompat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kummer Compatibility Theorem for `P2`-Translation on `FCurve`

Proves full `IdealEquiv` compatibility of `kummerCoords` with translation by `P2`
and `-P2` via the biquadratic form `B_P2`: `kummerCoords_add_P2`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

/-- Symmetry helper: swaps `(m₁, mp, mm)` with `(negMumford m₁, negMumford mm, negMumford mp)`. -/
lemma idealEquiv_add_P2_neg {m₁ mp mm : Mumford FCurve}
    (hp : IdealEquiv (m₁.toIdeal * P2_ideal) mp.toIdeal)
    (hm : IdealEquiv (m₁.toIdeal * negP2_ideal) mm.toIdeal) :
    IdealEquiv ((negMumford m₁).toIdeal * P2_ideal) (negMumford mm).toIdeal ∧
    IdealEquiv ((negMumford m₁).toIdeal * negP2_ideal) (negMumford mp).toIdeal := by
  have hX2_ne : (Polynomial.X - Polynomial.C (2 : ℚ) : Polynomial ℚ) ≠ 0 :=
    (Polynomial.monic_X_sub_C 2).ne_zero
  have hP2_top : IdealEquiv (P2_ideal * negP2_ideal) ⊤ := by
    rw [P2_ideal_mul_negP2]
    exact ⟨1, ofP (Polynomial.X - Polynomial.C 2), one_ne_zero,
      (ofPoly_eq_zero_iff _).not.mpr hX2_ne, by simp⟩
  constructor
  · have h1 := idealEquiv_mul hm (idealEquiv_refl ((negMumford m₁).toIdeal * P2_ideal * (negMumford mm).toIdeal))
    have hL : (m₁.toIdeal * negP2_ideal) * ((negMumford m₁).toIdeal * P2_ideal * (negMumford mm).toIdeal) =
        (m₁.toIdeal * (negMumford m₁).toIdeal) * (P2_ideal * negP2_ideal) * (negMumford mm).toIdeal := by ring
    have hR : mm.toIdeal * ((negMumford m₁).toIdeal * P2_ideal * (negMumford mm).toIdeal) =
        (mm.toIdeal * (negMumford mm).toIdeal) * ((negMumford m₁).toIdeal * P2_ideal) := by ring
    rw [hL, hR] at h1
    have hL_eq : IdealEquiv
        ((m₁.toIdeal * (negMumford m₁).toIdeal) * (P2_ideal * negP2_ideal) * (negMumford mm).toIdeal)
        (negMumford mm).toIdeal := by
      have ha := idealEquiv_mul (idealEquiv_mul (idealEquiv_mul_negMumford m₁) hP2_top) (idealEquiv_refl (negMumford mm).toIdeal)
      simpa only [Ideal.top_mul] using ha
    have hR_eq : IdealEquiv
        ((mm.toIdeal * (negMumford mm).toIdeal) * ((negMumford m₁).toIdeal * P2_ideal))
        ((negMumford m₁).toIdeal * P2_ideal) := by
      have hb := idealEquiv_mul (idealEquiv_mul_negMumford mm) (idealEquiv_refl ((negMumford m₁).toIdeal * P2_ideal))
      simpa only [Ideal.top_mul] using hb
    exact idealEquiv_trans (idealEquiv_symm hR_eq) (idealEquiv_trans (idealEquiv_symm h1) hL_eq)
  · have h1 := idealEquiv_mul hp (idealEquiv_refl ((negMumford m₁).toIdeal * negP2_ideal * (negMumford mp).toIdeal))
    have hL : (m₁.toIdeal * P2_ideal) * ((negMumford m₁).toIdeal * negP2_ideal * (negMumford mp).toIdeal) =
        (m₁.toIdeal * (negMumford m₁).toIdeal) * (P2_ideal * negP2_ideal) * (negMumford mp).toIdeal := by ring
    have hR : mp.toIdeal * ((negMumford m₁).toIdeal * negP2_ideal * (negMumford mp).toIdeal) =
        (mp.toIdeal * (negMumford mp).toIdeal) * ((negMumford m₁).toIdeal * negP2_ideal) := by ring
    rw [hL, hR] at h1
    have hL_eq : IdealEquiv
        ((m₁.toIdeal * (negMumford m₁).toIdeal) * (P2_ideal * negP2_ideal) * (negMumford mp).toIdeal)
        (negMumford mp).toIdeal := by
      have ha := idealEquiv_mul (idealEquiv_mul (idealEquiv_mul_negMumford m₁) hP2_top) (idealEquiv_refl (negMumford mp).toIdeal)
      simpa only [Ideal.top_mul] using ha
    have hR_eq : IdealEquiv
        ((mp.toIdeal * (negMumford mp).toIdeal) * ((negMumford m₁).toIdeal * negP2_ideal))
        ((negMumford m₁).toIdeal * negP2_ideal) := by
      have hb := idealEquiv_mul (idealEquiv_mul_negMumford mp) (idealEquiv_refl ((negMumford m₁).toIdeal * negP2_ideal))
      simpa only [Ideal.top_mul] using hb
    exact idealEquiv_trans (idealEquiv_symm hR_eq) (idealEquiv_trans (idealEquiv_symm h1) hL_eq)

/-- Helper for `addP2` when `m₁` has degree 2, `U(2) = 0`, and `V(2) = 8`. -/
lemma kummerCoords_add_P2_deg2_u2zero_pos {m₁ mp mm : Mumford FCurve}
    (h2 : m₁.U.natDegree = 2)
    (hU2 : m₁.U.eval 2 = 0) (hV2 : m₁.V.eval 2 = 8)
    (hp : IdealEquiv (m₁.toIdeal * P2_ideal) mp.toIdeal)
    (hm : IdealEquiv (m₁.toIdeal * negP2_ideal) mm.toIdeal) :
    ∃ lam : ℚ, lam ≠ 0 ∧ ∀ i j : Fin 4,
      kummerCoords mp i * kummerCoords mm j + kummerCoords mp j * kummerCoords mm i =
        lam * B_P2 i j (kummerCoords m₁) := by
  set s₁ := -m₁.U.coeff 1
  set s₂ := m₁.U.coeff 0
  set v₁ := m₁.V.coeff 1
  set v₀ := m₁.V.coeff 0
  have hU : m₁.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
    eq_quadratic_of_monic_deg_two m₁.monic h2
  have hV : m₁.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
    eq_linear_of_deg_lt_two (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
  set c := s₁ - 2
  have hs1_eq : s₁ = c + 2 := by ring
  have hs2_eq : s₂ = 2 * c := by
    rw [hU] at hU2
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hU2
    linarith
  have hv0_eq : v₀ = 8 - 2 * v₁ := by
    rw [hV] at hV2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hV2
    linarith
  have hU_fac : m₁.U = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c) := by
    rw [hU, hs1_eq, hs2_eq]; simp only [map_add, map_mul, map_ofNat]; ring
  have hV_eq : m₁.V = Polynomial.C v₁ * (Polynomial.X - Polynomial.C 2) + Polynomial.C 8 := by
    rw [hV, hv0_eq]; simp only [map_sub, map_mul, map_ofNat]; ring
  obtain ⟨hA, hB⟩ := mumford_deg2_eqs m₁ h2
  have hA' : 2 * v₁ * v₀ = deg2A s₁ s₂ v₁ := hA
  have hB' : v₀ ^ 2 = deg2B s₁ s₂ v₁ := hB
  have hk1 : kummerCoords m₁ = vec4 1 (c + 2) (2 * c)
      (v₁ ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) := by
    unfold kummerCoords; rw [h2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    change vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)) = _
    rw [hs1_eq, hs2_eq]; ring_nf
  by_cases hc2 : c = 2
  · -- Subcase c = 2: m₁ = 2*P2
    have hv1_eq : v₁ = 12 := by
      have hA0 := hA'
      rw [hs1_eq, hs2_eq, hv0_eq, hc2] at hA0
      unfold deg2A at hA0
      linarith
    have hm1_eq : m₁ = mumford2P2 := by
      apply mumford_ext
      · rw [hU_fac, hc2]; unfold mumford2P2 mumfordDeg2; dsimp; simp only [map_ofNat]; ring
      · rw [hV_eq, hv1_eq]; unfold mumford2P2 mumfordDeg2; dsimp; simp only [map_neg, map_ofNat]; ring
    have hmp_eq : mp = mumford3P2 := by
      apply mumford_eq_of_idealEquiv
      rw [hm1_eq] at hp
      exact idealEquiv_trans (idealEquiv_symm hp) idealEquiv_2P2_mul_P2
    have hP2_m : P2_ideal = (mumfordDeg1 2 8 (by unfold FEval; norm_num)).toIdeal := rfl
    have hmm_eq : mm = mumfordDeg1 2 8 (by unfold FEval; norm_num) := by
      apply mumford_eq_of_idealEquiv
      rw [hm1_eq] at hm
      have hprod : mumford2P2.toIdeal * negP2_ideal =
          Ideal.span {ofP (Polynomial.X - Polynomial.C 2)} * (mumfordDeg1 2 8 (by unfold FEval; norm_num)).toIdeal := by
        rw [← P2_ideal_sq_eq, ← hP2_m]
        calc (P2_ideal * P2_ideal) * negP2_ideal
            = (P2_ideal * negP2_ideal) * P2_ideal := by ring
          _ = Ideal.span {ofP (Polynomial.X - Polynomial.C 2)} * P2_ideal := by rw [P2_ideal_mul_negP2]
      exact idealEquiv_trans (idealEquiv_symm hm)
        (idealEquiv_of_mul_principal_left (Polynomial.monic_X_sub_C 2).ne_zero hprod)
    refine ⟨1 / 128, by norm_num, ?_⟩
    intro i j
    rw [hm1_eq, hmp_eq, hmm_eq, kummerCoords_mumford2P2, kummerCoords_mumford3P2, kummerCoords_mumfordDeg1]
    match i, j with
    | 0, 0 => unfold B_P2 vec4; norm_num
    | 0, 1 => unfold B_P2 vec4; norm_num
    | 0, 2 => unfold B_P2 vec4; norm_num
    | 0, 3 => unfold B_P2 vec4; norm_num
    | 1, 0 => unfold B_P2 vec4; norm_num
    | 1, 1 => unfold B_P2 vec4; norm_num
    | 1, 2 => unfold B_P2 vec4; norm_num
    | 1, 3 => unfold B_P2 vec4; norm_num
    | 2, 0 => unfold B_P2 vec4; norm_num
    | 2, 1 => unfold B_P2 vec4; norm_num
    | 2, 2 => unfold B_P2 vec4; norm_num
    | 2, 3 => unfold B_P2 vec4; norm_num
    | 3, 0 => unfold B_P2 vec4; norm_num
    | 3, 1 => unfold B_P2 vec4; norm_num
    | 3, 2 => unfold B_P2 vec4; norm_num
    | 3, 3 => unfold B_P2 vec4; norm_num
  · -- Subcase c ≠ 2: mm = (X - c, v₁*(c-2) + 8), mp = 1-step reduction of ((X-2)^2*(X-c), W)
    set d2 := 2 - c
    have hd2 : d2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc2)
    -- Identify mm: m₁.toIdeal = P2_ideal * (X - c, v₁*(c-2) + 8)
    set yc := v₁ * (c - 2) + 8
    have hyc : yc ^ 2 = FEval c := by
      obtain ⟨q, hq⟩ := m₁.dvd
      have hev := congrArg (Polynomial.eval c) hq
      rw [hV_eq, hU_fac] at hev
      simp only [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_mul] at hev
      simp only [yc]
      linarith
    have hrel : c ^ 4 + 18 * c ^ 3 - 12 * c ^ 2 - c * v₁ ^ 2 + 24 * c + 2 * v₁ ^ 2 - 16 * v₁ + 32 = 0 := by
      have hsub : (2 - c) * (c ^ 4 + 18 * c ^ 3 - 12 * c ^ 2 - c * v₁ ^ 2 + 24 * c + 2 * v₁ ^ 2 - 16 * v₁ + 32) = 0 := by
        unfold FEval at hyc
        simp only [yc] at hyc
        linear_combination hyc
      exact (mul_eq_zero.mp hsub).resolve_left hd2
    have hcop_2c : IsCoprime (Polynomial.X - Polynomial.C 2) (Polynomial.X - Polynomial.C c) := by
      refine ⟨Polynomial.C (-d2⁻¹), Polynomial.C (d2⁻¹), ?_⟩
      have h1' : Polynomial.C (-d2⁻¹) * (Polynomial.X - Polynomial.C 2) + Polynomial.C (d2⁻¹) * (Polynomial.X - Polynomial.C c) =
          Polynomial.C (d2⁻¹ * d2) := by
        simp only [d2, map_sub, map_neg, map_mul, map_ofNat]; ring
      rw [h1', inv_mul_cancel₀ hd2, map_one]
    have hdP2 : Polynomial.X - Polynomial.C (2 : ℚ) ∣ FCurve - (Polynomial.C (8 : ℚ)) ^ 2 := by
      refine ⟨Polynomial.X ^ 4 + Polynomial.C 18 * Polynomial.X ^ 3 + Polynomial.C (-12 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C 24 * Polynomial.X + Polynomial.C 32, ?_⟩
      simp only [FCurve, qU, map_neg, map_ofNat]; ring
    have hm1_fac : m₁.toIdeal = P2_ideal * (mumfordDeg1 c yc hyc).toIdeal := by
      rw [mumfordDeg1_toIdeal]
      unfold Mumford.toIdeal P2_ideal pointIdeal
      rw [hU_fac]
      have hd_yc : Polynomial.X - Polynomial.C c ∣ FCurve - (Polynomial.C yc) ^ 2 :=
        (mumfordDeg1 c yc hyc).dvd
      refine (ideal_mul_of_coprime hcop_2c hdP2 hd_yc ?_ ?_).symm
      · rw [hV_eq]; refine ⟨Polynomial.C v₁, ?_⟩; ring
      · rw [hV_eq]; refine ⟨Polynomial.C v₁, ?_⟩; simp only [yc, map_add, map_sub, map_mul, map_ofNat]; ring
    have hmm_eq : mm = mumfordDeg1 c yc hyc := by
      apply mumford_eq_of_idealEquiv
      have hprod : m₁.toIdeal * negP2_ideal =
          Ideal.span {ofP (Polynomial.X - Polynomial.C 2)} * (mumfordDeg1 c yc hyc).toIdeal := by
        rw [hm1_fac]
        calc (P2_ideal * (mumfordDeg1 c yc hyc).toIdeal) * negP2_ideal
            = (P2_ideal * negP2_ideal) * (mumfordDeg1 c yc hyc).toIdeal := by ring
          _ = Ideal.span {ofP (Polynomial.X - Polynomial.C 2)} * (mumfordDeg1 c yc hyc).toIdeal := by
                rw [P2_ideal_mul_negP2]
      exact idealEquiv_trans (idealEquiv_symm hm)
        (idealEquiv_of_mul_principal_left (Polynomial.monic_X_sub_C 2).ne_zero hprod)
    -- Identify mp: compose m₁ * P2 via ideal_mul_of_bezout and reduce 1 step
    set alpha := (12 - v₁) / d2
    set W : Polynomial ℚ := m₁.V + Polynomial.C alpha * m₁.U
    set s1n := -c ^ 3 - 16 * c ^ 2 + 76 * c + v₁ ^ 2 - 24 * v₁ + 64
    set s2n := c ^ 4 + 16 * c ^ 3 - 48 * c ^ 2 - c * v₁ ^ 2 + 112 * c + 4 * v₁ ^ 2 - 48 * v₁ + 112
    set v1n := -(12 - v₁) * s1n + d2 ^ 2 * ((c + 2) * (12 - v₁) - d2 * v₁)
    set s1_new := s1n / d2 ^ 2
    set s2_new := s2n / d2 ^ 2
    set v1_new := v1n / d2 ^ 3
    set v0_new := (12 - v₁) * s2n / d2 ^ 3 - (8 - 2 * v₁ + 2 * c * (12 - v₁) / d2)
    set U_new : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s1_new * Polynomial.X + Polynomial.C s2_new
    set V_new : Polynomial ℚ := Polynomial.C v1_new * Polynomial.X + Polynomial.C v0_new
    have hfac : FCurve - W ^ 2 = Polynomial.C (1 : ℚ) * (m₁.U * (Polynomial.X - Polynomial.C 2)) * U_new := by
      have hd2_sq : d2 ^ 2 ≠ 0 := pow_ne_zero 2 hd2
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd2_sq)
      have hW_s : Polynomial.C d2 * W =
          Polynomial.C d2 * (Polynomial.C v₁ * (Polynomial.X - Polynomial.C 2) + Polynomial.C 8) +
          Polynomial.C (12 - v₁) * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c)) := by
        simp only [W, hV_eq, hU_fac]
        have ha : Polynomial.C d2 * Polynomial.C alpha = Polynomial.C (12 - v₁) := by
          rw [← map_mul]; simp only [alpha, mul_div_cancel₀ _ hd2]
        calc Polynomial.C d2 * (Polynomial.C v₁ * (Polynomial.X - Polynomial.C 2) + Polynomial.C 8 +
              Polynomial.C alpha * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c)))
            = Polynomial.C d2 * (Polynomial.C v₁ * (Polynomial.X - Polynomial.C 2) + Polynomial.C 8) +
              (Polynomial.C d2 * Polynomial.C alpha) * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c)) := by ring
          _ = _ := by rw [ha]
      have hUn_s : Polynomial.C (d2 ^ 2) * U_new =
          Polynomial.C (d2 ^ 2) * Polynomial.X ^ 2 - Polynomial.C s1n * Polynomial.X + Polynomial.C s2n := by
        simp only [U_new, s1_new, s2_new]
        have h1' : Polynomial.C (d2 ^ 2) * Polynomial.C (s1n / d2 ^ 2) = Polynomial.C s1n := by
          rw [← map_mul, mul_div_cancel₀ s1n hd2_sq]
        have h2' : Polynomial.C (d2 ^ 2) * Polynomial.C (s2n / d2 ^ 2) = Polynomial.C s2n := by
          rw [← map_mul, mul_div_cancel₀ s2n hd2_sq]
        calc Polynomial.C (d2 ^ 2) * (Polynomial.X ^ 2 - Polynomial.C (s1n / d2 ^ 2) * Polynomial.X + Polynomial.C (s2n / d2 ^ 2))
            = Polynomial.C (d2 ^ 2) * Polynomial.X ^ 2 - (Polynomial.C (d2 ^ 2) * Polynomial.C (s1n / d2 ^ 2)) * Polynomial.X +
              Polynomial.C (d2 ^ 2) * Polynomial.C (s2n / d2 ^ 2) := by ring
          _ = _ := by rw [h1', h2']
      have hCrel : Polynomial.C (c ^ 4 + 18 * c ^ 3 - 12 * c ^ 2 - c * v₁ ^ 2 + 24 * c + 2 * v₁ ^ 2 - 16 * v₁ + 32) = 0 := by
        rw [hrel, map_zero]
      have hscaled : Polynomial.C (d2 ^ 2) * (FCurve - W ^ 2 - Polynomial.C (1 : ℚ) * (m₁.U * (Polynomial.X - Polynomial.C 2)) * U_new) =
          (Polynomial.X - Polynomial.C 2) ^ 2 * Polynomial.C (c - 2) *
            Polynomial.C (c ^ 4 + 18 * c ^ 3 - 12 * c ^ 2 - c * v₁ ^ 2 + 24 * c + 2 * v₁ ^ 2 - 16 * v₁ + 32) := by
        have hstep : Polynomial.C (d2 ^ 2) * (FCurve - W ^ 2 - Polynomial.C (1 : ℚ) * (m₁.U * (Polynomial.X - Polynomial.C 2)) * U_new) =
            Polynomial.C (d2 ^ 2) * FCurve - (Polynomial.C d2 * W) ^ 2 -
            (m₁.U * (Polynomial.X - Polynomial.C 2)) * (Polynomial.C (d2 ^ 2) * U_new) := by
          simp only [map_pow, map_one]; ring
        rw [hstep, hW_s, hUn_s, hU_fac]
        simp only [FCurve, qU, d2, s1n, s2n, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
        ring
      rw [hCrel, mul_zero] at hscaled
      rw [mul_sub] at hscaled
      exact sub_eq_zero.mp hscaled
    have hmul : m₁.toIdeal * P2_ideal =
        Ideal.span ({ofP (m₁.U * (Polynomial.X - Polynomial.C 2)), wGen - ofP W} : Set (CoordRing FCurve)) := by
      have hbez : (0 : Polynomial ℚ) * m₁.U + Polynomial.C (-v₁ / 16 : ℚ) * (Polynomial.X - Polynomial.C 2) +
          Polynomial.C (1 / 16 : ℚ) * (m₁.V + Polynomial.C 8) = 1 := by
        rw [zero_mul, zero_add, hV_eq]
        have h1' : Polynomial.C (-v₁ / 16 : ℚ) * (Polynomial.X - Polynomial.C 2) +
            Polynomial.C (1 / 16 : ℚ) * (Polynomial.C v₁ * (Polynomial.X - Polynomial.C 2) + Polynomial.C 8 + Polynomial.C 8) =
            Polynomial.C (-v₁ / 16 + (1 / 16) * v₁) * (Polynomial.X - Polynomial.C 2) +
            Polynomial.C ((1 / 16 : ℚ) * 16) := by
          simp only [map_add, map_mul, map_ofNat]; ring
        rw [h1']
        have h0' : -v₁ / 16 + (1 / 16 : ℚ) * v₁ = 0 := by ring
        rw [h0', map_zero, zero_mul, zero_add]; norm_num
      have hW1 : m₁.U ∣ W - m₁.V := ⟨Polynomial.C alpha, by simp only [W]; ring⟩
      have hW2 : Polynomial.X - Polynomial.C 2 ∣ W - Polynomial.C 8 := by
        refine ⟨Polynomial.C v₁ + Polynomial.C alpha * (Polynomial.X - Polynomial.C c), ?_⟩
        simp only [W, hV_eq, hU_fac]; ring
      have hW : m₁.U * (Polynomial.X - Polynomial.C 2) ∣ FCurve - W ^ 2 := by
        refine ⟨U_new, ?_⟩; rw [hfac, map_one, one_mul]
      exact ideal_mul_of_bezout hbez hW1 hW2 hW
    have hV_new : U_new ∣ V_new + W := by
      refine ⟨Polynomial.C alpha, ?_⟩
      have hd2_cube : d2 ^ 3 ≠ 0 := pow_ne_zero 3 hd2
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd2_cube)
      have hv1_eq : d2 ^ 3 * v1_new = v1n := mul_div_cancel₀ _ hd2_cube
      have hv0_eq' : d2 ^ 3 * v0_new = (12 - v₁) * s2n - d2 ^ 3 * (8 - 2 * v₁) - 2 * c * (12 - v₁) * d2 ^ 2 := by
        simp only [v0_new]; field_simp [hd2]; ring
      have ha_eq : d2 ^ 3 * alpha = (12 - v₁) * d2 ^ 2 := by
        simp only [alpha]; field_simp [hd2]
      have hs1_c : d2 ^ 3 * (alpha * s1_new) = (12 - v₁) * s1n := by
        simp only [alpha, s1_new]; field_simp [hd2]
      have hs2_c : d2 ^ 3 * (alpha * s2_new) = (12 - v₁) * s2n := by
        simp only [alpha, s2_new]; field_simp [hd2]
      have hL : Polynomial.C (d2 ^ 3) * (V_new + W) =
          Polynomial.C (d2 ^ 3 * v1_new) * Polynomial.X + Polynomial.C (d2 ^ 3 * v0_new) +
          Polynomial.C (d2 ^ 3) * (Polynomial.C v₁ * (Polynomial.X - Polynomial.C 2) + Polynomial.C 8) +
          Polynomial.C (d2 ^ 3 * alpha) * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c)) := by
        simp only [V_new, W, hV_eq, hU_fac, map_mul]; ring
      have hR : Polynomial.C (d2 ^ 3) * (U_new * Polynomial.C alpha) =
          Polynomial.C (d2 ^ 3 * alpha) * Polynomial.X ^ 2 -
          Polynomial.C (d2 ^ 3 * (alpha * s1_new)) * Polynomial.X +
          Polynomial.C (d2 ^ 3 * (alpha * s2_new)) := by
        simp only [U_new, map_mul]; ring
      rw [hL, hR, hv1_eq, hv0_eq', ha_eq, hs1_c, hs2_c]
      simp only [v1n, d2, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      ring
    have hdvd_new : U_new ∣ FCurve - V_new ^ 2 := dvd_sub_sq_of_reduce hfac hV_new
    set m_cand := mumfordDeg2 s1_new s2_new v1_new v0_new hdvd_new
    have hmp_eq : mp = m_cand := by
      apply mumford_eq_of_idealEquiv
      rw [hmul] at hp
      exact idealEquiv_trans (idealEquiv_symm hp)
        (idealEquiv_reduce_step one_ne_zero (monic_quadratic_poly s1_new s2_new).ne_zero hfac hV_new)
    obtain ⟨hk3_core, hbiq_core⟩ := addP2_deg2_u2zero_core c v₁ hd2 hrel
    set k3n := 4*c ^ 6 + 52*c ^ 5 - 400*c ^ 4 - 4*c ^ 3*v₁ ^ 2 + 1056*c ^ 3 + 28*c ^ 2*v₁ ^ 2 - 96*c ^ 2*v₁ - 1280*c ^ 2 - 64*c*v₁ ^ 2 + 384*c*v₁ + 320*c + 48*v₁ ^ 2 - 384*v₁ + 512
    have hkp_scale : ∀ i : Fin 4, d2 ^ 4 * kummerCoords mp i =
        vec4 (d2 ^ 4) (d2 ^ 2 * s1n) (d2 ^ 2 * s2n) k3n i := by
      intro i
      rw [hmp_eq, kummerCoords_mumfordDeg2]
      match i with
      | 0 => simp only [vec4, mul_one]
      | 1 => simp only [vec4, s1_new]; field_simp [hd2]
      | 2 => simp only [vec4, s2_new]; field_simp [hd2]
      | 3 =>
        simp only [vec4, s1_new, s2_new, v1_new]
        field_simp [hd2]
        linear_combination hk3_core
    refine ⟨1 / 128, by norm_num, ?_⟩
    intro i j
    have hd2_4 : d2 ^ 4 ≠ 0 := pow_ne_zero 4 hd2
    apply mul_left_cancel₀ (show (128 * d2 ^ 4 : ℚ) ≠ 0 by positivity)
    have h1' : (128 * d2 ^ 4) * (kummerCoords mp i * kummerCoords mm j + kummerCoords mp j * kummerCoords mm i) =
        128 * ((d2 ^ 4 * kummerCoords mp i) * kummerCoords mm j + (d2 ^ 4 * kummerCoords mp j) * kummerCoords mm i) := by ring
    rw [h1', hkp_scale i, hkp_scale j, hmm_eq, kummerCoords_mumfordDeg1, hk1]
    have hcore := hbiq_core i j
    calc 128 * (vec4 (d2 ^ 4) (d2 ^ 2 * s1n) (d2 ^ 2 * s2n) k3n i * vec4 0 1 c (c ^ 2) j +
            vec4 (d2 ^ 4) (d2 ^ 2 * s1n) (d2 ^ 2 * s2n) k3n j * vec4 0 1 c (c ^ 2) i)
        = d2 ^ 4 * B_P2 i j (vec4 1 (c + 2) (2 * c)
            (v₁ ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48))) := hcore
      _ = 128 * d2 ^ 4 * (1 / 128 * B_P2 i j (vec4 1 (c + 2) (2 * c)
            (v₁ ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)))) := by ring

/-- Helper for `addP2` when `m₁` has degree 2 and `U(2) ≠ 0`: computes `m₁ + (±P2)` in one step. -/
lemma idealEquiv_add_P2_deg2_u2ne {m₁ m_res : Mumford FCurve} {w8 : ℚ}
    (h2 : m₁.U.natDegree = 2)
    (hw8 : w8 ^ 2 = 64)
    (hU2 : m₁.U.eval 2 ≠ 0)
    (hrel : IdealEquiv (m₁.toIdeal * pointIdeal 2 w8) m_res.toIdeal) :
    let s₁ := -m₁.U.coeff 1
    let s₂ := m₁.U.coeff 0
    let v₁ := m₁.V.coeff 1
    let v₀ := m₁.V.coeff 0
    let d := 4 - 2 * s₁ + s₂
    d ≠ 0 ∧ ∀ i : Fin 4, d ^ 2 * kummerCoords m_res i =
      vec4 (d ^ 2) (p2A1 s₁ s₂ v₁ + w8 * p2B1 v₁ v₀)
        (p2A2 s₁ s₂ v₁ + w8 * p2B2 s₁ s₂ v₁ v₀)
        (p2A3 s₁ s₂ v₁ + w8 * p2B3 s₁ s₂ v₁ v₀) i := by
  intro s₁ s₂ v₁ v₀ d
  have hU : m₁.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
    eq_quadratic_of_monic_deg_two m₁.monic h2
  have hV : m₁.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
    eq_linear_of_deg_lt_two (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
  have hd : d ≠ 0 := by
    rw [hU] at hU2
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hU2
    intro hd0; apply hU2; linarith
  obtain ⟨hA, hB⟩ := mumford_deg2_eqs m₁ h2
  have hA' : 2 * v₁ * v₀ = deg2A s₁ s₂ v₁ := hA
  have hB' : v₀ ^ 2 = deg2B s₁ s₂ v₁ := hB
  set N := w8 - 2 * v₁ - v₀
  set W : Polynomial ℚ := m₁.V + Polynomial.C (N / d) * m₁.U
  set s1w := N ^ 2 - d ^ 2 * (s₁ + 18)
  set s2w := 4*s₁ ^ 4 - 4*s₁ ^ 3*s₂ + 56*s₁ ^ 3 + s₁ ^ 2*s₂ ^ 2 - 68*s₁ ^ 2*s₂ - 320*s₁ ^ 2 +
    22*s₁*s₂ ^ 2 + 208*s₁*s₂ + s₁*v₀ ^ 2 - 2*s₁*v₀*w8 - 4*s₁*v₁ ^ 2 + s₁*w8 ^ 2 + 480*s₁ -
    s₂ ^ 3 - 20*s₂ ^ 2 + 2*s₂*v₀*v₁ + 4*s₂*v₁ ^ 2 - 2*s₂*v₁*w8 - 112*s₂ - 2*v₀ ^ 2 + 4*v₀*w8 +
    8*v₁ ^ 2 - 2*w8 ^ 2 - 192
  set v1w := -N * s1w + d ^ 2 * (s₁ * N - d * v₁)
  set s1_new := s1w / d ^ 2
  set s2_new := s2w / d ^ 2
  set v1_new := v1w / d ^ 3
  set v0_new := N * s2w / d ^ 3 - N * s₂ / d - v₀
  set U_new : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s1_new * Polynomial.X + Polynomial.C s2_new
  set V_new : Polynomial ℚ := Polynomial.C v1_new * Polynomial.X + Polynomial.C v0_new
  have hcop : IsCoprime m₁.U (Polynomial.X - Polynomial.C 2) := by
    refine ⟨Polynomial.C (d⁻¹), Polynomial.C (-d⁻¹) * (Polynomial.X + Polynomial.C (2 - s₁)), ?_⟩
    rw [hU]
    have h1' : Polynomial.C (d⁻¹) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) +
        Polynomial.C (-d⁻¹) * (Polynomial.X + Polynomial.C (2 - s₁)) * (Polynomial.X - Polynomial.C 2) =
        Polynomial.C (d⁻¹ * d) := by
      simp only [d, map_add, map_sub, map_neg, map_mul, map_ofNat]; ring
    rw [h1', inv_mul_cancel₀ hd, map_one]
  have hd_w8 : Polynomial.X - Polynomial.C (2 : ℚ) ∣ FCurve - (Polynomial.C w8) ^ 2 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, eval_FCurve,
      Polynomial.eval_pow, Polynomial.eval_C, hw8]
    unfold FEval; norm_num
  have hW1 : m₁.U ∣ W - m₁.V := ⟨Polynomial.C (N / d), by simp only [W]; ring⟩
  have hW2 : Polynomial.X - Polynomial.C (2 : ℚ) ∣ W - Polynomial.C w8 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
    simp only [W, hU, hV, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hd_ev : (2 : ℚ) ^ 2 - s₁ * 2 + s₂ = d := by simp only [d]; ring
    rw [hd_ev, div_mul_cancel₀ N hd]
    simp only [N]; ring
  have hmul : m₁.toIdeal * pointIdeal 2 w8 =
      Ideal.span ({ofP (m₁.U * (Polynomial.X - Polynomial.C 2)), wGen - ofP W} : Set (CoordRing FCurve)) :=
    ideal_mul_of_coprime hcop m₁.dvd hd_w8 hW1 hW2
  have hfac : FCurve - W ^ 2 = Polynomial.C (1 : ℚ) * (m₁.U * (Polynomial.X - Polynomial.C 2)) * U_new := by
    have hd_sq : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_sq)
    have hW_s : Polynomial.C d * W = Polynomial.C d * m₁.V + Polynomial.C N * m₁.U := by
      simp only [W]
      have : Polynomial.C d * Polynomial.C (N / d) = Polynomial.C N := by
        rw [← map_mul, mul_div_cancel₀ N hd]
      calc Polynomial.C d * (m₁.V + Polynomial.C (N / d) * m₁.U)
          = Polynomial.C d * m₁.V + (Polynomial.C d * Polynomial.C (N / d)) * m₁.U := by ring
        _ = _ := by rw [this]
    have hUn_s : Polynomial.C (d ^ 2) * U_new =
        Polynomial.C (d ^ 2) * Polynomial.X ^ 2 - Polynomial.C s1w * Polynomial.X + Polynomial.C s2w := by
      simp only [U_new, s1_new, s2_new]
      have h1' : Polynomial.C (d ^ 2) * Polynomial.C (s1w / d ^ 2) = Polynomial.C s1w := by
        rw [← map_mul, mul_div_cancel₀ s1w hd_sq]
      have h2' : Polynomial.C (d ^ 2) * Polynomial.C (s2w / d ^ 2) = Polynomial.C s2w := by
        rw [← map_mul, mul_div_cancel₀ s2w hd_sq]
      calc Polynomial.C (d ^ 2) * (Polynomial.X ^ 2 - Polynomial.C (s1w / d ^ 2) * Polynomial.X + Polynomial.C (s2w / d ^ 2))
          = Polynomial.C (d ^ 2) * Polynomial.X ^ 2 - (Polynomial.C (d ^ 2) * Polynomial.C (s1w / d ^ 2)) * Polynomial.X +
            Polynomial.C (d ^ 2) * Polynomial.C (s2w / d ^ 2) := by ring
        _ = _ := by rw [h1', h2']
    have hCw : Polynomial.C (w8 ^ 2 - 64) = 0 := by rw [hw8, sub_self, map_zero]
    have hCc0 : Polynomial.C (v₀ ^ 2 - deg2B s₁ s₂ v₁) = 0 := by rw [hB', sub_self, map_zero]
    have hCc1 : Polynomial.C (2 * v₁ * v₀ - deg2A s₁ s₂ v₁) = 0 := by rw [hA', sub_self, map_zero]
    have hscaled : Polynomial.C (d ^ 2) * (FCurve - W ^ 2 - Polynomial.C (1 : ℚ) * (m₁.U * (Polynomial.X - Polynomial.C 2)) * U_new) =
        (m₁.U * Polynomial.C (-d)) * Polynomial.C (w8 ^ 2 - 64) +
        ((Polynomial.X - Polynomial.C 2) * (-Polynomial.X + Polynomial.C (s₁ - 2)) * Polynomial.C (-d)) * Polynomial.C (v₀ ^ 2 - deg2B s₁ s₂ v₁) +
        ((-Polynomial.C 2 * Polynomial.X + Polynomial.C s₂) * (Polynomial.X - Polynomial.C 2) * Polynomial.C (-d)) * Polynomial.C (2 * v₁ * v₀ - deg2A s₁ s₂ v₁) := by
      have hstep : Polynomial.C (d ^ 2) * (FCurve - W ^ 2 - Polynomial.C (1 : ℚ) * (m₁.U * (Polynomial.X - Polynomial.C 2)) * U_new) =
          Polynomial.C (d ^ 2) * FCurve - (Polynomial.C d * W) ^ 2 -
          (m₁.U * (Polynomial.X - Polynomial.C 2)) * (Polynomial.C (d ^ 2) * U_new) := by
        simp only [map_pow, map_one]; ring
      rw [hstep, hW_s, hUn_s, hU, hV]
      simp only [FCurve, qU, d, N, s1w, s2w, deg2A, deg2B, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rw [hCw, hCc0, hCc1, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hscaled
    rw [mul_sub] at hscaled
    exact sub_eq_zero.mp hscaled
  have hV_new : U_new ∣ V_new + W := by
    refine ⟨Polynomial.C (N / d), ?_⟩
    have hd_cube : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_cube)
    have hv1_eq : d ^ 3 * v1_new = v1w := mul_div_cancel₀ _ hd_cube
    have hv0_eq : d ^ 3 * v0_new = N * s2w - d ^ 2 * N * s₂ - d ^ 3 * v₀ := by
      simp only [v0_new]; field_simp [hd]
    have hNd : d ^ 3 * (N / d) = d ^ 2 * N := by field_simp [hd]
    have hNs1 : d ^ 3 * ((N / d) * s1_new) = N * s1w := by simp only [s1_new]; field_simp [hd]
    have hNs2 : d ^ 3 * ((N / d) * s2_new) = N * s2w := by simp only [s2_new]; field_simp [hd]
    have hL : Polynomial.C (d ^ 3) * (V_new + W) =
        Polynomial.C (d ^ 3 * v1_new) * Polynomial.X + Polynomial.C (d ^ 3 * v0_new) +
        Polynomial.C (d ^ 3) * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) +
        Polynomial.C (d ^ 3 * (N / d)) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) := by
      simp only [V_new, W, hU, hV, map_mul]; ring
    have hR : Polynomial.C (d ^ 3) * (U_new * Polynomial.C (N / d)) =
        Polynomial.C (d ^ 3 * (N / d)) * Polynomial.X ^ 2 -
        Polynomial.C (d ^ 3 * ((N / d) * s1_new)) * Polynomial.X +
        Polynomial.C (d ^ 3 * ((N / d) * s2_new)) := by
      simp only [U_new, map_mul]; ring
    rw [hL, hR, hv1_eq, hv0_eq, hNd, hNs1, hNs2]
    simp only [v1w, map_add, map_sub, map_mul, map_pow, map_neg]
    ring
  have hdvd_new : U_new ∣ FCurve - V_new ^ 2 := dvd_sub_sq_of_reduce hfac hV_new
  set m_cand := mumfordDeg2 s1_new s2_new v1_new v0_new hdvd_new
  have hm_eq : m_res = m_cand := by
    apply mumford_eq_of_idealEquiv
    rw [hmul] at hrel
    exact idealEquiv_trans (idealEquiv_symm hrel)
      (idealEquiv_reduce_step one_ne_zero (monic_quadratic_poly s1_new s2_new).ne_zero hfac hV_new)
  refine ⟨hd, ?_⟩
  intro i
  rw [hm_eq, kummerCoords_mumfordDeg2]
  match i with
  | 0 => simp only [vec4, mul_one]
  | 1 =>
    simp only [vec4, s1_new]
    rw [mul_div_cancel₀ s1w (pow_ne_zero 2 hd)]
    exact addP2_deg2_s1_eq s₁ s₂ v₁ v₀ w8 hw8 hA' hB'
  | 2 =>
    simp only [vec4, s2_new]
    rw [mul_div_cancel₀ s2w (pow_ne_zero 2 hd)]
    exact addP2_deg2_s2_eq s₁ s₂ v₁ v₀ w8 hw8 hA' hB'
  | 3 =>
    simp only [vec4, s1_new, s2_new, v1_new]
    have hk3 := addP2_deg2_k3_eq s₁ s₂ v₁ v₀ w8 hw8 hA' hB'
    dsimp only at hk3
    field_simp [hd]
    linear_combination hk3

/-- Compatibility of `kummerCoords` with translation by `P2` via the biquadratic form `B_P2`. -/
theorem kummerCoords_add_P2 {m₁ mp mm : Mumford FCurve}
    (hp : IdealEquiv (m₁.toIdeal * P2_ideal) mp.toIdeal)
    (hm : IdealEquiv (m₁.toIdeal * negP2_ideal) mm.toIdeal) :
    ∃ lam : ℚ, lam ≠ 0 ∧ ∀ i j : Fin 4,
      kummerCoords mp i * kummerCoords mm j + kummerCoords mp j * kummerCoords mm i =
        lam * B_P2 i j (kummerCoords m₁) := by
  by_cases h0 : m₁.U.natDegree = 0
  · have hU : m₁.U = 1 := eq_one_of_monic_deg_zero m₁.monic h0
    have hV : m₁.V = 0 := by rcases m₁.degV with hv | hv; exact hv; omega
    have hm1_eq : m₁ = mumfordZero := mumford_ext hU hV
    have hP2_m : P2_ideal = (mumfordDeg1 2 8 (by unfold FEval; norm_num)).toIdeal := rfl
    have hnegP2_m : negP2_ideal = (mumfordDeg1 2 (-8) (by unfold FEval; norm_num)).toIdeal := rfl
    have hmp_eq : mp = mumfordDeg1 2 8 (by unfold FEval; norm_num) := by
      apply mumford_eq_of_idealEquiv
      rw [hm1_eq, mumfordZero_toIdeal, Ideal.top_mul, hP2_m] at hp
      exact idealEquiv_symm hp
    have hmm_eq : mm = mumfordDeg1 2 (-8) (by unfold FEval; norm_num) := by
      apply mumford_eq_of_idealEquiv
      rw [hm1_eq, mumfordZero_toIdeal, Ideal.top_mul, hnegP2_m] at hm
      exact idealEquiv_symm hm
    refine ⟨2, by norm_num, ?_⟩
    intro i j
    rw [hm1_eq, hmp_eq, hmm_eq, kummerCoords_mumfordZero, kummerCoords_mumfordDeg1, kummerCoords_mumfordDeg1]
    match i, j with
    | 0, 0 => unfold B_P2 vec4; norm_num
    | 0, 1 => unfold B_P2 vec4; norm_num
    | 0, 2 => unfold B_P2 vec4; norm_num
    | 0, 3 => unfold B_P2 vec4; norm_num
    | 1, 0 => unfold B_P2 vec4; norm_num
    | 1, 1 => unfold B_P2 vec4; norm_num
    | 1, 2 => unfold B_P2 vec4; norm_num
    | 1, 3 => unfold B_P2 vec4; norm_num
    | 2, 0 => unfold B_P2 vec4; norm_num
    | 2, 1 => unfold B_P2 vec4; norm_num
    | 2, 2 => unfold B_P2 vec4; norm_num
    | 2, 3 => unfold B_P2 vec4; norm_num
    | 3, 0 => unfold B_P2 vec4; norm_num
    | 3, 1 => unfold B_P2 vec4; norm_num
    | 3, 2 => unfold B_P2 vec4; norm_num
    | 3, 3 => unfold B_P2 vec4; norm_num
  · by_cases h1 : m₁.U.natDegree = 1
    · set c := -m₁.U.coeff 0
      set y := m₁.V.coeff 0
      have hU : m₁.U = Polynomial.X - Polynomial.C c := eq_linear_of_monic_deg_one m₁.monic h1
      have hV : m₁.V = Polynomial.C y :=
        eq_const_of_deg_lt_one (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      have hy : y ^ 2 = FEval c := by
        obtain ⟨q, hq⟩ := m₁.dvd
        have hev := congrArg (Polynomial.eval c) hq
        rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV, Polynomial.eval_C,
          hU, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul] at hev
        linarith
      have hm1_eq : m₁ = mumfordDeg1 c y hy := mumford_ext hU hV
      by_cases hc2 : c = 2
      · have hy64 : y ^ 2 = 64 := by rw [hy, hc2]; unfold FEval; norm_num
        have hy_cases : y = 8 ∨ y = -8 := by
          have : (y - 8) * (y + 8) = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have hcase_pos : ∀ {m₁' mp' mm' : Mumford FCurve},
            m₁'.toIdeal = P2_ideal → kummerCoords m₁' = vec4 0 1 2 4 →
            IdealEquiv (m₁'.toIdeal * P2_ideal) mp'.toIdeal →
            IdealEquiv (m₁'.toIdeal * negP2_ideal) mm'.toIdeal →
            ∃ lam : ℚ, lam ≠ 0 ∧ ∀ i j : Fin 4,
              kummerCoords mp' i * kummerCoords mm' j + kummerCoords mp' j * kummerCoords mm' i =
                lam * B_P2 i j (kummerCoords m₁') := by
          intro m₁' mp' mm' hm1' hk1' hp' hm'
          have hmp' : mp' = mumford2P2 := by
            apply mumford_eq_of_idealEquiv
            rw [hm1', P2_ideal_sq_eq] at hp'
            exact idealEquiv_symm hp'
          have hmm' : mm' = mumfordZero := by
            apply mumford_eq_of_idealEquiv
            rw [hm1', P2_ideal_mul_negP2] at hm'
            rw [mumfordZero_toIdeal]
            exact idealEquiv_trans (idealEquiv_symm hm')
              ⟨1, ofP (Polynomial.X - Polynomial.C 2), one_ne_zero,
                (ofPoly_eq_zero_iff _).not.mpr (Polynomial.monic_X_sub_C 2).ne_zero, by simp⟩
          refine ⟨1 / 128, by norm_num, ?_⟩
          intro i j
          rw [hk1', hmp', hmm', kummerCoords_mumford2P2, kummerCoords_mumfordZero]
          match i, j with
          | 0, 0 => unfold B_P2 vec4; norm_num
          | 0, 1 => unfold B_P2 vec4; norm_num
          | 0, 2 => unfold B_P2 vec4; norm_num
          | 0, 3 => unfold B_P2 vec4; norm_num
          | 1, 0 => unfold B_P2 vec4; norm_num
          | 1, 1 => unfold B_P2 vec4; norm_num
          | 1, 2 => unfold B_P2 vec4; norm_num
          | 1, 3 => unfold B_P2 vec4; norm_num
          | 2, 0 => unfold B_P2 vec4; norm_num
          | 2, 1 => unfold B_P2 vec4; norm_num
          | 2, 2 => unfold B_P2 vec4; norm_num
          | 2, 3 => unfold B_P2 vec4; norm_num
          | 3, 0 => unfold B_P2 vec4; norm_num
          | 3, 1 => unfold B_P2 vec4; norm_num
          | 3, 2 => unfold B_P2 vec4; norm_num
          | 3, 3 => unfold B_P2 vec4; norm_num
        rcases hy_cases with hy8 | hy8
        · exact hcase_pos
            (by rw [hm1_eq, mumfordDeg1_toIdeal, hc2, hy8]; rfl)
            (by rw [hm1_eq, kummerCoords_mumfordDeg1, hc2]; norm_num) hp hm
        · obtain ⟨hp', hm'⟩ := idealEquiv_add_P2_neg hp hm
          have hnm_id : (negMumford m₁).toIdeal = P2_ideal := by
            unfold Mumford.toIdeal negMumford P2_ideal pointIdeal; dsimp
            rw [hU, hV, hc2, hy8, ← map_neg]; norm_num
          have hnm_k : kummerCoords (negMumford m₁) = vec4 0 1 2 4 := by
            rw [kummerCoords_negMumford, hm1_eq, kummerCoords_mumfordDeg1, hc2]; norm_num
          obtain ⟨lam, hlam, hbiq⟩ := hcase_pos hnm_id hnm_k hp' hm'
          refine ⟨lam, hlam, ?_⟩
          intro i j
          have h1' := hbiq i j
          rw [kummerCoords_negMumford, kummerCoords_negMumford, kummerCoords_negMumford] at h1'
          linarith
      · -- deg 1, c ≠ 2: no reduction needed!
        set d2 := 2 - c
        have hd2 : d2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc2)
        have hbuild : ∀ (w8 : ℚ) (m_res : Mumford FCurve),
            w8 ^ 2 = 64 → IdealEquiv (m₁.toIdeal * pointIdeal 2 w8) m_res.toIdeal →
            kummerCoords m_res = vec4 1 (c + 2) (2 * c)
              (((w8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) := by
          intro w8 m_res hw8 hrel
          have hcop : IsCoprime (Polynomial.X - Polynomial.C c) (Polynomial.X - Polynomial.C 2) := by
            refine ⟨Polynomial.C (d2⁻¹), Polynomial.C (-d2⁻¹), ?_⟩
            have h1' : Polynomial.C (d2⁻¹) * (Polynomial.X - Polynomial.C c) + Polynomial.C (-d2⁻¹) * (Polynomial.X - Polynomial.C 2) =
                Polynomial.C (d2⁻¹ * d2) := by
              simp only [d2, map_sub, map_neg, map_mul, map_ofNat]; ring
            rw [h1', inv_mul_cancel₀ hd2, map_one]
          have hd_w8 : Polynomial.X - Polynomial.C (2 : ℚ) ∣ FCurve - (Polynomial.C w8) ^ 2 := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, eval_FCurve,
              Polynomial.eval_pow, Polynomial.eval_C, hw8]
            unfold FEval; norm_num
          set v1c := (w8 - y) / d2
          set v0c := y - c * v1c
          set U_c : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (c + 2) * Polynomial.X + Polynomial.C (2 * c)
          set V_c : Polynomial ℚ := Polynomial.C v1c * Polynomial.X + Polynomial.C v0c
          have hUc_fac : (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C 2) = U_c := by
            simp only [U_c, map_add, map_mul, map_ofNat]; ring
          have hW1 : Polynomial.X - Polynomial.C c ∣ V_c - Polynomial.C y := by
            refine ⟨Polynomial.C v1c, ?_⟩
            simp only [V_c, v0c, map_sub, map_mul]; ring
          have hW2 : Polynomial.X - Polynomial.C 2 ∣ V_c - Polynomial.C w8 := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
            simp only [V_c, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, v0c, v1c, d2]
            field_simp [hd2]; ring
          have hmul : m₁.toIdeal * pointIdeal 2 w8 =
              Ideal.span ({ofP U_c, wGen - ofP V_c} : Set (CoordRing FCurve)) := by
            rw [hm1_eq, mumfordDeg1_toIdeal]
            unfold pointIdeal
            have hd_c : Polynomial.X - Polynomial.C c ∣ FCurve - (Polynomial.C y) ^ 2 :=
              (mumfordDeg1 c y hy).dvd
            have hstep := ideal_mul_of_coprime hcop hd_c hd_w8 hW1 hW2
            rwa [hUc_fac] at hstep
          have hdvd_c : U_c ∣ FCurve - V_c ^ 2 := by
            rw [← hUc_fac]
            apply IsCoprime.mul_dvd hcop
            · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
              simp only [V_c, Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              have : v1c * c + v0c = y := by simp only [v0c]; ring
              rw [this, hy, sub_self]
            · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
              simp only [V_c, Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              have hval : v1c * 2 + v0c = w8 := by
                simp only [v0c, v1c, d2]; field_simp [hd2]; ring
              rw [hval, hw8]; unfold FEval; norm_num
          have hres_eq : m_res = mumfordDeg2 (c + 2) (2 * c) v1c v0c hdvd_c := by
            apply mumford_eq_of_idealEquiv
            rw [hmul] at hrel
            exact idealEquiv_symm hrel
          rw [hres_eq, kummerCoords_mumfordDeg2]
          congr 1; ring
        have hkp := hbuild 8 mp (by norm_num) hp
        have hkm := hbuild (-8) mm (by norm_num) hm
        refine ⟨2 / d2 ^ 2, div_ne_zero (by norm_num) (pow_ne_zero 2 hd2), ?_⟩
        intro i j
        rw [hkp, hkm, hm1_eq, kummerCoords_mumfordDeg1]
        have hy4 : y ^ 4 = FEval c ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
        have hsym : ∀ a b : Fin 4,
            (vec4 1 (c + 2) (2 * c) (((8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) a *
              vec4 1 (c + 2) (2 * c) (((-8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) b +
              vec4 1 (c + 2) (2 * c) (((8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) b *
              vec4 1 (c + 2) (2 * c) (((-8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) a =
              2 / d2 ^ 2 * B_P2 a b (vec4 0 1 c (c ^ 2))) →
            (vec4 1 (c + 2) (2 * c) (((8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) b *
              vec4 1 (c + 2) (2 * c) (((-8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) a +
              vec4 1 (c + 2) (2 * c) (((8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) a *
              vec4 1 (c + 2) (2 * c) (((-8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) b =
              2 / d2 ^ 2 * B_P2 b a (vec4 0 1 c (c ^ 2))) := by
          intro a b hab; rw [B_P2_symm b a, add_comm]; exact hab
        have h_base : ∀ (a b : Fin 4), (a.val ≤ b.val) →
            vec4 1 (c + 2) (2 * c) (((8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) a *
              vec4 1 (c + 2) (2 * c) (((-8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) b +
              vec4 1 (c + 2) (2 * c) (((8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) b *
              vec4 1 (c + 2) (2 * c) (((-8 - y) / d2) ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) a =
              2 / d2 ^ 2 * B_P2 a b (vec4 0 1 c (c ^ 2)) := by
          intro a b _hab
          match a, b with
          | 0, 0 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; ring
          | 0, 1 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; ring
          | 0, 2 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; ring
          | 0, 3 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; unfold FEval at hy; linear_combination 2 * hy
          | 1, 1 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; ring
          | 1, 2 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; ring
          | 1, 3 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; unfold FEval at hy; linear_combination 2 * (c + 2) * hy
          | 2, 2 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; ring
          | 2, 3 => unfold B_P2 vec4; field_simp [hd2]; simp only [d2]; unfold FEval at hy; linear_combination 2 * c * hy
          | 3, 3 =>
            unfold B_P2 vec4
            field_simp [hd2]
            simp only [d2]
            unfold FEval at hy hy4
            have h1' : ((8 - y) ^ 2 - (2 - c) ^ 2 * ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) *
                ((-8 - y) ^ 2 - (2 - c) ^ 2 * ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) =
                y ^ 4 - 2 * y ^ 2 * (64 + (2 - c) ^ 2 * ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) +
                (64 - (2 - c) ^ 2 * ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) ^ 2 := by ring
            have h2' : 2 * (((8 - y) ^ 2 - (2 - c) ^ 2 * ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48)) *
                ((-8 - y) ^ 2 - (2 - c) ^ 2 * ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48))) =
                2 * (2 - c) ^ 2 * (256 * 1 ^ 2 + 1536 * 1 * c + 128 * 1 * c ^ 2 - 2304 * c ^ 2 + 128 * c * c ^ 2 + 16 * (c ^ 2) ^ 2) := by
              rw [h1', hy4, hy]; ring
            linear_combination h2'
          | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => omega
        by_cases hle : i.val ≤ j.val
        · exact h_base i j hle
        · exact hsym j i (h_base j i (by omega))
    · -- deg 2
      have h2 : m₁.U.natDegree = 2 := by have := m₁.degU; omega
      by_cases hU2 : m₁.U.eval 2 = 0
      · have hV2_sq : (m₁.V.eval 2) ^ 2 = 64 := by
          obtain ⟨q, hq⟩ := m₁.dvd
          have hev := congrArg (Polynomial.eval 2) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, Polynomial.eval_mul, hU2, zero_mul] at hev
          unfold FEval at hev; linarith
        have hV2_cases : m₁.V.eval 2 = 8 ∨ m₁.V.eval 2 = -8 := by
          have : (m₁.V.eval 2 - 8) * (m₁.V.eval 2 + 8) = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases hV2_cases with hv8 | hv8
        · exact kummerCoords_add_P2_deg2_u2zero_pos h2 hU2 hv8 hp hm
        · obtain ⟨hp', hm'⟩ := idealEquiv_add_P2_neg hp hm
          have hV2' : (negMumford m₁).V.eval 2 = 8 := by
            unfold negMumford; dsimp; rw [Polynomial.eval_neg, hv8]; norm_num
          obtain ⟨lam, hlam, hbiq⟩ :=
            kummerCoords_add_P2_deg2_u2zero_pos (m₁ := negMumford m₁) h2 hU2 hV2' hp' hm'
          refine ⟨lam, hlam, ?_⟩
          intro i j
          have h1' := hbiq i j
          rw [kummerCoords_negMumford, kummerCoords_negMumford, kummerCoords_negMumford] at h1'
          linarith
      · -- deg 2, U(2) ≠ 0
        obtain ⟨hd, hkp⟩ := idealEquiv_add_P2_deg2_u2ne h2 (w8 := 8) (by norm_num) hU2 hp
        obtain ⟨_, hkm⟩ := idealEquiv_add_P2_deg2_u2ne h2 (w8 := -8) (by norm_num) hU2 hm
        set s₁ := -m₁.U.coeff 1
        set s₂ := m₁.U.coeff 0
        set v₁ := m₁.V.coeff 1
        set v₀ := m₁.V.coeff 0
        set d := 4 - 2 * s₁ + s₂
        obtain ⟨hA, hB⟩ := mumford_deg2_eqs m₁ h2
        have hbiq := addP2_deg2_biquad_core s₁ s₂ v₁ v₀ hA hB
        have hk1 : kummerCoords m₁ = vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)) := by
          unfold kummerCoords; rw [h2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; rfl
        refine ⟨2 / d ^ 2, div_ne_zero (by norm_num) (pow_ne_zero 2 hd), ?_⟩
        intro i j
        have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
        apply mul_left_cancel₀ hd4
        have hL : d ^ 4 * (kummerCoords mp i * kummerCoords mm j + kummerCoords mp j * kummerCoords mm i) =
            (d ^ 2 * kummerCoords mp i) * (d ^ 2 * kummerCoords mm j) +
            (d ^ 2 * kummerCoords mp j) * (d ^ 2 * kummerCoords mm i) := by ring
        rw [hL, hkp i, hkp j, hkm i, hkm j, hk1]
        have hcore := hbiq i j
        have hneg_eq : ∀ idx : Fin 4,
            vec4 (d ^ 2) (p2A1 s₁ s₂ v₁ + -8 * p2B1 v₁ v₀) (p2A2 s₁ s₂ v₁ + -8 * p2B2 s₁ s₂ v₁ v₀)
              (p2A3 s₁ s₂ v₁ + -8 * p2B3 s₁ s₂ v₁ v₀) idx =
            vec4 (d ^ 2) (p2A1 s₁ s₂ v₁ - 8 * p2B1 v₁ v₀) (p2A2 s₁ s₂ v₁ - 8 * p2B2 s₁ s₂ v₁ v₀)
              (p2A3 s₁ s₂ v₁ - 8 * p2B3 s₁ s₂ v₁ v₀) idx := by
          intro idx; match idx with | 0 => rfl | 1 => unfold vec4; ring | 2 => unfold vec4; ring | 3 => unfold vec4; ring
        rw [hneg_eq i, hneg_eq j, hcore]
        field_simp [hd]
        simp only [d]; ring

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
