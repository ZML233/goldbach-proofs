import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GradedRingB
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GenericFiberSides

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
# Generic Fiber Containment (`lem:descent`, `lem:last`, `thm:generic`)

Original formalization of Section 6 (`lem:descent`, `lem:last`, `thm:generic`)
from the CC BY 4.0 paper:
Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi,
Weakly F-regular local domains that are not strongly F-regular: Applications to
localization at one element, test ideals, and uniformity for Frobenius powers (December 2026).

In characteristic 2 over `K = A[1/t]` (`A = (ZMod 2)[t]_{(t)}`), this module establishes:
1. `lem_descent`: single-step descent in `V (2 * q + 1) m` modulo `u^q`, `v^q`, and `deltaVar`.
2. `lem_last`: terminal decomposition of `V (2 * q + 1) (q + 1)` along `x^q`, `y^q`, `z^q`
   using the explicit normal-form projectors `nfX`, `nfY`, `nfZ` and `exists_homog_sub_mem_J_pow`.
3. `thm_generic_V`: `q`-step descent plus `lem_last` giving
   `V (2 * q + 1) (2 * q + 1) ⊆ (u^q, v^q, a^q, b^q, c^q) * V (q + 1) (q + 1)`.
4. `V_nn_clear_denom` and `delta_Rt_mul_X_sq_pow_mem_IRt_frob`: denominator clearing from
   `V n n` to `B` and localization to `Rt`, showing `delta_Rt * (X_Rt ^ 2) ^ (2 ^ e) ∈ IRt^[2^e]`.
-/

/-!
## Part 1: Characteristic-2 helpers on `SK` and `lem:descent`
-/

private theorem char2_add_self_SK (f : SK) : f + f = 0 := by
  ext μ
  simp [char2_add_self_K]

private theorem deltaVar_pow_mul_mem_V {d m r : ℕ} {g : SK} (hg : g ∈ V d m) :
    deltaVar ^ r * g ∈ V d (r + m) := by
  have hpow : (deltaVar : SK) ^ r ∈ V (r * 0) (r * 1) := pow_mem_V deltaVar_mem_V r
  have hmul := mul_mem_V hpow hg
  simpa [mul_zero, zero_add, mul_one] using hmul

/-- Lemma `lem:descent`: for `q = 2^e` and `m ≥ q`, every form in `V (2 * q + 1) m`
    decomposes as `uK^q * G₁ + vK^q * G₂ + deltaVar * H` with `G₁, G₂ ∈ V (q + 1) (m - q)`
    and `H ∈ V (2 * q + 1) (m - 1)`. -/
theorem lem_descent (e m : ℕ) (hm : 2 ^ e ≤ m) {F : SK} (hF : F ∈ V (2 * 2 ^ e + 1) m) :
    ∃ G₁ ∈ V (2 ^ e + 1) (m - 2 ^ e),
      ∃ G₂ ∈ V (2 ^ e + 1) (m - 2 ^ e),
        ∃ H ∈ V (2 * 2 ^ e + 1) (m - 1),
          F = uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂ + deltaVar * H := by
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow hm
  have hd1 : 1 ≤ 2 ^ e + 1 := Nat.le_add_left 1 (2 ^ e)
  obtain ⟨⟨ξ₁, ξ₂⟩, hξ⟩ := lem_edge e m hm (rho (2 * 2 ^ e + 1) m ⟨F, hF⟩)
  obtain ⟨⟨G₁, hG₁⟩, hρ₁⟩ := rho_surjective (2 ^ e + 1) (m - 2 ^ e) hd1 ξ₁
  obtain ⟨⟨G₂, hG₂⟩, hρ₂⟩ := rho_surjective (2 ^ e + 1) (m - 2 ^ e) hd1 ξ₂
  set C : SK := uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂
  have hC : C ∈ V (2 * 2 ^ e + 1) m := edge_combo_mem_V hm hG₁ hG₂
  have hdiff_mem : F - C ∈ V (2 * 2 ^ e + 1) m := Submodule.sub_mem _ hF hC
  have hρC : rho (2 * 2 ^ e + 1) m ⟨C, hC⟩ = rho (2 * 2 ^ e + 1) m ⟨F, hF⟩ := by
    rw [rho_edge_combo hm hG₁ hG₂, hρ₁, hρ₂, hξ]
  have hρ0 : rho (2 * 2 ^ e + 1) m ⟨F - C, hdiff_mem⟩ = 0 := by
    have hsub_eq : (⟨F - C, hdiff_mem⟩ : V (2 * 2 ^ e + 1) m) = ⟨F, hF⟩ - ⟨C, hC⟩ := rfl
    rw [hsub_eq, map_sub, hρC, sub_self]
  obtain ⟨H, hH, hFH⟩ := (ker_rho (2 * 2 ^ e + 1) m hm1 ⟨F - C, hdiff_mem⟩).mp hρ0
  refine ⟨G₁, hG₁, G₂, hG₂, H, hH, ?_⟩
  have hFC : F - C = deltaVar * H := hFH
  calc
    F = C + (F - C) := by ring
    _ = uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂ + deltaVar * H := by rw [hFC]

/-!
## Part 2: Terminal decomposition along `(x^q, y^q, z^q)` (`lem:last`)
-/

private theorem xVar_pow_eq_monomial (q : ℕ) :
    (xVar : SK) ^ q = MvPolynomial.monomial (mkExp q 0 0) 1 := by
  rw [monomial_eq_mul]
  simp

private theorem yVar_pow_eq_monomial (q : ℕ) :
    (yVar : SK) ^ q = MvPolynomial.monomial (mkExp 0 q 0) 1 := by
  rw [monomial_eq_mul]
  simp

private theorem zVar_pow_eq_monomial (q : ℕ) :
    (zVar : SK) ^ q = MvPolynomial.monomial (mkExp 0 0 q) 1 := by
  rw [monomial_eq_mul]
  simp

private theorem isHomogeneous_monomial_mkExp (α β γ N : ℕ) (h : α + β + γ = N) (c : K) :
    (MvPolynomial.monomial (mkExp α β γ) c : SK).IsHomogeneous N := by
  refine isHomogeneous_iff_sum.mpr fun ν hν => ?_
  rw [MvPolynomial.coeff_monomial] at hν
  split_ifs at hν with hEq
  · subst hEq
    simpa [mkExp_zero, mkExp_one, mkExp_two] using h
  · exact absurd rfl hν

private theorem split_homog_pigeonhole (q : ℕ) {F : SK} (hF : F.IsHomogeneous (5 * q + 4)) :
    ∃ h₀ h₁ h₂ : SK,
      h₀.IsHomogeneous (4 * q + 4) ∧
      h₁.IsHomogeneous (4 * q + 4) ∧
      h₂.IsHomogeneous (4 * q + 4) ∧
      F = xVar ^ q * h₀ + yVar ^ q * h₁ + zVar ^ q * h₂ := by
  let h₀ : SK := ∑ μ ∈ F.support,
    if q ≤ μ 0 then MvPolynomial.monomial (mkExp (μ 0 - q) (μ 1) (μ 2)) (F.coeff μ) else 0
  let h₁ : SK := ∑ μ ∈ F.support,
    if ¬ q ≤ μ 0 ∧ q ≤ μ 1 then
      MvPolynomial.monomial (mkExp (μ 0) (μ 1 - q) (μ 2)) (F.coeff μ)
    else 0
  let h₂ : SK := ∑ μ ∈ F.support,
    if ¬ q ≤ μ 0 ∧ ¬ q ≤ μ 1 then
      MvPolynomial.monomial (mkExp (μ 0) (μ 1) (μ 2 - q)) (F.coeff μ)
    else 0
  refine ⟨h₀, h₁, h₂, ?_, ?_, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg := isHomogeneous_iff_sum.mp hF μ (MvPolynomial.mem_support_iff.mp hμ)
    split_ifs with h0
    · exact isHomogeneous_monomial_mkExp _ _ _ _ (by omega) _
    · exact MvPolynomial.isHomogeneous_zero (Fin 3) K _
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg := isHomogeneous_iff_sum.mp hF μ (MvPolynomial.mem_support_iff.mp hμ)
    split_ifs with h1
    · exact isHomogeneous_monomial_mkExp _ _ _ _ (by omega) _
    · exact MvPolynomial.isHomogeneous_zero (Fin 3) K _
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg := isHomogeneous_iff_sum.mp hF μ (MvPolynomial.mem_support_iff.mp hμ)
    split_ifs with h2
    · exact isHomogeneous_monomial_mkExp _ _ _ _ (by omega) _
    · exact MvPolynomial.isHomogeneous_zero (Fin 3) K _
  · conv_lhs => rw [F.as_sum]
    dsimp only [h₀, h₁, h₂]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hdeg := isHomogeneous_iff_sum.mp hF μ (MvPolynomial.mem_support_iff.mp hμ)
    by_cases h0 : q ≤ μ 0
    · simp only [h0, false_and, not_true_eq_false, ite_true, ite_false,
        mul_zero, add_zero]
      rw [xVar_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mkExp_add]
      congr 2
      exact (eq_mkExp_iff μ (q + (μ 0 - q)) (0 + μ 1) (0 + μ 2)).mpr
        ⟨by omega, by omega, by omega⟩
    · by_cases h1 : q ≤ μ 1
      · simp only [h0, h1, not_false_eq_true, not_true_eq_false, and_true, and_false,
          ite_true, ite_false, mul_zero, zero_add, add_zero]
        rw [yVar_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mkExp_add]
        congr 2
        exact (eq_mkExp_iff μ (0 + μ 0) (q + (μ 1 - q)) (0 + μ 2)).mpr
          ⟨by omega, by omega, by omega⟩
      · simp only [h0, h1, not_false_eq_true, and_self, and_false, ite_true, ite_false,
          mul_zero, zero_add]
        rw [zVar_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mkExp_add]
        congr 2
        exact (eq_mkExp_iff μ (0 + μ 0) (0 + μ 1) (q + (μ 2 - q))).mpr
          ⟨by omega, by omega, by omega⟩

private theorem nfX_factor_zVar_pow (q : ℕ) {h : SK} (hh : h.IsHomogeneous (4 * q + 4)) :
    ∃ r : SK, r.IsHomogeneous (3 * q + 4) ∧ h - zVar ^ q * r ∈ Jx tK ^ (q + 1) := by
  set g : SK := nfX tK (q + 1) h
  have hgH : g.IsHomogeneous (4 * q + 4) := nfX_isHomogeneous tK (q + 1) (4 * q + 4) hh
  have hge : ∀ μ ∈ g.support, q ≤ μ 2 := by
    intro μ hμ
    have hdeg := isHomogeneous_iff_sum.mp hgH μ (MvPolynomial.mem_support_iff.mp hμ)
    have hsub := nfX_support_subset tK (q + 1) h hμ
    omega
  let r : SK := ∑ μ ∈ g.support,
    MvPolynomial.monomial (mkExp (μ 0) (μ 1) (μ 2 - q)) (g.coeff μ)
  have hrH : r.IsHomogeneous (3 * q + 4) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg := isHomogeneous_iff_sum.mp hgH μ (MvPolynomial.mem_support_iff.mp hμ)
    have hq2 := hge μ hμ
    exact isHomogeneous_monomial_mkExp _ _ _ _ (by omega) _
  have hgr : g = zVar ^ q * r := by
    conv_lhs => rw [g.as_sum]
    dsimp only [r]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hq2 := hge μ hμ
    rw [zVar_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mkExp_add]
    congr 2
    exact (eq_mkExp_iff μ (0 + μ 0) (0 + μ 1) (q + (μ 2 - q))).mpr ⟨by omega, by omega, by omega⟩
  refine ⟨r, hrH, ?_⟩
  rw [← hgr]
  exact sub_nfX_mem_Jx_pow tK (q + 1) h

private theorem nfY_factor_xVar_pow (q : ℕ) {h : SK} (hh : h.IsHomogeneous (4 * q + 4)) :
    ∃ r : SK, r.IsHomogeneous (3 * q + 4) ∧ h - xVar ^ q * r ∈ Jy tK ^ (q + 1) := by
  obtain ⟨r₀, hr₀H, hr₀mem⟩ := nfX_factor_zVar_pow q (cyc_symm_isHomogeneous hh)
  refine ⟨cyc K r₀, cyc_isHomogeneous hr₀H, ?_⟩
  rw [mem_Jy_pow_iff_symm_mem_Jx_pow, map_sub, map_mul, map_pow, cyc_symm_xVar,
    AlgEquiv.symm_apply_apply]
  exact hr₀mem

private theorem nfZ_factor_yVar_pow (q : ℕ) {h : SK} (hh : h.IsHomogeneous (4 * q + 4)) :
    ∃ r : SK, r.IsHomogeneous (3 * q + 4) ∧ h - yVar ^ q * r ∈ Jz tK ^ (q + 1) := by
  obtain ⟨r₀, hr₀H, hr₀mem⟩ := nfY_factor_xVar_pow q (cyc_symm_isHomogeneous hh)
  refine ⟨cyc K r₀, cyc_isHomogeneous hr₀H, ?_⟩
  rw [mem_Jz_pow_iff_symm_mem_Jy_pow, map_sub, map_mul, map_pow, cyc_symm_yVar,
    AlgEquiv.symm_apply_apply]
  exact hr₀mem

private theorem xVar_pow_ne_zero (q : ℕ) : (xVar : SK) ^ q ≠ 0 :=
  pow_ne_zero q (MvPolynomial.X_ne_zero 0)

private theorem yVar_pow_ne_zero (q : ℕ) : (yVar : SK) ^ q ≠ 0 :=
  pow_ne_zero q (MvPolynomial.X_ne_zero 1)

private theorem zVar_pow_ne_zero (q : ℕ) : (zVar : SK) ^ q ≠ 0 :=
  pow_ne_zero q (MvPolynomial.X_ne_zero 2)

private theorem isHomogeneous_var_pow_mul {q d : ℕ} {v ω : SK}
    (hv : v.IsHomogeneous 1) (hω : ω.IsHomogeneous d) :
    (v ^ q * ω).IsHomogeneous (q + d) := by
  have h1 : (v ^ q).IsHomogeneous (1 * q) := hv.pow q
  have h2 := h1.mul hω
  have hdeg : 1 * q + d = q + d := by omega
  rwa [hdeg] at h2

private theorem lem_last_gen (q : ℕ) {F : SK} (hF : F ∈ V (2 * q + 1) (q + 1)) :
    ∃ H₀ ∈ V (q + 1) (q + 1),
      ∃ H₁ ∈ V (q + 1) (q + 1),
        ∃ H₂ ∈ V (q + 1) (q + 1),
          F = xVar ^ q * H₀ + yVar ^ q * H₁ + zVar ^ q * H₂ := by
  rcases mem_V_iff.mp hF with ⟨hFx, hFy, hFz, hFH⟩
  have hdegF : 2 * q + 1 + 3 * (q + 1) = 5 * q + 4 := by omega
  rw [hdegF] at hFH
  obtain ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, hsplit⟩ := split_homog_pigeonhole q hFH
  -- Factor normal forms at the three vertices `x`, `y`, `z`.
  obtain ⟨rx₀, hrx₀H, hrx₀⟩ := nfX_factor_zVar_pow q hh₀
  obtain ⟨rx₁, hrx₁H, hrx₁⟩ := nfX_factor_zVar_pow q hh₁
  obtain ⟨ry₁, hry₁H, hry₁⟩ := nfY_factor_xVar_pow q hh₁
  obtain ⟨ry₂, hry₂H, hry₂⟩ := nfY_factor_xVar_pow q hh₂
  obtain ⟨rz₂, hrz₂H, hrz₂⟩ := nfZ_factor_yVar_pow q hh₂
  obtain ⟨rz₀, hrz₀H, hrz₀⟩ := nfZ_factor_yVar_pow q hh₀
  -- Deduce the third congruence at each vertex using `nfX_mul_zVar_pow` and cyclic counterparts.
  have hrx₂ : h₂ + xVar ^ q * rx₀ + yVar ^ q * rx₁ ∈ Jx tK ^ (q + 1) := by
    have hmul : zVar ^ q * (h₂ + xVar ^ q * rx₀ + yVar ^ q * rx₁) ∈ Jx tK ^ (q + 1) := by
      have hEq : zVar ^ q * (h₂ + xVar ^ q * rx₀ + yVar ^ q * rx₁) =
          F - xVar ^ q * (h₀ - zVar ^ q * rx₀) - yVar ^ q * (h₁ - zVar ^ q * rx₁) := by
        rw [hsplit]; ring
      rw [hEq]
      exact Ideal.sub_mem _
        (Ideal.sub_mem _ hFx (Ideal.mul_mem_left _ _ hrx₀))
        (Ideal.mul_mem_left _ _ hrx₁)
    rw [mem_Jx_pow_iff_nfX_eq_zero] at hmul ⊢
    rw [nfX_mul_zVar_pow] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (zVar_pow_ne_zero q)
  have hry₀ : h₀ + yVar ^ q * ry₁ + zVar ^ q * ry₂ ∈ Jy tK ^ (q + 1) := by
    have hmul : xVar ^ q * (h₀ + yVar ^ q * ry₁ + zVar ^ q * ry₂) ∈ Jy tK ^ (q + 1) := by
      have hEq : xVar ^ q * (h₀ + yVar ^ q * ry₁ + zVar ^ q * ry₂) =
          F - yVar ^ q * (h₁ - xVar ^ q * ry₁) - zVar ^ q * (h₂ - xVar ^ q * ry₂) := by
        rw [hsplit]; ring
      rw [hEq]
      exact Ideal.sub_mem _
        (Ideal.sub_mem _ hFy (Ideal.mul_mem_left _ _ hry₁))
        (Ideal.mul_mem_left _ _ hry₂)
    rw [mem_Jy_pow_iff_nfY_eq_zero] at hmul ⊢
    rw [nfY_mul_xVar_pow] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (xVar_pow_ne_zero q)
  have hrz₁ : h₁ + zVar ^ q * rz₂ + xVar ^ q * rz₀ ∈ Jz tK ^ (q + 1) := by
    have hmul : yVar ^ q * (h₁ + zVar ^ q * rz₂ + xVar ^ q * rz₀) ∈ Jz tK ^ (q + 1) := by
      have hEq : yVar ^ q * (h₁ + zVar ^ q * rz₂ + xVar ^ q * rz₀) =
          F - zVar ^ q * (h₂ - yVar ^ q * rz₂) - xVar ^ q * (h₀ - yVar ^ q * rz₀) := by
        rw [hsplit]; ring
      rw [hEq]
      exact Ideal.sub_mem _
        (Ideal.sub_mem _ hFz (Ideal.mul_mem_left _ _ hrz₂))
        (Ideal.mul_mem_left _ _ hrz₀)
    rw [mem_Jz_pow_iff_nfZ_eq_zero] at hmul ⊢
    rw [nfZ_mul_yVar_pow] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (yVar_pow_ne_zero q)
  -- Lift the three symmetric off-diagonal adjusters `ω01, ω02, ω12` of degree `1 + 3 * (q + 1)`.
  have hdeg3 : 3 * q + 4 = 1 + 3 * (q + 1) := by omega
  rw [hdeg3] at hrx₀H hrx₁H hry₁H hry₂H hrz₂H hrz₀H
  have h0H : (0 : SK).IsHomogeneous (1 + 3 * (q + 1)) :=
    MvPolynomial.isHomogeneous_zero (Fin 3) K _
  obtain ⟨ω01, hω01H, hω01x, hω01y, hω01z⟩ :=
    exists_homog_sub_mem_J_pow 1 (q + 1) le_rfl h0H hry₁H hrz₀H
  obtain ⟨ω02, hω02H, hω02x, hω02y, hω02z⟩ :=
    exists_homog_sub_mem_J_pow 1 (q + 1) le_rfl hrx₀H hry₂H h0H
  obtain ⟨ω12, hω12H, hω12x, hω12y, hω12z⟩ :=
    exists_homog_sub_mem_J_pow 1 (q + 1) le_rfl hrx₁H h0H hrz₂H
  rw [sub_zero] at hω01x hω02z hω12y
  -- Assemble `H₀, H₁, H₂` and verify membership in `V (q + 1) (q + 1)` and total sum `F`.
  set H₀ : SK := h₀ + yVar ^ q * ω01 + zVar ^ q * ω02
  set H₁ : SK := h₁ + xVar ^ q * ω01 + zVar ^ q * ω12
  set H₂ : SK := h₂ + xVar ^ q * ω02 + yVar ^ q * ω12
  have hdeg4 : 4 * q + 4 = (q + 1) + 3 * (q + 1) := by omega
  have hdegQ : q + (1 + 3 * (q + 1)) = (q + 1) + 3 * (q + 1) := by omega
  have hH₀_mem : H₀ ∈ V (q + 1) (q + 1) := by
    rw [mem_V_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEq : H₀ = (h₀ - zVar ^ q * rx₀) + yVar ^ q * ω01 + zVar ^ q * (ω02 - rx₀) := by
        calc
          H₀ = (h₀ - zVar ^ q * rx₀) + yVar ^ q * ω01 + zVar ^ q * (ω02 - rx₀) +
                (zVar ^ q * rx₀ + zVar ^ q * rx₀) := by ring
          _ = (h₀ - zVar ^ q * rx₀) + yVar ^ q * ω01 + zVar ^ q * (ω02 - rx₀) + 0 := by
                rw [char2_add_self_SK]
          _ = (h₀ - zVar ^ q * rx₀) + yVar ^ q * ω01 + zVar ^ q * (ω02 - rx₀) := add_zero _
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hrx₀ (Ideal.mul_mem_left _ _ hω01x))
        (Ideal.mul_mem_left _ _ hω02x)
    · have hEq : H₀ = (h₀ + yVar ^ q * ry₁ + zVar ^ q * ry₂) +
          yVar ^ q * (ω01 - ry₁) + zVar ^ q * (ω02 - ry₂) := by ring
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hry₀ (Ideal.mul_mem_left _ _ hω01y))
        (Ideal.mul_mem_left _ _ hω02y)
    · have hEq : H₀ = (h₀ - yVar ^ q * rz₀) + yVar ^ q * (ω01 - rz₀) + zVar ^ q * ω02 := by
        calc
          H₀ = (h₀ - yVar ^ q * rz₀) + yVar ^ q * (ω01 - rz₀) + zVar ^ q * ω02 +
                (yVar ^ q * rz₀ + yVar ^ q * rz₀) := by ring
          _ = (h₀ - yVar ^ q * rz₀) + yVar ^ q * (ω01 - rz₀) + zVar ^ q * ω02 + 0 := by
                rw [char2_add_self_SK]
          _ = (h₀ - yVar ^ q * rz₀) + yVar ^ q * (ω01 - rz₀) + zVar ^ q * ω02 := add_zero _
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hrz₀ (Ideal.mul_mem_left _ _ hω01z))
        (Ideal.mul_mem_left _ _ hω02z)
    · exact ((hdeg4 ▸ hh₀).add (hdegQ ▸ isHomogeneous_var_pow_mul yVar_isHomogeneous hω01H)).add
        (hdegQ ▸ isHomogeneous_var_pow_mul zVar_isHomogeneous hω02H)
  have hH₁_mem : H₁ ∈ V (q + 1) (q + 1) := by
    rw [mem_V_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEq : H₁ = (h₁ - zVar ^ q * rx₁) + xVar ^ q * ω01 + zVar ^ q * (ω12 - rx₁) := by
        calc
          H₁ = (h₁ - zVar ^ q * rx₁) + xVar ^ q * ω01 + zVar ^ q * (ω12 - rx₁) +
                (zVar ^ q * rx₁ + zVar ^ q * rx₁) := by ring
          _ = (h₁ - zVar ^ q * rx₁) + xVar ^ q * ω01 + zVar ^ q * (ω12 - rx₁) + 0 := by
                rw [char2_add_self_SK]
          _ = (h₁ - zVar ^ q * rx₁) + xVar ^ q * ω01 + zVar ^ q * (ω12 - rx₁) := add_zero _
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hrx₁ (Ideal.mul_mem_left _ _ hω01x))
        (Ideal.mul_mem_left _ _ hω12x)
    · have hEq : H₁ = (h₁ - xVar ^ q * ry₁) + xVar ^ q * (ω01 - ry₁) + zVar ^ q * ω12 := by
        calc
          H₁ = (h₁ - xVar ^ q * ry₁) + xVar ^ q * (ω01 - ry₁) + zVar ^ q * ω12 +
                (xVar ^ q * ry₁ + xVar ^ q * ry₁) := by ring
          _ = (h₁ - xVar ^ q * ry₁) + xVar ^ q * (ω01 - ry₁) + zVar ^ q * ω12 + 0 := by
                rw [char2_add_self_SK]
          _ = (h₁ - xVar ^ q * ry₁) + xVar ^ q * (ω01 - ry₁) + zVar ^ q * ω12 := add_zero _
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hry₁ (Ideal.mul_mem_left _ _ hω01y))
        (Ideal.mul_mem_left _ _ hω12y)
    · have hEq : H₁ = (h₁ + zVar ^ q * rz₂ + xVar ^ q * rz₀) +
          xVar ^ q * (ω01 - rz₀) + zVar ^ q * (ω12 - rz₂) := by ring
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hrz₁ (Ideal.mul_mem_left _ _ hω01z))
        (Ideal.mul_mem_left _ _ hω12z)
    · exact ((hdeg4 ▸ hh₁).add (hdegQ ▸ isHomogeneous_var_pow_mul xVar_isHomogeneous hω01H)).add
        (hdegQ ▸ isHomogeneous_var_pow_mul zVar_isHomogeneous hω12H)
  have hH₂_mem : H₂ ∈ V (q + 1) (q + 1) := by
    rw [mem_V_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEq : H₂ = (h₂ + xVar ^ q * rx₀ + yVar ^ q * rx₁) +
          xVar ^ q * (ω02 - rx₀) + yVar ^ q * (ω12 - rx₁) := by ring
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hrx₂ (Ideal.mul_mem_left _ _ hω02x))
        (Ideal.mul_mem_left _ _ hω12x)
    · have hEq : H₂ = (h₂ - xVar ^ q * ry₂) + xVar ^ q * (ω02 - ry₂) + yVar ^ q * ω12 := by
        calc
          H₂ = (h₂ - xVar ^ q * ry₂) + xVar ^ q * (ω02 - ry₂) + yVar ^ q * ω12 +
                (xVar ^ q * ry₂ + xVar ^ q * ry₂) := by ring
          _ = (h₂ - xVar ^ q * ry₂) + xVar ^ q * (ω02 - ry₂) + yVar ^ q * ω12 + 0 := by
                rw [char2_add_self_SK]
          _ = (h₂ - xVar ^ q * ry₂) + xVar ^ q * (ω02 - ry₂) + yVar ^ q * ω12 := add_zero _
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hry₂ (Ideal.mul_mem_left _ _ hω02y))
        (Ideal.mul_mem_left _ _ hω12y)
    · have hEq : H₂ = (h₂ - yVar ^ q * rz₂) + xVar ^ q * ω02 + yVar ^ q * (ω12 - rz₂) := by
        calc
          H₂ = (h₂ - yVar ^ q * rz₂) + xVar ^ q * ω02 + yVar ^ q * (ω12 - rz₂) +
                (yVar ^ q * rz₂ + yVar ^ q * rz₂) := by ring
          _ = (h₂ - yVar ^ q * rz₂) + xVar ^ q * ω02 + yVar ^ q * (ω12 - rz₂) + 0 := by
                rw [char2_add_self_SK]
          _ = (h₂ - yVar ^ q * rz₂) + xVar ^ q * ω02 + yVar ^ q * (ω12 - rz₂) := add_zero _
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.add_mem _ hrz₂ (Ideal.mul_mem_left _ _ hω02z))
        (Ideal.mul_mem_left _ _ hω12z)
    · exact ((hdeg4 ▸ hh₂).add (hdegQ ▸ isHomogeneous_var_pow_mul xVar_isHomogeneous hω02H)).add
        (hdegQ ▸ isHomogeneous_var_pow_mul yVar_isHomogeneous hω12H)
  refine ⟨H₀, hH₀_mem, H₁, hH₁_mem, H₂, hH₂_mem, ?_⟩
  calc
    F = xVar ^ q * h₀ + yVar ^ q * h₁ + zVar ^ q * h₂ := hsplit
    _ = (xVar ^ q * h₀ + yVar ^ q * h₁ + zVar ^ q * h₂) + 0 + 0 + 0 := by simp
    _ = (xVar ^ q * h₀ + yVar ^ q * h₁ + zVar ^ q * h₂) +
          (xVar ^ q * yVar ^ q * ω01 + xVar ^ q * yVar ^ q * ω01) +
          (xVar ^ q * zVar ^ q * ω02 + xVar ^ q * zVar ^ q * ω02) +
          (yVar ^ q * zVar ^ q * ω12 + yVar ^ q * zVar ^ q * ω12) := by
            rw [char2_add_self_SK, char2_add_self_SK, char2_add_self_SK]
    _ = xVar ^ q * H₀ + yVar ^ q * H₁ + zVar ^ q * H₂ := by ring

/-- Lemma `lem:last` specialized to `q = 2^e`. -/
theorem lem_last (e : ℕ) {F : SK} (hF : F ∈ V (2 * 2 ^ e + 1) (2 ^ e + 1)) :
    ∃ H₀ ∈ V (2 ^ e + 1) (2 ^ e + 1),
      ∃ H₁ ∈ V (2 ^ e + 1) (2 ^ e + 1),
        ∃ H₂ ∈ V (2 ^ e + 1) (2 ^ e + 1),
          F = xVar ^ (2 ^ e) * H₀ + yVar ^ (2 ^ e) * H₁ + zVar ^ (2 ^ e) * H₂ :=
  lem_last_gen (2 ^ e) hF

/-!
## Part 3: Iterated `q`-step descent and `thm:generic` in `SK`
-/

private theorem descent_iter (e : ℕ) {F : SK} (hF : F ∈ V (2 * 2 ^ e + 1) (2 * 2 ^ e + 1)) :
    ∀ r ≤ 2 ^ e,
      ∃ G₁ ∈ V (2 ^ e + 1) (2 ^ e + 1),
        ∃ G₂ ∈ V (2 ^ e + 1) (2 ^ e + 1),
          ∃ H ∈ V (2 * 2 ^ e + 1) (2 * 2 ^ e + 1 - r),
            F = uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂ + deltaVar ^ r * H := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, F, by simpa using hF, ?_⟩
    ring
  | succ r ih =>
    intro hr
    obtain ⟨G₁, hG₁, G₂, hG₂, H, hH, hEq⟩ := ih (by omega)
    have hm : 2 ^ e ≤ 2 * 2 ^ e + 1 - r := by omega
    obtain ⟨A₁, hA₁, A₂, hA₂, H', hH', hHEq⟩ := lem_descent e (2 * 2 ^ e + 1 - r) hm hH
    have hdegA : r + (2 * 2 ^ e + 1 - r - 2 ^ e) = 2 ^ e + 1 := by omega
    have hdegH : 2 * 2 ^ e + 1 - r - 1 = 2 * 2 ^ e + 1 - (r + 1) := by omega
    have hDA₁ : deltaVar ^ r * A₁ ∈ V (2 ^ e + 1) (2 ^ e + 1) := by
      have h := deltaVar_pow_mul_mem_V (r := r) hA₁
      rwa [hdegA] at h
    have hDA₂ : deltaVar ^ r * A₂ ∈ V (2 ^ e + 1) (2 ^ e + 1) := by
      have h := deltaVar_pow_mul_mem_V (r := r) hA₂
      rwa [hdegA] at h
    refine ⟨G₁ + deltaVar ^ r * A₁, Submodule.add_mem _ hG₁ hDA₁,
      G₂ + deltaVar ^ r * A₂, Submodule.add_mem _ hG₂ hDA₂,
      H', hdegH ▸ hH', ?_⟩
    rw [hEq, hHEq, pow_succ]
    ring

/-- Theorem `thm:generic` in `SK`: every form in `V (2 * q + 1) (2 * q + 1)` lies in
    `(uK^q, vK^q, aK^q, bK^q, cK^q) * V (q + 1) (q + 1)`. -/
theorem thm_generic_V (e : ℕ) {F : SK} (hF : F ∈ V (2 * 2 ^ e + 1) (2 * 2 ^ e + 1)) :
    ∃ g_u ∈ V (2 ^ e + 1) (2 ^ e + 1),
      ∃ g_v ∈ V (2 ^ e + 1) (2 ^ e + 1),
        ∃ g_a ∈ V (2 ^ e + 1) (2 ^ e + 1),
          ∃ g_b ∈ V (2 ^ e + 1) (2 ^ e + 1),
            ∃ g_c ∈ V (2 ^ e + 1) (2 ^ e + 1),
              F = uK ^ (2 ^ e) * g_u + vK ^ (2 ^ e) * g_v +
                aK ^ (2 ^ e) * g_a + bK ^ (2 ^ e) * g_b + cK ^ (2 ^ e) * g_c := by
  obtain ⟨G₁, hG₁, G₂, hG₂, H, hH, hEq⟩ := descent_iter e hF (2 ^ e) le_rfl
  have hsub : 2 * 2 ^ e + 1 - 2 ^ e = 2 ^ e + 1 := by omega
  rw [hsub] at hH
  obtain ⟨H₀, hH₀, H₁, hH₁, H₂, hH₂, hHEq⟩ := lem_last e hH
  refine ⟨G₁, hG₁, G₂, hG₂, H₀, hH₀, H₁, hH₁, H₂, hH₂, ?_⟩
  have ha : deltaVar ^ (2 ^ e) * xVar ^ (2 ^ e) = aK ^ (2 ^ e) := by
    rw [← mul_pow, mul_comm, aK]
  have hb : deltaVar ^ (2 ^ e) * yVar ^ (2 ^ e) = bK ^ (2 ^ e) := by
    rw [← mul_pow, mul_comm, bK]
  have hc : deltaVar ^ (2 ^ e) * zVar ^ (2 ^ e) = cK ^ (2 ^ e) := by
    rw [← mul_pow, mul_comm, cK]
  calc
    F = uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂ +
          deltaVar ^ (2 ^ e) * (xVar ^ (2 ^ e) * H₀ + yVar ^ (2 ^ e) * H₁ + zVar ^ (2 ^ e) * H₂) := by
            rw [hEq, hHEq]
    _ = uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂ +
          (deltaVar ^ (2 ^ e) * xVar ^ (2 ^ e)) * H₀ +
          (deltaVar ^ (2 ^ e) * yVar ^ (2 ^ e)) * H₁ +
          (deltaVar ^ (2 ^ e) * zVar ^ (2 ^ e)) * H₂ := by ring
    _ = uK ^ (2 ^ e) * G₁ + vK ^ (2 ^ e) * G₂ +
          aK ^ (2 ^ e) * H₀ + bK ^ (2 ^ e) * H₁ + cK ^ (2 ^ e) * H₂ := by rw [ha, hb, hc]

/-!
## Part 4: Denominator clearing `V n n → B` and localization to `Rt`
-/

/-- Canonical coefficient inclusion `S = A[x, y, z] →+* SK = K[x, y, z]`. -/
noncomputable def mapSK : S →+* SK := MvPolynomial.map (algebraMap A K)

private theorem mapSK_injective : Function.Injective mapSK :=
  MvPolynomial.map_injective (algebraMap A K) algebraMap_A_K_injective

private theorem mapSK_xVar : mapSK (xVar : S) = xVar := MvPolynomial.map_X _ 0
private theorem mapSK_yVar : mapSK (yVar : S) = yVar := MvPolynomial.map_X _ 1
private theorem mapSK_zVar : mapSK (zVar : S) = zVar := MvPolynomial.map_X _ 2

private theorem mapSK_deltaVar : mapSK (deltaVar : S) = deltaVar := by
  simp only [deltaVar, map_mul, mapSK_xVar, mapSK_yVar, mapSK_zVar]

private theorem mapSK_C (a : A) :
    mapSK (MvPolynomial.C a : S) = MvPolynomial.C (algebraMap A K a) :=
  MvPolynomial.map_C (algebraMap A K) a

private theorem mapSK_C_tA : mapSK (MvPolynomial.C tA : S) = MvPolynomial.C tK :=
  mapSK_C tA

private theorem mapSK_aS : mapSK aS = aK := by
  simp only [aS, aK, map_mul, mapSK_xVar, mapSK_deltaVar]

private theorem mapSK_bS : mapSK bS = bK := by
  simp only [bS, bK, map_mul, mapSK_yVar, mapSK_deltaVar]

private theorem mapSK_cS : mapSK cS = cK := by
  simp only [cS, cK, map_mul, mapSK_zVar, mapSK_deltaVar]

private theorem mapSK_deltaS : mapSK deltaS = aK * bK * cK := by
  simp only [deltaS, map_mul, mapSK_aS, mapSK_bS, mapSK_cS]

private theorem mapSK_XS : mapSK XS = XK := by
  rw [XS, XK]
  simp only [map_mul, map_add, map_pow, mapSK_xVar, mapSK_yVar, mapSK_zVar, mapSK_C_tA]

private theorem mapSK_YS : mapSK YS = YK := by
  rw [YS, YK, mapSK, cyc_map, ← mapSK, mapSK_XS]

private theorem mapSK_ZS : mapSK ZS = ZK := by
  rw [ZS, ZK, mapSK, cyc_map, ← mapSK, mapSK_YS]

private theorem mapSK_uS : mapSK uS = uK := by
  simp only [uS, uK, map_add, mapSK_XS, mapSK_YS]

private theorem mapSK_vS : mapSK vS = vK := by
  simp only [vS, vK, map_add, mapSK_YS, mapSK_ZS]

private theorem exists_pow_tK_mul_eq_algebraMap (c : K) :
    ∃ (k : ℕ) (a : A), tK ^ k * c = algebraMap A K a := by
  obtain ⟨⟨a, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers tA) c
  dsimp only at hcs
  rcases s.2 with ⟨k, hk⟩
  refine ⟨k, a, ?_⟩
  have hspec := IsLocalization.mk'_spec' K a s
  rw [hcs, ← hk, map_pow] at hspec
  exact hspec

private theorem exists_clear_denom_SK (f : SK) :
    ∃ (k : ℕ) (g : S), mapSK g = MvPolynomial.C (tK ^ k) * f := by
  choose kfun afun hspec using fun μ : Fin 3 →₀ ℕ => exists_pow_tK_mul_eq_algebraMap (f.coeff μ)
  let Kmax : ℕ := f.support.sup kfun
  let g : S := ∑ μ ∈ f.support, MvPolynomial.monomial μ (tA ^ (Kmax - kfun μ) * afun μ)
  refine ⟨Kmax, g, ?_⟩
  dsimp only [g]
  rw [map_sum]
  conv_rhs => rw [f.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [mapSK, MvPolynomial.map_monomial, map_mul, map_pow]
  have hle : kfun μ ≤ Kmax := Finset.le_sup hμ
  have hcoeff : tK ^ (Kmax - kfun μ) * algebraMap A K (afun μ) = tK ^ Kmax * f.coeff μ := by
    rw [← hspec μ, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  change MvPolynomial.monomial μ (tK ^ (Kmax - kfun μ) * algebraMap A K (afun μ)) = _
  rw [hcoeff, MvPolynomial.C_mul_monomial]

/-- Denominator clearing from `V n n` to `B`: every form `f ∈ V n n` clears by some `tK^k`
    to the image of an element of `B` (in fact `Bn n`). -/
theorem V_nn_clear_denom (n : ℕ) {f : SK} (hf : f ∈ V n n) :
    ∃ (k : ℕ) (b : B), mapSK (b : S) = MvPolynomial.C (tK ^ k) * f := by
  obtain ⟨k, g, hg⟩ := exists_clear_denom_SK f
  rcases mem_V_iff.mp hf with ⟨hfx, hfy, hfz, hfh⟩
  have hgx : g ∈ Jx tA ^ n := by
    rw [mem_Jx_pow_iff_nfX_eq_zero]
    apply mapSK_injective
    rw [map_zero, mapSK, map_nfX, ← mapSK, hg]
    change nfX tK n (MvPolynomial.C (tK ^ k) * f) = 0
    rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul,
      (mem_Jx_pow_iff_nfX_eq_zero tK n f).mp hfx, smul_zero]
  have hgy : g ∈ Jy tA ^ n := by
    rw [mem_Jy_pow_iff_nfY_eq_zero]
    apply mapSK_injective
    rw [map_zero, mapSK, map_nfY, ← mapSK, hg]
    change nfY tK n (MvPolynomial.C (tK ^ k) * f) = 0
    rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul,
      (mem_Jy_pow_iff_nfY_eq_zero tK n f).mp hfy, smul_zero]
  have hgz : g ∈ Jz tA ^ n := by
    rw [mem_Jz_pow_iff_nfZ_eq_zero]
    apply mapSK_injective
    rw [map_zero, mapSK, map_nfZ, ← mapSK, hg]
    change nfZ tK n (MvPolynomial.C (tK ^ k) * f) = 0
    rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul,
      (mem_Jz_pow_iff_nfZ_eq_zero tK n f).mp hfz, smul_zero]
  have hgH : g.IsHomogeneous (4 * n) := by
    intro μ hμ
    have hcoeff : algebraMap A K (g.coeff μ) = tK ^ k * f.coeff μ := by
      have h1 := congrArg (fun p : SK => p.coeff μ) hg
      rw [← MvPolynomial.coeff_map, ← mapSK]
      rw [h1, MvPolynomial.coeff_C_mul]
    have halg_ne : algebraMap A K (g.coeff μ) ≠ 0 := fun h0 =>
      hμ (algebraMap_A_K_injective (h0.trans (map_zero _).symm))
    have hf_ne : f.coeff μ ≠ 0 := by
      intro hf0
      rw [hf0, mul_zero] at hcoeff
      exact halg_ne hcoeff
    have hdeg := hfh hf_ne
    have h4 : n + 3 * n = 4 * n := by omega
    rwa [h4] at hdeg
  have hgBn : g ∈ Bn n := mem_Bn_iff.mpr ⟨⟨hgx, hgy, hgz⟩, hgH⟩
  exact ⟨k, ⟨g, mem_B_of_mem_Bn hgBn⟩, hg⟩

private theorem mapSK_tB_pow_mul_clear {k k₀ : ℕ} (hle : k₀ ≤ k) {b : B} {f : SK}
    (hb : mapSK (b : S) = MvPolynomial.C (tK ^ k₀) * f) :
    mapSK (tB : S) ^ (k - k₀) * mapSK (b : S) = MvPolynomial.C (tK ^ k) * f := by
  rw [val_tB, mapSK_C_tA, hb, ← mul_assoc, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul,
    ← pow_add, Nat.sub_add_cancel hle]

/-- Generic fiber containment in `B` after clearing a power of `tB`:
    for every `e : ℕ`, there exists `k : ℕ` with `tB^k * deltaB * (XB^2)^(2^e) ∈ IB^[2^e]`. -/
theorem exists_tB_pow_mul_deltaB_mul_XB_sq_pow (e : ℕ) :
    ∃ (k : ℕ) (h_u h_v h_a h_b h_c : B),
      tB ^ k * (deltaB * (XB ^ 2) ^ (2 ^ e)) =
        uB ^ (2 ^ e) * h_u + vB ^ (2 ^ e) * h_v +
          aB ^ (2 ^ e) * h_a + bB ^ (2 ^ e) * h_b + cB ^ (2 ^ e) * h_c := by
  have hXpow : XK ^ (2 * 2 ^ e) ∈ V (2 * 2 ^ e) (2 * 2 ^ e) := by
    simpa [mul_one] using pow_mem_V XK_mem_V (2 * 2 ^ e)
  have hF : aK * XK ^ (2 * 2 ^ e) ∈ V (2 * 2 ^ e + 1) (2 * 2 ^ e + 1) := by
    have h := mul_mem_V aK_mem_V hXpow
    have hcomm : 1 + 2 * 2 ^ e = 2 * 2 ^ e + 1 := Nat.add_comm 1 (2 * 2 ^ e)
    rwa [hcomm] at h
  obtain ⟨g_u, hg_u, g_v, hg_v, g_a, hg_a, g_b, hg_b, g_c, hg_c, hdecomp⟩ := thm_generic_V e hF
  have hbc : bK * cK ∈ V 2 2 :=
    mul_mem_V (d₁ := 1) (m₁ := 1) (d₂ := 1) (m₂ := 1) bK_mem_V cK_mem_V
  have hbc_mul : ∀ {g : SK}, g ∈ V (2 ^ e + 1) (2 ^ e + 1) →
      bK * cK * g ∈ V (2 ^ e + 3) (2 ^ e + 3) := by
    intro g hg
    have h := mul_mem_V hbc hg
    have hsum : 2 + (2 ^ e + 1) = 2 ^ e + 3 := by omega
    rwa [hsum] at h
  obtain ⟨k_u, b_u, hb_u⟩ := V_nn_clear_denom (2 ^ e + 3) (hbc_mul hg_u)
  obtain ⟨k_v, b_v, hb_v⟩ := V_nn_clear_denom (2 ^ e + 3) (hbc_mul hg_v)
  obtain ⟨k_a, b_a, hb_a⟩ := V_nn_clear_denom (2 ^ e + 3) (hbc_mul hg_a)
  obtain ⟨k_b, b_b, hb_b⟩ := V_nn_clear_denom (2 ^ e + 3) (hbc_mul hg_b)
  obtain ⟨k_c, b_c, hb_c⟩ := V_nn_clear_denom (2 ^ e + 3) (hbc_mul hg_c)
  let k : ℕ := max k_u (max k_v (max k_a (max k_b k_c)))
  have hku : k_u ≤ k := le_max_left _ _
  have hkv : k_v ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hka : k_a ≤ k := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkb : k_b ≤ k := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hkc : k_c ≤ k := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let h_u : B := tB ^ (k - k_u) * b_u
  let h_v : B := tB ^ (k - k_v) * b_v
  let h_a : B := tB ^ (k - k_a) * b_a
  let h_b : B := tB ^ (k - k_b) * b_b
  let h_c : B := tB ^ (k - k_c) * b_c
  have hEq : tB ^ k * (deltaB * (XB ^ 2) ^ (2 ^ e)) =
      uB ^ (2 ^ e) * h_u + vB ^ (2 ^ e) * h_v +
        aB ^ (2 ^ e) * h_a + bB ^ (2 ^ e) * h_b + cB ^ (2 ^ e) * h_c := by
    apply Subtype.ext
    apply mapSK_injective
    have hlhs : mapSK ((tB ^ k * (deltaB * (XB ^ 2) ^ (2 ^ e)) : B) : S) =
        MvPolynomial.C (tK ^ k) * ((bK * cK) * (aK * XK ^ (2 * 2 ^ e))) := by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, val_tB, val_deltaB, val_XB,
        map_mul, map_pow, mapSK_C_tA, mapSK_deltaS, mapSK_XS]
      rw [← MvPolynomial.C_pow, ← pow_mul]
      ring
    have hrhs : mapSK ((uB ^ (2 ^ e) * h_u + vB ^ (2 ^ e) * h_v +
        aB ^ (2 ^ e) * h_a + bB ^ (2 ^ e) * h_b + cB ^ (2 ^ e) * h_c : B) : S) =
        uK ^ (2 ^ e) * (MvPolynomial.C (tK ^ k) * (bK * cK * g_u)) +
          vK ^ (2 ^ e) * (MvPolynomial.C (tK ^ k) * (bK * cK * g_v)) +
          aK ^ (2 ^ e) * (MvPolynomial.C (tK ^ k) * (bK * cK * g_a)) +
          bK ^ (2 ^ e) * (MvPolynomial.C (tK ^ k) * (bK * cK * g_b)) +
          cK ^ (2 ^ e) * (MvPolynomial.C (tK ^ k) * (bK * cK * g_c)) := by
      dsimp only [h_u, h_v, h_a, h_b, h_c]
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
        val_uB, val_vB, val_aB, val_bB, val_cB, map_add, map_mul, map_pow,
        mapSK_uS, mapSK_vS, mapSK_aS, mapSK_bS, mapSK_cS]
      rw [mapSK_tB_pow_mul_clear hku hb_u, mapSK_tB_pow_mul_clear hkv hb_v,
        mapSK_tB_pow_mul_clear hka hb_a, mapSK_tB_pow_mul_clear hkb hb_b,
        mapSK_tB_pow_mul_clear hkc hb_c, MvPolynomial.C_pow]
    rw [hlhs, hrhs, hdecomp]
    ring
  exact ⟨k, h_u, h_v, h_a, h_b, h_c, hEq⟩

private theorem algebraMap_B_Rt_mem_IRt {x : B} (hx : x ∈ IB) : algebraMap B Rt x ∈ IRt := by
  rw [IsScalarTower.algebraMap_apply B R Rt]
  exact Ideal.mem_map_of_mem (algebraMap R Rt) (Ideal.mem_map_of_mem (algebraMap B R) hx)

/-- Theorem `thm:generic` on `Rt = R[1/t]`: for every `e : ℕ`,
    `delta_Rt * (X_Rt ^ 2) ^ (2 ^ e)` belongs to the Frobenius power ideal `IRt^[2^e]`. -/
theorem delta_Rt_mul_X_sq_pow_mem_IRt_frob (e : ℕ) :
    delta_Rt * (X_Rt ^ 2) ^ (2 ^ e) ∈
      Ideal.span ((fun a : Rt => a ^ (2 ^ e)) '' (IRt : Set Rt)) := by
  set J : Ideal Rt := Ideal.span ((fun a : Rt => a ^ (2 ^ e)) '' (IRt : Set Rt))
  have hgen : ∀ x : B, x ∈ IB → (algebraMap B Rt x) ^ (2 ^ e) ∈ J := fun x hx =>
    Ideal.subset_span ⟨algebraMap B Rt x, algebraMap_B_Rt_mem_IRt hx, rfl⟩
  have huJ : (algebraMap B Rt uB) ^ (2 ^ e) ∈ J := hgen uB (Ideal.subset_span (by simp))
  have hvJ : (algebraMap B Rt vB) ^ (2 ^ e) ∈ J := hgen vB (Ideal.subset_span (by simp))
  have haJ : (algebraMap B Rt aB) ^ (2 ^ e) ∈ J := hgen aB (Ideal.subset_span (by simp))
  have hbJ : (algebraMap B Rt bB) ^ (2 ^ e) ∈ J := hgen bB (Ideal.subset_span (by simp))
  have hcJ : (algebraMap B Rt cB) ^ (2 ^ e) ∈ J := hgen cB (Ideal.subset_span (by simp))
  obtain ⟨k, h_u, h_v, h_a, h_b, h_c, hEqB⟩ := exists_tB_pow_mul_deltaB_mul_XB_sq_pow e
  have hEqRt := congrArg (algebraMap B Rt) hEqB
  simp only [map_add, map_mul, map_pow] at hEqRt
  have hprod_mem : algebraMap B Rt tB ^ k * (delta_Rt * (X_Rt ^ 2) ^ (2 ^ e)) ∈ J := by
    change algebraMap B Rt tB ^ k *
        (algebraMap B Rt deltaB * (algebraMap B Rt XB ^ 2) ^ (2 ^ e)) ∈ J
    rw [hEqRt]
    exact Ideal.add_mem _
      (Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.add_mem _
            (Ideal.mul_mem_right _ _ huJ)
            (Ideal.mul_mem_right _ _ hvJ))
          (Ideal.mul_mem_right _ _ haJ))
        (Ideal.mul_mem_right _ _ hbJ))
      (Ideal.mul_mem_right _ _ hcJ)
  have ht_unit : IsUnit (algebraMap B Rt tB ^ k) := by
    rw [← map_pow, IsScalarTower.algebraMap_apply B R Rt, map_pow]
    exact IsLocalization.map_units Rt (⟨tR ^ k, ⟨k, rfl⟩⟩ : Sloc)
  obtain ⟨u, hu⟩ := ht_unit
  rw [← hu] at hprod_mem
  have hcancel := Ideal.mul_mem_left J (↑u⁻¹ : Rt) hprod_mem
  simpa [← mul_assoc] using hcancel

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
