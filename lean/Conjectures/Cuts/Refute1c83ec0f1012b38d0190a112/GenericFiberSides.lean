import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GenericFiberRestriction

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
# Generic Fiber Generators and Edge Decomposition (`lem:edge`)

Original formalization of Section 6 (`lem:edge` and boundary images `barU`, `barV`)
from the CC BY 4.0 paper:
Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi,
Weakly F-regular local domains that are not strongly F-regular: Applications to
localization at one element, test ideals, and uniformity for Frobenius powers (December 2026).

This module builds on `GenericFiberRestriction` and establishes:
- The quartic generators `XK, YK, ZK, uK, vK, aK, bK, cK` in `V 1 1`.
- Explicit boundary images `barU = rho 1 1 uK` and `barV = rho 1 1 vK` in `W 1 1`.
- `lem:edge`: surjectivity of `edgeMapZ e m` for all `m : ℤ` and `edgeMap e m hm`
  for all `m ≥ 2 ^ e`, via the explicit kernel equivalence `kerEdgeMapZEquiv`.
-/

/-!
## Part 4: Generators in `V 1 1`, explicit `barU` / `barV`, and `lem:edge`
-/

/-- Quartic generators `X, Y, Z, u, v, a, b, c` in `SK`. -/
noncomputable def XK : SK :=
  xVar * (zVar ^ 3 + MvPolynomial.C tK * xVar ^ 3 + MvPolynomial.C (tK ^ 2) * yVar ^ 3)

noncomputable def YK : SK := cyc K XK

noncomputable def ZK : SK := cyc K YK

noncomputable def uK : SK := XK + YK

noncomputable def vK : SK := YK + ZK

noncomputable def aK : SK := xVar * deltaVar

noncomputable def bK : SK := yVar * deltaVar

noncomputable def cK : SK := zVar * deltaVar

theorem YK_eq :
    YK = yVar * (xVar ^ 3 + MvPolynomial.C tK * yVar ^ 3 + MvPolynomial.C (tK ^ 2) * zVar ^ 3) := by
  simp [YK, XK]

theorem ZK_eq :
    ZK = zVar * (yVar ^ 3 + MvPolynomial.C tK * zVar ^ 3 + MvPolynomial.C (tK ^ 2) * xVar ^ 3) := by
  simp [ZK, YK_eq]

private theorem isHomogeneous_C_mul_cube (c : K) {v : SK} (hv : v.IsHomogeneous 1) :
    (MvPolynomial.C c * v ^ 3).IsHomogeneous 3 := by
  have hc : (MvPolynomial.C c : SK).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C (Fin 3) c
  have hv3 : (v ^ 3).IsHomogeneous (1 * 3) := hv.pow 3
  have hm := hc.mul hv3
  have hdeg : 0 + 1 * 3 = 3 := by omega
  rwa [hdeg] at hm

theorem XK_mem_V : XK ∈ V 1 1 := by
  rw [mem_V_iff, pow_one, pow_one, pow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold XK
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · have hEq : XK = xVar * Dy tK + (MvPolynomial.C (tK ^ 2) * xVar * yVar ^ 2) * yVar := by
      rw [XK, Dy_eq]; ring
    rw [hEq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · have hEq : XK = (xVar * zVar ^ 2) * zVar + (MvPolynomial.C tK * xVar) * Dz tK := by
      rw [XK, Dz_eq, map_pow]; ring
    rw [hEq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · unfold XK
    have hz3 : (zVar ^ 3 : SK).IsHomogeneous 3 := by
      have h := zVar_isHomogeneous.pow 3
      have hdeg : 1 * 3 = 3 := by omega
      rwa [hdeg] at h
    have hx3 : (MvPolynomial.C tK * xVar ^ 3 : SK).IsHomogeneous 3 :=
      isHomogeneous_C_mul_cube tK xVar_isHomogeneous
    have hy3 : (MvPolynomial.C (tK ^ 2) * yVar ^ 3 : SK).IsHomogeneous 3 :=
      isHomogeneous_C_mul_cube (tK ^ 2) yVar_isHomogeneous
    have h3 : (zVar ^ 3 + MvPolynomial.C tK * xVar ^ 3 +
        MvPolynomial.C (tK ^ 2) * yVar ^ 3 : SK).IsHomogeneous 3 :=
      (hz3.add hx3).add hy3
    have h4 := xVar_isHomogeneous.mul h3
    have hdeg : 1 + 3 = 1 + 3 * 1 := by omega
    rwa [hdeg] at h4

theorem YK_mem_V : YK ∈ V 1 1 := cyc_mem_V XK_mem_V

theorem ZK_mem_V : ZK ∈ V 1 1 := cyc_mem_V YK_mem_V

theorem uK_mem_V : uK ∈ V 1 1 := Submodule.add_mem _ XK_mem_V YK_mem_V

theorem vK_mem_V : vK ∈ V 1 1 := Submodule.add_mem _ YK_mem_V ZK_mem_V

theorem aK_mem_V : aK ∈ V 1 1 := by
  have hx : (xVar : SK) ∈ V 1 0 := by
    rw [V_zero_eq, MvPolynomial.mem_homogeneousSubmodule]
    exact xVar_isHomogeneous
  have h := deltaVar_mul_mem_V hx
  simpa [aK, mul_comm] using h

theorem bK_mem_V : bK ∈ V 1 1 := by
  have h : cyc K aK = bK := by simp [aK, bK]
  rw [← h]
  exact cyc_mem_V aK_mem_V

theorem cK_mem_V : cK ∈ V 1 1 := by
  have h : cyc K bK = cK := by simp [bK, cK]
  rw [← h]
  exact cyc_mem_V bK_mem_V

theorem evalSideX_XK : evalSideX XK = 0 := by
  simp [XK]

theorem evalSideY_XK : evalSideY XK = Dpoly := by
  simp [XK, Dpoly]

theorem evalSideZ_XK : evalSideZ XK = Dpoly * (Polynomial.C tK * Polynomial.X) := by
  simp only [XK, Dpoly, map_mul, map_add, map_pow, evalSideZ_xVar, evalSideZ_yVar, evalSideZ_zVar,
    evalSideZ_C]
  ring

theorem evalSideX_YK : evalSideX YK = Dpoly * (Polynomial.C tK * Polynomial.X) := by
  rw [YK, evalSideX_cyc, evalSideZ_XK]

theorem evalSideY_YK : evalSideY YK = 0 := by
  rw [YK, evalSideY_cyc, evalSideX_XK]

theorem evalSideZ_YK : evalSideZ YK = Dpoly := by
  rw [YK, evalSideZ_cyc, evalSideY_XK]

theorem evalSideX_ZK : evalSideX ZK = Dpoly := by
  rw [ZK, evalSideX_cyc, evalSideZ_YK]

theorem evalSideY_ZK : evalSideY ZK = Dpoly * (Polynomial.C tK * Polynomial.X) := by
  rw [ZK, evalSideY_cyc, evalSideX_YK]

theorem evalSideZ_ZK : evalSideZ ZK = 0 := by
  rw [ZK, evalSideZ_cyc, evalSideY_YK]

theorem rho_XK :
    (rho 1 1 ⟨XK, XK_mem_V⟩).1 = (0, 1, Polynomial.C tK * Polynomial.X) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Polynomial.divByMonic (evalSideX XK) (Dpoly ^ 1) = 0
    simp [evalSideX_XK]
  · change Polynomial.divByMonic (evalSideY XK) (Dpoly ^ 1) = 1
    rw [pow_one, evalSideY_XK]
    simpa using divByMonic_mul_eq_self (q := (1 : Polynomial K)) Dpoly_monic
  · change Polynomial.divByMonic (evalSideZ XK) (Dpoly ^ 1) = Polynomial.C tK * Polynomial.X
    rw [pow_one, evalSideZ_XK, divByMonic_mul_eq_self Dpoly_monic]

theorem rho_YK :
    (rho 1 1 ⟨YK, YK_mem_V⟩).1 = (Polynomial.C tK * Polynomial.X, 0, 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Polynomial.divByMonic (evalSideX YK) (Dpoly ^ 1) = Polynomial.C tK * Polynomial.X
    rw [pow_one, evalSideX_YK, divByMonic_mul_eq_self Dpoly_monic]
  · change Polynomial.divByMonic (evalSideY YK) (Dpoly ^ 1) = 0
    simp [evalSideY_YK]
  · change Polynomial.divByMonic (evalSideZ YK) (Dpoly ^ 1) = 1
    rw [pow_one, evalSideZ_YK]
    simpa using divByMonic_mul_eq_self (q := (1 : Polynomial K)) Dpoly_monic

theorem rho_ZK :
    (rho 1 1 ⟨ZK, ZK_mem_V⟩).1 = (1, Polynomial.C tK * Polynomial.X, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Polynomial.divByMonic (evalSideX ZK) (Dpoly ^ 1) = 1
    rw [pow_one, evalSideX_ZK]
    simpa using divByMonic_mul_eq_self (q := (1 : Polynomial K)) Dpoly_monic
  · change Polynomial.divByMonic (evalSideY ZK) (Dpoly ^ 1) = Polynomial.C tK * Polynomial.X
    rw [pow_one, evalSideY_ZK, divByMonic_mul_eq_self Dpoly_monic]
  · change Polynomial.divByMonic (evalSideZ ZK) (Dpoly ^ 1) = 0
    simp [evalSideZ_ZK]

/-- Boundary images `barU = ρ_1(u)` and `barV = ρ_1(v)` in `W 1 1`. -/
noncomputable def barU : W 1 1 := rho 1 1 ⟨uK, uK_mem_V⟩

noncomputable def barV : W 1 1 := rho 1 1 ⟨vK, vK_mem_V⟩

theorem barU_val :
    (barU : Polynomial K × Polynomial K × Polynomial K) =
      (Polynomial.C tK * Polynomial.X, 1, Polynomial.C tK * Polynomial.X + 1) := by
  have hsum : (⟨uK, uK_mem_V⟩ : V 1 1) = ⟨XK, XK_mem_V⟩ + ⟨YK, YK_mem_V⟩ := rfl
  change (rho 1 1 ⟨uK, uK_mem_V⟩).1 = _
  rw [hsum, map_add]
  change ((rho 1 1 ⟨XK, XK_mem_V⟩).1.1 + (rho 1 1 ⟨YK, YK_mem_V⟩).1.1,
    (rho 1 1 ⟨XK, XK_mem_V⟩).1.2.1 + (rho 1 1 ⟨YK, YK_mem_V⟩).1.2.1,
    (rho 1 1 ⟨XK, XK_mem_V⟩).1.2.2 + (rho 1 1 ⟨YK, YK_mem_V⟩).1.2.2) = _
  rw [rho_XK, rho_YK]
  simp

theorem barV_val :
    (barV : Polynomial K × Polynomial K × Polynomial K) =
      (Polynomial.C tK * Polynomial.X + 1, Polynomial.C tK * Polynomial.X, 1) := by
  have hsum : (⟨vK, vK_mem_V⟩ : V 1 1) = ⟨YK, YK_mem_V⟩ + ⟨ZK, ZK_mem_V⟩ := rfl
  change (rho 1 1 ⟨vK, vK_mem_V⟩).1 = _
  rw [hsum, map_add]
  change ((rho 1 1 ⟨YK, YK_mem_V⟩).1.1 + (rho 1 1 ⟨ZK, ZK_mem_V⟩).1.1,
    (rho 1 1 ⟨YK, YK_mem_V⟩).1.2.1 + (rho 1 1 ⟨ZK, ZK_mem_V⟩).1.2.1,
    (rho 1 1 ⟨YK, YK_mem_V⟩).1.2.2 + (rho 1 1 ⟨ZK, ZK_mem_V⟩).1.2.2) = _
  rw [rho_YK, rho_ZK]
  simp

theorem barU_pow_mem_W (q : ℕ) :
    (barU.1.1 ^ q, barU.1.2.1 ^ q, barU.1.2.2 ^ q) ∈ W q q := by
  have h := rho_pow uK_mem_V q
  have hmem : (rho (q * 1) (q * 1) ⟨uK ^ q, pow_mem_V uK_mem_V q⟩).1 ∈ W (q * 1) (q * 1) :=
    (rho (q * 1) (q * 1) ⟨uK ^ q, pow_mem_V uK_mem_V q⟩).2
  rw [h] at hmem
  simpa [barU, mul_one] using hmem

theorem barV_pow_mem_W (q : ℕ) :
    (barV.1.1 ^ q, barV.1.2.1 ^ q, barV.1.2.2 ^ q) ∈ W q q := by
  have h := rho_pow vK_mem_V q
  have hmem : (rho (q * 1) (q * 1) ⟨vK ^ q, pow_mem_V vK_mem_V q⟩).1 ∈ W (q * 1) (q * 1) :=
    (rho (q * 1) (q * 1) ⟨vK ^ q, pow_mem_V vK_mem_V q⟩).2
  rw [h] at hmem
  simpa [barV, mul_one] using hmem

private theorem barU_pow_two_pow (e : ℕ) :
    (barU.1.1 ^ (2 ^ e), barU.1.2.1 ^ (2 ^ e), barU.1.2.2 ^ (2 ^ e)) =
      (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e),
       1,
       Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1) := by
  have hu := barU_val
  have h1 : barU.1.1 = Polynomial.C tK * Polynomial.X := congrArg Prod.fst hu
  have h2 : barU.1.2.1 = 1 := congrArg (fun p => p.2.1) hu
  have h3 : barU.1.2.2 = Polynomial.C tK * Polynomial.X + 1 := congrArg (fun p => p.2.2) hu
  rw [h1, h2, h3, one_pow, char2_add_pow_two_pow_poly, one_pow, mul_pow, ← Polynomial.C_pow]

private theorem barV_pow_two_pow (e : ℕ) :
    (barV.1.1 ^ (2 ^ e), barV.1.2.1 ^ (2 ^ e), barV.1.2.2 ^ (2 ^ e)) =
      (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1,
       Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e),
       1) := by
  have hv := barV_val
  have h1 : barV.1.1 = Polynomial.C tK * Polynomial.X + 1 := congrArg Prod.fst hv
  have h2 : barV.1.2.1 = Polynomial.C tK * Polynomial.X := congrArg (fun p => p.2.1) hv
  have h3 : barV.1.2.2 = 1 := congrArg (fun p => p.2.2) hv
  rw [h1, h2, h3, one_pow, char2_add_pow_two_pow_poly, one_pow, mul_pow, ← Polynomial.C_pow]

private theorem edgeMapZ_mem_WZ (e : ℕ) (m : ℤ)
    (ξ : WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) × WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ))) :
    (barU.1.1 ^ (2 ^ e) * ξ.1.1.1 + barV.1.1 ^ (2 ^ e) * ξ.2.1.1,
     barU.1.2.1 ^ (2 ^ e) * ξ.1.1.2.1 + barV.1.2.1 ^ (2 ^ e) * ξ.2.1.2.1,
     barU.1.2.2 ^ (2 ^ e) * ξ.1.1.2.2 + barV.1.2.2 ^ (2 ^ e) * ξ.2.1.2.2) ∈
      WZ (2 * 2 ^ e + 1) m := by
  have h1 := mul_mem_WZ (barU_pow_mem_W (2 ^ e)) ξ.1.2
  have h2 := mul_mem_WZ (barV_pow_mem_W (2 ^ e)) ξ.2.2
  have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
  have hs : ((2 ^ e : ℕ) : ℤ) + (m - ((2 ^ e : ℕ) : ℤ)) = m := by ring
  rw [hd, hs] at h1 h2
  simpa only [Prod.mk_add_mk] using (WZ (2 * 2 ^ e + 1) m).add_mem h1 h2

/-- The edge map `W(q+1, m-q)^2 → W(2q+1, m)` sending `(ξ₁, ξ₂) ↦ barU^q * ξ₁ + barV^q * ξ₂`
    for `q = 2^e` and any integer shift `m : ℤ`. -/
noncomputable def edgeMapZ (e : ℕ) (m : ℤ) :
    WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) × WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) →ₗ[K]
      WZ (2 * 2 ^ e + 1) m where
  toFun ξ :=
    ⟨(barU.1.1 ^ (2 ^ e) * ξ.1.1.1 + barV.1.1 ^ (2 ^ e) * ξ.2.1.1,
      barU.1.2.1 ^ (2 ^ e) * ξ.1.1.2.1 + barV.1.2.1 ^ (2 ^ e) * ξ.2.1.2.1,
      barU.1.2.2 ^ (2 ^ e) * ξ.1.1.2.2 + barV.1.2.2 ^ (2 ^ e) * ξ.2.1.2.2),
     edgeMapZ_mem_WZ e m ξ⟩
  map_add' ξ η := by
    apply Subtype.ext
    refine Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))
  map_smul' c ξ := by
    apply Subtype.ext
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))

private theorem coeff_deg_le_one_of_mul_monomial_le {q : ℕ} {p : Polynomial K}
    (hdeg : ∀ k > q + 1, (Polynomial.C (tK ^ q) * Polynomial.X ^ q * p).coeff k = 0) :
    ∀ k > 1, p.coeff k = 0 := by
  intro k hk
  have h := hdeg (k + q) (by omega)
  have hmul : (Polynomial.C (tK ^ q) * Polynomial.X ^ q * p).coeff (k + q) =
      tK ^ q * p.coeff k := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul]
  rw [hmul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero q tK_ne_zero)

private theorem coeff_deg_le_one_of_mul_monomial_add_one_le {q : ℕ} (hq : 1 ≤ q)
    {p : Polynomial K}
    (hdeg : ∀ k > q + 1, ((Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p).coeff k = 0) :
    ∀ k > 1, p.coeff k = 0 := by
  intro k hk
  by_contra hne
  have hp0 : p ≠ 0 := fun hz => hne (by simp [hz])
  have hle : k ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hne
  set f : Polynomial K := Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1
  have hcm_deg : (Polynomial.C (tK ^ q) * Polynomial.X ^ q).natDegree = q :=
    Polynomial.natDegree_C_mul_X_pow q (tK ^ q) (pow_ne_zero q tK_ne_zero)
  have hf_deg : f.natDegree = q := by
    unfold f
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hcm_deg
    · rw [Polynomial.natDegree_one, hcm_deg]
      omega
  have hf_ne : f ≠ 0 := by
    intro hz
    have hc := congrArg (fun r : Polynomial K => r.coeff 0) hz
    have h0q : (0 : ℕ) ≠ q := by omega
    simp [f, h0q] at hc
  have hfp_deg : (f * p).natDegree = q + p.natDegree := by
    rw [Polynomial.natDegree_mul hf_ne hp0, hf_deg]
  have hlc : (f * p).coeff (f * p).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hf_ne hp0)
  exact hlc (hdeg (f * p).natDegree (by omega))

private theorem coeff_edge_monomial_mul {q : ℕ} (hq : 1 ≤ q) {p : Polynomial K}
    (hp : ∀ k > 1, p.coeff k = 0) :
    (Polynomial.C (tK ^ q) * Polynomial.X ^ q * p).coeff 0 = 0 ∧
    (Polynomial.C (tK ^ q) * Polynomial.X ^ q * p).coeff (q + 1) = tK ^ q * p.coeff 1 ∧
    ((Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p).coeff 0 = p.coeff 0 ∧
    ((Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p).coeff (q + 1) = tK ^ q * p.coeff 1 := by
  have hq0 : q ≠ 0 := by omega
  have h1 : (Polynomial.C (tK ^ q) * Polynomial.X ^ q * p).coeff 0 = 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp [hq0]
  have h2 : (Polynomial.C (tK ^ q) * Polynomial.X ^ q * p).coeff (q + 1) = tK ^ q * p.coeff 1 := by
    rw [Nat.add_comm q 1, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul]
  have h3 : ((Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p).coeff 0 = p.coeff 0 := by
    rw [add_mul, one_mul, Polynomial.coeff_add, h1, zero_add]
  have h4 : ((Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p).coeff (q + 1) =
      tK ^ q * p.coeff 1 := by
    rw [add_mul, one_mul, Polynomial.coeff_add, h2, hp (q + 1) (by omega), add_zero]
  exact ⟨h1, h2, h3, h4⟩

private theorem edgeMapZ_apply_eq (e : ℕ) (m : ℤ)
    (ξ : WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) × WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ))) :
    (edgeMapZ e m ξ).1 =
      (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * ξ.1.1.1 +
          (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1) * ξ.2.1.1,
       ξ.1.1.2.1 + Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * ξ.2.1.2.1,
       (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1) * ξ.1.1.2.2 + ξ.2.1.2.2) := by
  have hu := barU_pow_two_pow e
  have hv := barV_pow_two_pow e
  have hu1 : barU.1.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) :=
    congrArg Prod.fst hu
  have hu2 : barU.1.2.1 ^ (2 ^ e) = 1 := congrArg (fun p => p.2.1) hu
  have hu3 : barU.1.2.2 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1 :=
    congrArg (fun p => p.2.2) hu
  have hv1 : barV.1.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1 :=
    congrArg Prod.fst hv
  have hv2 : barV.1.2.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) :=
    congrArg (fun p => p.2.1) hv
  have hv3 : barV.1.2.2 ^ (2 ^ e) = 1 := congrArg (fun p => p.2.2) hv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change barU.1.1 ^ (2 ^ e) * ξ.1.1.1 + barV.1.1 ^ (2 ^ e) * ξ.2.1.1 = _
    rw [hu1, hv1]
  · change barU.1.2.1 ^ (2 ^ e) * ξ.1.1.2.1 + barV.1.2.1 ^ (2 ^ e) * ξ.2.1.2.1 = _
    rw [hu2, hv2, one_mul]
  · change barU.1.2.2 ^ (2 ^ e) * ξ.1.1.2.2 + barV.1.2.2 ^ (2 ^ e) * ξ.2.1.2.2 = _
    rw [hu3, hv3, one_mul]

private theorem ker_edge_algebra (q : ℕ) {p1 p2 p3 q1 q2 q3 : Polynomial K}
    (h1 : Polynomial.C (tK ^ q) * Polynomial.X ^ q * p1 +
          (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * q1 = 0)
    (h2 : p2 + Polynomial.C (tK ^ q) * Polynomial.X ^ q * q2 = 0)
    (h3 : (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p3 + q3 = 0) :
    q1 = Polynomial.C (tK ^ q) * Polynomial.X ^ q * (p1 + q1) ∧
    p1 = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * (p1 + q1) ∧
    p2 = Polynomial.C (tK ^ q) * Polynomial.X ^ q * q2 ∧
    q3 = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p3 := by
  have hq1 : q1 = Polynomial.C (tK ^ q) * Polynomial.X ^ q * (p1 + q1) := by
    have hcalc : q1 + Polynomial.C (tK ^ q) * Polynomial.X ^ q * (p1 + q1) = 0 := by
      calc
        q1 + Polynomial.C (tK ^ q) * Polynomial.X ^ q * (p1 + q1)
          = Polynomial.C (tK ^ q) * Polynomial.X ^ q * p1 +
              (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * q1 := by ring
        _ = 0 := h1
    have hneg := eq_neg_of_add_eq_zero_left hcalc
    rwa [char2_neg_poly] at hneg
  have hp1 : p1 = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * (p1 + q1) := by
    calc
      p1 = q1 + (p1 + q1) := by
        rw [add_left_comm, char2_add_self_poly, add_zero]
      _ = Polynomial.C (tK ^ q) * Polynomial.X ^ q * (p1 + q1) + (p1 + q1) := by rw [← hq1]
      _ = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * (p1 + q1) := by ring
  have hp2 : p2 = Polynomial.C (tK ^ q) * Polynomial.X ^ q * q2 := by
    have hneg := eq_neg_of_add_eq_zero_left h2
    rwa [char2_neg_poly] at hneg
  have hq3 : q3 = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p3 := by
    have hneg := eq_neg_of_add_eq_zero_right h3
    rwa [char2_neg_poly] at hneg
  exact ⟨hq1, hp1, hp2, hq3⟩

private theorem ker_edge_mem_WZ (q : ℕ) (hq : 1 ≤ q) (m : ℤ)
    {p1 p2 p3 q1 q2 q3 : Polynomial K}
    (hp : (p1, p2, p3) ∈ WZ (q + 1) (m - (q : ℤ)))
    (hqm : (q1, q2, q3) ∈ WZ (q + 1) (m - (q : ℤ)))
    (hq1 : q1 = Polynomial.C (tK ^ q) * Polynomial.X ^ q * (p1 + q1))
    (hp1 : p1 = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * (p1 + q1))
    (hp2 : p2 = Polynomial.C (tK ^ q) * Polynomial.X ^ q * q2)
    (hq3 : q3 = (Polynomial.C (tK ^ q) * Polynomial.X ^ q + 1) * p3) :
    (p1 + q1, q2, p3) ∈ WZ 1 (m - 2 * (q : ℤ)) := by
  rcases mem_WZ_iff.mp hp with ⟨h1x, h1y, h1z, g1xy, g1yz, g1zx⟩
  rcases mem_WZ_iff.mp hqm with ⟨h2x, h2y, h2z, g2xy, g2yz, g2zx⟩
  have hk1 : ∀ k > 1, (p1 + q1).coeff k = 0 :=
    coeff_deg_le_one_of_mul_monomial_le (hq1 ▸ h2x)
  have hk2 : ∀ k > 1, q2.coeff k = 0 :=
    coeff_deg_le_one_of_mul_monomial_le (hp2 ▸ h1y)
  have hk3 : ∀ k > 1, p3.coeff k = 0 :=
    coeff_deg_le_one_of_mul_monomial_add_one_le hq (hq3 ▸ h2z)
  have c1 := coeff_edge_monomial_mul hq hk1
  have c2 := coeff_edge_monomial_mul hq hk2
  have c3 := coeff_edge_monomial_mul hq hk3
  have htz : (tK ^ q : K) * tK ^ (m - 2 * (q : ℤ)) = tK ^ (m - (q : ℤ)) := by
    rw [← zpow_natCast tK q, ← zpow_add₀ tK_ne_zero]
    congr 1; ring
  rw [mem_WZ_iff]
  refine ⟨hk1, hk2, hk3, ?_, ?_, ?_⟩
  · rw [hp2, hp1, c2.2.1, c1.2.2.1] at g1xy
    apply mul_left_cancel₀ (pow_ne_zero q tK_ne_zero)
    rw [g1xy, ← mul_assoc, htz]
  · rw [hq3, c3.2.2.2] at g2yz
    apply mul_left_cancel₀ (pow_ne_zero q tK_ne_zero)
    rw [g2yz, ← mul_assoc, htz]
  · rw [hp1, c1.2.2.2] at g1zx
    apply mul_left_cancel₀ (pow_ne_zero q tK_ne_zero)
    rw [g1zx, ← mul_assoc, htz]

private theorem kerEdgeMapZ_eqs {e : ℕ} {m : ℤ}
    (ξ : LinearMap.ker (edgeMapZ e m)) :
    ξ.1.2.1.1 = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * (ξ.1.1.1.1 + ξ.1.2.1.1) ∧
    ξ.1.1.1.1 = (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1) * (ξ.1.1.1.1 + ξ.1.2.1.1) ∧
    ξ.1.1.1.2.1 = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * ξ.1.2.1.2.1 ∧
    ξ.1.2.1.2.2 = (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1) * ξ.1.1.1.2.2 := by
  have h0 : (edgeMapZ e m ξ.1).1 = (0, 0, 0) := by
    have hker : edgeMapZ e m ξ.1 = 0 := ξ.2
    exact congrArg Subtype.val hker
  rw [edgeMapZ_apply_eq] at h0
  exact ker_edge_algebra (2 ^ e)
    (congrArg Prod.fst h0)
    (congrArg (fun u => u.2.1) h0)
    (congrArg (fun u => u.2.2) h0)

private theorem kerEdgeMapZ_toFun_mem {e : ℕ} {m : ℤ}
    (ξ : LinearMap.ker (edgeMapZ e m)) :
    (ξ.1.1.1.1 + ξ.1.2.1.1, ξ.1.2.1.2.1, ξ.1.1.1.2.2) ∈
      WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ)) := by
  rcases kerEdgeMapZ_eqs ξ with ⟨hq1, hp1, hp2, hq3⟩
  exact ker_edge_mem_WZ (2 ^ e) Nat.one_le_two_pow m ξ.1.1.2 ξ.1.2.2 hq1 hp1 hp2 hq3

private noncomputable def kerEdgeMapZ_invPair (e : ℕ) (m : ℤ)
    (k : WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ))) :
    WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) × WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) :=
  (⟨(barV.1.1 ^ (2 ^ e) * k.1.1,
     barV.1.2.1 ^ (2 ^ e) * k.1.2.1,
     barV.1.2.2 ^ (2 ^ e) * k.1.2.2),
    by
     have h := mul_mem_WZ (barV_pow_mem_W (2 ^ e)) k.2
     have hs : ((2 ^ e : ℕ) : ℤ) + (m - 2 * ((2 ^ e : ℕ) : ℤ)) = m - ((2 ^ e : ℕ) : ℤ) := by
       ring
     rwa [hs] at h⟩,
   ⟨(barU.1.1 ^ (2 ^ e) * k.1.1,
     barU.1.2.1 ^ (2 ^ e) * k.1.2.1,
     barU.1.2.2 ^ (2 ^ e) * k.1.2.2),
    by
     have h := mul_mem_WZ (barU_pow_mem_W (2 ^ e)) k.2
     have hs : ((2 ^ e : ℕ) : ℤ) + (m - 2 * ((2 ^ e : ℕ) : ℤ)) = m - ((2 ^ e : ℕ) : ℤ) := by
       ring
     rwa [hs] at h⟩)

private theorem kerEdgeMapZ_inv_mem_ker {e : ℕ} {m : ℤ}
    (k : WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ))) :
    kerEdgeMapZ_invPair e m k ∈ LinearMap.ker (edgeMapZ e m) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change barU.1.1 ^ (2 ^ e) * (barV.1.1 ^ (2 ^ e) * k.1.1) +
        barV.1.1 ^ (2 ^ e) * (barU.1.1 ^ (2 ^ e) * k.1.1) = 0
    have heq : barV.1.1 ^ (2 ^ e) * (barU.1.1 ^ (2 ^ e) * k.1.1) =
        barU.1.1 ^ (2 ^ e) * (barV.1.1 ^ (2 ^ e) * k.1.1) := by ring
    rw [heq, char2_add_self_poly]
  · change barU.1.2.1 ^ (2 ^ e) * (barV.1.2.1 ^ (2 ^ e) * k.1.2.1) +
        barV.1.2.1 ^ (2 ^ e) * (barU.1.2.1 ^ (2 ^ e) * k.1.2.1) = 0
    have heq : barV.1.2.1 ^ (2 ^ e) * (barU.1.2.1 ^ (2 ^ e) * k.1.2.1) =
        barU.1.2.1 ^ (2 ^ e) * (barV.1.2.1 ^ (2 ^ e) * k.1.2.1) := by ring
    rw [heq, char2_add_self_poly]
  · change barU.1.2.2 ^ (2 ^ e) * (barV.1.2.2 ^ (2 ^ e) * k.1.2.2) +
        barV.1.2.2 ^ (2 ^ e) * (barU.1.2.2 ^ (2 ^ e) * k.1.2.2) = 0
    have heq : barV.1.2.2 ^ (2 ^ e) * (barU.1.2.2 ^ (2 ^ e) * k.1.2.2) =
        barU.1.2.2 ^ (2 ^ e) * (barV.1.2.2 ^ (2 ^ e) * k.1.2.2) := by ring
    rw [heq, char2_add_self_poly]

private theorem kerEdgeMapZ_left_inv {e : ℕ} {m : ℤ}
    (ξ : LinearMap.ker (edgeMapZ e m)) :
    (⟨kerEdgeMapZ_invPair e m
        ⟨(ξ.1.1.1.1 + ξ.1.2.1.1, ξ.1.2.1.2.1, ξ.1.1.1.2.2), kerEdgeMapZ_toFun_mem ξ⟩,
      kerEdgeMapZ_inv_mem_ker _⟩ : LinearMap.ker (edgeMapZ e m)) = ξ := by
  rcases kerEdgeMapZ_eqs ξ with ⟨hξ21, hξ11, hξ12, hξ23⟩
  have hu := barU_pow_two_pow e
  have hv := barV_pow_two_pow e
  have hu1 : barU.1.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) :=
    congrArg Prod.fst hu
  have hu2 : barU.1.2.1 ^ (2 ^ e) = 1 := congrArg (fun p => p.2.1) hu
  have hu3 : barU.1.2.2 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1 :=
    congrArg (fun p => p.2.2) hu
  have hv1 : barV.1.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1 :=
    congrArg Prod.fst hv
  have hv2 : barV.1.2.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) :=
    congrArg (fun p => p.2.1) hv
  have hv3 : barV.1.2.2 ^ (2 ^ e) = 1 := congrArg (fun p => p.2.2) hv
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change barV.1.1 ^ (2 ^ e) * (ξ.1.1.1.1 + ξ.1.2.1.1) = ξ.1.1.1.1
      exact (congrArg (· * (ξ.1.1.1.1 + ξ.1.2.1.1)) hv1).trans hξ11.symm
    · change barV.1.2.1 ^ (2 ^ e) * ξ.1.2.1.2.1 = ξ.1.1.1.2.1
      exact (congrArg (· * ξ.1.2.1.2.1) hv2).trans hξ12.symm
    · change barV.1.2.2 ^ (2 ^ e) * ξ.1.1.1.2.2 = ξ.1.1.1.2.2
      exact (congrArg (· * ξ.1.1.1.2.2) hv3).trans (one_mul _)
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change barU.1.1 ^ (2 ^ e) * (ξ.1.1.1.1 + ξ.1.2.1.1) = ξ.1.2.1.1
      exact (congrArg (· * (ξ.1.1.1.1 + ξ.1.2.1.1)) hu1).trans hξ21.symm
    · change barU.1.2.1 ^ (2 ^ e) * ξ.1.2.1.2.1 = ξ.1.2.1.2.1
      exact (congrArg (· * ξ.1.2.1.2.1) hu2).trans (one_mul _)
    · change barU.1.2.2 ^ (2 ^ e) * ξ.1.1.1.2.2 = ξ.1.2.1.2.2
      exact (congrArg (· * ξ.1.1.1.2.2) hu3).trans hξ23.symm

private theorem kerEdgeMapZ_right_inv {e : ℕ} {m : ℤ}
    (k : WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ))) :
    (⟨((kerEdgeMapZ_invPair e m k).1.1.1 + (kerEdgeMapZ_invPair e m k).2.1.1,
       (kerEdgeMapZ_invPair e m k).2.1.2.1,
       (kerEdgeMapZ_invPair e m k).1.1.2.2),
      kerEdgeMapZ_toFun_mem ⟨kerEdgeMapZ_invPair e m k, kerEdgeMapZ_inv_mem_ker k⟩⟩ :
      WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ))) = k := by
  have hu := barU_pow_two_pow e
  have hv := barV_pow_two_pow e
  have hu1 : barU.1.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) :=
    congrArg Prod.fst hu
  have hu2 : barU.1.2.1 ^ (2 ^ e) = 1 := congrArg (fun p => p.2.1) hu
  have hv1 : barV.1.1 ^ (2 ^ e) = Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1 :=
    congrArg Prod.fst hv
  have hv3 : barV.1.2.2 ^ (2 ^ e) = 1 := congrArg (fun p => p.2.2) hv
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change barV.1.1 ^ (2 ^ e) * k.1.1 + barU.1.1 ^ (2 ^ e) * k.1.1 = k.1.1
    rw [hv1, hu1]
    calc
      (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) + 1) * k.1.1 +
          Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * k.1.1
        = (Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * k.1.1 +
            Polynomial.C (tK ^ (2 ^ e)) * Polynomial.X ^ (2 ^ e) * k.1.1) + k.1.1 := by ring
      _ = 0 + k.1.1 := by rw [char2_add_self_poly]
      _ = k.1.1 := zero_add _
  · change barU.1.2.1 ^ (2 ^ e) * k.1.2.1 = k.1.2.1
    rw [hu2, one_mul]
  · change barV.1.2.2 ^ (2 ^ e) * k.1.2.2 = k.1.2.2
    rw [hv3, one_mul]

/-- Explicit kernel equivalence `ker (edgeMapZ e m) ≃ₗ[K] WZ 1 (m - 2 * 2 ^ e)`. -/
noncomputable def kerEdgeMapZEquiv (e : ℕ) (m : ℤ) :
    LinearMap.ker (edgeMapZ e m) ≃ₗ[K] WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ)) where
  toFun ξ := ⟨(ξ.1.1.1.1 + ξ.1.2.1.1, ξ.1.2.1.2.1, ξ.1.1.1.2.2), kerEdgeMapZ_toFun_mem ξ⟩
  map_add' ξ η := by
    apply Subtype.ext
    refine Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp))
  map_smul' c ξ := by
    apply Subtype.ext
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  invFun k := ⟨kerEdgeMapZ_invPair e m k, kerEdgeMapZ_inv_mem_ker k⟩
  left_inv := kerEdgeMapZ_left_inv
  right_inv := kerEdgeMapZ_right_inv

/-- Lemma `lem:edge` for arbitrary integer shift `m : ℤ`. -/
theorem edgeMapZ_surjective (e : ℕ) (m : ℤ) : Function.Surjective (edgeMapZ e m) := by
  rw [← LinearMap.range_eq_top]
  have h1 : 1 ≤ 2 ^ e + 1 := Nat.le_add_left 1 (2 ^ e)
  have h2 : 1 ≤ 2 * 2 ^ e + 1 := Nat.le_add_left 1 (2 * 2 ^ e)
  have : Module.Finite K (WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ))) :=
    finite_WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) h1
  have : Module.Finite K (WZ (2 * 2 ^ e + 1) m) :=
    finite_WZ (2 * 2 ^ e + 1) m h2
  apply eq_top_of_finrank_eq_sub
  have hrn := finrank_range_add_ker_prod_sub (edgeMapZ e m)
  rw [finrank_prod_sub, finrank_WZ (2 ^ e + 1) (m - ((2 ^ e : ℕ) : ℤ)) h1,
    (kerEdgeMapZEquiv e m).finrank_eq, finrank_WZ 1 (m - 2 * ((2 ^ e : ℕ) : ℤ)) le_rfl] at hrn
  rw [finrank_WZ (2 * 2 ^ e + 1) m h2]
  omega

private theorem edgeMap_mem_W (e m : ℕ) (hm : 2 ^ e ≤ m)
    (ξ : W (2 ^ e + 1) (m - 2 ^ e) × W (2 ^ e + 1) (m - 2 ^ e)) :
    (barU.1.1 ^ (2 ^ e) * ξ.1.1.1 + barV.1.1 ^ (2 ^ e) * ξ.2.1.1,
     barU.1.2.1 ^ (2 ^ e) * ξ.1.1.2.1 + barV.1.2.1 ^ (2 ^ e) * ξ.2.1.2.1,
     barU.1.2.2 ^ (2 ^ e) * ξ.1.1.2.2 + barV.1.2.2 ^ (2 ^ e) * ξ.2.1.2.2) ∈
      W (2 * 2 ^ e + 1) m := by
  have h1 := mul_mem_W (barU_pow_mem_W (2 ^ e)) ξ.1.2
  have h2 := mul_mem_W (barV_pow_mem_W (2 ^ e)) ξ.2.2
  have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
  have hs : 2 ^ e + (m - 2 ^ e) = m := by omega
  rw [hd, hs] at h1 h2
  simpa only [Prod.mk_add_mk] using (W (2 * 2 ^ e + 1) m).add_mem h1 h2

/-- The edge map `W(q+1, m-q)^2 → W(2q+1, m)` for `q = 2^e` and `m : ℕ` with `q ≤ m`. -/
noncomputable def edgeMap (e m : ℕ) (hm : 2 ^ e ≤ m) :
    W (2 ^ e + 1) (m - 2 ^ e) × W (2 ^ e + 1) (m - 2 ^ e) →ₗ[K] W (2 * 2 ^ e + 1) m where
  toFun ξ :=
    ⟨(barU.1.1 ^ (2 ^ e) * ξ.1.1.1 + barV.1.1 ^ (2 ^ e) * ξ.2.1.1,
      barU.1.2.1 ^ (2 ^ e) * ξ.1.1.2.1 + barV.1.2.1 ^ (2 ^ e) * ξ.2.1.2.1,
      barU.1.2.2 ^ (2 ^ e) * ξ.1.1.2.2 + barV.1.2.2 ^ (2 ^ e) * ξ.2.1.2.2),
     edgeMap_mem_W e m hm ξ⟩
  map_add' ξ η := by
    apply Subtype.ext
    refine Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))
  map_smul' c ξ := by
    apply Subtype.ext
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- Lemma `lem:edge`: surjectivity of `edgeMap e m hm` for every `e : ℕ` and `m ≥ 2^e`. -/
theorem edgeMap_surjective (e m : ℕ) (hm : 2 ^ e ≤ m) :
    Function.Surjective (edgeMap e m hm) := by
  intro w
  obtain ⟨⟨ξ₁, ξ₂⟩, hξ⟩ := edgeMapZ_surjective e (m : ℤ) w
  have hcast : ((m - 2 ^ e : ℕ) : ℤ) = (m : ℤ) - ((2 ^ e : ℕ) : ℤ) := Nat.cast_sub hm
  refine ⟨(⟨ξ₁.1, by simp [W, hcast]⟩, ⟨ξ₂.1, by simp [W, hcast]⟩), ?_⟩
  apply Subtype.ext
  exact congrArg Subtype.val hξ

/-- Alias for `edgeMap_surjective` (`lem:edge`). -/
theorem lem_edge (e m : ℕ) (hm : 2 ^ e ≤ m) :
    Function.Surjective (edgeMap e m hm) :=
  edgeMap_surjective e m hm

/-- Compatibility of `rho` with `edgeMap` on combinations `uK^q * F₁ + vK^q * F₂`. -/
theorem edge_combo_mem_V {e m : ℕ} (hm : 2 ^ e ≤ m) {F₁ F₂ : SK}
    (hF₁ : F₁ ∈ V (2 ^ e + 1) (m - 2 ^ e)) (hF₂ : F₂ ∈ V (2 ^ e + 1) (m - 2 ^ e)) :
    uK ^ (2 ^ e) * F₁ + vK ^ (2 ^ e) * F₂ ∈ V (2 * 2 ^ e + 1) m := by
  have hu : uK ^ (2 ^ e) ∈ V (2 ^ e) (2 ^ e) := by
    simpa [mul_one] using pow_mem_V uK_mem_V (2 ^ e)
  have hv : vK ^ (2 ^ e) ∈ V (2 ^ e) (2 ^ e) := by
    simpa [mul_one] using pow_mem_V vK_mem_V (2 ^ e)
  have h1 := mul_mem_V hu hF₁
  have h2 := mul_mem_V hv hF₂
  have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
  have hs : 2 ^ e + (m - 2 ^ e) = m := by omega
  rw [hd, hs] at h1 h2
  exact Submodule.add_mem _ h1 h2

theorem rho_edge_combo {e m : ℕ} (hm : 2 ^ e ≤ m) {F₁ F₂ : SK}
    (hF₁ : F₁ ∈ V (2 ^ e + 1) (m - 2 ^ e)) (hF₂ : F₂ ∈ V (2 ^ e + 1) (m - 2 ^ e)) :
    rho (2 * 2 ^ e + 1) m ⟨uK ^ (2 ^ e) * F₁ + vK ^ (2 ^ e) * F₂, edge_combo_mem_V hm hF₁ hF₂⟩ =
      edgeMap e m hm (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₁, hF₁⟩,
        rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₂, hF₂⟩) := by
  have hu : uK ^ (2 ^ e) ∈ V (2 ^ e) (2 ^ e) := by
    simpa [mul_one] using pow_mem_V uK_mem_V (2 ^ e)
  have hv : vK ^ (2 ^ e) ∈ V (2 ^ e) (2 ^ e) := by
    simpa [mul_one] using pow_mem_V vK_mem_V (2 ^ e)
  have h1 : uK ^ (2 ^ e) * F₁ ∈ V (2 * 2 ^ e + 1) m := by
    have h := mul_mem_V hu hF₁
    have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
    have hs : 2 ^ e + (m - 2 ^ e) = m := by omega
    rwa [hd, hs] at h
  have h2 : vK ^ (2 ^ e) * F₂ ∈ V (2 * 2 ^ e + 1) m := by
    have h := mul_mem_V hv hF₂
    have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
    have hs : 2 ^ e + (m - 2 ^ e) = m := by omega
    rwa [hd, hs] at h
  have hsum :
      (⟨uK ^ (2 ^ e) * F₁ + vK ^ (2 ^ e) * F₂, edge_combo_mem_V hm hF₁ hF₂⟩ :
        V (2 * 2 ^ e + 1) m) = ⟨uK ^ (2 ^ e) * F₁, h1⟩ + ⟨vK ^ (2 ^ e) * F₂, h2⟩ := rfl
  rw [hsum, map_add]
  have hru : (rho (2 ^ e) (2 ^ e) ⟨uK ^ (2 ^ e), hu⟩).1 =
      (barU.1.1 ^ (2 ^ e), barU.1.2.1 ^ (2 ^ e), barU.1.2.2 ^ (2 ^ e)) := by
    have hval : (rho (2 ^ e) (2 ^ e) ⟨uK ^ (2 ^ e), hu⟩).1 =
        (rho (2 ^ e * 1) (2 ^ e * 1) ⟨uK ^ (2 ^ e), pow_mem_V uK_mem_V (2 ^ e)⟩).1 := by
      simp [rho]
    rw [hval, rho_pow uK_mem_V (2 ^ e)]
    rfl
  have hrv : (rho (2 ^ e) (2 ^ e) ⟨vK ^ (2 ^ e), hv⟩).1 =
      (barV.1.1 ^ (2 ^ e), barV.1.2.1 ^ (2 ^ e), barV.1.2.2 ^ (2 ^ e)) := by
    have hval : (rho (2 ^ e) (2 ^ e) ⟨vK ^ (2 ^ e), hv⟩).1 =
        (rho (2 ^ e * 1) (2 ^ e * 1) ⟨vK ^ (2 ^ e), pow_mem_V vK_mem_V (2 ^ e)⟩).1 := by
      simp [rho]
    rw [hval, rho_pow vK_mem_V (2 ^ e)]
    rfl
  have hr1 : (rho (2 * 2 ^ e + 1) m ⟨uK ^ (2 ^ e) * F₁, h1⟩).1 =
      (barU.1.1 ^ (2 ^ e) * (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₁, hF₁⟩).1.1,
       barU.1.2.1 ^ (2 ^ e) * (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₁, hF₁⟩).1.2.1,
       barU.1.2.2 ^ (2 ^ e) * (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₁, hF₁⟩).1.2.2) := by
    have hm1 := rho_mul hu hF₁
    have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
    have hs : 2 ^ e + (m - 2 ^ e) = m := by omega
    rw [hru] at hm1
    have hval : (rho (2 * 2 ^ e + 1) m ⟨uK ^ (2 ^ e) * F₁, h1⟩).1 =
        (rho (2 ^ e + (2 ^ e + 1)) (2 ^ e + (m - 2 ^ e)) ⟨uK ^ (2 ^ e) * F₁, mul_mem_V hu hF₁⟩).1 := by
      simp [rho, hs]
    rw [hval, hm1]
  have hr2 : (rho (2 * 2 ^ e + 1) m ⟨vK ^ (2 ^ e) * F₂, h2⟩).1 =
      (barV.1.1 ^ (2 ^ e) * (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₂, hF₂⟩).1.1,
       barV.1.2.1 ^ (2 ^ e) * (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₂, hF₂⟩).1.2.1,
       barV.1.2.2 ^ (2 ^ e) * (rho (2 ^ e + 1) (m - 2 ^ e) ⟨F₂, hF₂⟩).1.2.2) := by
    have hm2 := rho_mul hv hF₂
    have hd : 2 ^ e + (2 ^ e + 1) = 2 * 2 ^ e + 1 := by omega
    have hs : 2 ^ e + (m - 2 ^ e) = m := by omega
    rw [hrv] at hm2
    have hval : (rho (2 * 2 ^ e + 1) m ⟨vK ^ (2 ^ e) * F₂, h2⟩).1 =
        (rho (2 ^ e + (2 ^ e + 1)) (2 ^ e + (m - 2 ^ e)) ⟨vK ^ (2 ^ e) * F₂, mul_mem_V hv hF₂⟩).1 := by
      simp [rho, hs]
    rw [hval, hm2]
  apply Subtype.ext
  change ((rho (2 * 2 ^ e + 1) m ⟨uK ^ (2 ^ e) * F₁, h1⟩).1.1 +
      (rho (2 * 2 ^ e + 1) m ⟨vK ^ (2 ^ e) * F₂, h2⟩).1.1,
    (rho (2 * 2 ^ e + 1) m ⟨uK ^ (2 ^ e) * F₁, h1⟩).1.2.1 +
      (rho (2 * 2 ^ e + 1) m ⟨vK ^ (2 ^ e) * F₂, h2⟩).1.2.1,
    (rho (2 * 2 ^ e + 1) m ⟨uK ^ (2 ^ e) * F₁, h1⟩).1.2.2 +
      (rho (2 * 2 ^ e + 1) m ⟨vK ^ (2 ^ e) * F₂, h2⟩).1.2.2) = _
  rw [hr1, hr2]
  rfl

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
