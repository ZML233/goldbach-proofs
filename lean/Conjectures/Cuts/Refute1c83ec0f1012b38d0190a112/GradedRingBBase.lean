import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
# Graded Ring `B`, Splitting Projection, Local Ring `R`, and `X^2 ∉ I_loc`

Original formalization of Section 2 (Lemma 2.3, Proposition 2.4, Corollary 2.5) of the CC BY 4.0
paper:
Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi,
*Weakly F-regular local domains that are not strongly F-regular* (December 2026),
specialized to characteristic 2 over `A = (ZMod 2)[t]_{(t)}`.

This module constructs:
1. The graded `A`-subalgebra `B ⊆ S := A[x, y, z]` with components
   `B_n = J_x^n ∩ J_y^n ∩ J_z^n ∩ S_{4n}`, the six quartic generators `a, b, c, X, Y, Z`,
   the element `delta = abc = (xyz)^4`, and their exact quadratic and `delta`-multiplier relations.
2. The unified matrix-mod-`t` invertibility proof yielding:
   - the split exact sequence `0 → B_n → S_{4n} → ⊕ (S / J_σ^n)_{4n} → 0` and the explicit
     `A`-linear projection `piB : S_{4n} →ₗ[A] S` onto `B_n`,
   - the explicit `A`-basis `Bn_basis n` of `B_n` by products `e * X^i * Y^j * Z^l`,
   - finite generation `B = A[a, b, c, X, Y, Z]`, hence `IsNoetherianRing B`.
3. The local ring `R = B_m` at the vertex `m = ker(evOrigin)`, its localization `R_t = R[1/t]`,
   the ideal `I = (a, b, c, X + Y, Y + Z)`, and the non-membership `X_Rt ^ 2 ∉ IRt` via an explicit
   `A`-linear functional on `Bn_basis 2`.
-/

/-!
## Part 1: Ambient polynomial ring `S`, graded components `Bn`, subalgebra `B`, and generators
-/

/-- Ambient 3-variable polynomial ring `S = A[x, y, z]`. -/
abbrev S : Type := P3 A

noncomputable instance instCommRingA : CommRing A := inferInstance

noncomputable instance instCommRingS : CommRing S := inferInstance

instance instCharPS : CharP S 2 :=
  charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin 3) (R := A)) 2

theorem two_eq_zero_A : (2 : A) = 0 := by
  exact_mod_cast CharP.cast_eq_zero A 2

private theorem two_eq_zero_S : (2 : S) = 0 := by
  exact_mod_cast CharP.cast_eq_zero S 2

/-- Degree-`4n` homogeneous component `S_{4n}` of `S`. -/
noncomputable def S4n (n : ℕ) : Submodule A S :=
  MvPolynomial.homogeneousSubmodule (Fin 3) A (4 * n)

/-- Degree-`n` component `B_n = J_x^n ∩ J_y^n ∩ J_z^n ∩ S_{4n}` as an `A`-submodule of `S`. -/
noncomputable def Bn (n : ℕ) : Submodule A S :=
  (Jx tA ^ n ⊓ Jy tA ^ n ⊓ Jz tA ^ n).restrictScalars A ⊓
    MvPolynomial.homogeneousSubmodule (Fin 3) A (4 * n)

theorem mem_Bn_iff {n : ℕ} {f : S} :
    f ∈ Bn n ↔ (f ∈ Jx tA ^ n ∧ f ∈ Jy tA ^ n ∧ f ∈ Jz tA ^ n) ∧ f.IsHomogeneous (4 * n) := by
  simp only [Bn, Submodule.mem_inf, Submodule.restrictScalars_mem,
    MvPolynomial.mem_homogeneousSubmodule]
  tauto

theorem Bn_le_S4n (n : ℕ) : Bn n ≤ S4n n :=
  inf_le_right

theorem Bn_mul_mem {m n : ℕ} {f g : S} (hf : f ∈ Bn m) (hg : g ∈ Bn n) :
    f * g ∈ Bn (m + n) := by
  rw [mem_Bn_iff] at hf hg ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul hf.1.1 hg.1.1
  · rw [pow_add]; exact Ideal.mul_mem_mul hf.1.2.1 hg.1.2.1
  · rw [pow_add]; exact Ideal.mul_mem_mul hf.1.2.2 hg.1.2.2
  · simpa [mul_add] using hf.2.mul hg.2

theorem C_mem_Bn_zero (r : A) : (MvPolynomial.C r : S) ∈ Bn 0 := by
  rw [mem_Bn_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [pow_zero]
  · simp [pow_zero]
  · simp [pow_zero]
  · simpa using MvPolynomial.isHomogeneous_C (Fin 3) r

theorem cyc_mem_Bn {n : ℕ} {f : S} (hf : f ∈ Bn n) : cyc A f ∈ Bn n := by
  rw [mem_Bn_iff] at hf ⊢
  refine ⟨⟨?_, ?_, ?_⟩, cyc_isHomogeneous hf.2⟩
  · rw [← cyc_map_Jz_pow]; exact Ideal.mem_map_of_mem _ hf.1.2.2
  · rw [← cyc_map_Jx_pow]; exact Ideal.mem_map_of_mem _ hf.1.1
  · rw [← cyc_map_Jy_pow]; exact Ideal.mem_map_of_mem _ hf.1.2.1

private theorem homogeneousComponent_mul_eq (f g : S) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (f * g) =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          if i + j = d then
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
          else 0 := by
  have hf : f = ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f :=
    (MvPolynomial.sum_homogeneousComponent f).symm
  have hg : g = ∑ j ∈ Finset.range (g.totalDegree + 1), MvPolynomial.homogeneousComponent j g :=
    (MvPolynomial.sum_homogeneousComponent g).symm
  conv_lhs => rw [hf, hg, Finset.sum_mul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hhom : (MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) A (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j g)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  by_cases h : i + j = d
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem homogeneousComponent_mul_of_isHomogeneous {k : ℕ} (q g : S)
    (hg : g.IsHomogeneous k) (d : ℕ) (hkd : k ≤ d) :
    MvPolynomial.homogeneousComponent d (q * g) =
      MvPolynomial.homogeneousComponent (d - k) q * g := by
  have hq : q = ∑ i ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent i q :=
    (MvPolynomial.sum_homogeneousComponent q).symm
  conv_lhs => rw [hq, Finset.sum_mul]
  rw [map_sum]
  have hterm : ∀ i,
      MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent i q * g) =
        if i = d - k then MvPolynomial.homogeneousComponent i q * g else 0 := by
    intro i
    have hhom : (MvPolynomial.homogeneousComponent i q * g) ∈
        MvPolynomial.homogeneousSubmodule (Fin 3) A (i + k) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous i q).mul hg
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    have hiff : d = i + k ↔ i = d - k := by omega
    by_cases h : i = d - k
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
  simp_rw [hterm]
  by_cases hmem : d - k ∈ Finset.range (q.totalDegree + 1)
  · rw [Finset.sum_ite_eq' _ _ (fun i => MvPolynomial.homogeneousComponent i q * g), ite_eq_left hmem]
  · rw [Finset.sum_ite_eq' _ _ (fun i => MvPolynomial.homogeneousComponent i q * g), ite_eq_right hmem]
    have hlt : q.totalDegree < d - k := by
      rw [Finset.mem_range] at hmem
      omega
    rw [MvPolynomial.homogeneousComponent_eq_zero (d - k) q hlt, zero_mul]

private theorem B_one_mem_aux :
    (∀ n, MvPolynomial.homogeneousComponent (4 * n) (1 : S) ∈ Bn n) ∧
      (∀ d, ¬ 4 ∣ d → MvPolynomial.homogeneousComponent d (1 : S) = 0) := by
  have h1 : (1 : S) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) A 0 :=
    MvPolynomial.isHomogeneous_one (Fin 3) A
  constructor
  · intro n
    rw [MvPolynomial.homogeneousComponent_of_mem h1]
    split_ifs with h0
    · have hn : n = 0 := by omega
      subst hn
      simpa using C_mem_Bn_zero 1
    · exact Submodule.zero_mem _
  · intro d hd
    rw [MvPolynomial.homogeneousComponent_of_mem h1]
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hd (dvd_zero 4)
    exact ite_eq_right hd0

/-- The graded `A`-subalgebra `B = ⊕_{n ≥ 0} B_n` of `S = A[x, y, z]`. -/
noncomputable def B : Subalgebra A S :=
  { carrier :=
      {f : S | (∀ n, MvPolynomial.homogeneousComponent (4 * n) f ∈ Bn n) ∧
        (∀ d, ¬ 4 ∣ d → MvPolynomial.homogeneousComponent d f = 0)},
    algebraMap_mem' := fun r => by
      have hC : (algebraMap A S r) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) A 0 := by
        simp [MvPolynomial.algebraMap_eq]
      constructor
      · intro n
        rw [MvPolynomial.homogeneousComponent_of_mem hC]
        split_ifs with h0
        · have hn : n = 0 := by omega
          subst hn
          simpa [MvPolynomial.algebraMap_eq] using C_mem_Bn_zero r
        · exact Submodule.zero_mem _
      · intro d hd
        rw [MvPolynomial.homogeneousComponent_of_mem hC]
        have hd0 : d ≠ 0 := by
          rintro rfl
          exact hd (dvd_zero 4)
        exact ite_eq_right hd0,
    one_mem' := B_one_mem_aux, add_mem' := fun {f g} hf hg => by
      constructor
      · intro n
        rw [map_add]
        exact Submodule.add_mem _ (hf.1 n) (hg.1 n)
      · intro d hd
        rw [map_add, hf.2 d hd, hg.2 d hd, add_zero],
    mul_mem' := fun {f g} hf hg => by
      constructor
      · intro n
        rw [homogeneousComponent_mul_eq]
        refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
        split_ifs with hij
        · by_cases hi : 4 ∣ i
          · by_cases hj : 4 ∣ j
            · obtain ⟨a, rfl⟩ := hi
              obtain ⟨b, rfl⟩ := hj
              have hab : a + b = n := by omega
              subst hab
              exact Bn_mul_mem (hf.1 a) (hg.1 b)
            · rw [hg.2 j hj, mul_zero]
              exact Submodule.zero_mem _
          · rw [hf.2 i hi, zero_mul]
            exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
      · intro d hd
        rw [homogeneousComponent_mul_eq]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · by_cases hi : 4 ∣ i
          · by_cases hj : 4 ∣ j
            · exact absurd (hij ▸ dvd_add hi hj) hd
            · rw [hg.2 j hj, mul_zero]
          · rw [hf.2 i hi, zero_mul]
        · rfl }

theorem mem_B_of_mem_Bn {n : ℕ} {f : S} (hf : f ∈ Bn n) : f ∈ B := by
  have hhom : f ∈ MvPolynomial.homogeneousSubmodule (Fin 3) A (4 * n) := (mem_Bn_iff.mp hf).2
  refine ⟨fun m => ?_, fun d hd => ?_⟩
  · rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    split_ifs with hm
    · have hmn : m = n := by omega
      subst hmn
      exact hf
    · exact Submodule.zero_mem _
  · rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    have hne : d ≠ 4 * n := by
      rintro rfl
      exact hd ⟨n, rfl⟩
    exact ite_eq_right hne

theorem homogeneousComponent_mem_Bn {f : S} (hf : f ∈ B) (n : ℕ) :
    MvPolynomial.homogeneousComponent (4 * n) f ∈ Bn n :=
  hf.1 n

theorem homogeneousComponent_eq_zero_of_mem_B {f : S} (hf : f ∈ B) {d : ℕ} (hd : ¬ 4 ∣ d) :
    MvPolynomial.homogeneousComponent d f = 0 :=
  hf.2 d hd

theorem eq_sum_homogeneousComponent_mul_four {f : S} (hf : f ∈ B) :
    f = ∑ n ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent (4 * n) f := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  have hsub : Finset.image (fun n => 4 * n) (Finset.range (f.totalDegree + 1)) ⊆
      Finset.range (4 * (f.totalDegree + 1)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨n, hn, rfl⟩
    rw [Finset.mem_range] at hn ⊢
    omega
  have hsum1 : ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f =
      ∑ i ∈ Finset.range (4 * (f.totalDegree + 1)), MvPolynomial.homogeneousComponent i f := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [Finset.mem_range] at hi
    exact MvPolynomial.homogeneousComponent_eq_zero i f (by omega)
  rw [hsum1]
  symm
  calc
    ∑ n ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent (4 * n) f
      = ∑ d ∈ Finset.image (fun n => 4 * n) (Finset.range (f.totalDegree + 1)),
          MvPolynomial.homogeneousComponent d f := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp only at hab
        omega
    _ = ∑ d ∈ Finset.range (4 * (f.totalDegree + 1)), MvPolynomial.homogeneousComponent d f := by
        refine Finset.sum_subset hsub fun d hd hnot => ?_
        by_cases h4 : 4 ∣ d
        · rcases h4 with ⟨n, rfl⟩
          exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨n, ?_, rfl⟩
          rw [Finset.mem_range] at hd ⊢
          omega
        · exact hf.2 d h4

noncomputable instance instCommRingB : CommRing B := B.toCommRing

instance instIsDomainB : IsDomain B := by
  have hinj : Function.Injective B.val.toRingHom := Subtype.val_injective
  have hnt : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hnz : NoZeroDivisors B :=
    Function.Injective.noZeroDivisors B.val.toRingHom hinj (map_zero _) (map_mul _)
  exact NoZeroDivisors.to_isDomain B

theorem algebraMap_A_B_injective : Function.Injective (algebraMap A B) := fun _ _ h => by
  simpa [MvPolynomial.algebraMap_eq] using congrArg Subtype.val h

instance instCharPB : CharP B 2 :=
  charP_of_injective_ringHom algebraMap_A_B_injective 2

/-!
### Six quartic generators `a, b, c, X, Y, Z` and exact algebraic relations
-/

noncomputable def aS : S := xVar * deltaVar

noncomputable def bS : S := yVar * deltaVar

noncomputable def cS : S := zVar * deltaVar

noncomputable def XS : S :=
  xVar * (zVar ^ 3 + MvPolynomial.C tA * xVar ^ 3 + MvPolynomial.C (tA ^ 2) * yVar ^ 3)

noncomputable def YS : S := cyc A XS

noncomputable def ZS : S := cyc A YS

noncomputable def deltaS : S := aS * bS * cS

noncomputable def uS : S := XS + YS

noncomputable def vS : S := YS + ZS

@[simp]
theorem cyc_aS : cyc A aS = bS := by
  simp [aS, bS]

@[simp]
theorem cyc_bS : cyc A bS = cS := by
  simp [bS, cS]

@[simp]
theorem cyc_cS : cyc A cS = aS := by
  simp [cS, aS]

@[simp]
theorem cyc_XS : cyc A XS = YS := rfl

@[simp]
theorem cyc_YS : cyc A YS = ZS := rfl

@[simp]
theorem cyc_ZS : cyc A ZS = XS := cyc_cube XS

@[simp]
theorem cyc_C (r : A) : cyc A (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [cyc]

theorem YS_eq :
    YS = yVar * (xVar ^ 3 + MvPolynomial.C tA * yVar ^ 3 + MvPolynomial.C (tA ^ 2) * zVar ^ 3) := by
  simp only [YS, XS, map_add, map_mul, map_pow, cyc_xVar, cyc_yVar, cyc_zVar, cyc_C]

theorem ZS_eq :
    ZS = zVar * (yVar ^ 3 + MvPolynomial.C tA * zVar ^ 3 + MvPolynomial.C (tA ^ 2) * xVar ^ 3) := by
  simp only [ZS, YS_eq, map_add, map_mul, map_pow, cyc_xVar, cyc_yVar, cyc_zVar, cyc_C]

theorem deltaS_eq_deltaVar_pow_four : deltaS = deltaVar ^ 4 := by
  unfold deltaS aS bS cS deltaVar
  ring

private theorem xVar_isHomogeneous : (xVar : S).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X A (0 : Fin 3)

private theorem yVar_isHomogeneous : (yVar : S).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X A (1 : Fin 3)

private theorem zVar_isHomogeneous : (zVar : S).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X A (2 : Fin 3)

private theorem deltaVar_isHomogeneous : (deltaVar : S).IsHomogeneous 3 := by
  simpa [deltaVar] using (xVar_isHomogeneous.mul yVar_isHomogeneous).mul zVar_isHomogeneous

theorem aS_mem_Bn : aS ∈ Bn 1 := by
  rw [mem_Bn_iff]
  have hx : xVar ∈ Jx tA := Ideal.subset_span (by simp)
  have hy : yVar ∈ Jy tA := Ideal.subset_span (by simp)
  have hz : zVar ∈ Jz tA := Ideal.subset_span (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [pow_one, aS, deltaVar]
    exact Ideal.mul_mem_right _ _ hx
  · rw [pow_one, aS, deltaVar]
    have : (xVar : S) * (xVar * yVar * zVar) = yVar * (xVar * xVar * zVar) := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hy
  · rw [pow_one, aS, deltaVar]
    have : (xVar : S) * (xVar * yVar * zVar) = zVar * (xVar * xVar * yVar) := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hz
  · simpa [aS] using xVar_isHomogeneous.mul deltaVar_isHomogeneous

theorem bS_mem_Bn : bS ∈ Bn 1 := by
  simpa [cyc_aS] using cyc_mem_Bn aS_mem_Bn

theorem cS_mem_Bn : cS ∈ Bn 1 := by
  simpa [cyc_bS] using cyc_mem_Bn bS_mem_Bn

theorem XS_mem_Bn : XS ∈ Bn 1 := by
  rw [mem_Bn_iff]
  have hx : xVar ∈ Jx tA := Ideal.subset_span (by simp)
  have hy : yVar ∈ Jy tA := Ideal.subset_span (by simp)
  have hdy : Dy tA ∈ Jy tA := Ideal.subset_span (by simp)
  have hz : zVar ∈ Jz tA := Ideal.subset_span (by simp)
  have hdz : Dz tA ∈ Jz tA := Ideal.subset_span (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [pow_one, XS]
    exact Ideal.mul_mem_right _ _ hx
  · rw [pow_one]
    have hEq : XS = xVar * Dy tA + yVar * (MvPolynomial.C (tA ^ 2) * xVar * yVar ^ 2) := by
      rw [XS, Dy_eq]
      ring
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hdy) (Ideal.mul_mem_right _ _ hy)
  · rw [pow_one]
    have hEq : XS = MvPolynomial.C tA * xVar * Dz tA + zVar * (xVar * zVar ^ 2) := by
      rw [XS, Dz_eq]
      simp only [map_pow]
      ring
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hdz) (Ideal.mul_mem_right _ _ hz)
  · have hz3 : (zVar ^ 3 : S).IsHomogeneous 3 := by
      simpa using zVar_isHomogeneous.pow 3
    have hx3 : (xVar ^ 3 : S).IsHomogeneous 3 := by
      simpa using xVar_isHomogeneous.pow 3
    have hy3 : (yVar ^ 3 : S).IsHomogeneous 3 := by
      simpa using yVar_isHomogeneous.pow 3
    have h3 : (zVar ^ 3 + MvPolynomial.C tA * xVar ^ 3 +
        MvPolynomial.C (tA ^ 2) * yVar ^ 3).IsHomogeneous 3 := by
      refine (MvPolynomial.IsHomogeneous.add hz3 ?_).add ?_
      · simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) tA).mul hx3
      · simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (tA ^ 2)).mul hy3
    exact xVar_isHomogeneous.mul h3

theorem YS_mem_Bn : YS ∈ Bn 1 := by
  simpa [cyc_XS] using cyc_mem_Bn XS_mem_Bn

theorem ZS_mem_Bn : ZS ∈ Bn 1 := by
  simpa [cyc_YS] using cyc_mem_Bn YS_mem_Bn

theorem uS_mem_Bn : uS ∈ Bn 1 :=
  Submodule.add_mem _ XS_mem_Bn YS_mem_Bn

theorem vS_mem_Bn : vS ∈ Bn 1 :=
  Submodule.add_mem _ YS_mem_Bn ZS_mem_Bn

theorem deltaS_mem_Bn : deltaS ∈ Bn 3 := by
  simpa [deltaS] using Bn_mul_mem (Bn_mul_mem aS_mem_Bn bS_mem_Bn) cS_mem_Bn

noncomputable def aB : B := ⟨aS, mem_B_of_mem_Bn aS_mem_Bn⟩

noncomputable def bB : B := ⟨bS, mem_B_of_mem_Bn bS_mem_Bn⟩

noncomputable def cB : B := ⟨cS, mem_B_of_mem_Bn cS_mem_Bn⟩

noncomputable def XB : B := ⟨XS, mem_B_of_mem_Bn XS_mem_Bn⟩

noncomputable def YB : B := ⟨YS, mem_B_of_mem_Bn YS_mem_Bn⟩

noncomputable def ZB : B := ⟨ZS, mem_B_of_mem_Bn ZS_mem_Bn⟩

noncomputable def deltaB : B := aB * bB * cB

noncomputable def uB : B := XB + YB

noncomputable def vB : B := YB + ZB

noncomputable def tB : B := algebraMap A B tA

@[simp] theorem val_aB : (aB : S) = aS := rfl
@[simp] theorem val_bB : (bB : S) = bS := rfl
@[simp] theorem val_cB : (cB : S) = cS := rfl
@[simp] theorem val_XB : (XB : S) = XS := rfl
@[simp] theorem val_YB : (YB : S) = YS := rfl
@[simp] theorem val_ZB : (ZB : S) = ZS := rfl
@[simp] theorem val_deltaB : (deltaB : S) = deltaS := rfl
@[simp] theorem val_uB : (uB : S) = uS := rfl
@[simp] theorem val_vB : (vB : S) = vS := rfl
@[simp] theorem val_tB : (tB : S) = MvPolynomial.C tA := rfl

theorem ZS_mul_aS_add :
    ZS * aS + MvPolynomial.C tA * XS * cS = MvPolynomial.C etaA * bS ^ 2 := by
  have h : ZS * aS + MvPolynomial.C tA * XS * cS =
      MvPolynomial.C etaA * bS ^ 2 +
        2 * (MvPolynomial.C tA * xVar ^ 2 * yVar * zVar ^ 5 +
          MvPolynomial.C (tA ^ 2) * xVar ^ 5 * yVar * zVar ^ 2) := by
    rw [ZS_eq, XS, aS, bS, cS, deltaVar, etaA]
    simp only [map_add, map_one, map_pow]
    ring
  rw [h, two_eq_zero_S, zero_mul, add_zero]

theorem XS_mul_bS_add :
    XS * bS + MvPolynomial.C tA * YS * aS = MvPolynomial.C etaA * cS ^ 2 := by
  have h := congrArg (cyc A) ZS_mul_aS_add
  simp only [map_add, map_mul, map_pow, cyc_ZS, cyc_aS, cyc_XS, cyc_cS, cyc_bS, cyc_C] at h
  exact h

theorem YS_mul_cS_add :
    YS * cS + MvPolynomial.C tA * ZS * bS = MvPolynomial.C etaA * aS ^ 2 := by
  have h := congrArg (cyc A) XS_mul_bS_add
  simp only [map_add, map_mul, map_pow, cyc_XS, cyc_bS, cyc_YS, cyc_aS, cyc_cS, cyc_C] at h
  exact h

theorem ZB_mul_aB_add :
    ZB * aB + tB * XB * cB = algebraMap A B etaA * bB ^ 2 := by
  apply Subtype.ext
  simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow] using ZS_mul_aS_add

theorem XB_mul_bB_add :
    XB * bB + tB * YB * aB = algebraMap A B etaA * cB ^ 2 := by
  apply Subtype.ext
  simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow] using XS_mul_bS_add

theorem YB_mul_cB_add :
    YB * cB + tB * ZB * bB = algebraMap A B etaA * aB ^ 2 := by
  apply Subtype.ext
  simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow] using YS_mul_cS_add

theorem deltaS_mul_XS :
    deltaS * XS = aS * (cS ^ 3 + MvPolynomial.C tA * aS ^ 3 + MvPolynomial.C (tA ^ 2) * bS ^ 3) := by
  unfold deltaS XS aS bS cS deltaVar
  ring

theorem deltaS_mul_YS :
    deltaS * YS = bS * (aS ^ 3 + MvPolynomial.C tA * bS ^ 3 + MvPolynomial.C (tA ^ 2) * cS ^ 3) := by
  have h := congrArg (cyc A) deltaS_mul_XS
  have hcd : cyc A deltaS = deltaS := by
    simp [deltaS_eq_deltaVar_pow_four]
  simp only [map_add, map_mul, map_pow, hcd, cyc_XS, cyc_aS, cyc_bS, cyc_cS, cyc_C] at h
  rwa [← MvPolynomial.C_pow] at h

theorem deltaS_mul_ZS :
    deltaS * ZS = cS * (bS ^ 3 + MvPolynomial.C tA * cS ^ 3 + MvPolynomial.C (tA ^ 2) * aS ^ 3) := by
  have h := congrArg (cyc A) deltaS_mul_YS
  have hcd : cyc A deltaS = deltaS := by
    simp [deltaS_eq_deltaVar_pow_four]
  simp only [map_add, map_mul, map_pow, hcd, cyc_YS, cyc_aS, cyc_bS, cyc_cS, cyc_C] at h
  rwa [← MvPolynomial.C_pow] at h

theorem deltaB_mul_XB :
    deltaB * XB = aB * (cB ^ 3 + tB * aB ^ 3 + tB ^ 2 * bB ^ 3) := by
  apply Subtype.ext
  simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow, map_pow] using deltaS_mul_XS

theorem deltaB_mul_YB :
    deltaB * YB = bB * (aB ^ 3 + tB * bB ^ 3 + tB ^ 2 * cB ^ 3) := by
  apply Subtype.ext
  simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow, map_pow] using deltaS_mul_YS

theorem deltaB_mul_ZB :
    deltaB * ZB = cB * (bB ^ 3 + tB * cB ^ 3 + tB ^ 2 * aB ^ 3) := by
  apply Subtype.ext
  simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow, map_pow] using deltaS_mul_ZS

/-!
## Part 2: Monomial partition, mod-`t` matrix invertibility, splitting `piB`, and basis of `B_n`
-/

/-- Helper constructor for exponent triples in `Fin 3 →₀ ℕ`. -/
noncomputable def mkMon (α β γ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.cons α (Finsupp.cons β (Finsupp.cons γ (0 : Fin 0 →₀ ℕ)))

@[simp] theorem mkMon_zero (α β γ : ℕ) : mkMon α β γ 0 = α := rfl
@[simp] theorem mkMon_one (α β γ : ℕ) : mkMon α β γ 1 = β := rfl
@[simp] theorem mkMon_two (α β γ : ℕ) : mkMon α β γ 2 = γ := rfl

theorem mkMon_eta (m : Fin 3 →₀ ℕ) : mkMon (m 0) (m 1) (m 2) = m := by
  ext i
  fin_cases i <;> rfl

theorem mkMon_injective {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℕ}
    (h : mkMon α₁ β₁ γ₁ = mkMon α₂ β₂ γ₂) : α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ :=
  ⟨congrArg (fun u => u 0) h, congrArg (fun u => u 1) h, congrArg (fun u => u 2) h⟩

theorem weight_one_fin3 (m : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) m = m 0 + m 1 + m 2 := by
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) m = m 0 + m 1 + m 2
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_apply]
  have hsum : ∑ i ∈ m.support, m i = ∑ i : Fin 3, m i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hsum, Fin.sum_univ_three]

/-- Degree-`4n` monomial exponent set `M_{4n}`. -/
noncomputable def M4n (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (4 * n + 1)).sigma fun α => Finset.range (4 * n + 1 - α)).image
    fun p => mkMon p.1 p.2 (4 * n - p.1 - p.2)

theorem mem_M4n_iff {n : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ M4n n ↔ m 0 + m 1 + m 2 = 4 * n := by
  simp only [M4n, Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    dsimp only at hα hβ ⊢
    simp only [mkMon_zero, mkMon_one, mkMon_two]
    omega
  · intro hsum
    refine ⟨⟨m 0, m 1⟩, ?_, ?_⟩
    · dsimp only
      exact ⟨by omega, by omega⟩
    · dsimp only
      have h2 : 4 * n - m 0 - m 1 = m 2 := by omega
      rw [h2, mkMon_eta]

/-- Monomials of degree `4n` supporting `nfX t n`. -/
noncomputable def Ex (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (M4n n).filter fun m => m 0 < n ∧ m 1 < 3 * (n - m 0)

/-- Monomials of degree `4n` supporting `nfY t n`. -/
noncomputable def Ey (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (M4n n).filter fun m => m 1 < n ∧ m 2 < 3 * (n - m 1)

/-- Monomials of degree `4n` supporting `nfZ t n`. -/
noncomputable def Ez (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (M4n n).filter fun m => m 2 < n ∧ m 0 < 3 * (n - m 2)

/-- Remaining degree-`4n` monomials outside `Ex ∪ Ey ∪ Ez`. -/
noncomputable def EB (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  M4n n \ (Ex n ∪ Ey n ∪ Ez n)

theorem mem_Ex_iff {n : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Ex n ↔ m 0 + m 1 + m 2 = 4 * n ∧ m 0 < n ∧ m 1 < 3 * (n - m 0) := by
  simp [Ex, mem_M4n_iff]

theorem mem_Ey_iff {n : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Ey n ↔ m 0 + m 1 + m 2 = 4 * n ∧ m 1 < n ∧ m 2 < 3 * (n - m 1) := by
  simp [Ey, mem_M4n_iff]

theorem mem_Ez_iff {n : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Ez n ↔ m 0 + m 1 + m 2 = 4 * n ∧ m 2 < n ∧ m 0 < 3 * (n - m 2) := by
  simp [Ez, mem_M4n_iff]

theorem disjoint_Ex_Ey (n : ℕ) : Disjoint (Ex n) (Ey n) := by
  rw [Finset.disjoint_left]
  intro m hx hy
  rw [mem_Ex_iff] at hx
  rw [mem_Ey_iff] at hy
  omega

theorem disjoint_Ex_Ez (n : ℕ) : Disjoint (Ex n) (Ez n) := by
  rw [Finset.disjoint_left]
  intro m hx hz
  rw [mem_Ex_iff] at hx
  rw [mem_Ez_iff] at hz
  omega

theorem disjoint_Ey_Ez (n : ℕ) : Disjoint (Ey n) (Ez n) := by
  rw [Finset.disjoint_left]
  intro m hy hz
  rw [mem_Ey_iff] at hy
  rw [mem_Ez_iff] at hz
  omega

private theorem two_mul_tri_sum (d : ℕ) :
    2 * (∑ α ∈ Finset.range (d + 1), (d + 1 - α)) = (d + 1) * (d + 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hmul : 2 * ((∑ k ∈ Finset.range (d + 1), (d + 1 - k)) + (d + 2)) =
        2 * (∑ k ∈ Finset.range (d + 1), (d + 1 - k)) + 2 * (d + 2) := by ring
    rw [hmul, ih]
    ring

private theorem two_mul_ex_sum (n : ℕ) :
    2 * (∑ α ∈ Finset.range n, 3 * (n - α)) = 3 * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hmul : 2 * ((∑ k ∈ Finset.range n, 3 * (n - k)) + 3 * (n + 1)) =
        2 * (∑ k ∈ Finset.range n, 3 * (n - k)) + 6 * (n + 1) := by ring
    rw [hmul, ih]
    ring

private theorem two_mul_card_M4n (n : ℕ) :
    2 * (M4n n).card = (4 * n + 1) * (4 * n + 2) := by
  have hinj : Set.InjOn (fun p : (α : ℕ) × ℕ => mkMon p.1 p.2 (4 * n - p.1 - p.2))
      ↑((Finset.range (4 * n + 1)).sigma fun α => Finset.range (4 * n + 1 - α)) := by
    intro p _ q _ hpq
    obtain ⟨h0, h1, _⟩ := mkMon_injective hpq
    cases p; cases q
    simp only at h0 h1
    subst h0; subst h1; rfl
  rw [M4n, Finset.card_image_of_injOn hinj, Finset.card_sigma]
  simp only [Finset.card_range]
  exact two_mul_tri_sum (4 * n)

private theorem two_mul_card_Ex (n : ℕ) :
    2 * (Ex n).card = 3 * n * (n + 1) := by
  have heq : Ex n =
      ((Finset.range n).sigma fun α => Finset.range (3 * (n - α))).image
        fun p => mkMon p.1 p.2 (4 * n - p.1 - p.2) := by
    ext m
    simp only [mem_Ex_iff, Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
    constructor
    · rintro ⟨hsum, h0, h1⟩
      refine ⟨⟨m 0, m 1⟩, ⟨h0, h1⟩, ?_⟩
      have h2 : 4 * n - m 0 - m 1 = m 2 := by omega
      rw [h2, mkMon_eta]
    · rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
      dsimp only at hα hβ ⊢
      simp only [mkMon_zero, mkMon_one, mkMon_two]
      omega
  have hinj : Set.InjOn (fun p : (α : ℕ) × ℕ => mkMon p.1 p.2 (4 * n - p.1 - p.2))
      ↑((Finset.range n).sigma fun α => Finset.range (3 * (n - α))) := by
    intro p _ q _ hpq
    obtain ⟨h0, h1, _⟩ := mkMon_injective hpq
    cases p; cases q
    simp only at h0 h1
    subst h0; subst h1; rfl
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_sigma]
  simp only [Finset.card_range]
  exact two_mul_ex_sum n

private theorem card_Ey_eq_card_Ex (n : ℕ) : (Ey n).card = (Ex n).card := by
  refine Finset.card_bij (fun m _ => m.mapDomain fin3Cycle.symm) ?_ ?_ ?_
  · intro m hm
    rw [mem_Ey_iff] at hm
    rw [mem_Ex_iff]
    simp only [mapDomain_fin3Cycle_symm_zero, mapDomain_fin3Cycle_symm_one,
      mapDomain_fin3Cycle_symm_two]
    omega
  · intro m₁ _ m₂ _ h
    have := congrArg (Finsupp.mapDomain fin3Cycle) h
    have hcancel : ∀ m : Fin 3 →₀ ℕ, (m.mapDomain fin3Cycle.symm).mapDomain fin3Cycle = m := by
      intro m
      rw [← Finsupp.mapDomain_comp]
      have hcomp : fin3Cycle ∘ fin3Cycle.symm = id := funext fin3Cycle.apply_symm_apply
      rw [hcomp, Finsupp.mapDomain_id]
    simpa [hcancel] using this
  · intro m hm
    rw [mem_Ex_iff] at hm
    refine ⟨m.mapDomain fin3Cycle, ?_, ?_⟩
    · rw [mem_Ey_iff]
      have h0 : (m.mapDomain fin3Cycle) 0 = m 2 := by
        rw [Finsupp.mapDomain_equiv_apply]; rfl
      have h1 : (m.mapDomain fin3Cycle) 1 = m 0 := by
        rw [Finsupp.mapDomain_equiv_apply]; rfl
      have h2 : (m.mapDomain fin3Cycle) 2 = m 1 := by
        rw [Finsupp.mapDomain_equiv_apply]; rfl
      omega
    · rw [← Finsupp.mapDomain_comp]
      have hcomp : fin3Cycle.symm ∘ fin3Cycle = id := funext fin3Cycle.symm_apply_apply
      rw [hcomp, Finsupp.mapDomain_id]

private theorem card_Ez_eq_card_Ey (n : ℕ) : (Ez n).card = (Ey n).card := by
  refine Finset.card_bij (fun m _ => m.mapDomain fin3Cycle.symm) ?_ ?_ ?_
  · intro m hm
    rw [mem_Ez_iff] at hm
    rw [mem_Ey_iff]
    simp only [mapDomain_fin3Cycle_symm_zero, mapDomain_fin3Cycle_symm_one,
      mapDomain_fin3Cycle_symm_two]
    omega
  · intro m₁ _ m₂ _ h
    have := congrArg (Finsupp.mapDomain fin3Cycle) h
    have hcancel : ∀ m : Fin 3 →₀ ℕ, (m.mapDomain fin3Cycle.symm).mapDomain fin3Cycle = m := by
      intro m
      rw [← Finsupp.mapDomain_comp]
      have hcomp : fin3Cycle ∘ fin3Cycle.symm = id := funext fin3Cycle.apply_symm_apply
      rw [hcomp, Finsupp.mapDomain_id]
    simpa [hcancel] using this
  · intro m hm
    rw [mem_Ey_iff] at hm
    refine ⟨m.mapDomain fin3Cycle, ?_, ?_⟩
    · rw [mem_Ez_iff]
      have h0 : (m.mapDomain fin3Cycle) 0 = m 2 := by
        rw [Finsupp.mapDomain_equiv_apply]; rfl
      have h1 : (m.mapDomain fin3Cycle) 1 = m 0 := by
        rw [Finsupp.mapDomain_equiv_apply]; rfl
      have h2 : (m.mapDomain fin3Cycle) 2 = m 1 := by
        rw [Finsupp.mapDomain_equiv_apply]; rfl
      omega
    · rw [← Finsupp.mapDomain_comp]
      have hcomp : fin3Cycle.symm ∘ fin3Cycle = id := funext fin3Cycle.symm_apply_apply
      rw [hcomp, Finsupp.mapDomain_id]

theorem two_mul_card_EB (n : ℕ) :
    2 * (EB n).card = 7 * n ^ 2 + 3 * n + 2 := by
  have hsub : Ex n ∪ Ey n ∪ Ez n ⊆ M4n n := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
  have hdisj1 : Disjoint (Ex n) (Ey n) := disjoint_Ex_Ey n
  have hdisj2 : Disjoint (Ex n ∪ Ey n) (Ez n) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_Ex_Ez n, disjoint_Ey_Ez n⟩
  have hcard_u : (Ex n ∪ Ey n ∪ Ez n).card = (Ex n).card + (Ey n).card + (Ez n).card := by
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hcard_eb : (EB n).card + (Ex n ∪ Ey n ∪ Ez n).card = (M4n n).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hm := two_mul_card_M4n n
  have hx := two_mul_card_Ex n
  have hy := card_Ey_eq_card_Ex n
  have hz := card_Ez_eq_card_Ey n
  have hmul_eq : 2 * (EB n).card + 6 * (Ex n).card = 2 * (M4n n).card := by
    omega
  have hcalc : (4 * n + 1) * (4 * n + 2) = 7 * n ^ 2 + 3 * n + 2 + 3 * (3 * n * (n + 1)) := by
    ring
  omega

/-!
### Seven-element basis index `Pn n` and bijection `Pn n ≃ EB n`
-/

/-- `B`-degree of the 7 basis multipliers `1, a, b, c, ab, bc, ca`. -/
def e7Deg : Fin 7 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2

/-- The 7 basis multipliers `1, a, b, c, ab, bc, ca` in `S`. -/
noncomputable def e7S : Fin 7 → S
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => aS
  | ⟨2, _⟩ => bS
  | ⟨3, _⟩ => cS
  | ⟨4, _⟩ => aS * bS
  | ⟨5, _⟩ => bS * cS
  | ⟨6, _⟩ => cS * aS

/-- The 7 basis multipliers `1, a, b, c, ab, bc, ca` in `B`. -/
noncomputable def e7B : Fin 7 → B
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => aB
  | ⟨2, _⟩ => bB
  | ⟨3, _⟩ => cB
  | ⟨4, _⟩ => aB * bB
  | ⟨5, _⟩ => bB * cB
  | ⟨6, _⟩ => cB * aB

/-- Exponent vector of each of the 7 basis multipliers. -/
noncomputable def e7Exp : Fin 7 → Fin 3 →₀ ℕ
  | ⟨0, _⟩ => mkMon 0 0 0
  | ⟨1, _⟩ => mkMon 2 1 1
  | ⟨2, _⟩ => mkMon 1 2 1
  | ⟨3, _⟩ => mkMon 1 1 2
  | ⟨4, _⟩ => mkMon 3 3 2
  | ⟨5, _⟩ => mkMon 2 3 3
  | ⟨6, _⟩ => mkMon 3 2 3

private theorem val_e7B (e : Fin 7) : (e7B e : S) = e7S e := by
  fin_cases e <;> rfl

private theorem e7S_mem_Bn (e : Fin 7) : e7S e ∈ Bn (e7Deg e) := by
  fin_cases e
  · change (1 : S) ∈ Bn 0
    rw [← map_one MvPolynomial.C]
    exact C_mem_Bn_zero 1
  · change aS ∈ Bn 1; exact aS_mem_Bn
  · change bS ∈ Bn 1; exact bS_mem_Bn
  · change cS ∈ Bn 1; exact cS_mem_Bn
  · change aS * bS ∈ Bn (1 + 1); exact Bn_mul_mem aS_mem_Bn bS_mem_Bn
  · change bS * cS ∈ Bn (1 + 1); exact Bn_mul_mem bS_mem_Bn cS_mem_Bn
  · change cS * aS ∈ Bn (1 + 1); exact Bn_mul_mem cS_mem_Bn aS_mem_Bn

/-- Index finset `Pn n` of basis products `e * X^i * Y^j * Z^l` of `B`-degree `n`. -/
def Pn (n : ℕ) : Finset (Fin 7 × ℕ × ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin 7)) ×ˢ
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
      fun p => e7Deg p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = n

theorem mem_Pn_iff {n : ℕ} {p : Fin 7 × ℕ × ℕ × ℕ} :
    p ∈ Pn n ↔ e7Deg p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = n := by
  simp only [Pn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

/-- Basis monomial `e * X^i * Y^j * Z^l` in `S`. -/
noncomputable def genPnS (p : Fin 7 × ℕ × ℕ × ℕ) : S :=
  e7S p.1 * XS ^ p.2.1 * YS ^ p.2.2.1 * ZS ^ p.2.2.2

/-- Basis monomial `e * X^i * Y^j * Z^l` in `B`. -/
noncomputable def genPnB (p : Fin 7 × ℕ × ℕ × ℕ) : B :=
  e7B p.1 * XB ^ p.2.1 * YB ^ p.2.2.1 * ZB ^ p.2.2.2

theorem val_genPnB (p : Fin 7 × ℕ × ℕ × ℕ) : (genPnB p : S) = genPnS p := by
  simp [genPnB, genPnS, val_e7B]

private theorem pow_mem_Bn {f : S} (hf : f ∈ Bn 1) (k : ℕ) : f ^ k ∈ Bn k := by
  induction k with
  | zero => simpa using C_mem_Bn_zero 1
  | succ k ih =>
    rw [pow_succ]
    exact Bn_mul_mem ih hf

theorem genPnS_mem_Bn {n : ℕ} {p : Fin 7 × ℕ × ℕ × ℕ} (hp : p ∈ Pn n) :
    genPnS p ∈ Bn n := by
  rw [mem_Pn_iff] at hp
  have h1 := Bn_mul_mem (e7S_mem_Bn p.1) (pow_mem_Bn XS_mem_Bn p.2.1)
  have h2 := Bn_mul_mem h1 (pow_mem_Bn YS_mem_Bn p.2.2.1)
  have h3 := Bn_mul_mem h2 (pow_mem_Bn ZS_mem_Bn p.2.2.2)
  rwa [hp] at h3

/-- Exponent vector of `genPnS p` modulo `tA`. -/
noncomputable def pnExp (p : Fin 7 × ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  mkMon
    (e7Exp p.1 0 + p.2.1 + 3 * p.2.2.1)
    (e7Exp p.1 1 + p.2.2.1 + 3 * p.2.2.2)
    (e7Exp p.1 2 + 3 * p.2.1 + p.2.2.2)

private theorem mkMon_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    mkMon a₁ b₁ c₁ + mkMon a₂ b₂ c₂ = mkMon (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i
  fin_cases i <;> rfl

private theorem mkMon_nsmul (k α β γ : ℕ) :
    k • mkMon α β γ = mkMon (k * α) (k * β) (k * γ) := by
  ext i
  fin_cases i <;> rfl

private theorem map_ev0_xVar : MvPolynomial.map ev0 (xVar : S) = MvPolynomial.monomial (mkMon 1 0 0) 1 := by
  rw [xVar, MvPolynomial.map_X, MvPolynomial.X]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
  ext i
  fin_cases i <;> simp [mkMon_zero, mkMon_one, mkMon_two]

private theorem map_ev0_yVar : MvPolynomial.map ev0 (yVar : S) = MvPolynomial.monomial (mkMon 0 1 0) 1 := by
  rw [yVar, MvPolynomial.map_X, MvPolynomial.X]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
  ext i
  fin_cases i <;> simp [mkMon_zero, mkMon_one, mkMon_two]

private theorem map_ev0_zVar : MvPolynomial.map ev0 (zVar : S) = MvPolynomial.monomial (mkMon 0 0 1) 1 := by
  rw [zVar, MvPolynomial.map_X, MvPolynomial.X]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
  ext i
  fin_cases i <;> simp [mkMon_zero, mkMon_one, mkMon_two]

private theorem map_ev0_aS : MvPolynomial.map ev0 aS = MvPolynomial.monomial (mkMon 2 1 1) 1 := by
  simp only [aS, deltaVar, map_mul, map_ev0_xVar, map_ev0_yVar, map_ev0_zVar,
    MvPolynomial.monomial_mul_monomial, mkMon_add, one_mul]

private theorem map_ev0_bS : MvPolynomial.map ev0 bS = MvPolynomial.monomial (mkMon 1 2 1) 1 := by
  simp only [bS, deltaVar, map_mul, map_ev0_xVar, map_ev0_yVar, map_ev0_zVar,
    MvPolynomial.monomial_mul_monomial, mkMon_add, one_mul]

private theorem map_ev0_cS : MvPolynomial.map ev0 cS = MvPolynomial.monomial (mkMon 1 1 2) 1 := by
  simp only [cS, deltaVar, map_mul, map_ev0_xVar, map_ev0_yVar, map_ev0_zVar,
    MvPolynomial.monomial_mul_monomial, mkMon_add, one_mul]

private theorem map_ev0_e7S (e : Fin 7) :
    MvPolynomial.map ev0 (e7S e) = MvPolynomial.monomial (e7Exp e) 1 := by
  fin_cases e
  · simp [e7S, e7Exp, mkMon]
  · exact map_ev0_aS
  · exact map_ev0_bS
  · exact map_ev0_cS
  · simp [e7S, e7Exp, map_mul, map_ev0_aS, map_ev0_bS, mkMon_add]
  · simp [e7S, e7Exp, map_mul, map_ev0_bS, map_ev0_cS, mkMon_add]
  · simp [e7S, e7Exp, map_mul, map_ev0_cS, map_ev0_aS, mkMon_add]

private theorem map_ev0_XS : MvPolynomial.map ev0 XS = MvPolynomial.monomial (mkMon 1 0 3) 1 := by
  simp only [XS, map_mul, map_add, map_pow, MvPolynomial.map_C, ev0_tA, zero_pow (by decide : 2 ≠ 0),
    map_zero, zero_mul, add_zero, map_ev0_xVar, map_ev0_zVar, MvPolynomial.monomial_pow,
    MvPolynomial.monomial_mul_monomial, mkMon_nsmul, mkMon_add, one_pow, one_mul]

private theorem map_ev0_YS : MvPolynomial.map ev0 YS = MvPolynomial.monomial (mkMon 3 1 0) 1 := by
  simp only [YS_eq, map_mul, map_add, map_pow, MvPolynomial.map_C, ev0_tA,
    zero_pow (by decide : 2 ≠ 0), map_zero, zero_mul, add_zero, map_ev0_xVar, map_ev0_yVar,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, mkMon_nsmul, mkMon_add,
    one_pow, one_mul]

private theorem map_ev0_ZS : MvPolynomial.map ev0 ZS = MvPolynomial.monomial (mkMon 0 3 1) 1 := by
  simp only [ZS_eq, map_mul, map_add, map_pow, MvPolynomial.map_C, ev0_tA,
    zero_pow (by decide : 2 ≠ 0), map_zero, zero_mul, add_zero, map_ev0_yVar, map_ev0_zVar,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, mkMon_nsmul, mkMon_add,
    one_pow, one_mul]

theorem map_ev0_genPnS (p : Fin 7 × ℕ × ℕ × ℕ) :
    MvPolynomial.map ev0 (genPnS p) = MvPolynomial.monomial (pnExp p) 1 := by
  simp only [genPnS, map_mul, map_pow, map_ev0_e7S, map_ev0_XS, map_ev0_YS, map_ev0_ZS,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, mkMon_nsmul, one_pow, one_mul]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
  rw [← mkMon_eta (e7Exp p.1)]
  simp only [mkMon_add, pnExp]
  congr 1 <;> ring

theorem pnExp_mem_EB {n : ℕ} {p : Fin 7 × ℕ × ℕ × ℕ} (hp : p ∈ Pn n) :
    pnExp p ∈ EB n := by
  rw [mem_Pn_iff] at hp
  rcases p with ⟨e, i, j, l⟩
  simp only [EB, Finset.mem_sdiff, Finset.mem_union, mem_M4n_iff, mem_Ex_iff, mem_Ey_iff,
    mem_Ez_iff, pnExp, mkMon_zero, mkMon_one, mkMon_two]
  fin_cases e <;> simp only [e7Deg, e7Exp, mkMon_zero, mkMon_one, mkMon_two] at hp ⊢ <;> omega

private def e7Res : Fin 7 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 6
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 5

private theorem e7Res_lt (e : Fin 7) : e7Res e < 7 := by
  fin_cases e <;> decide

private theorem e7Res_injective : Function.Injective e7Res := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [e7Res]

private theorem pnExp_linear_res (e : Fin 7) (i j l n : ℕ)
    (hdeg : e7Deg e + i + j + l = n) :
    3 * (pnExp (e, i, j, l) 0) + pnExp (e, i, j, l) 1 = 3 * n + e7Res e + 7 * j := by
  fin_cases e <;>
    simp only [pnExp, e7Deg, e7Exp, e7Res, mkMon_zero, mkMon_one] at hdeg ⊢ <;> omega

theorem pnExp_injOn (n : ℕ) : Set.InjOn pnExp (Pn n : Set (Fin 7 × ℕ × ℕ × ℕ)) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_Pn_iff] at hp hq
  rcases p with ⟨e₁, i₁, j₁, l₁⟩
  rcases q with ⟨e₂, i₂, j₂, l₂⟩
  have hres1 := pnExp_linear_res e₁ i₁ j₁ l₁ n hp
  have hres2 := pnExp_linear_res e₂ i₂ j₂ l₂ n hq
  have h0 : pnExp (e₁, i₁, j₁, l₁) 0 = pnExp (e₂, i₂, j₂, l₂) 0 := congrArg (fun u => u 0) hpq
  have h1 : pnExp (e₁, i₁, j₁, l₁) 1 = pnExp (e₂, i₂, j₂, l₂) 1 := congrArg (fun u => u 1) hpq
  have h2 : pnExp (e₁, i₁, j₁, l₁) 2 = pnExp (e₂, i₂, j₂, l₂) 2 := congrArg (fun u => u 2) hpq
  have hr1 := e7Res_lt e₁
  have hr2 := e7Res_lt e₂
  have hreq : e7Res e₁ = e7Res e₂ := by omega
  have he : e₁ = e₂ := e7Res_injective hreq
  subst he
  simp only [pnExp, mkMon_zero, mkMon_one, mkMon_two] at h0 h1 h2
  have hijl : i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂ := by omega
  rcases hijl with ⟨rfl, rfl, rfl⟩
  rfl

private theorem two_mul_card_triples_eq (k n : ℕ) (hk : k ≤ n) :
    2 * (((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = k).card) = (k + 1) * (k + 2) := by
  have heq :
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = k) =
      ((Finset.range (k + 1)).sigma fun a => Finset.range (k + 1 - a)).image
        fun p => (p.1, p.2, k - p.1 - p.2) := by
    ext ⟨i, j, l⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Finset.mem_sigma, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hsum⟩
      refine ⟨⟨i, j⟩, ?_, ?_⟩
      · dsimp only; exact ⟨by omega, by omega⟩
      · dsimp only; exact ⟨rfl, rfl, by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h1, h2, h3⟩
      dsimp only at ha hb h1 h2 h3
      subst h1; subst h2; subst h3
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun p : (a : ℕ) × ℕ => (p.1, p.2, k - p.1 - p.2))
      ↑((Finset.range (k + 1)).sigma fun a => Finset.range (k + 1 - a)) := by
    intro p _ q _ hpq
    cases p; cases q
    simp only [Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl, _⟩
    rfl
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_sigma]
  simp only [Finset.card_range]
  exact two_mul_tri_sum k

private theorem two_mul_card_Pn (n : ℕ) :
    2 * (Pn n).card = 7 * n ^ 2 + 3 * n + 2 := by
  have hpart : (Pn n).card =
      ∑ e : Fin 7,
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          fun t : ℕ × ℕ × ℕ => e7Deg e + t.1 + t.2.1 + t.2.2 = n).card := by
    have hbij : (Pn n).card =
        ((Finset.univ : Finset (Fin 7)).sigma fun e =>
          (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            fun t : ℕ × ℕ × ℕ => e7Deg e + t.1 + t.2.1 + t.2.2 = n).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, true_and]
        rw [mem_Pn_iff] at hp
        exact ⟨⟨by omega, by omega, by omega⟩, hp⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        exact ⟨(s.1, s.2), mem_Pn_iff.mpr hs.2, rfl⟩
    rw [hbij, Finset.card_sigma]
  rw [hpart, Finset.mul_sum, Fin.sum_univ_seven]
  have hdeg0 :
      2 * ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun t : ℕ × ℕ × ℕ => e7Deg 0 + t.1 + t.2.1 + t.2.2 = n).card = (n + 1) * (n + 2) := by
    simpa [e7Deg] using two_mul_card_triples_eq n n le_rfl
  have hdeg1 : ∀ e : Fin 7, e7Deg e = 1 →
      2 * ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun t : ℕ × ℕ × ℕ => e7Deg e + t.1 + t.2.1 + t.2.2 = n).card = n * (n + 1) := by
    intro e he
    rw [he]
    cases n with
    | zero =>
      have hemp : ((Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter
          fun t : ℕ × ℕ × ℕ => 1 + t.1 + t.2.1 + t.2.2 = 0) = ∅ := by
        ext ⟨i, j, l⟩
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h; omega
      rw [hemp]; simp
    | succ m =>
      have hpred :
          ((Finset.range (m + 2) ×ˢ Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
            fun t : ℕ × ℕ × ℕ => 1 + t.1 + t.2.1 + t.2.2 = m + 1) =
          ((Finset.range (m + 2) ×ˢ Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
            fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = m) := by
        ext ⟨i, j, l⟩
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hpred]
      simpa using two_mul_card_triples_eq m (m + 1) (Nat.le_succ m)
  have hdeg2 : ∀ e : Fin 7, e7Deg e = 2 →
      2 * ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun t : ℕ × ℕ × ℕ => e7Deg e + t.1 + t.2.1 + t.2.2 = n).card = (n - 1) * n := by
    intro e he
    rw [he]
    cases n with
    | zero =>
      have hemp : ((Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter
          fun t : ℕ × ℕ × ℕ => 2 + t.1 + t.2.1 + t.2.2 = 0) = ∅ := by
        ext ⟨i, j, l⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; intro h; omega
      rw [hemp]; simp
    | succ m =>
      cases m with
      | zero =>
        have hemp : ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
            fun t : ℕ × ℕ × ℕ => 2 + t.1 + t.2.1 + t.2.2 = 1) = ∅ := by
          ext ⟨i, j, l⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; intro h; omega
        rw [hemp]; simp
      | succ k =>
        have hpred :
            ((Finset.range (k + 3) ×ˢ Finset.range (k + 3) ×ˢ Finset.range (k + 3)).filter
              fun t : ℕ × ℕ × ℕ => 2 + t.1 + t.2.1 + t.2.2 = k + 2) =
            ((Finset.range (k + 3) ×ˢ Finset.range (k + 3) ×ˢ Finset.range (k + 3)).filter
              fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = k) := by
          ext ⟨i, j, l⟩
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hpred]
        simpa using two_mul_card_triples_eq k (k + 2) (by omega)
  rw [hdeg0, hdeg1 1 rfl, hdeg1 2 rfl, hdeg1 3 rfl, hdeg2 4 rfl, hdeg2 5 rfl, hdeg2 6 rfl]
  cases n with
  | zero => decide
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

theorem card_Pn_eq_card_EB (n : ℕ) : (Pn n).card = (EB n).card := by
  have h1 := two_mul_card_Pn n
  have h2 := two_mul_card_EB n
  omega

/-- Explicit bijection `Pn n ≃ EB n` induced by leading monomials modulo `tA`. -/
noncomputable def pnEquivEB (n : ℕ) : Pn n ≃ EB n :=
  Equiv.ofBijective
    (fun p : Pn n => (⟨pnExp p.1, pnExp_mem_EB p.2⟩ : EB n))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro p q hpq
        apply Subtype.ext
        exact pnExp_injOn n p.2 q.2 (congrArg Subtype.val hpq)
      · simp [card_Pn_eq_card_EB])

@[simp]
theorem pnEquivEB_val (n : ℕ) (p : Pn n) : (pnEquivEB n p).1 = pnExp p.1 := rfl


end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
