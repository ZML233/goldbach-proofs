import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GradedRingBBase
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
### Reusable mod-`tA` matrix invertibility lemma
-/

private noncomputable def linearEquiv_of_map_ev0_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → A) →ₗ[A] (ι → A))
    (h1 : ∀ i j : ι, ev0 (f (Pi.single j 1) i) = if i = j then 1 else 0) :
    (ι → A) ≃ₗ[A] (ι → A) := by
  let M : Matrix ι ι A := LinearMap.toMatrix' f
  have hMev : M.map ev0 = (1 : Matrix ι ι (ZMod 2)) := by
    ext i j
    simp only [M, Matrix.map_apply, LinearMap.toMatrix'_apply, Matrix.one_apply]
    exact h1 i j
  have hdet_ev : ev0 M.det = 1 := by
    rw [RingHom.map_det]
    change (M.map ev0).det = 1
    rw [hMev, Matrix.det_one]
  have hdet_unit : IsUnit M.det :=
    (isUnit_iff_ev0_ne_zero M.det).mpr (by rw [hdet_ev]; decide)
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_unit
  let u : (Matrix ι ι A)ˣ := hM_unit.unit
  have hu : (u : Matrix ι ι A) = M := hM_unit.unit_spec
  let invLin : (ι → A) →ₗ[A] (ι → A) := Matrix.toLin' (↑u⁻¹ : Matrix ι ι A)
  have hleft : invLin.comp f = LinearMap.id := by
    have hM : Matrix.toLin' M = f := Matrix.toLin'_toMatrix' f
    rw [← hM, ← hu]
    change (Matrix.toLin' (↑u⁻¹ : Matrix ι ι A)).comp (Matrix.toLin' (u : Matrix ι ι A)) =
      LinearMap.id
    rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one]
  have hright : f.comp invLin = LinearMap.id := by
    have hM : Matrix.toLin' M = f := Matrix.toLin'_toMatrix' f
    rw [← hM, ← hu]
    change (Matrix.toLin' (u : Matrix ι ι A)).comp (Matrix.toLin' (↑u⁻¹ : Matrix ι ι A)) =
      LinearMap.id
    rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one]
  exact LinearEquiv.ofLinearMap f invLin hright hleft

private theorem linearEquiv_of_map_ev0_eq_one_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → A) →ₗ[A] (ι → A))
    (h1 : ∀ i j : ι, ev0 (f (Pi.single j 1) i) = if i = j then 1 else 0) (v : ι → A) :
    linearEquiv_of_map_ev0_eq_one f h1 v = f v := rfl

/-!
### Matrix 1 (`lem:split`): splitting `phiN`, `psiN`, `secN`, and projection `piB`
-/

private theorem monomial_mem_S4n {n : ℕ} {m : Fin 3 →₀ ℕ} (hm : m ∈ M4n n) (c : A) :
    MvPolynomial.monomial m c ∈ S4n n := by
  rw [S4n, MvPolynomial.mem_homogeneousSubmodule]
  refine MvPolynomial.isHomogeneous_monomial (d := m) c ?_
  rw [Finsupp.degree_eq_weight_one]
  change Finsupp.weight (1 : Fin 3 → ℕ) m = 4 * n
  rw [weight_one_fin3]
  exact mem_M4n_iff.mp hm

/-- Standard coordinate equivalence `S_{4n} ≃ₗ[A] (M_{4n} → A)`. -/
noncomputable def S4nEquiv (n : ℕ) : S4n n ≃ₗ[A] (M4n n → A) where
  toFun f m := f.1.coeff m.1
  invFun v :=
    ⟨∑ m : M4n n, MvPolynomial.monomial m.1 (v m),
      Submodule.sum_mem _ fun m _ => monomial_mem_S4n m.2 (v m)⟩
  map_add' f g := by ext m; simp
  map_smul' r f := by ext m; simp
  left_inv f := by
    apply Subtype.ext
    ext d
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ M4n n
    · rw [Finset.sum_eq_single (⟨d, hd⟩ : M4n n)]
      · simp
      · intro b _ hbd
        have hne : b.1 ≠ d := fun h => hbd (Subtype.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hdeg := f.2 hne
        rw [weight_one_fin3] at hdeg
        exact hd (mem_M4n_iff.mpr hdeg)
      · intro b _
        have hne : b.1 ≠ d := fun h => hd (h ▸ b.2)
        simp [hne]
  right_inv v := by
    ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      have hne : b.1 ≠ m.1 := fun h => hbm (Subtype.ext h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

/-- The `A`-linear map extracting the `(Ex, Ey, Ez)` normal-form coefficients of `(nfX, nfY, nfZ)`. -/
noncomputable def phiN (n : ℕ) :
    S4n n →ₗ[A] (Ex n → A) × (Ey n → A) × (Ez n → A) where
  toFun f :=
    (fun m => (nfX tA n f.1).coeff m.1,
      fun m => (nfY tA n f.1).coeff m.1,
      fun m => (nfZ tA n f.1).coeff m.1)
  map_add' f g := by
    ext m <;> simp [map_add]
  map_smul' r f := by
    ext m <;> simp [map_smul]

theorem ker_phiN_iff (n : ℕ) (f : S4n n) :
    f ∈ LinearMap.ker (phiN n) ↔ (f : S) ∈ Bn n := by
  rw [LinearMap.mem_ker, mem_Bn_iff]
  have hhom : (f : S).IsHomogeneous (4 * n) := f.2
  have hx_iff : (∀ m : Ex n, (nfX tA n f.1).coeff m.1 = 0) ↔ f.1 ∈ Jx tA ^ n := by
    rw [mem_Jx_pow_iff_nfX_eq_zero]
    constructor
    · intro h
      ext d
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hsupp : d ∈ (nfX tA n f.1).support := MvPolynomial.mem_support_iff.mpr hne
      have hsub := nfX_support_subset tA n f.1 hsupp
      have hdeg := nfX_isHomogeneous tA n (4 * n) hhom hne
      rw [weight_one_fin3] at hdeg
      have hdEx : d ∈ Ex n := mem_Ex_iff.mpr ⟨hdeg, hsub.1, hsub.2⟩
      exact hne (h ⟨d, hdEx⟩)
    · intro h m
      rw [h]
      simp
  have hy_iff : (∀ m : Ey n, (nfY tA n f.1).coeff m.1 = 0) ↔ f.1 ∈ Jy tA ^ n := by
    rw [mem_Jy_pow_iff_nfY_eq_zero]
    constructor
    · intro h
      ext d
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hsupp : d ∈ (nfY tA n f.1).support := MvPolynomial.mem_support_iff.mpr hne
      have hsub := nfY_support_subset tA n f.1 hsupp
      have hdeg := nfY_isHomogeneous tA n (4 * n) hhom hne
      rw [weight_one_fin3] at hdeg
      have hdEy : d ∈ Ey n := mem_Ey_iff.mpr ⟨hdeg, hsub.1, hsub.2⟩
      exact hne (h ⟨d, hdEy⟩)
    · intro h m
      rw [h]
      simp
  have hz_iff : (∀ m : Ez n, (nfZ tA n f.1).coeff m.1 = 0) ↔ f.1 ∈ Jz tA ^ n := by
    rw [mem_Jz_pow_iff_nfZ_eq_zero]
    constructor
    · intro h
      ext d
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hsupp : d ∈ (nfZ tA n f.1).support := MvPolynomial.mem_support_iff.mpr hne
      have hsub := nfZ_support_subset tA n f.1 hsupp
      have hdeg := nfZ_isHomogeneous tA n (4 * n) hhom hne
      rw [weight_one_fin3] at hdeg
      have hdEz : d ∈ Ez n := mem_Ez_iff.mpr ⟨hdeg, hsub.1, hsub.2⟩
      exact hne (h ⟨d, hdEz⟩)
    · intro h m
      rw [h]
      simp
  constructor
  · intro h
    have hx0 : ∀ m : Ex n, (nfX tA n f.1).coeff m.1 = 0 := fun m => congrFun (congrArg Prod.fst h) m
    have hy0 : ∀ m : Ey n, (nfY tA n f.1).coeff m.1 = 0 :=
      fun m => congrFun (congrArg (fun p => p.2.1) h) m
    have hz0 : ∀ m : Ez n, (nfZ tA n f.1).coeff m.1 = 0 :=
      fun m => congrFun (congrArg (fun p => p.2.2) h) m
    exact ⟨⟨hx_iff.mp hx0, hy_iff.mp hy0, hz_iff.mp hz0⟩, hhom⟩
  · rintro ⟨⟨hx, hy, hz⟩, _⟩
    ext m
    · exact hx_iff.mpr hx m
    · exact hy_iff.mpr hy m
    · exact hz_iff.mpr hz m

/-- Monomial lifting map `(Ex n → A) × (Ey n → A) × (Ez n → A) →ₗ[A] S4n n`. -/
noncomputable def psiN (n : ℕ) :
    (Ex n → A) × (Ey n → A) × (Ez n → A) →ₗ[A] S4n n where
  toFun v :=
    ⟨(∑ m : Ex n, MvPolynomial.monomial m.1 (v.1 m)) +
      (∑ m : Ey n, MvPolynomial.monomial m.1 (v.2.1 m)) +
      (∑ m : Ez n, MvPolynomial.monomial m.1 (v.2.2 m)),
      Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.sum_mem _ fun m _ => monomial_mem_S4n (Finset.filter_subset _ _ m.2) _)
          (Submodule.sum_mem _ fun m _ => monomial_mem_S4n (Finset.filter_subset _ _ m.2) _))
        (Submodule.sum_mem _ fun m _ => monomial_mem_S4n (Finset.filter_subset _ _ m.2) _)⟩
  map_add' v w := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib,
      Submodule.coe_add]
    ring
  map_smul' r v := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      SetLike.val_smul, ← MvPolynomial.smul_monomial, smul_add, Finset.smul_sum]

private noncomputable def eIdxEquiv (n : ℕ) :
    ((Ex n → A) × (Ey n → A) × (Ez n → A)) ≃ₗ[A] (Ex n ⊕ Ey n ⊕ Ez n → A) where
  toFun v
    | Sum.inl x => v.1 x
    | Sum.inr (Sum.inl y) => v.2.1 y
    | Sum.inr (Sum.inr z) => v.2.2 z
  invFun w := (fun x => w (Sum.inl x), fun y => w (Sum.inr (Sum.inl y)),
    fun z => w (Sum.inr (Sum.inr z)))
  map_add' v w := by
    ext i
    rcases i with x | y | z <;> rfl
  map_smul' r v := by
    ext i
    rcases i with x | y | z <;> rfl
  left_inv v := by
    rcases v with ⟨vx, vy, vz⟩
    rfl
  right_inv w := by
    ext i
    rcases i with x | y | z <;> rfl

private theorem psiN_single_inl (n : ℕ) (x : Ex n) :
    (psiN n ((eIdxEquiv n).symm (Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inl x) 1)) : S) =
      MvPolynomial.monomial x.1 1 := by
  simp only [psiN, LinearMap.coe_mk, AddHom.coe_mk, eIdxEquiv, LinearEquiv.coe_symm_mk]
  have h1 : ∑ m : Ex n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inl x) (1 : A)) (Sum.inl m)) =
      MvPolynomial.monomial x.1 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hbx
      have hne : (Sum.inl b : Ex n ⊕ Ey n ⊕ Ez n) ≠ Sum.inl x := fun h => hbx (Sum.inl.inj h)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have h2 : ∑ m : Ey n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inl x) (1 : A)) (Sum.inr (Sum.inl m))) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne]
  have h3 : ∑ m : Ez n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inl x) (1 : A)) (Sum.inr (Sum.inr m))) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne]
  rw [h1, h2, h3, add_zero, add_zero]

private theorem psiN_single_inr_inl (n : ℕ) (y : Ey n) :
    (psiN n ((eIdxEquiv n).symm (Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inl y)) 1)) : S) =
      MvPolynomial.monomial y.1 1 := by
  simp only [psiN, LinearMap.coe_mk, AddHom.coe_mk, eIdxEquiv, LinearEquiv.coe_symm_mk]
  have h1 : ∑ m : Ex n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inl y)) (1 : A)) (Sum.inl m)) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne]
  have h2 : ∑ m : Ey n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inl y)) (1 : A)) (Sum.inr (Sum.inl m))) =
      MvPolynomial.monomial y.1 1 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hby
      have hne : (Sum.inr (Sum.inl b) : Ex n ⊕ Ey n ⊕ Ez n) ≠ Sum.inr (Sum.inl y) :=
        fun h => hby (Sum.inl.inj (Sum.inr.inj h))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ y) h
  have h3 : ∑ m : Ez n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inl y)) (1 : A)) (Sum.inr (Sum.inr m))) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne]
  rw [h1, h2, h3, zero_add, add_zero]

private theorem psiN_single_inr_inr (n : ℕ) (z : Ez n) :
    (psiN n ((eIdxEquiv n).symm (Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inr z)) 1)) : S) =
      MvPolynomial.monomial z.1 1 := by
  simp only [psiN, LinearMap.coe_mk, AddHom.coe_mk, eIdxEquiv, LinearEquiv.coe_symm_mk]
  have h1 : ∑ m : Ex n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inr z)) (1 : A)) (Sum.inl m)) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne]
  have h2 : ∑ m : Ey n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inr z)) (1 : A)) (Sum.inr (Sum.inl m))) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne]
  have h3 : ∑ m : Ez n, MvPolynomial.monomial m.1
      ((Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inr z)) (1 : A)) (Sum.inr (Sum.inr m))) =
      MvPolynomial.monomial z.1 1 := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hbz
      have hne : (Sum.inr (Sum.inr b) : Ex n ⊕ Ey n ⊕ Ez n) ≠ Sum.inr (Sum.inr z) :=
        fun h => hbz (Sum.inr.inj (Sum.inr.inj h))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ z) h
  rw [h1, h2, h3, zero_add, zero_add]

private theorem ev0_nfX_monomial (n : ℕ) (m m' : Fin 3 →₀ ℕ) (hm' : m' ∈ Ex n) :
    ev0 ((nfX tA n (MvPolynomial.monomial m 1)).coeff m') = if m' = m then 1 else 0 := by
  rw [← MvPolynomial.coeff_map, map_nfX, ev0_tA, MvPolynomial.map_monomial, map_one,
    nfX_zero_coeff]
  have h := (mem_Ex_iff.mp hm').2
  rw [ite_eq_left h, MvPolynomial.coeff_monomial]
  by_cases heq : m' = m
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]

private theorem ev0_nfY_monomial (n : ℕ) (m m' : Fin 3 →₀ ℕ) (hm' : m' ∈ Ey n) :
    ev0 ((nfY tA n (MvPolynomial.monomial m 1)).coeff m') = if m' = m then 1 else 0 := by
  rw [← MvPolynomial.coeff_map, map_nfY, ev0_tA, MvPolynomial.map_monomial, map_one,
    nfY_zero_coeff]
  have h := (mem_Ey_iff.mp hm').2
  rw [ite_eq_left h, MvPolynomial.coeff_monomial]
  by_cases heq : m' = m
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]

private theorem ev0_nfZ_monomial (n : ℕ) (m m' : Fin 3 →₀ ℕ) (hm' : m' ∈ Ez n) :
    ev0 ((nfZ tA n (MvPolynomial.monomial m 1)).coeff m') = if m' = m then 1 else 0 := by
  rw [← MvPolynomial.coeff_map, map_nfZ, ev0_tA, MvPolynomial.map_monomial, map_one,
    nfZ_zero_coeff]
  have h := (mem_Ez_iff.mp hm').2
  rw [ite_eq_left h, MvPolynomial.coeff_monomial]
  by_cases heq : m' = m
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]

/-- The composite `phiN n ∘ psiN n` is an `A`-linear equivalence. -/
noncomputable def compNEquiv (n : ℕ) :
    ((Ex n → A) × (Ey n → A) × (Ez n → A)) ≃ₗ[A]
      ((Ex n → A) × (Ey n → A) × (Ez n → A)) := by
  let f : (Ex n ⊕ Ey n ⊕ Ez n → A) →ₗ[A] (Ex n ⊕ Ey n ⊕ Ez n → A) :=
    (eIdxEquiv n).toLinearMap.comp
      (((phiN n).comp (psiN n)).comp (eIdxEquiv n).symm.toLinearMap)
  have hf1 : ∀ i j : Ex n ⊕ Ey n ⊕ Ez n, ev0 (f (Pi.single j 1) i) = if i = j then 1 else 0 := by
    intro i j
    rcases j with x | y | z
    · rcases i with x' | y' | z'
      · change ev0 ((nfX tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inl x) 1))).1).coeff x'.1) = _
        rw [psiN_single_inl, ev0_nfX_monomial n x.1 x'.1 x'.2]
        by_cases h : x' = x
        · subst h; simp
        · have hne : x'.1 ≠ x.1 := fun hc => h (Subtype.ext hc)
          have hne2 : (Sum.inl x' : Ex n ⊕ Ey n ⊕ Ez n) ≠ Sum.inl x := fun hc => h (Sum.inl.inj hc)
          rw [ite_eq_right hne, ite_eq_right hne2]
      · change ev0 ((nfY tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inl x) 1))).1).coeff y'.1) = _
        rw [psiN_single_inl, ev0_nfY_monomial n x.1 y'.1 y'.2]
        have hne : y'.1 ≠ x.1 := fun hc =>
          Finset.disjoint_left.mp (disjoint_Ex_Ey n) x.2 (hc ▸ y'.2)
        simp [hne]
      · change ev0 ((nfZ tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inl x) 1))).1).coeff z'.1) = _
        rw [psiN_single_inl, ev0_nfZ_monomial n x.1 z'.1 z'.2]
        have hne : z'.1 ≠ x.1 := fun hc =>
          Finset.disjoint_left.mp (disjoint_Ex_Ez n) x.2 (hc ▸ z'.2)
        simp [hne]
    · rcases i with x' | y' | z'
      · change ev0 ((nfX tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inr (Sum.inl y)) 1))).1).coeff x'.1) = _
        rw [psiN_single_inr_inl, ev0_nfX_monomial n y.1 x'.1 x'.2]
        have hne : x'.1 ≠ y.1 := fun hc =>
          Finset.disjoint_left.mp (disjoint_Ex_Ey n) x'.2 (hc ▸ y.2)
        simp [hne]
      · change ev0 ((nfY tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inr (Sum.inl y)) 1))).1).coeff y'.1) = _
        rw [psiN_single_inr_inl, ev0_nfY_monomial n y.1 y'.1 y'.2]
        by_cases h : y' = y
        · subst h; simp
        · have hne : y'.1 ≠ y.1 := fun hc => h (Subtype.ext hc)
          have hne2 : (Sum.inr (Sum.inl y') : Ex n ⊕ Ey n ⊕ Ez n) ≠ Sum.inr (Sum.inl y) :=
            fun hc => h (Sum.inl.inj (Sum.inr.inj hc))
          rw [ite_eq_right hne, ite_eq_right hne2]
      · change ev0 ((nfZ tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inr (Sum.inl y)) 1))).1).coeff z'.1) = _
        rw [psiN_single_inr_inl, ev0_nfZ_monomial n y.1 z'.1 z'.2]
        have hne : z'.1 ≠ y.1 := fun hc =>
          Finset.disjoint_left.mp (disjoint_Ey_Ez n) y.2 (hc ▸ z'.2)
        simp [hne]
    · rcases i with x' | y' | z'
      · change ev0 ((nfX tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inr (Sum.inr z)) 1))).1).coeff x'.1) = _
        rw [psiN_single_inr_inr, ev0_nfX_monomial n z.1 x'.1 x'.2]
        have hne : x'.1 ≠ z.1 := fun hc =>
          Finset.disjoint_left.mp (disjoint_Ex_Ez n) x'.2 (hc ▸ z.2)
        simp [hne]
      · change ev0 ((nfY tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inr (Sum.inr z)) 1))).1).coeff y'.1) = _
        rw [psiN_single_inr_inr, ev0_nfY_monomial n z.1 y'.1 y'.2]
        have hne : y'.1 ≠ z.1 := fun hc =>
          Finset.disjoint_left.mp (disjoint_Ey_Ez n) y'.2 (hc ▸ z.2)
        simp [hne]
      · change ev0 ((nfZ tA n (psiN n ((eIdxEquiv n).symm (Pi.single (Sum.inr (Sum.inr z)) 1))).1).coeff z'.1) = _
        rw [psiN_single_inr_inr, ev0_nfZ_monomial n z.1 z'.1 z'.2]
        by_cases h : z' = z
        · subst h; simp
        · have hne : z'.1 ≠ z.1 := fun hc => h (Subtype.ext hc)
          have hne2 : (Sum.inr (Sum.inr z') : Ex n ⊕ Ey n ⊕ Ez n) ≠ Sum.inr (Sum.inr z) :=
            fun hc => h (Sum.inr.inj (Sum.inr.inj hc))
          rw [ite_eq_right hne, ite_eq_right hne2]
  exact ((eIdxEquiv n).trans (linearEquiv_of_map_ev0_eq_one f hf1)).trans (eIdxEquiv n).symm

theorem compNEquiv_apply (n : ℕ) (v : (Ex n → A) × (Ey n → A) × (Ez n → A)) :
    compNEquiv n v = phiN n (psiN n v) := by
  simp [compNEquiv, linearEquiv_of_map_ev0_eq_one_apply]

/-- Explicit right inverse section `secN n` of `phiN n`. -/
noncomputable def secN (n : ℕ) :
    (Ex n → A) × (Ey n → A) × (Ez n → A) →ₗ[A] S4n n :=
  (psiN n).comp (compNEquiv n).symm.toLinearMap

theorem phiN_secN (n : ℕ) (v : (Ex n → A) × (Ey n → A) × (Ez n → A)) :
    phiN n (secN n v) = v := by
  change phiN n (psiN n ((compNEquiv n).symm v)) = v
  rw [← compNEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Explicit `A`-linear projection `piB n : S4n n →ₗ[A] S` onto `B_n`. -/
noncomputable def piB (n : ℕ) : S4n n →ₗ[A] S where
  toFun f := (f : S) - (secN n (phiN n f) : S)
  map_add' f g := by
    simp only [Submodule.coe_add, map_add]
    ring
  map_smul' r f := by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply, smul_sub]

theorem piB_mem_Bn (n : ℕ) (f : S4n n) : piB n f ∈ Bn n := by
  let d : S4n n := f - secN n (phiN n f)
  have hd : (d : S) = piB n f := rfl
  rw [← hd, ← ker_phiN_iff n d, LinearMap.mem_ker]
  simp only [d, map_sub, phiN_secN, sub_self]

theorem piB_eq_self {n : ℕ} {f : S4n n} (hf : (f : S) ∈ Bn n) : piB n f = f := by
  have hker : phiN n f = 0 := (ker_phiN_iff n f).mpr hf
  change (f : S) - (secN n (phiN n f) : S) = f
  rw [hker, map_zero, Submodule.coe_zero, sub_zero]

theorem piB_sub_mem_tA_pow {n M : ℕ} {f : S4n n}
    (hf : ∃ b ∈ Bn n, ∃ g : S4n n, (f : S) = b + tA ^ M • (g : S)) :
    ∃ h : S4n n, piB n f - (f : S) = tA ^ M • (h : S) := by
  rcases hf with ⟨b, hb, g, hfg⟩
  let bSub : S4n n := ⟨b, Bn_le_S4n n hb⟩
  have hfeq : f = bSub + tA ^ M • g := by
    apply Subtype.ext
    simpa [bSub] using hfg
  refine ⟨⟨piB n g - (g : S), Submodule.sub_mem _ (Bn_le_S4n n (piB_mem_Bn n g)) g.2⟩, ?_⟩
  rw [hfeq, map_add, map_smul, piB_eq_self hb]
  simp only [Submodule.coe_add, SetLike.val_smul, smul_sub]
  ring

theorem mem_Bn_add_tA_pow_of_mem_J {n M : ℕ} (f : S4n n)
    (hx : ∃ gx : S, (f : S) - tA ^ M • gx ∈ Jx tA ^ n)
    (hy : ∃ gy : S, (f : S) - tA ^ M • gy ∈ Jy tA ^ n)
    (hz : ∃ gz : S, (f : S) - tA ^ M • gz ∈ Jz tA ^ n) :
    ∃ b ∈ Bn n, ∃ g : S4n n, (f : S) = b + tA ^ M • (g : S) := by
  rcases hx with ⟨gx, hgx⟩
  rcases hy with ⟨gy, hgy⟩
  rcases hz with ⟨gz, hgz⟩
  have hfx : nfX tA n f.1 = tA ^ M • nfX tA n gx := by
    have h0 := (mem_Jx_pow_iff_nfX_eq_zero tA n _).mp hgx
    rw [map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  have hfy : nfY tA n f.1 = tA ^ M • nfY tA n gy := by
    have h0 := (mem_Jy_pow_iff_nfY_eq_zero tA n _).mp hgy
    rw [map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  have hfz : nfZ tA n f.1 = tA ^ M • nfZ tA n gz := by
    have h0 := (mem_Jz_pow_iff_nfZ_eq_zero tA n _).mp hgz
    rw [map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  let v : (Ex n → A) × (Ey n → A) × (Ez n → A) :=
    (fun m => (nfX tA n gx).coeff m.1,
      fun m => (nfY tA n gy).coeff m.1,
      fun m => (nfZ tA n gz).coeff m.1)
  have hphi : phiN n f = tA ^ M • v := by
    ext m
    · change (nfX tA n f.1).coeff m.1 = tA ^ M * (nfX tA n gx).coeff m.1
      rw [hfx, MvPolynomial.coeff_smul, smul_eq_mul]
    · change (nfY tA n f.1).coeff m.1 = tA ^ M * (nfY tA n gy).coeff m.1
      rw [hfy, MvPolynomial.coeff_smul, smul_eq_mul]
    · change (nfZ tA n f.1).coeff m.1 = tA ^ M * (nfZ tA n gz).coeff m.1
      rw [hfz, MvPolynomial.coeff_smul, smul_eq_mul]
  refine ⟨piB n f, piB_mem_Bn n f, secN n v, ?_⟩
  have hdef : piB n f = (f : S) - (secN n (phiN n f) : S) := rfl
  rw [hdef, hphi, map_smul, SetLike.val_smul]
  ring

theorem Bn_inter_tA_pow {n M : ℕ} {s : S} (hs : tA ^ M • s ∈ Bn n) : s ∈ Bn n := by
  have htne : tA ^ M ≠ 0 := pow_ne_zero M tA_ne_zero
  rw [mem_Bn_iff] at hs ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_Jx_pow_iff_nfX_eq_zero]
    have h0 := (mem_Jx_pow_iff_nfX_eq_zero tA n _).mp hs.1.1
    rw [map_smul] at h0
    ext d
    have hc := congrArg (fun p : S => p.coeff d) h0
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hc ⊢
    exact (mul_eq_zero.mp hc).resolve_left htne
  · rw [mem_Jy_pow_iff_nfY_eq_zero]
    have h0 := (mem_Jy_pow_iff_nfY_eq_zero tA n _).mp hs.1.2.1
    rw [map_smul] at h0
    ext d
    have hc := congrArg (fun p : S => p.coeff d) h0
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hc ⊢
    exact (mul_eq_zero.mp hc).resolve_left htne
  · rw [mem_Jz_pow_iff_nfZ_eq_zero]
    have h0 := (mem_Jz_pow_iff_nfZ_eq_zero tA n _).mp hs.1.2.2
    rw [map_smul] at h0
    ext d
    have hc := congrArg (fun p : S => p.coeff d) h0
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hc ⊢
    exact (mul_eq_zero.mp hc).resolve_left htne
  · intro d hd
    have hc : (tA ^ M • s).coeff d ≠ 0 := by
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      exact mul_ne_zero htne hd
    exact hs.2 hc

/-!
### Matrix 2 (`prop:structure(2)`): `Theta`, `Bn_basis`, `B = adjoin`, and `IsNoetherianRing B`
-/

/-- The combined `A`-linear map from `Pn n` basis products and `(Ex, Ey, Ez)` monomials to `S4n n`. -/
noncomputable def Theta (n : ℕ) :
    (Pn n → A) × ((Ex n → A) × (Ey n → A) × (Ez n → A)) →ₗ[A] S4n n where
  toFun v :=
    ⟨∑ p : Pn n, v.1 p • genPnS p.1,
      Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Bn_le_S4n n (genPnS_mem_Bn p.2))⟩ +
      psiN n v.2
  map_add' v w := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      map_add, Submodule.coe_add]
    ring
  map_smul' r v := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      map_smul, Submodule.coe_add, SetLike.val_smul, smul_add, Finset.smul_sum, mul_smul]

private noncomputable def domEquiv (n : ℕ) :
    ((Pn n → A) × ((Ex n → A) × (Ey n → A) × (Ez n → A))) ≃ₗ[A]
      (Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) → A) where
  toFun v
    | Sum.inl p => v.1 p
    | Sum.inr e => eIdxEquiv n v.2 e
  invFun w := (fun p => w (Sum.inl p), (eIdxEquiv n).symm (fun e => w (Sum.inr e)))
  map_add' v w := by
    ext i
    rcases i with p | e
    · rfl
    · simp [map_add]
  map_smul' r v := by
    ext i
    rcases i with p | e
    · rfl
    · simp [map_smul]
  left_inv v := by
    rcases v with ⟨vB, vE⟩
    ext x
    · rfl
    · exact congrFun (congrArg Prod.fst ((eIdxEquiv n).symm_apply_apply vE)) x
    · exact congrFun (congrArg (fun p => p.2.1) ((eIdxEquiv n).symm_apply_apply vE)) x
    · exact congrFun (congrArg (fun p => p.2.2) ((eIdxEquiv n).symm_apply_apply vE)) x
  right_inv w := by
    ext i
    rcases i with p | e
    · rfl
    · simp

private noncomputable def totEquivM4n (n : ℕ) :
    (Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n)) ≃ M4n n where
  toFun
    | Sum.inl p => ⟨(pnEquivEB n p).1, Finset.sdiff_subset (pnEquivEB n p).2⟩
    | Sum.inr (Sum.inl x) => ⟨x.1, Finset.filter_subset _ _ x.2⟩
    | Sum.inr (Sum.inr (Sum.inl y)) => ⟨y.1, Finset.filter_subset _ _ y.2⟩
    | Sum.inr (Sum.inr (Sum.inr z)) => ⟨z.1, Finset.filter_subset _ _ z.2⟩
  invFun m :=
    if hx : m.1 ∈ Ex n then Sum.inr (Sum.inl ⟨m.1, hx⟩)
    else if hy : m.1 ∈ Ey n then Sum.inr (Sum.inr (Sum.inl ⟨m.1, hy⟩))
    else if hz : m.1 ∈ Ez n then Sum.inr (Sum.inr (Sum.inr ⟨m.1, hz⟩))
    else Sum.inl ((pnEquivEB n).symm ⟨m.1, by
      simp only [EB, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨m.2, fun h => by rcases h with (h | h) | h <;> contradiction⟩⟩)
  left_inv k := by
    rcases k with p | x | y | z
    · have hEB : (pnEquivEB n p).1 ∈ EB n := (pnEquivEB n p).2
      simp only [EB, Finset.mem_sdiff, Finset.mem_union] at hEB
      have hnx : (pnEquivEB n p).1 ∉ Ex n := fun h => hEB.2 (Or.inl (Or.inl h))
      have hny : (pnEquivEB n p).1 ∉ Ey n := fun h => hEB.2 (Or.inl (Or.inr h))
      have hnz : (pnEquivEB n p).1 ∉ Ez n := fun h => hEB.2 (Or.inr h)
      simp only [hnx, hny, hnz, ↓reduceDIte]
      congr 1
      exact (pnEquivEB n).symm_apply_apply p
    · simp [x.2]
    · have hnx : y.1 ∉ Ex n := fun h => Finset.disjoint_left.mp (disjoint_Ex_Ey n) h y.2
      simp [hnx, y.2]
    · have hnx : z.1 ∉ Ex n := fun h => Finset.disjoint_left.mp (disjoint_Ex_Ez n) h z.2
      have hny : z.1 ∉ Ey n := fun h => Finset.disjoint_left.mp (disjoint_Ey_Ez n) h z.2
      simp [hnx, hny, z.2]
  right_inv m := by
    by_cases hx : m.1 ∈ Ex n
    · simp [hx]
    · by_cases hy : m.1 ∈ Ey n
      · simp [hx, hy]
      · by_cases hz : m.1 ∈ Ez n
        · simp [hx, hy, hz]
        · simp only [hx, hy, hz, ↓reduceDIte]
          apply Subtype.ext
          change ((pnEquivEB n) ((pnEquivEB n).symm ⟨m.1, _⟩)).1 = m.1
          rw [Equiv.apply_symm_apply]

open Classical in
/-- `Theta n` is an `A`-linear equivalence. -/
noncomputable def ThetaEquiv (n : ℕ) :
    ((Pn n → A) × ((Ex n → A) × (Ey n → A) × (Ez n → A))) ≃ₗ[A] S4n n := by
  let reidx : (M4n n → A) ≃ₗ[A] (Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) → A) :=
    LinearEquiv.funCongrLeft A A (totEquivM4n n)
  let f : (M4n n → A) →ₗ[A] (M4n n → A) :=
    (S4nEquiv n).toLinearMap.comp
      ((Theta n).comp ((domEquiv n).symm.toLinearMap.comp reidx.toLinearMap))
  have hf1 : ∀ i j : M4n n, ev0 (f (Pi.single j 1) i) = if i = j then 1 else 0 := by
    intro i j
    have hreidx : reidx (Pi.single (M := fun _ : M4n n => A) j 1) =
        Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A) ((totEquivM4n n).symm j) 1 := by
      ext k
      simp only [reidx, LinearEquiv.funCongrLeft_apply]
      by_cases hk : k = (totEquivM4n n).symm j
      · subst hk; simp
      · have hne : totEquivM4n n k ≠ j := fun h => hk ((totEquivM4n n).eq_symm_apply.mpr h)
        change Pi.single (M := fun _ : M4n n => A) j (1 : A) (totEquivM4n n k) = _
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
    have hval : f (Pi.single j 1) i =
        ((Theta n ((domEquiv n).symm
          (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
            ((totEquivM4n n).symm j) 1))) : S).coeff i.1 := by
      change (S4nEquiv n (Theta n ((domEquiv n).symm
        (reidx (Pi.single (M := fun _ : M4n n => A) j 1))))) i = _
      rw [hreidx]
      rfl
    rw [hval, ← MvPolynomial.coeff_map]
    set k0 := (totEquivM4n n).symm j with hk0_def
    have hk0_eq : totEquivM4n n k0 = j := (totEquivM4n n).apply_symm_apply j
    have hmap_eq : MvPolynomial.map ev0
        ((Theta n ((domEquiv n).symm
          (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A) k0 1))) : S) =
        MvPolynomial.monomial j.1 1 := by
      rcases k0 with p | x | y | z
      · have htheta : (Theta n ((domEquiv n).symm
            (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A) (Sum.inl p) 1)) : S) =
            genPnS p.1 := by
          simp only [Theta, LinearMap.coe_mk, AddHom.coe_mk, domEquiv, LinearEquiv.coe_symm_mk,
            Submodule.coe_add]
          have h1 : ∑ q : Pn n,
              ((Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A) (Sum.inl p) (1 : A))
                (Sum.inl q)) • genPnS q.1 = genPnS p.1 := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hqp
              have hne : (Sum.inl q : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n)) ≠ Sum.inl p :=
                fun h => hqp (Sum.inl.inj h)
              simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ p) h
          have hzero : (fun e : Ex n ⊕ Ey n ⊕ Ez n =>
              (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A) (Sum.inl p) (1 : A))
                (Sum.inr e)) = 0 := by
            ext e; simp [Pi.single_eq_of_ne]
          rw [h1, hzero, map_zero, map_zero, Submodule.coe_zero, add_zero]
        rw [htheta, map_ev0_genPnS]
        have hj : pnExp p.1 = j.1 := by
          simpa [totEquivM4n, pnEquivEB_val] using congrArg Subtype.val hk0_eq
        rw [hj]
      · have htheta : (Theta n ((domEquiv n).symm
            (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
              (Sum.inr (Sum.inl x)) 1)) : S) = MvPolynomial.monomial x.1 1 := by
          simp only [Theta, LinearMap.coe_mk, AddHom.coe_mk, domEquiv, LinearEquiv.coe_symm_mk,
            Submodule.coe_add]
          have h1 : ∑ q : Pn n,
              ((Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
                (Sum.inr (Sum.inl x)) (1 : A)) (Sum.inl q)) • genPnS q.1 = 0 :=
            Finset.sum_eq_zero fun q _ => by simp [Pi.single_eq_of_ne]
          have h2 : (fun e : Ex n ⊕ Ey n ⊕ Ez n =>
              (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
                (Sum.inr (Sum.inl x)) (1 : A)) (Sum.inr e)) =
              Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inl x) 1 := by
            ext e
            by_cases he : e = Sum.inl x
            · subst he; simp
            · have hne : (Sum.inr e : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n)) ≠ Sum.inr (Sum.inl x) :=
                fun h => he (Sum.inr.inj h)
              simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne he]
          rw [h1, zero_add, h2, psiN_single_inl]
        rw [htheta, MvPolynomial.map_monomial, map_one]
        have hj : x.1 = j.1 := by simpa [totEquivM4n] using congrArg Subtype.val hk0_eq
        rw [hj]
      · have htheta : (Theta n ((domEquiv n).symm
            (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
              (Sum.inr (Sum.inr (Sum.inl y))) 1)) : S) = MvPolynomial.monomial y.1 1 := by
          simp only [Theta, LinearMap.coe_mk, AddHom.coe_mk, domEquiv, LinearEquiv.coe_symm_mk,
            Submodule.coe_add]
          have h1 : ∑ q : Pn n,
              ((Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
                (Sum.inr (Sum.inr (Sum.inl y))) (1 : A)) (Sum.inl q)) • genPnS q.1 = 0 :=
            Finset.sum_eq_zero fun q _ => by simp [Pi.single_eq_of_ne]
          have h2 : (fun e : Ex n ⊕ Ey n ⊕ Ez n =>
              (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
                (Sum.inr (Sum.inr (Sum.inl y))) (1 : A)) (Sum.inr e)) =
              Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inl y)) 1 := by
            ext e
            by_cases he : e = Sum.inr (Sum.inl y)
            · subst he; simp
            · have hne : (Sum.inr e : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n)) ≠ Sum.inr (Sum.inr (Sum.inl y)) :=
                fun h => he (Sum.inr.inj h)
              simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne he]
          rw [h1, zero_add, h2, psiN_single_inr_inl]
        rw [htheta, MvPolynomial.map_monomial, map_one]
        have hj : y.1 = j.1 := by simpa [totEquivM4n] using congrArg Subtype.val hk0_eq
        rw [hj]
      · have htheta : (Theta n ((domEquiv n).symm
            (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
              (Sum.inr (Sum.inr (Sum.inr z))) 1)) : S) = MvPolynomial.monomial z.1 1 := by
          simp only [Theta, LinearMap.coe_mk, AddHom.coe_mk, domEquiv, LinearEquiv.coe_symm_mk,
            Submodule.coe_add]
          have h1 : ∑ q : Pn n,
              ((Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
                (Sum.inr (Sum.inr (Sum.inr z))) (1 : A)) (Sum.inl q)) • genPnS q.1 = 0 :=
            Finset.sum_eq_zero fun q _ => by simp [Pi.single_eq_of_ne]
          have h2 : (fun e : Ex n ⊕ Ey n ⊕ Ez n =>
              (Pi.single (M := fun _ : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n) => A)
                (Sum.inr (Sum.inr (Sum.inr z))) (1 : A)) (Sum.inr e)) =
              Pi.single (M := fun _ : Ex n ⊕ Ey n ⊕ Ez n => A) (Sum.inr (Sum.inr z)) 1 := by
            ext e
            by_cases he : e = Sum.inr (Sum.inr z)
            · subst he; simp
            · have hne : (Sum.inr e : Pn n ⊕ (Ex n ⊕ Ey n ⊕ Ez n)) ≠ Sum.inr (Sum.inr (Sum.inr z)) :=
                fun h => he (Sum.inr.inj h)
              simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne he]
          rw [h1, zero_add, h2, psiN_single_inr_inr]
        rw [htheta, MvPolynomial.map_monomial, map_one]
        have hj : z.1 = j.1 := by simpa [totEquivM4n] using congrArg Subtype.val hk0_eq
        rw [hj]
    rw [hmap_eq, MvPolynomial.coeff_monomial]
    by_cases h : i = j
    · subst h; simp
    · have hne : j.1 ≠ i.1 := fun hc => h (Subtype.ext hc.symm)
      rw [ite_eq_right hne, ite_eq_right h]
  exact (((domEquiv n).trans reidx.symm).trans (linearEquiv_of_map_ev0_eq_one f hf1)).trans
    (S4nEquiv n).symm

theorem ThetaEquiv_apply (n : ℕ) (v : (Pn n → A) × ((Ex n → A) × (Ey n → A) × (Ez n → A))) :
    ThetaEquiv n v = Theta n v := by
  dsimp only [ThetaEquiv, LinearEquiv.trans_apply]
  rw [linearEquiv_of_map_ev0_eq_one_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- The `A`-linear equivalence `(Pn n → A) ≃ₗ[A] Bn n`. -/
noncomputable def Bn_equiv (n : ℕ) : (Pn n → A) ≃ₗ[A] Bn n := by
  let g : (Pn n → A) →ₗ[A] Bn n :=
    { toFun := fun v =>
        ⟨∑ p : Pn n, v p • genPnS p.1,
          Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (genPnS_mem_Bn p.2)⟩
      map_add' := fun v w => by
        apply Subtype.ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        apply Subtype.ext
        simp [Finset.smul_sum, mul_smul] }
  have hbij : Function.Bijective g := by
    constructor
    · intro v w hvw
      have hth : ThetaEquiv n (v, 0) = ThetaEquiv n (w, 0) := by
        rw [ThetaEquiv_apply, ThetaEquiv_apply]
        apply Subtype.ext
        simpa [Theta, g] using congrArg Subtype.val hvw
      exact congrArg Prod.fst ((ThetaEquiv n).injective hth)
    · intro b
      let bS4 : S4n n := ⟨b.1, Bn_le_S4n n b.2⟩
      obtain ⟨⟨vB, vE⟩, hv⟩ := (ThetaEquiv n).surjective bS4
      rw [ThetaEquiv_apply] at hv
      have hphi0 : phiN n bS4 = 0 := (ker_phiN_iff n bS4).mpr b.2
      have hsum_mem : (∑ p : Pn n, vB p • genPnS p.1) ∈ Bn n :=
        Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (genPnS_mem_Bn p.2)
      let sumS4 : S4n n := ⟨∑ p : Pn n, vB p • genPnS p.1, Bn_le_S4n n hsum_mem⟩
      have hphi_sum : phiN n sumS4 = 0 := (ker_phiN_iff n sumS4).mpr hsum_mem
      have hcomp0 : compNEquiv n vE = 0 := by
        rw [compNEquiv_apply]
        have hEq : bS4 = sumS4 + psiN n vE := hv.symm
        have h1 := congrArg (phiN n) hEq
        rw [hphi0, map_add, hphi_sum, zero_add] at h1
        exact h1.symm
      have hvE : vE = 0 := (compNEquiv n).injective (by simpa using hcomp0)
      subst hvE
      refine ⟨vB, ?_⟩
      apply Subtype.ext
      have h1 := congrArg Subtype.val hv
      simpa [Theta, g, bS4] using h1
  exact LinearEquiv.ofBijective g hbij

theorem Bn_equiv_apply (n : ℕ) (v : Pn n → A) :
    (Bn_equiv n v : S) = ∑ p : Pn n, v p • genPnS p.1 := rfl

/-- Explicit `A`-basis of `B_n` indexed by `Pn n`. -/
noncomputable def Bn_basis (n : ℕ) : Module.Basis (Pn n) A (Bn n) :=
  Module.Basis.ofEquivFun (Bn_equiv n).symm

theorem Bn_basis_apply (n : ℕ) (p : Pn n) : (Bn_basis n p : S) = genPnS p.1 := by
  rw [Bn_basis, Module.Basis.coe_ofEquivFun]
  change ((Bn_equiv n) (Pi.single (M := fun _ : Pn n => A) p 1) : S) = genPnS p.1
  change (∑ q : Pn n, (Pi.single (M := fun _ : Pn n => A) p (1 : A) q) • genPnS q.1) = genPnS p.1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Pi.single_eq_of_ne hqp]
  · intro h; exact absurd (Finset.mem_univ p) h

theorem B_eq_adjoin :
    (⊤ : Subalgebra A B) = Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) := by
  symm
  rw [eq_top_iff]
  intro x _
  have ha : aB ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) :=
    Algebra.subset_adjoin (by simp)
  have hb : bB ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) :=
    Algebra.subset_adjoin (by simp)
  have hc : cB ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) :=
    Algebra.subset_adjoin (by simp)
  have hX : XB ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) :=
    Algebra.subset_adjoin (by simp)
  have hY : YB ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) :=
    Algebra.subset_adjoin (by simp)
  have hZ : ZB ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) :=
    Algebra.subset_adjoin (by simp)
  have he7 : ∀ e : Fin 7, e7B e ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) := by
    intro e
    fin_cases e
    · exact one_mem _
    · exact ha
    · exact hb
    · exact hc
    · exact mul_mem ha hb
    · exact mul_mem hb hc
    · exact mul_mem hc ha
  have hgen : ∀ p : Fin 7 × ℕ × ℕ × ℕ,
      genPnB p ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) := fun p =>
    mul_mem (mul_mem (mul_mem (he7 p.1) (pow_mem hX _)) (pow_mem hY _)) (pow_mem hZ _)
  have hx_sum : x = ∑ n ∈ Finset.range ((x : S).totalDegree + 1),
      (⟨MvPolynomial.homogeneousComponent (4 * n) (x : S),
        mem_B_of_mem_Bn (homogeneousComponent_mem_Bn x.2 n)⟩ : B) := by
    apply Subtype.ext
    simpa using eq_sum_homogeneousComponent_mul_four x.2
  rw [hx_sum]
  refine sum_mem fun n _ => ?_
  let b : Bn n := ⟨MvPolynomial.homogeneousComponent (4 * n) (x : S),
    homogeneousComponent_mem_Bn x.2 n⟩
  obtain ⟨v, hv⟩ := (Bn_equiv n).surjective b
  have hbn_eq : (⟨MvPolynomial.homogeneousComponent (4 * n) (x : S),
      mem_B_of_mem_Bn (homogeneousComponent_mem_Bn x.2 n)⟩ : B) =
      ∑ p : Pn n, v p • genPnB p.1 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hv
    rw [Bn_equiv_apply] at hval
    simpa [val_genPnB, b] using hval.symm
  rw [hbn_eq]
  refine sum_mem fun p _ => Subalgebra.smul_mem _ (hgen p.1) (v p)

theorem B_eq_adjoin_S :
    B = Algebra.adjoin A ({aS, bS, cS, XS, YS, ZS} : Set S) := by
  apply le_antisymm
  · intro f hf
    have hmem : (⟨f, hf⟩ : B) ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) := by
      rw [← B_eq_adjoin]; trivial
    have himg : B.val ⟨f, hf⟩ ∈
        (Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B)).map B.val :=
      Subalgebra.mem_map.mpr ⟨⟨f, hf⟩, hmem, rfl⟩
    rw [AlgHom.map_adjoin] at himg
    simpa [Set.image_insert_eq, Set.image_singleton] using himg
  · rw [Algebra.adjoin_le_iff]
    intro g hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_B_of_mem_Bn aS_mem_Bn
    · exact mem_B_of_mem_Bn bS_mem_Bn
    · exact mem_B_of_mem_Bn cS_mem_Bn
    · exact mem_B_of_mem_Bn XS_mem_Bn
    · exact mem_B_of_mem_Bn YS_mem_Bn
    · exact mem_B_of_mem_Bn ZS_mem_Bn

instance instIsNoetherianRingA : IsNoetherianRing A :=
  IsLocalization.isNoetherianRing primeX.primeCompl A (inferInstance : IsNoetherianRing P1)

open Classical in
instance instFiniteTypeAB : Algebra.FiniteType A B :=
  ⟨⟨{aB, bB, cB, XB, YB, ZB}, by
    simpa [Finset.coe_insert, Finset.coe_singleton] using B_eq_adjoin.symm⟩⟩

instance instIsNoetherianRingB : IsNoetherianRing B :=
  Algebra.FiniteType.isNoetherianRing A B

/-!
## Part 3: Local ring `R`, localization `R_t`, ideal `I`, and `X_Rt ^ 2 ∉ IRt`
-/

/-- Evaluation at the vertex `(t, x, y, z) = (0, 0, 0, 0)`. -/
noncomputable def evOrigin : B →+* ZMod 2 :=
  (ev0.comp MvPolynomial.constantCoeff).comp B.val.toRingHom

theorem evOrigin_apply (x : B) : evOrigin x = ev0 ((x : S).constantCoeff) := rfl

theorem evOrigin_surjective : Function.Surjective evOrigin := by
  intro c
  obtain ⟨r, rfl⟩ := ev0_surjective c
  refine ⟨algebraMap A B r, ?_⟩
  simp [evOrigin_apply]

theorem evOrigin_tB : evOrigin tB = 0 := by
  simp [evOrigin_apply, val_tB]

theorem evOrigin_of_mem_Bn_pos {n : ℕ} (hn : 0 < n) {x : B} (hx : (x : S) ∈ Bn n) :
    evOrigin x = 0 := by
  rw [evOrigin_apply]
  have hhom : (x : S).IsHomogeneous (4 * n) := (mem_Bn_iff.mp hx).2
  have hcc : (x : S).constantCoeff = 0 := by
    rw [MvPolynomial.constantCoeff_eq]
    by_contra hne
    have hdeg := hhom hne
    rw [weight_one_fin3] at hdeg
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hdeg
    omega
  rw [hcc, map_zero]

theorem evOrigin_aB : evOrigin aB = 0 := evOrigin_of_mem_Bn_pos Nat.one_pos aS_mem_Bn
theorem evOrigin_bB : evOrigin bB = 0 := evOrigin_of_mem_Bn_pos Nat.one_pos bS_mem_Bn
theorem evOrigin_cB : evOrigin cB = 0 := evOrigin_of_mem_Bn_pos Nat.one_pos cS_mem_Bn
theorem evOrigin_XB : evOrigin XB = 0 := evOrigin_of_mem_Bn_pos Nat.one_pos XS_mem_Bn
theorem evOrigin_YB : evOrigin YB = 0 := evOrigin_of_mem_Bn_pos Nat.one_pos YS_mem_Bn
theorem evOrigin_ZB : evOrigin ZB = 0 := evOrigin_of_mem_Bn_pos Nat.one_pos ZS_mem_Bn

/-- The maximal ideal at the vertex `m_B = (t, B_+) = ker(evOrigin)`. -/
noncomputable def mB : Ideal B := RingHom.ker evOrigin

instance instIsMaximal_mB : mB.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective evOrigin evOrigin_surjective

instance instIsPrime_mB : mB.IsPrime := instIsMaximal_mB.isPrime

/-- The local ring `R = B_{m_B}` at the vertex. -/
abbrev R : Type := Localization.AtPrime mB

noncomputable instance instCommRingR : CommRing R := inferInstance

instance instIsDomainR : IsDomain R :=
  IsLocalization.isDomain_localization mB.primeCompl_le_nonZeroDivisors

instance instIsNoetherianRingR : IsNoetherianRing R :=
  IsLocalization.isNoetherianRing mB.primeCompl R instIsNoetherianRingB

theorem algebraMap_B_R_injective : Function.Injective (algebraMap B R) :=
  IsLocalization.injective R mB.primeCompl_le_nonZeroDivisors

instance instCharPR : CharP R 2 :=
  charP_of_injective_ringHom algebraMap_B_R_injective 2

/-- Image of the uniformizer `t` in `R`. -/
noncomputable def tR : R := algebraMap B R tB

theorem tB_ne_zero : tB ≠ 0 := by
  intro h
  have hS : (MvPolynomial.C tA : S) = 0 := congrArg Subtype.val h
  exact tA_ne_zero (by simpa using hS)

theorem tR_ne_zero : tR ≠ 0 := by
  intro h
  exact tB_ne_zero (algebraMap_B_R_injective (by rw [← tR, h, map_zero]))

theorem tR_mem_maximalIdeal : tR ∈ IsLocalRing.maximalIdeal R := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := mB)]
  exact Ideal.mem_map_of_mem (algebraMap B R) evOrigin_tB

theorem span_tR_ne_top : Ideal.span {tR} ≠ ⊤ := by
  intro htop
  have hle : Ideal.span {tR} ≤ IsLocalRing.maximalIdeal R :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr tR_mem_maximalIdeal)
  rw [htop, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle

/-- Multiplicative set `{1, t, t^2, ...}` in `R`. -/
noncomputable def Sloc : Submonoid R := Submonoid.powers tR

/-- The localization `R_t = R[1/t]`. -/
abbrev Rt : Type := Localization Sloc

noncomputable instance instCommRingRt : CommRing Rt := inferInstance

theorem Sloc_le_nonZeroDivisors : Sloc ≤ nonZeroDivisors R :=
  Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero tR_ne_zero)

instance instIsDomainRt : IsDomain Rt :=
  IsLocalization.isDomain_localization Sloc_le_nonZeroDivisors

instance instIsNoetherianRingRt : IsNoetherianRing Rt :=
  IsLocalization.isNoetherianRing Sloc Rt instIsNoetherianRingR

theorem algebraMap_R_Rt_injective : Function.Injective (algebraMap R Rt) :=
  IsLocalization.injective Rt Sloc_le_nonZeroDivisors

instance instCharPRt : CharP Rt 2 :=
  charP_of_injective_ringHom algebraMap_R_Rt_injective 2

noncomputable instance instAlgebraBRt : Algebra B Rt :=
  { (inferInstance : Module B Rt) with
    algebraMap := (algebraMap R Rt).comp (algebraMap B R)
    commutes' := fun _ _ => mul_comm _ _
    smul_def' := fun r x => by
      change r • x = algebraMap R Rt (algebraMap B R r) * x
      rw [← algebraMap_smul R r x, Algebra.smul_def] }

instance instIsScalarTowerBRRt : IsScalarTower B R Rt := inferInstance

theorem algebraMap_B_Rt_injective : Function.Injective (algebraMap B Rt) :=
  algebraMap_R_Rt_injective.comp algebraMap_B_R_injective

theorem minimalPrimes_Rt : minimalPrimes Rt = {⊥} := by
  have hbot : (⊥ : Ideal Rt).IsPrime := by
    refine ⟨by simp, fun {a b} hab => ?_⟩
    simpa [Ideal.mem_bot] using mul_eq_zero.mp (Ideal.mem_bot.mp hab)
  ext P
  simp only [minimalPrimes, Set.mem_singleton_iff]
  constructor
  · intro hP
    exact le_antisymm (hP.2 ⟨hbot, bot_le⟩ bot_le) bot_le
  · rintro rfl
    exact ⟨⟨hbot, le_rfl⟩, fun _ _ h => le_antisymm h bot_le ▸ le_rfl⟩

/-- The ideal `I_B = (a, b, c, X + Y, Y + Z)` in `B`. -/
noncomputable def IB : Ideal B := Ideal.span ({aB, bB, cB, uB, vB} : Set B)

/-- Extension `I_R = I_B R` to `R`. -/
noncomputable def IR : Ideal R := IB.map (algebraMap B R)

/-- Extension `I_{R_t} = I_R R_t` to `R_t`. -/
noncomputable def IRt : Ideal Rt := IR.map (algebraMap R Rt)

/-- Image of `X` in `R_t`. -/
noncomputable def X_Rt : Rt := algebraMap B Rt XB

/-- Image of `delta` in `R_t`. -/
noncomputable def delta_Rt : Rt := algebraMap B Rt deltaB

theorem deltaB_ne_zero : deltaB ≠ 0 := by
  intro h
  have hS : deltaS = 0 := congrArg Subtype.val h
  rw [deltaS_eq_deltaVar_pow_four] at hS
  have hd0 : (deltaVar : S) = 0 := eq_zero_of_pow_eq_zero hS
  have hx0 : (xVar : S) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hy0 : (yVar : S) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hz0 : (zVar : S) ≠ 0 := MvPolynomial.X_ne_zero 2
  exact mul_ne_zero (mul_ne_zero hx0 hy0) hz0 hd0

theorem delta_Rt_ne_zero : delta_Rt ≠ 0 := by
  intro h
  exact deltaB_ne_zero (algebraMap_B_Rt_injective (by rw [← delta_Rt, h, map_zero]))

theorem delta_Rt_notMem_minimalPrimes : ∀ P ∈ minimalPrimes Rt, delta_Rt ∉ P := by
  intro P hP
  rw [minimalPrimes_Rt, Set.mem_singleton_iff] at hP
  subst hP
  exact fun h => delta_Rt_ne_zero (Ideal.mem_bot.mp h)

/-!
### Non-membership `X_Rt ^ 2 ∉ IRt` via an explicit `A`-linear functional on `Bn_basis 2`
-/

/-- The `A`-linear functional on `B_2` sending pure `X, Y, Z` quadrics to `1` and all other
basis elements to `0`. -/
private noncomputable def L2 : Bn 2 →ₗ[A] A :=
  (Bn_basis 2).constr A fun p => if p.1.1 = 0 then (1 : A) else 0

private theorem L2_genPnS {p : Fin 7 × ℕ × ℕ × ℕ} (hp : p ∈ Pn 2) :
    L2 ⟨genPnS p, genPnS_mem_Bn hp⟩ = if p.1 = 0 then 1 else 0 := by
  have hbeq : (⟨genPnS p, genPnS_mem_Bn hp⟩ : Bn 2) = Bn_basis 2 ⟨p, hp⟩ := by
    apply Subtype.ext
    exact (Bn_basis_apply 2 ⟨p, hp⟩).symm
  rw [hbeq, L2, Module.Basis.constr_basis]

private theorem Bn_mul_mem_two {f g : S} (hf : f ∈ Bn 1) (hg : g ∈ Bn 1) :
    f * g ∈ Bn 2 :=
  (congrArg (fun k => f * g ∈ Bn k) (show 1 + 1 = 2 by decide)).mp (Bn_mul_mem hf hg)

private theorem L2_val_eq {f g : Bn 2} (h : (f : S) = (g : S)) : L2 f = L2 g := by
  rw [Subtype.ext h]

private theorem L2_mul_comm {x y : S} (hx : x ∈ Bn 1) (hy : y ∈ Bn 1) :
    L2 ⟨x * y, Bn_mul_mem_two hx hy⟩ = L2 ⟨y * x, Bn_mul_mem_two hy hx⟩ :=
  L2_val_eq (mul_comm x y)

private theorem L2_aS_mul_XS : L2 ⟨aS * XS, Bn_mul_mem_two aS_mem_Bn XS_mem_Bn⟩ = 0 := by
  have hp : ((1 : Fin 7), 1, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨aS * XS, Bn_mul_mem_two aS_mem_Bn XS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (1, 1, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_aS_mul_YS : L2 ⟨aS * YS, Bn_mul_mem_two aS_mem_Bn YS_mem_Bn⟩ = 0 := by
  have hp : ((1 : Fin 7), 0, 1, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨aS * YS, Bn_mul_mem_two aS_mem_Bn YS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (1, 0, 1, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_aS_mul_ZS : L2 ⟨aS * ZS, Bn_mul_mem_two aS_mem_Bn ZS_mem_Bn⟩ = 0 := by
  have hp : ((1 : Fin 7), 0, 0, 1) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨aS * ZS, Bn_mul_mem_two aS_mem_Bn ZS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (1, 0, 0, 1), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_bS_mul_XS : L2 ⟨bS * XS, Bn_mul_mem_two bS_mem_Bn XS_mem_Bn⟩ = 0 := by
  have hp : ((2 : Fin 7), 1, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨bS * XS, Bn_mul_mem_two bS_mem_Bn XS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (2, 1, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_bS_mul_YS : L2 ⟨bS * YS, Bn_mul_mem_two bS_mem_Bn YS_mem_Bn⟩ = 0 := by
  have hp : ((2 : Fin 7), 0, 1, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨bS * YS, Bn_mul_mem_two bS_mem_Bn YS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (2, 0, 1, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_bS_mul_ZS : L2 ⟨bS * ZS, Bn_mul_mem_two bS_mem_Bn ZS_mem_Bn⟩ = 0 := by
  have hp : ((2 : Fin 7), 0, 0, 1) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨bS * ZS, Bn_mul_mem_two bS_mem_Bn ZS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (2, 0, 0, 1), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_cS_mul_XS : L2 ⟨cS * XS, Bn_mul_mem_two cS_mem_Bn XS_mem_Bn⟩ = 0 := by
  have hp : ((3 : Fin 7), 1, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨cS * XS, Bn_mul_mem_two cS_mem_Bn XS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (3, 1, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_cS_mul_YS : L2 ⟨cS * YS, Bn_mul_mem_two cS_mem_Bn YS_mem_Bn⟩ = 0 := by
  have hp : ((3 : Fin 7), 0, 1, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨cS * YS, Bn_mul_mem_two cS_mem_Bn YS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (3, 0, 1, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_cS_mul_ZS : L2 ⟨cS * ZS, Bn_mul_mem_two cS_mem_Bn ZS_mem_Bn⟩ = 0 := by
  have hp : ((3 : Fin 7), 0, 0, 1) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨cS * ZS, Bn_mul_mem_two cS_mem_Bn ZS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (3, 0, 0, 1), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_aS_mul_bS : L2 ⟨aS * bS, Bn_mul_mem_two aS_mem_Bn bS_mem_Bn⟩ = 0 := by
  have hp : ((4 : Fin 7), 0, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨aS * bS, Bn_mul_mem_two aS_mem_Bn bS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (4, 0, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_bS_mul_cS : L2 ⟨bS * cS, Bn_mul_mem_two bS_mem_Bn cS_mem_Bn⟩ = 0 := by
  have hp : ((5 : Fin 7), 0, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨bS * cS, Bn_mul_mem_two bS_mem_Bn cS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (5, 0, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_cS_mul_aS : L2 ⟨cS * aS, Bn_mul_mem_two cS_mem_Bn aS_mem_Bn⟩ = 0 := by
  have hp : ((6 : Fin 7), 0, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨cS * aS, Bn_mul_mem_two cS_mem_Bn aS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (6, 0, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; exact ite_eq_right (by decide)

private theorem L2_aS_mul_aS : L2 ⟨aS * aS, Bn_mul_mem_two aS_mem_Bn aS_mem_Bn⟩ = 0 := by
  have hEq : etaA • (⟨aS * aS, Bn_mul_mem_two aS_mem_Bn aS_mem_Bn⟩ : Bn 2) =
      ⟨cS * YS, Bn_mul_mem_two cS_mem_Bn YS_mem_Bn⟩ +
        tA • ⟨bS * ZS, Bn_mul_mem_two bS_mem_Bn ZS_mem_Bn⟩ := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Submodule.coe_add, MvPolynomial.smul_eq_C_mul]
    have h := YS_mul_cS_add.symm
    have hsq : aS ^ 2 = aS * aS := sq aS
    rw [hsq] at h
    calc
      MvPolynomial.C etaA * (aS * aS) = YS * cS + MvPolynomial.C tA * ZS * bS := h
      _ = cS * YS + MvPolynomial.C tA * (bS * ZS) := by ring
  have hL := congrArg L2 hEq
  rw [map_smul, map_add, map_smul, L2_cS_mul_YS, L2_bS_mul_ZS, smul_zero, add_zero,
    smul_eq_mul] at hL
  exact (mul_eq_zero.mp hL).resolve_left isUnit_etaA.ne_zero

private theorem L2_bS_mul_bS : L2 ⟨bS * bS, Bn_mul_mem_two bS_mem_Bn bS_mem_Bn⟩ = 0 := by
  have hEq : etaA • (⟨bS * bS, Bn_mul_mem_two bS_mem_Bn bS_mem_Bn⟩ : Bn 2) =
      ⟨aS * ZS, Bn_mul_mem_two aS_mem_Bn ZS_mem_Bn⟩ +
        tA • ⟨cS * XS, Bn_mul_mem_two cS_mem_Bn XS_mem_Bn⟩ := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Submodule.coe_add, MvPolynomial.smul_eq_C_mul]
    have h := ZS_mul_aS_add.symm
    have hsq : bS ^ 2 = bS * bS := sq bS
    rw [hsq] at h
    calc
      MvPolynomial.C etaA * (bS * bS) = ZS * aS + MvPolynomial.C tA * XS * cS := h
      _ = aS * ZS + MvPolynomial.C tA * (cS * XS) := by ring
  have hL := congrArg L2 hEq
  rw [map_smul, map_add, map_smul, L2_aS_mul_ZS, L2_cS_mul_XS, smul_zero, add_zero,
    smul_eq_mul] at hL
  exact (mul_eq_zero.mp hL).resolve_left isUnit_etaA.ne_zero

private theorem L2_cS_mul_cS : L2 ⟨cS * cS, Bn_mul_mem_two cS_mem_Bn cS_mem_Bn⟩ = 0 := by
  have hEq : etaA • (⟨cS * cS, Bn_mul_mem_two cS_mem_Bn cS_mem_Bn⟩ : Bn 2) =
      ⟨bS * XS, Bn_mul_mem_two bS_mem_Bn XS_mem_Bn⟩ +
        tA • ⟨aS * YS, Bn_mul_mem_two aS_mem_Bn YS_mem_Bn⟩ := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Submodule.coe_add, MvPolynomial.smul_eq_C_mul]
    have h := XS_mul_bS_add.symm
    have hsq : cS ^ 2 = cS * cS := sq cS
    rw [hsq] at h
    calc
      MvPolynomial.C etaA * (cS * cS) = XS * bS + MvPolynomial.C tA * YS * aS := h
      _ = bS * XS + MvPolynomial.C tA * (aS * YS) := by ring
  have hL := congrArg L2 hEq
  rw [map_smul, map_add, map_smul, L2_bS_mul_XS, L2_aS_mul_YS, smul_zero, add_zero,
    smul_eq_mul] at hL
  exact (mul_eq_zero.mp hL).resolve_left isUnit_etaA.ne_zero

private theorem L2_XS_mul_XS : L2 ⟨XS * XS, Bn_mul_mem_two XS_mem_Bn XS_mem_Bn⟩ = 1 := by
  have hp : ((0 : Fin 7), 2, 0, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨XS * XS, Bn_mul_mem_two XS_mem_Bn XS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (0, 2, 0, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S, sq]
  rw [heq, h]; simp

private theorem L2_YS_mul_YS : L2 ⟨YS * YS, Bn_mul_mem_two YS_mem_Bn YS_mem_Bn⟩ = 1 := by
  have hp : ((0 : Fin 7), 0, 2, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨YS * YS, Bn_mul_mem_two YS_mem_Bn YS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (0, 0, 2, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S, sq]
  rw [heq, h]; simp

private theorem L2_ZS_mul_ZS : L2 ⟨ZS * ZS, Bn_mul_mem_two ZS_mem_Bn ZS_mem_Bn⟩ = 1 := by
  have hp : ((0 : Fin 7), 0, 0, 2) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨ZS * ZS, Bn_mul_mem_two ZS_mem_Bn ZS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (0, 0, 0, 2), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S, sq]
  rw [heq, h]; simp

private theorem L2_XS_mul_YS : L2 ⟨XS * YS, Bn_mul_mem_two XS_mem_Bn YS_mem_Bn⟩ = 1 := by
  have hp : ((0 : Fin 7), 1, 1, 0) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨XS * YS, Bn_mul_mem_two XS_mem_Bn YS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (0, 1, 1, 0), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; simp

private theorem L2_YS_mul_ZS : L2 ⟨YS * ZS, Bn_mul_mem_two YS_mem_Bn ZS_mem_Bn⟩ = 1 := by
  have hp : ((0 : Fin 7), 0, 1, 1) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨YS * ZS, Bn_mul_mem_two YS_mem_Bn ZS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (0, 0, 1, 1), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; simp

private theorem L2_XS_mul_ZS : L2 ⟨XS * ZS, Bn_mul_mem_two XS_mem_Bn ZS_mem_Bn⟩ = 1 := by
  have hp : ((0 : Fin 7), 1, 0, 1) ∈ Pn 2 := mem_Pn_iff.mpr rfl
  have h := L2_genPnS hp
  have heq : (⟨XS * ZS, Bn_mul_mem_two XS_mem_Bn ZS_mem_Bn⟩ : Bn 2) =
      ⟨genPnS (0, 1, 0, 1), genPnS_mem_Bn hp⟩ := by
    apply Subtype.ext; simp [genPnS, e7S]
  rw [heq, h]; simp

private theorem L2_mul_gen_eq_zero {g : S} (hg : g ∈ Bn 1)
    (hgen : g = aS ∨ g = bS ∨ g = cS ∨ g = uS ∨ g = vS) (q : Bn 1) :
    L2 ⟨q.1 * g, Bn_mul_mem_two q.2 hg⟩ = 0 := by
  obtain ⟨v, hv⟩ := (Bn_equiv 1).surjective q
  have hq : q.1 = ∑ p : Pn 1, v p • genPnS p.1 := by
    have := congrArg Subtype.val hv
    rw [Bn_equiv_apply] at this
    exact this.symm
  have hsplit : (⟨q.1 * g, Bn_mul_mem_two q.2 hg⟩ : Bn 2) =
      ∑ p : Pn 1, v p • (⟨genPnS p.1 * g, Bn_mul_mem_two (genPnS_mem_Bn p.2) hg⟩ : Bn 2) := by
    apply Subtype.ext
    simp [hq, Finset.sum_mul]
  rw [hsplit, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, smul_eq_mul]
  suffices h0 : L2 ⟨genPnS p.1 * g, Bn_mul_mem_two (genPnS_mem_Bn p.2) hg⟩ = 0 by
    rw [h0, mul_zero]
  rcases p with ⟨⟨e, i, j, l⟩, hp⟩
  rw [mem_Pn_iff] at hp
  have hbase : genPnS (e, i, j, l) = aS ∨ genPnS (e, i, j, l) = bS ∨ genPnS (e, i, j, l) = cS ∨
      genPnS (e, i, j, l) = XS ∨ genPnS (e, i, j, l) = YS ∨ genPnS (e, i, j, l) = ZS := by
    fin_cases e
    · simp only [e7Deg] at hp
      have : (i = 1 ∧ j = 0 ∧ l = 0) ∨ (i = 0 ∧ j = 1 ∧ l = 0) ∨ (i = 0 ∧ j = 0 ∧ l = 1) := by
        omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · right; right; right; left; simp [genPnS, e7S]
      · right; right; right; right; left; simp [genPnS, e7S]
      · right; right; right; right; right; simp [genPnS, e7S]
    · simp only [e7Deg] at hp
      have : i = 0 ∧ j = 0 ∧ l = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩
      left; simp [genPnS, e7S]
    · simp only [e7Deg] at hp
      have : i = 0 ∧ j = 0 ∧ l = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩
      right; left; simp [genPnS, e7S]
    · simp only [e7Deg] at hp
      have : i = 0 ∧ j = 0 ∧ l = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩
      right; right; left; simp [genPnS, e7S]
    · simp only [e7Deg] at hp; omega
    · simp only [e7Deg] at hp; omega
    · simp only [e7Deg] at hp; omega
  have h11 : (1 : A) + 1 = 0 := by rw [← two_eq_zero_A]; ring
  have hpair : ∀ (x : S) (hx : x ∈ Bn 1),
      (x = aS ∨ x = bS ∨ x = cS ∨ x = XS ∨ x = YS ∨ x = ZS) →
      L2 ⟨x * g, Bn_mul_mem_two hx hg⟩ = 0 := by
    intro x hx hxc
    rcases hgen with rfl | rfl | rfl | rfl | rfl
    · rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact L2_aS_mul_aS
      · rw [L2_mul_comm hx hg]; exact L2_aS_mul_bS
      · exact L2_cS_mul_aS
      · rw [L2_mul_comm hx hg]; exact L2_aS_mul_XS
      · rw [L2_mul_comm hx hg]; exact L2_aS_mul_YS
      · rw [L2_mul_comm hx hg]; exact L2_aS_mul_ZS
    · rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact L2_aS_mul_bS
      · exact L2_bS_mul_bS
      · rw [L2_mul_comm hx hg]; exact L2_bS_mul_cS
      · rw [L2_mul_comm hx hg]; exact L2_bS_mul_XS
      · rw [L2_mul_comm hx hg]; exact L2_bS_mul_YS
      · rw [L2_mul_comm hx hg]; exact L2_bS_mul_ZS
    · rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [L2_mul_comm hx hg]; exact L2_cS_mul_aS
      · exact L2_bS_mul_cS
      · exact L2_cS_mul_cS
      · rw [L2_mul_comm hx hg]; exact L2_cS_mul_XS
      · rw [L2_mul_comm hx hg]; exact L2_cS_mul_YS
      · rw [L2_mul_comm hx hg]; exact L2_cS_mul_ZS
    · have hadd : (⟨x * uS, Bn_mul_mem_two hx uS_mem_Bn⟩ : Bn 2) =
          ⟨x * XS, Bn_mul_mem_two hx XS_mem_Bn⟩ + ⟨x * YS, Bn_mul_mem_two hx YS_mem_Bn⟩ := by
        apply Subtype.ext; simp [uS, mul_add]
      rw [hadd, map_add]
      rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [L2_aS_mul_XS, L2_aS_mul_YS, add_zero]
      · rw [L2_bS_mul_XS, L2_bS_mul_YS, add_zero]
      · rw [L2_cS_mul_XS, L2_cS_mul_YS, add_zero]
      · rw [L2_XS_mul_XS, L2_XS_mul_YS, h11]
      · rw [L2_mul_comm YS_mem_Bn XS_mem_Bn, L2_XS_mul_YS, L2_YS_mul_YS, h11]
      · rw [L2_mul_comm ZS_mem_Bn XS_mem_Bn, L2_mul_comm ZS_mem_Bn YS_mem_Bn,
          L2_XS_mul_ZS, L2_YS_mul_ZS, h11]
    · have hadd : (⟨x * vS, Bn_mul_mem_two hx vS_mem_Bn⟩ : Bn 2) =
          ⟨x * YS, Bn_mul_mem_two hx YS_mem_Bn⟩ + ⟨x * ZS, Bn_mul_mem_two hx ZS_mem_Bn⟩ := by
        apply Subtype.ext; simp [vS, mul_add]
      rw [hadd, map_add]
      rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [L2_aS_mul_YS, L2_aS_mul_ZS, add_zero]
      · rw [L2_bS_mul_YS, L2_bS_mul_ZS, add_zero]
      · rw [L2_cS_mul_YS, L2_cS_mul_ZS, add_zero]
      · rw [L2_XS_mul_YS, L2_XS_mul_ZS, h11]
      · rw [L2_YS_mul_YS, L2_YS_mul_ZS, h11]
      · rw [L2_mul_comm ZS_mem_Bn YS_mem_Bn, L2_YS_mul_ZS, L2_ZS_mul_ZS, h11]
  exact hpair (genPnS (e, i, j, l)) (genPnS_mem_Bn (mem_Pn_iff.mpr hp)) hbase

theorem X_Rt_sq_notMem_IRt : X_Rt ^ 2 ∉ IRt := by
  intro hmem
  rw [IRt, IsLocalization.mem_map_algebraMap_iff Sloc Rt] at hmem
  rcases hmem with ⟨⟨⟨r, hr⟩, ⟨u, hu⟩⟩, hru⟩
  rcases hu with ⟨k, rfl⟩
  have hR_eq : (algebraMap B R XB) ^ 2 * tR ^ k = r := by
    apply algebraMap_R_Rt_injective
    simpa [X_Rt, map_mul, map_pow, IsScalarTower.algebraMap_apply B R Rt] using hru
  have hR_mem : algebraMap B R (tB ^ k * XB ^ 2) ∈ IR := by
    have : algebraMap B R (tB ^ k * XB ^ 2) = r := by
      rw [map_mul, map_pow, map_pow, mul_comm]
      exact hR_eq
    rw [this]; exact hr
  rw [IR, IsLocalization.mem_map_algebraMap_iff mB.primeCompl R] at hR_mem
  rcases hR_mem with ⟨⟨⟨y, hy⟩, ⟨sB, hsB⟩⟩, hys⟩
  have hB_eq : sB * (tB ^ k * XB ^ 2) = y := by
    apply algebraMap_B_R_injective
    rw [map_mul, mul_comm]
    exact hys
  have hB_mem : sB * (tB ^ k * XB ^ 2) ∈ IB := hB_eq ▸ hy
  -- Decompose membership in the 5-generator ideal `IB`.
  have h5 : ∃ qa qb qc qu qv : B,
      sB * (tB ^ k * XB ^ 2) = qa * aB + qb * bB + qc * cB + qu * uB + qv * vB := by
    rw [IB, Ideal.mem_span_insert] at hB_mem
    rcases hB_mem with ⟨qa, r1, hr1, heq1⟩
    rw [Ideal.mem_span_insert] at hr1
    rcases hr1 with ⟨qb, r2, hr2, heq2⟩
    rw [Ideal.mem_span_insert] at hr2
    rcases hr2 with ⟨qc, r3, hr3, heq3⟩
    rw [Ideal.mem_span_insert] at hr3
    rcases hr3 with ⟨qu, r4, hr4, heq4⟩
    rw [Ideal.mem_span_singleton] at hr4
    rcases hr4 with ⟨qv, rfl⟩
    refine ⟨qa, qb, qc, qu, qv, ?_⟩
    rw [heq1, heq2, heq3, heq4]
    ring
  rcases h5 with ⟨qa, qb, qc, qu, qv, hdecomp⟩
  have hdecompS : (sB : S) * (MvPolynomial.C (tA ^ k) * XS ^ 2) =
      (qa : S) * aS + (qb : S) * bS + (qc : S) * cS + (qu : S) * uS + (qv : S) * vS := by
    have := congrArg Subtype.val hdecomp
    simpa [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow, val_tB, map_pow] using this
  have h8 := congrArg (MvPolynomial.homogeneousComponent 8) hdecompS
  -- Compute LHS degree-8 component.
  have hXS2_hom : (MvPolynomial.C (tA ^ k) * XS ^ 2).IsHomogeneous 8 := by
    have hX1 : XS.IsHomogeneous 4 := (mem_Bn_iff.mp XS_mem_Bn).2
    have hX2 : (XS ^ 2).IsHomogeneous 8 := by simpa using hX1.pow 2
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (tA ^ k)).mul hX2
  have hlhs8 : MvPolynomial.homogeneousComponent 8
      ((sB : S) * (MvPolynomial.C (tA ^ k) * XS ^ 2)) =
      ((sB : S).constantCoeff * tA ^ k) • (XS * XS) := by
    rw [homogeneousComponent_mul_of_isHomogeneous (sB : S) _ hXS2_hom 8 le_rfl,
      Nat.sub_self, MvPolynomial.homogeneousComponent_zero,
      ← MvPolynomial.constantCoeff_eq, MvPolynomial.smul_eq_C_mul, map_mul, sq]
    ring
  -- Compute RHS degree-8 component.
  have hrhs8 : MvPolynomial.homogeneousComponent 8
      ((qa : S) * aS + (qb : S) * bS + (qc : S) * cS + (qu : S) * uS + (qv : S) * vS) =
      MvPolynomial.homogeneousComponent 4 (qa : S) * aS +
        MvPolynomial.homogeneousComponent 4 (qb : S) * bS +
        MvPolynomial.homogeneousComponent 4 (qc : S) * cS +
        MvPolynomial.homogeneousComponent 4 (qu : S) * uS +
        MvPolynomial.homogeneousComponent 4 (qv : S) * vS := by
    simp only [map_add]
    rw [homogeneousComponent_mul_of_isHomogeneous (qa : S) aS (mem_Bn_iff.mp aS_mem_Bn).2 8 (by decide),
      homogeneousComponent_mul_of_isHomogeneous (qb : S) bS (mem_Bn_iff.mp bS_mem_Bn).2 8 (by decide),
      homogeneousComponent_mul_of_isHomogeneous (qc : S) cS (mem_Bn_iff.mp cS_mem_Bn).2 8 (by decide),
      homogeneousComponent_mul_of_isHomogeneous (qu : S) uS (mem_Bn_iff.mp uS_mem_Bn).2 8 (by decide),
      homogeneousComponent_mul_of_isHomogeneous (qv : S) vS (mem_Bn_iff.mp vS_mem_Bn).2 8 (by decide)]
  rw [hlhs8, hrhs8] at h8
  -- Apply `L2` to both sides in `Bn 2`.
  let lhsB2 : Bn 2 := ((sB : S).constantCoeff * tA ^ k) • ⟨XS * XS, Bn_mul_mem_two XS_mem_Bn XS_mem_Bn⟩
  let qa1 : Bn 1 := ⟨MvPolynomial.homogeneousComponent 4 (qa : S), homogeneousComponent_mem_Bn qa.2 1⟩
  let qb1 : Bn 1 := ⟨MvPolynomial.homogeneousComponent 4 (qb : S), homogeneousComponent_mem_Bn qb.2 1⟩
  let qc1 : Bn 1 := ⟨MvPolynomial.homogeneousComponent 4 (qc : S), homogeneousComponent_mem_Bn qc.2 1⟩
  let qu1 : Bn 1 := ⟨MvPolynomial.homogeneousComponent 4 (qu : S), homogeneousComponent_mem_Bn qu.2 1⟩
  let qv1 : Bn 1 := ⟨MvPolynomial.homogeneousComponent 4 (qv : S), homogeneousComponent_mem_Bn qv.2 1⟩
  let rhsB2 : Bn 2 :=
    ⟨qa1.1 * aS, Bn_mul_mem_two qa1.2 aS_mem_Bn⟩ +
      ⟨qb1.1 * bS, Bn_mul_mem_two qb1.2 bS_mem_Bn⟩ +
      ⟨qc1.1 * cS, Bn_mul_mem_two qc1.2 cS_mem_Bn⟩ +
      ⟨qu1.1 * uS, Bn_mul_mem_two qu1.2 uS_mem_Bn⟩ +
      ⟨qv1.1 * vS, Bn_mul_mem_two qv1.2 vS_mem_Bn⟩
  have hB2eq : lhsB2 = rhsB2 := Subtype.ext h8
  have hL := congrArg L2 hB2eq
  have hL_lhs : L2 lhsB2 = (sB : S).constantCoeff * tA ^ k := by
    simp only [lhsB2, map_smul, L2_XS_mul_XS, smul_eq_mul, mul_one]
  have hL_rhs : L2 rhsB2 = 0 := by
    simp only [rhsB2, map_add]
    rw [L2_mul_gen_eq_zero aS_mem_Bn (Or.inl rfl) qa1,
      L2_mul_gen_eq_zero bS_mem_Bn (Or.inr (Or.inl rfl)) qb1,
      L2_mul_gen_eq_zero cS_mem_Bn (Or.inr (Or.inr (Or.inl rfl))) qc1,
      L2_mul_gen_eq_zero uS_mem_Bn (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) qu1,
      L2_mul_gen_eq_zero vS_mem_Bn (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) qv1]
    simp
  rw [hL_lhs, hL_rhs] at hL
  have hs0_ne : (sB : S).constantCoeff ≠ 0 := by
    intro hc0
    apply hsB
    show evOrigin sB = 0
    rw [evOrigin_apply, hc0, map_zero]
  exact mul_ne_zero hs0_ne (pow_ne_zero k tA_ne_zero) hL

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
