import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
## Part 1: Base DVR `A`, uniformizer `tA`, residue map `ev0`, and fraction field `K`
-/

instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Univariate polynomial ring over `ZMod 2`. -/
abbrev P1 : Type := Polynomial (ZMod 2)

/-- The maximal ideal `(X)` in `(ZMod 2)[X]`. -/
noncomputable def primeX : Ideal P1 := Ideal.span {Polynomial.X}

theorem primeX_eq_ker_eval0 :
    primeX = RingHom.ker (Polynomial.evalRingHom (0 : ZMod 2)) := by
  ext f
  simp only [primeX, Ideal.mem_span_singleton, RingHom.mem_ker, Polynomial.coe_evalRingHom,
    Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

theorem evalRingHom_zero_surjective :
    Function.Surjective (Polynomial.evalRingHom (0 : ZMod 2)) := fun c =>
  ⟨Polynomial.C c, by simp⟩

instance primeX_isMaximal : primeX.IsMaximal := by
  rw [primeX_eq_ker_eval0]
  exact RingHom.ker_isMaximal_of_surjective _ evalRingHom_zero_surjective

instance primeX_isPrime : primeX.IsPrime := primeX_isMaximal.isPrime

/-- The base discrete valuation ring `A = (ZMod 2)[X]_{(X)}`. -/
abbrev A : Type := Localization.AtPrime primeX

instance instIsDomainA : IsDomain A :=
  IsLocalization.isDomain_localization primeX.primeCompl_le_nonZeroDivisors

theorem algebraMap_P1_A_injective : Function.Injective (algebraMap P1 A) :=
  IsLocalization.injective A primeX.primeCompl_le_nonZeroDivisors

instance instCharPA : CharP A 2 :=
  charP_of_injective_ringHom algebraMap_P1_A_injective 2

/-- Uniformizer `t` in `A`. -/
noncomputable def tA : A := algebraMap P1 A Polynomial.X

theorem tA_ne_zero : tA ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (algebraMap_P1_A_injective (by rw [← tA, h, map_zero]))

/-- Residue field projection `A →+* ZMod 2` lifting evaluation at `0`. -/
noncomputable def ev0 : A →+* ZMod 2 :=
  IsLocalization.lift (M := primeX.primeCompl) (g := Polynomial.evalRingHom (0 : ZMod 2))
    (fun y => by
      have hy : (Polynomial.evalRingHom (0 : ZMod 2)) y.1 ≠ 0 := by
        intro h0
        have hmem : ∀ f : P1, (Polynomial.evalRingHom (0 : ZMod 2)) f = 0 → f ∈ primeX := by
          intro f hf
          rw [primeX_eq_ker_eval0, RingHom.mem_ker]
          exact hf
        exact y.2 (hmem y.1 h0)
      exact isUnit_iff_ne_zero.mpr hy)

@[simp]
theorem ev0_algebraMap (f : P1) : ev0 (algebraMap P1 A f) = f.eval 0 := by
  simp [ev0]

@[simp]
theorem ev0_tA : ev0 tA = 0 := by
  simp [tA]

theorem ev0_surjective : Function.Surjective ev0 := fun c =>
  ⟨algebraMap P1 A (Polynomial.C c), by simp⟩

theorem maximalIdeal_A_eq_ker : IsLocalRing.maximalIdeal A = RingHom.ker ev0 := by
  have hmax : (RingHom.ker ev0).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev0 ev0_surjective
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

theorem maximalIdeal_A_eq_span_tA : IsLocalRing.maximalIdeal A = Ideal.span {tA} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := primeX)]
  change Ideal.map (algebraMap P1 A) (Ideal.span {Polynomial.X}) = Ideal.span {tA}
  rw [Ideal.map_span, Set.image_singleton, tA]

theorem isUnit_iff_ev0_ne_zero (a : A) : IsUnit a ↔ ev0 a ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, maximalIdeal_A_eq_ker, RingHom.mem_ker]

theorem tA_dvd_iff_ev0_eq_zero (a : A) : tA ∣ a ↔ ev0 a = 0 := by
  rw [← Ideal.mem_span_singleton, ← maximalIdeal_A_eq_span_tA, maximalIdeal_A_eq_ker,
    RingHom.mem_ker]

/-- The unit `eta = 1 + t ^ 3` in `A`. -/
noncomputable def etaA : A := 1 + tA ^ 3

theorem isUnit_etaA : IsUnit etaA := by
  rw [isUnit_iff_ev0_ne_zero]
  simp [etaA]

theorem exists_pow_tA_mul_unit (a : A) (ha : a ≠ 0) :
    ∃ (k : ℕ) (u : A), IsUnit u ∧ a = tA ^ k * u := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective primeX.primeCompl a
  dsimp only at hfs
  have hf : f ≠ 0 := by
    rintro rfl
    apply ha
    rw [← hfs, IsLocalization.mk'_zero]
  obtain ⟨q, hfq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  simp only [map_zero, sub_zero] at hfq hndvd
  refine ⟨f.rootMultiplicity 0, IsLocalization.mk' A q s, ?_, ?_⟩
  · rw [isUnit_iff_ev0_ne_zero]
    have hq0 : q.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.X_dvd_iff.not.mp hndvd
    intro hu0
    have hmul : ev0 (algebraMap P1 A s.1 * IsLocalization.mk' A q s) = 0 := by
      rw [map_mul, hu0, mul_zero]
    rw [IsLocalization.mk'_spec' A q s, ev0_algebraMap] at hmul
    exact hq0 hmul
  · have hmul : algebraMap P1 A s.1 * a =
        algebraMap P1 A s.1 * (tA ^ f.rootMultiplicity 0 * IsLocalization.mk' A q s) := by
      rw [← hfs, IsLocalization.mk'_spec' A f s, mul_left_comm,
        IsLocalization.mk'_spec' A q s, tA, ← map_pow, ← map_mul, ← hfq]
    have hs : IsUnit (algebraMap P1 A s.1) := IsLocalization.map_units A s
    exact hs.mul_right_inj.mp hmul

/-- Fraction field `K = A[1/t]` of `A`. -/
abbrev K : Type := Localization.Away tA

theorem algebraMap_A_K_injective : Function.Injective (algebraMap A K) :=
  IsLocalization.injective K (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero tA_ne_zero))

/-- Image of the uniformizer `tA` in `K`. -/
noncomputable def tK : K := algebraMap A K tA

theorem tK_ne_zero : tK ≠ 0 := by
  intro h
  exact tA_ne_zero (algebraMap_A_K_injective (by rw [← tK, h, map_zero]))

theorem isUnit_tK : IsUnit tK :=
  IsLocalization.Away.algebraMap_isUnit tA

instance instNontrivialK : Nontrivial K := ⟨⟨tK, 0, tK_ne_zero⟩⟩

noncomputable instance instFieldK : Field K :=
  Field.ofIsUnitOrEqZero fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.mk'_surjective (Submonoid.powers tA) x
      dsimp only at has
      have ha : a ≠ 0 := by
        rintro rfl
        apply hx
        rw [← has, IsLocalization.mk'_zero]
      obtain ⟨k, u, hu, rfl⟩ := exists_pow_tA_mul_unit a ha
      have hprod : IsUnit (algebraMap A K s.1 * x) := by
        rw [← has, IsLocalization.mk'_spec' K _ s, map_mul, map_pow]
        exact (isUnit_tK.pow k).mul (hu.map (algebraMap A K))
      exact isUnit_of_mul_isUnit_right hprod

instance instCharPK : CharP K 2 :=
  charP_of_injective_ringHom algebraMap_A_K_injective 2

/-!
## Part 2: Ambient 3-variable polynomial ring `P3 R₀` and cyclic symmetry `cyc`
-/

/-- Ambient 3-variable polynomial ring `R₀[x, y, z]`. -/
abbrev P3 (R₀ : Type) [CommRing R₀] : Type := MvPolynomial (Fin 3) R₀

noncomputable def xVar {R₀ : Type} [CommRing R₀] : P3 R₀ := MvPolynomial.X 0

noncomputable def yVar {R₀ : Type} [CommRing R₀] : P3 R₀ := MvPolynomial.X 1

noncomputable def zVar {R₀ : Type} [CommRing R₀] : P3 R₀ := MvPolynomial.X 2

noncomputable def deltaVar {R₀ : Type} [CommRing R₀] : P3 R₀ := xVar * yVar * zVar

/-- Cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` of `Fin 3`. -/
def fin3Cycle : Equiv.Perm (Fin 3) where
  toFun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  invFun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem fin3Cycle_zero : fin3Cycle 0 = 1 := rfl

@[simp]
theorem fin3Cycle_one : fin3Cycle 1 = 2 := rfl

@[simp]
theorem fin3Cycle_two : fin3Cycle 2 = 0 := rfl

@[simp]
theorem fin3Cycle_symm_zero : fin3Cycle.symm 0 = 2 := rfl

@[simp]
theorem fin3Cycle_symm_one : fin3Cycle.symm 1 = 0 := rfl

@[simp]
theorem fin3Cycle_symm_two : fin3Cycle.symm 2 = 1 := rfl

theorem fin3Cycle_apply_cube (i : Fin 3) : fin3Cycle (fin3Cycle (fin3Cycle i)) = i := by
  fin_cases i <;> rfl

theorem fin3Cycle_cube : fin3Cycle ^ 3 = 1 := by
  ext i
  fin_cases i <;> rfl

private theorem mapDomain_fin3Cycle_symm_cancel (m : Fin 3 →₀ ℕ) :
    (m.mapDomain fin3Cycle.symm).mapDomain fin3Cycle = m := by
  rw [← Finsupp.mapDomain_comp]
  have hcomp : fin3Cycle ∘ fin3Cycle.symm = id := funext fin3Cycle.apply_symm_apply
  rw [hcomp, Finsupp.mapDomain_id]

private theorem mapDomain_fin3Cycle_cancel (m : Fin 3 →₀ ℕ) :
    (m.mapDomain fin3Cycle).mapDomain fin3Cycle.symm = m := by
  rw [← Finsupp.mapDomain_comp]
  have hcomp : fin3Cycle.symm ∘ fin3Cycle = id := funext fin3Cycle.symm_apply_apply
  rw [hcomp, Finsupp.mapDomain_id]

/-- Cyclic algebra automorphism `x ↦ y ↦ z ↦ x` of `P3 R₀`. -/
noncomputable def cyc (R₀ : Type) [CommRing R₀] : P3 R₀ ≃ₐ[R₀] P3 R₀ :=
  MvPolynomial.renameEquiv R₀ fin3Cycle

@[simp]
theorem cyc_xVar {R₀ : Type} [CommRing R₀] : cyc R₀ xVar = yVar := by
  simp [cyc, xVar, yVar]

@[simp]
theorem cyc_yVar {R₀ : Type} [CommRing R₀] : cyc R₀ yVar = zVar := by
  simp [cyc, yVar, zVar]

@[simp]
theorem cyc_zVar {R₀ : Type} [CommRing R₀] : cyc R₀ zVar = xVar := by
  simp [cyc, zVar, xVar]

@[simp]
theorem cyc_symm_xVar {R₀ : Type} [CommRing R₀] : (cyc R₀).symm xVar = zVar := by
  simp [cyc, xVar, zVar]

@[simp]
theorem cyc_symm_yVar {R₀ : Type} [CommRing R₀] : (cyc R₀).symm yVar = xVar := by
  simp [cyc, yVar, xVar]

@[simp]
theorem cyc_symm_zVar {R₀ : Type} [CommRing R₀] : (cyc R₀).symm zVar = yVar := by
  simp [cyc, zVar, yVar]

@[simp]
theorem cyc_deltaVar {R₀ : Type} [CommRing R₀] : cyc R₀ deltaVar = deltaVar := by
  simp only [deltaVar, map_mul, cyc_xVar, cyc_yVar, cyc_zVar]
  ring

theorem cyc_cube {R₀ : Type} [CommRing R₀] (f : P3 R₀) :
    cyc R₀ (cyc R₀ (cyc R₀ f)) = f := by
  simp only [cyc, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
  have hcomp : fin3Cycle ∘ fin3Cycle ∘ fin3Cycle = id := funext fin3Cycle_apply_cube
  rw [hcomp, MvPolynomial.rename_id]
  rfl

theorem cyc_isHomogeneous {R₀ : Type} [CommRing R₀] {d : ℕ} {f : P3 R₀}
    (hf : f.IsHomogeneous d) : (cyc R₀ f).IsHomogeneous d := by
  simpa [cyc] using hf.rename_isHomogeneous

theorem cyc_symm_isHomogeneous {R₀ : Type} [CommRing R₀] {d : ℕ} {f : P3 R₀}
    (hf : f.IsHomogeneous d) : ((cyc R₀).symm f).IsHomogeneous d := by
  simpa [cyc] using hf.rename_isHomogeneous

theorem cyc_map {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁) (f : P3 R₀) :
    MvPolynomial.map φ (cyc R₀ f) = cyc R₁ (MvPolynomial.map φ f) := by
  simp [cyc, MvPolynomial.map_rename]

theorem cyc_symm_map {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁) (f : P3 R₀) :
    MvPolynomial.map φ ((cyc R₀).symm f) = (cyc R₁).symm (MvPolynomial.map φ f) := by
  simp [cyc, MvPolynomial.map_rename]

theorem coeff_cyc {R₀ : Type} [CommRing R₀] (f : P3 R₀) (m : Fin 3 →₀ ℕ) :
    (cyc R₀ f).coeff m = f.coeff (m.mapDomain fin3Cycle.symm) := by
  conv_lhs => rw [← mapDomain_fin3Cycle_symm_cancel m]
  exact MvPolynomial.coeff_rename_mapDomain fin3Cycle fin3Cycle.injective f _

theorem coeff_cyc_symm {R₀ : Type} [CommRing R₀] (f : P3 R₀) (m : Fin 3 →₀ ℕ) :
    ((cyc R₀).symm f).coeff m = f.coeff (m.mapDomain fin3Cycle) := by
  conv_lhs => rw [← mapDomain_fin3Cycle_cancel m]
  exact MvPolynomial.coeff_rename_mapDomain fin3Cycle.symm fin3Cycle.symm.injective f _

@[simp]
theorem mapDomain_fin3Cycle_symm_zero (m : Fin 3 →₀ ℕ) :
    (m.mapDomain fin3Cycle.symm) 0 = m 1 := by
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

@[simp]
theorem mapDomain_fin3Cycle_symm_one (m : Fin 3 →₀ ℕ) :
    (m.mapDomain fin3Cycle.symm) 1 = m 2 := by
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

@[simp]
theorem mapDomain_fin3Cycle_symm_two (m : Fin 3 →₀ ℕ) :
    (m.mapDomain fin3Cycle.symm) 2 = m 0 := by
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

/-- The cubic `D_x = y^3 + t_0 * z^3`. -/
noncomputable def Dx {R₀ : Type} [CommRing R₀] (t₀ : R₀) : P3 R₀ :=
  yVar ^ 3 + MvPolynomial.C t₀ * zVar ^ 3

/-- The cubic `D_y = cyc D_x = z^3 + t_0 * x^3`. -/
noncomputable def Dy {R₀ : Type} [CommRing R₀] (t₀ : R₀) : P3 R₀ :=
  cyc R₀ (Dx t₀)

/-- The cubic `D_z = cyc D_y = x^3 + t_0 * y^3`. -/
noncomputable def Dz {R₀ : Type} [CommRing R₀] (t₀ : R₀) : P3 R₀ :=
  cyc R₀ (Dy t₀)

theorem Dy_eq {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    Dy t₀ = zVar ^ 3 + MvPolynomial.C t₀ * xVar ^ 3 := by
  simp [Dy, Dx, cyc, xVar, yVar, zVar]

theorem Dz_eq {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    Dz t₀ = xVar ^ 3 + MvPolynomial.C t₀ * yVar ^ 3 := by
  simp [Dz, Dy_eq, cyc, xVar, yVar, zVar]

@[simp]
theorem cyc_Dx {R₀ : Type} [CommRing R₀] (t₀ : R₀) : cyc R₀ (Dx t₀) = Dy t₀ := rfl

@[simp]
theorem cyc_Dy {R₀ : Type} [CommRing R₀] (t₀ : R₀) : cyc R₀ (Dy t₀) = Dz t₀ := rfl

@[simp]
theorem cyc_Dz {R₀ : Type} [CommRing R₀] (t₀ : R₀) : cyc R₀ (Dz t₀) = Dx t₀ :=
  cyc_cube (Dx t₀)

theorem map_Dx {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁) (t₀ : R₀) :
    MvPolynomial.map φ (Dx t₀) = Dx (φ t₀) := by
  simp [Dx, yVar, zVar]

theorem map_Dy {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁) (t₀ : R₀) :
    MvPolynomial.map φ (Dy t₀) = Dy (φ t₀) := by
  rw [Dy, cyc_map, map_Dx]
  rfl

theorem map_Dz {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁) (t₀ : R₀) :
    MvPolynomial.map φ (Dz t₀) = Dz (φ t₀) := by
  rw [Dz, cyc_map, map_Dy]
  rfl

theorem Dx_isHomogeneous {R₀ : Type} [CommRing R₀] (t₀ : R₀) : (Dx t₀).IsHomogeneous 3 := by
  unfold Dx yVar zVar
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_X R₀ (1 : Fin 3)).pow 3
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) t₀).mul
      ((MvPolynomial.isHomogeneous_X R₀ (2 : Fin 3)).pow 3)

theorem Dy_isHomogeneous {R₀ : Type} [CommRing R₀] (t₀ : R₀) : (Dy t₀).IsHomogeneous 3 :=
  cyc_isHomogeneous (Dx_isHomogeneous t₀)

theorem Dz_isHomogeneous {R₀ : Type} [CommRing R₀] (t₀ : R₀) : (Dz t₀).IsHomogeneous 3 :=
  cyc_isHomogeneous (Dy_isHomogeneous t₀)

/-- The ideals `J_x = (x, D_x)`, `J_y = (y, D_y)`, `J_z = (z, D_z)`. -/
noncomputable def Jx {R₀ : Type} [CommRing R₀] (t₀ : R₀) : Ideal (P3 R₀) :=
  Ideal.span {xVar, Dx t₀}

noncomputable def Jy {R₀ : Type} [CommRing R₀] (t₀ : R₀) : Ideal (P3 R₀) :=
  Ideal.span {yVar, Dy t₀}

noncomputable def Jz {R₀ : Type} [CommRing R₀] (t₀ : R₀) : Ideal (P3 R₀) :=
  Ideal.span {zVar, Dz t₀}

theorem cyc_map_Jx {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    Ideal.map (cyc R₀).toRingHom (Jx t₀) = Jy t₀ := by
  simp [Jx, Jy, Ideal.map_span]

theorem cyc_map_Jy {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    Ideal.map (cyc R₀).toRingHom (Jy t₀) = Jz t₀ := by
  simp [Jy, Jz, Ideal.map_span]

theorem cyc_map_Jz {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    Ideal.map (cyc R₀).toRingHom (Jz t₀) = Jx t₀ := by
  simp [Jz, Jx, Ideal.map_span]

theorem cyc_map_Jx_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) :
    Ideal.map (cyc R₀).toRingHom (Jx t₀ ^ n) = Jy t₀ ^ n := by
  rw [Ideal.map_pow, cyc_map_Jx]

theorem cyc_map_Jy_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) :
    Ideal.map (cyc R₀).toRingHom (Jy t₀ ^ n) = Jz t₀ ^ n := by
  rw [Ideal.map_pow, cyc_map_Jy]

theorem cyc_map_Jz_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) :
    Ideal.map (cyc R₀).toRingHom (Jz t₀ ^ n) = Jx t₀ ^ n := by
  rw [Ideal.map_pow, cyc_map_Jz]

theorem mem_Jy_pow_iff_symm_mem_Jx_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ)
    (f : P3 R₀) : f ∈ Jy t₀ ^ n ↔ (cyc R₀).symm f ∈ Jx t₀ ^ n := by
  rw [← cyc_map_Jx_pow]
  constructor
  · intro hf
    have hmap : Ideal.map (cyc R₀).symm.toRingHom (Ideal.map (cyc R₀).toRingHom (Jx t₀ ^ n)) =
        Jx t₀ ^ n := by
      rw [Ideal.map_map]
      have hid : (cyc R₀).symm.toRingHom.comp (cyc R₀).toRingHom = RingHom.id (P3 R₀) := by
        apply RingHom.ext
        intro g
        exact (cyc R₀).symm_apply_apply g
      rw [hid, Ideal.map_id]
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hf
  · intro hf
    have hmem := Ideal.mem_map_of_mem (cyc R₀).toRingHom hf
    simpa using hmem

theorem mem_Jz_pow_iff_symm_mem_Jy_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ)
    (f : P3 R₀) : f ∈ Jz t₀ ^ n ↔ (cyc R₀).symm f ∈ Jy t₀ ^ n := by
  rw [← cyc_map_Jy_pow]
  constructor
  · intro hf
    have hmap : Ideal.map (cyc R₀).symm.toRingHom (Ideal.map (cyc R₀).toRingHom (Jy t₀ ^ n)) =
        Jy t₀ ^ n := by
      rw [Ideal.map_map]
      have hid : (cyc R₀).symm.toRingHom.comp (cyc R₀).toRingHom = RingHom.id (P3 R₀) := by
        apply RingHom.ext
        intro g
        exact (cyc R₀).symm_apply_apply g
      rw [hid, Ideal.map_id]
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hf
  · intro hf
    have hmem := Ideal.mem_map_of_mem (cyc R₀).toRingHom hf
    simpa using hmem

/-!
## Part 3: Explicit `R₀`-linear normal-form projectors `nfX`, `nfY`, `nfZ`
-/

/-- Helper equivalence `MvPolynomial (Fin 1) R₀ ≃ₐ[R₀] Polynomial R₀`. -/
noncomputable def fin1Equiv (R₀ : Type) [CommRing R₀] :
    MvPolynomial (Fin 1) R₀ ≃ₐ[R₀] Polynomial R₀ :=
  (MvPolynomial.finSuccEquiv R₀ 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv R₀ (Fin 0)))

/-- Helper equivalence `MvPolynomial (Fin 2) R₀ ≃ₐ[R₀] Polynomial (Polynomial R₀)`. -/
noncomputable def fin2Equiv (R₀ : Type) [CommRing R₀] :
    MvPolynomial (Fin 2) R₀ ≃ₐ[R₀] Polynomial (Polynomial R₀) :=
  (MvPolynomial.finSuccEquiv R₀ 1).trans (Polynomial.mapAlgEquiv (fin1Equiv R₀))

/-- Equivalence `P3 R₀ ≃ₐ[R₀] ((R₀[z])[y])[x]` with outer `x`, middle `y`, inner `z`. -/
noncomputable def splitXYZ (R₀ : Type) [CommRing R₀] :
    P3 R₀ ≃ₐ[R₀] Polynomial (Polynomial (Polynomial R₀)) :=
  (MvPolynomial.finSuccEquiv R₀ 2).trans (Polynomial.mapAlgEquiv (fin2Equiv R₀))

@[simp]
theorem splitXYZ_C {R₀ : Type} [CommRing R₀] (r : R₀) :
    splitXYZ R₀ (MvPolynomial.C r) = Polynomial.C (Polynomial.C (Polynomial.C r)) := by
  have hc := (splitXYZ R₀).commutes r
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc

@[simp]
theorem splitXYZ_xVar {R₀ : Type} [CommRing R₀] :
    splitXYZ R₀ xVar = Polynomial.X := by
  simp [splitXYZ, xVar, MvPolynomial.finSuccEquiv_X_zero]

@[simp]
theorem splitXYZ_yVar {R₀ : Type} [CommRing R₀] :
    splitXYZ R₀ yVar = Polynomial.C Polynomial.X := by
  change Polynomial.mapAlgEquiv (fin2Equiv R₀)
      (MvPolynomial.finSuccEquiv R₀ 2 (MvPolynomial.X (0 : Fin 2).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [fin2Equiv, MvPolynomial.finSuccEquiv_X_zero]

@[simp]
theorem splitXYZ_zVar {R₀ : Type} [CommRing R₀] :
    splitXYZ R₀ zVar = Polynomial.C (Polynomial.C Polynomial.X) := by
  change Polynomial.mapAlgEquiv (fin2Equiv R₀)
      (MvPolynomial.finSuccEquiv R₀ 2 (MvPolynomial.X (1 : Fin 2).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp only [Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  congr 1
  change Polynomial.mapAlgEquiv (fin1Equiv R₀)
      (MvPolynomial.finSuccEquiv R₀ 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [fin1Equiv, MvPolynomial.finSuccEquiv_X_zero]

/-- Monic cubic polynomial `y^3 + t_0 * z^3` in `(R₀[z])[y]`. -/
noncomputable def dyMonic {R₀ : Type} [CommRing R₀] (t₀ : R₀) : Polynomial (Polynomial R₀) :=
  Polynomial.X ^ 3 + Polynomial.C (Polynomial.C t₀ * Polynomial.X ^ 3)

@[simp]
theorem splitXYZ_Dx {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    splitXYZ R₀ (Dx t₀) = Polynomial.C (dyMonic t₀) := by
  simp [Dx, dyMonic, map_add, map_mul, map_pow]

theorem dyMonic_monic {R₀ : Type} [CommRing R₀] (t₀ : R₀) : (dyMonic t₀).Monic := by
  unfold dyMonic
  exact Polynomial.monic_X_pow_add_C (Polynomial.C t₀ * Polynomial.X ^ 3) (by decide)

theorem dyMonic_pow_monic {R₀ : Type} [CommRing R₀] (t₀ : R₀) (k : ℕ) :
    ((dyMonic t₀) ^ k).Monic :=
  (dyMonic_monic t₀).pow k

theorem dyMonic_natDegree {R₀ : Type} [CommRing R₀] [Nontrivial R₀] (t₀ : R₀) :
    (dyMonic t₀).natDegree = 3 := by
  unfold dyMonic
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    decide

theorem dyMonic_pow_natDegree {R₀ : Type} [CommRing R₀] [Nontrivial R₀] (t₀ : R₀) (k : ℕ) :
    ((dyMonic t₀) ^ k).natDegree = 3 * k := by
  rw [(dyMonic_monic t₀).natDegree_pow, dyMonic_natDegree, mul_comm]

theorem dyMonic_pow_degree {R₀ : Type} [CommRing R₀] [Nontrivial R₀] (t₀ : R₀) (k : ℕ) :
    ((dyMonic t₀) ^ k).degree = (3 * k : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (dyMonic_pow_monic t₀ k).ne_zero, dyMonic_pow_natDegree]

private theorem fin3_finsupp_cons_eq (m : Fin 3 →₀ ℕ) :
    Finsupp.cons (m 0) (Finsupp.cons (m 1) (Finsupp.cons (m 2) (0 : Fin 0 →₀ ℕ))) = m := by
  ext i
  fin_cases i <;> rfl

private theorem fin3_weight_one (m : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) m = m 0 + m 1 + m 2 := by
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) m = m 0 + m 1 + m 2
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_apply]
  have hsum : ∑ i ∈ m.support, m i = ∑ i : Fin 3, m i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi
  rw [hsum, Fin.sum_univ_three]

private theorem fin3_weight_one_cons (α β γ : ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ)
      (Finsupp.cons α (Finsupp.cons β (Finsupp.cons γ (0 : Fin 0 →₀ ℕ)))) = α + β + γ := by
  rw [fin3_weight_one]
  rfl

private theorem poly_ext {S : Type*} [Semiring S] {p q : Polynomial S}
    (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem splitXYZ_coeff_coeff_coeff {R₀ : Type} [CommRing R₀] (f : P3 R₀) (α β γ : ℕ) :
    (((splitXYZ R₀ f).coeff α).coeff β).coeff γ =
      f.coeff (Finsupp.cons α (Finsupp.cons β (Finsupp.cons γ (0 : Fin 0 →₀ ℕ)))) := by
  have h1 : ∀ (p : MvPolynomial (Fin 1) R₀) (c : ℕ),
      (fin1Equiv R₀ p).coeff c = p.coeff (Finsupp.cons c (0 : Fin 0 →₀ ℕ)) := by
    intro p c
    simp only [fin1Equiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, Polynomial.coeff_map]
    change MvPolynomial.isEmptyAlgEquiv R₀ (Fin 0) ((MvPolynomial.finSuccEquiv R₀ 0 p).coeff c) = _
    have hempty : ∀ (q : MvPolynomial (Fin 0) R₀),
        MvPolynomial.isEmptyAlgEquiv R₀ (Fin 0) q = q.coeff 0 := by
      intro q
      rw [MvPolynomial.eq_C_of_isEmpty q]
      simp [MvPolynomial.coeff_C]
    rw [hempty, MvPolynomial.finSuccEquiv_coeff_coeff]
  have h2 : ∀ (q : MvPolynomial (Fin 2) R₀) (b c : ℕ),
      ((fin2Equiv R₀ q).coeff b).coeff c =
        q.coeff (Finsupp.cons b (Finsupp.cons c (0 : Fin 0 →₀ ℕ))) := by
    intro q b c
    simp only [fin2Equiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, Polynomial.coeff_map]
    change (fin1Equiv R₀ ((MvPolynomial.finSuccEquiv R₀ 1 q).coeff b)).coeff c = _
    rw [h1, MvPolynomial.finSuccEquiv_coeff_coeff]
  simp only [splitXYZ, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, Polynomial.coeff_map]
  change ((fin2Equiv R₀ ((MvPolynomial.finSuccEquiv R₀ 2 f).coeff α)).coeff β).coeff γ = _
  rw [h2, MvPolynomial.finSuccEquiv_coeff_coeff]

theorem splitXYZ_coeff_m {R₀ : Type} [CommRing R₀] (f : P3 R₀) (m : Fin 3 →₀ ℕ) :
    (((splitXYZ R₀ f).coeff (m 0)).coeff (m 1)).coeff (m 2) = f.coeff m := by
  rw [splitXYZ_coeff_coeff_coeff, fin3_finsupp_cons_eq]

theorem splitXYZ_monomial {R₀ : Type} [CommRing R₀] (m : Fin 3 →₀ ℕ) (c : R₀) :
    splitXYZ R₀ (MvPolynomial.monomial m c) =
      Polynomial.monomial (m 0) (Polynomial.monomial (m 1) (Polynomial.monomial (m 2) c)) := by
  apply poly_ext; intro α
  apply poly_ext; intro β
  apply poly_ext; intro γ
  rw [splitXYZ_coeff_coeff_coeff, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial_apply]
  by_cases h0 : m 0 = α
  · subst h0
    rw [ite_eq_left rfl, Polynomial.coeff_monomial_apply]
    by_cases h1 : m 1 = β
    · subst h1
      rw [ite_eq_left rfl, Polynomial.coeff_monomial_apply]
      by_cases h2 : m 2 = γ
      · subst h2
        rw [fin3_finsupp_cons_eq, ite_eq_left rfl, ite_eq_left rfl]
      · have hne : m ≠ Finsupp.cons (m 0) (Finsupp.cons (m 1) (Finsupp.cons γ (0 : Fin 0 →₀ ℕ))) := by
          intro heq
          exact h2 (congrArg (fun u : Fin 3 →₀ ℕ => u 2) heq)
        rw [ite_eq_right hne, ite_eq_right h2]
    · have hne : m ≠ Finsupp.cons (m 0) (Finsupp.cons β (Finsupp.cons γ (0 : Fin 0 →₀ ℕ))) := by
        intro heq
        exact h1 (congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq)
      rw [ite_eq_right hne, ite_eq_right h1, Polynomial.coeff_zero]
  · have hne : m ≠ Finsupp.cons α (Finsupp.cons β (Finsupp.cons γ (0 : Fin 0 →₀ ℕ))) := by
      intro heq
      exact h0 (congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq)
    rw [ite_eq_right hne, ite_eq_right h0, Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem splitXYZ_map {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁) (f : P3 R₀) :
    splitXYZ R₁ (MvPolynomial.map φ f) =
      Polynomial.map (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) (splitXYZ R₀ f) := by
  have hhom :
      (splitXYZ R₁).toRingHom.comp (MvPolynomial.map φ) =
        (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom φ))).comp
          (splitXYZ R₀).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      simp [splitXYZ_C]
    · intro i
      fin_cases i
      · change splitXYZ R₁ (MvPolynomial.map φ xVar) =
            Polynomial.map (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) (splitXYZ R₀ xVar)
        have hmx : MvPolynomial.map φ (xVar : P3 R₀) = xVar := MvPolynomial.map_X φ 0
        rw [hmx, splitXYZ_xVar, splitXYZ_xVar, Polynomial.map_X]
      · change splitXYZ R₁ (MvPolynomial.map φ yVar) =
            Polynomial.map (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) (splitXYZ R₀ yVar)
        have hmy : MvPolynomial.map φ (yVar : P3 R₀) = yVar := MvPolynomial.map_X φ 1
        rw [hmy, splitXYZ_yVar, splitXYZ_yVar, Polynomial.map_C, Polynomial.coe_mapRingHom,
          Polynomial.map_X]
      · change splitXYZ R₁ (MvPolynomial.map φ zVar) =
            Polynomial.map (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) (splitXYZ R₀ zVar)
        have hmz : MvPolynomial.map φ (zVar : P3 R₀) = zVar := MvPolynomial.map_X φ 2
        rw [hmz, splitXYZ_zVar, splitXYZ_zVar, Polynomial.map_C, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X]
  exact RingHom.congr_fun hhom f

private theorem C_mul_modByMonic {S : Type*} [CommRing S] (c : S) (p : Polynomial S)
    {q : Polynomial S} (hq : q.Monic) :
    Polynomial.modByMonic (Polynomial.C c * p) q =
      Polynomial.C c * Polynomial.modByMonic p q := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · refine (Polynomial.div_modByMonic_unique
      (Polynomial.C c * Polynomial.divByMonic p q)
      (Polynomial.C c * Polynomial.modByMonic p q) hq ⟨?_, ?_⟩).2
    · calc
        Polynomial.C c * Polynomial.modByMonic p q +
            q * (Polynomial.C c * Polynomial.divByMonic p q)
          = Polynomial.C c *
              (Polynomial.modByMonic p q + q * Polynomial.divByMonic p q) := by ring
        _ = Polynomial.C c * p := by rw [Polynomial.modByMonic_add_div]
    · have hdeg : (Polynomial.C c * Polynomial.modByMonic p q).degree ≤
          (Polynomial.modByMonic p q).degree :=
        (Polynomial.degree_mul_le _ _).trans (by
          have hC : (Polynomial.C c).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
          calc
            (Polynomial.C c).degree + (Polynomial.modByMonic p q).degree
              ≤ 0 + (Polynomial.modByMonic p q).degree :=
                by exact add_le_add hC le_rfl
            _ = (Polynomial.modByMonic p q).degree := zero_add _)
      exact hdeg.trans_lt (Polynomial.degree_modByMonic_lt p hq)

private theorem smul_modByMonic {R₀ : Type} [CommRing R₀] (r : R₀)
    (p : Polynomial (Polynomial R₀)) {q : Polynomial (Polynomial R₀)} (hq : q.Monic) :
    Polynomial.modByMonic (r • p) q = r • Polynomial.modByMonic p q := by
  have hsmul : ∀ u : Polynomial (Polynomial R₀),
      r • u = Polynomial.C (Polynomial.C r) * u := by
    intro u
    apply poly_ext; intro β
    apply poly_ext; intro γ
    simp [Polynomial.coeff_C_mul]
  rw [hsmul, hsmul, C_mul_modByMonic _ _ hq]

/-- Auxiliary `R₀`-linear normal-form operator on `((R₀[z])[y])[x]`. -/
private noncomputable def nfXAux {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) :
    Polynomial (Polynomial (Polynomial R₀)) →ₗ[R₀] Polynomial (Polynomial (Polynomial R₀)) where
  toFun P := ∑ α ∈ Finset.range n,
    Polynomial.monomial α (Polynomial.modByMonic (P.coeff α) ((dyMonic t₀) ^ (n - α)))
  map_add' P Q := by
    simp only [Polynomial.coeff_add, Polynomial.add_modByMonic, map_add, Finset.sum_add_distrib]
  map_smul' r P := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hcoeff : (r • P).coeff α = r • P.coeff α := by
      apply poly_ext; intro β
      apply poly_ext; intro γ
      simp
    rw [hcoeff, smul_modByMonic r (P.coeff α) (dyMonic_pow_monic t₀ (n - α)),
      Polynomial.smul_monomial]

private theorem nfXAux_coeff {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ)
    (P : Polynomial (Polynomial (Polynomial R₀))) (α : ℕ) :
    (nfXAux t₀ n P).coeff α =
      if α < n then Polynomial.modByMonic (P.coeff α) ((dyMonic t₀) ^ (n - α)) else 0 := by
  simp only [nfXAux, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial_apply]
  by_cases hα : α < n
  · rw [ite_eq_left hα, Finset.sum_eq_single α]
    · simp
    · intro b _ hba
      exact ite_eq_right hba
    · intro hnot
      exact absurd (Finset.mem_range.mpr hα) hnot
  · rw [ite_eq_right hα]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ α := by
      intro h
      exact hα (h ▸ Finset.mem_range.mp hb)
    exact ite_eq_right hne

/-- Explicit `R₀`-linear normal-form projector modulo `J_x ^ n`. -/
noncomputable def nfX {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) : P3 R₀ →ₗ[R₀] P3 R₀ :=
  (splitXYZ R₀).symm.toLinearMap.comp ((nfXAux t₀ n).comp (splitXYZ R₀).toLinearMap)

/-- Explicit `R₀`-linear normal-form projector modulo `J_y ^ n`. -/
noncomputable def nfY {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) : P3 R₀ →ₗ[R₀] P3 R₀ :=
  (cyc R₀).toLinearMap.comp ((nfX t₀ n).comp (cyc R₀).symm.toLinearMap)

/-- Explicit `R₀`-linear normal-form projector modulo `J_z ^ n`. -/
noncomputable def nfZ {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) : P3 R₀ →ₗ[R₀] P3 R₀ :=
  (cyc R₀).toLinearMap.comp ((nfY t₀ n).comp (cyc R₀).symm.toLinearMap)

theorem nfY_apply {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    nfY t₀ n f = cyc R₀ (nfX t₀ n ((cyc R₀).symm f)) := rfl

theorem nfZ_apply {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    nfZ t₀ n f = cyc R₀ (nfY t₀ n ((cyc R₀).symm f)) := rfl

theorem splitXYZ_nfX_coeff {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) (α : ℕ) :
    (splitXYZ R₀ (nfX t₀ n f)).coeff α =
      if α < n then Polynomial.modByMonic ((splitXYZ R₀ f).coeff α) ((dyMonic t₀) ^ (n - α))
      else 0 := by
  simp only [nfX, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
  exact nfXAux_coeff t₀ n (splitXYZ R₀ f) α

theorem sub_nfX_mem_Jx_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    f - nfX t₀ n f ∈ Jx t₀ ^ n := by
  set P := splitXYZ R₀ f
  set Q := splitXYZ R₀ (nfX t₀ n f)
  set N := max n (P.natDegree + 1)
  have hP : P = ∑ α ∈ Finset.range N, Polynomial.monomial α (P.coeff α) :=
    P.as_sum_range' N (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right n _))
  have hQ : Q = ∑ α ∈ Finset.range N, Polynomial.monomial α (Q.coeff α) := by
    have hdeg : ∀ α, N ≤ α → Q.coeff α = 0 := by
      intro α hα
      have hge : ¬ α < n := not_lt.mpr ((le_max_left n _).trans hα)
      simp [Q, splitXYZ_nfX_coeff, hge]
    apply poly_ext; intro α
    rw [Polynomial.finsetSum_coeff]
    by_cases hα : α < N
    · rw [Finset.sum_eq_single α]
      · simp
      · intro b _ hba
        simp [hba]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hα) hnot
    · rw [hdeg α (not_lt.mp hα)]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ α := fun h => hα (h ▸ Finset.mem_range.mp hb)
      simp [hne]
  have hdiff : f - nfX t₀ n f =
      ∑ α ∈ Finset.range N, (splitXYZ R₀).symm (Polynomial.monomial α (P.coeff α - Q.coeff α)) := by
    apply (splitXYZ R₀).injective
    rw [map_sub, map_sum]
    simp only [AlgEquiv.apply_symm_apply]
    change P - Q = ∑ α ∈ Finset.range N, Polynomial.monomial α (P.coeff α - Q.coeff α)
    conv_lhs => rw [hP, hQ]
    simp_rw [map_sub]
    rw [Finset.sum_sub_distrib]
  rw [hdiff]
  refine Ideal.sum_mem _ fun α _ => ?_
  have hxmem : xVar ∈ Jx t₀ := Ideal.subset_span (by simp)
  have hdxmem : Dx t₀ ∈ Jx t₀ := Ideal.subset_span (by simp)
  have hmon : ∀ (k : ℕ) (r : Polynomial (Polynomial R₀)),
      (splitXYZ R₀).symm (Polynomial.monomial k r) =
        xVar ^ k * (splitXYZ R₀).symm (Polynomial.C r) := by
    intro k r
    apply (splitXYZ R₀).injective
    simp [map_mul, map_pow, Polynomial.C_mul_X_pow_eq_monomial]
  by_cases hα : α < n
  · have hsub : P.coeff α - Q.coeff α =
        (dyMonic t₀) ^ (n - α) *
          Polynomial.divByMonic (P.coeff α) ((dyMonic t₀) ^ (n - α)) := by
      have hqα : Q.coeff α = Polynomial.modByMonic (P.coeff α) ((dyMonic t₀) ^ (n - α)) := by
        simp [Q, P, splitXYZ_nfX_coeff, hα]
      rw [hqα]
      exact (eq_sub_iff_add_eq'.mpr (Polynomial.modByMonic_add_div _ _)).symm
    rw [hmon, hsub, map_mul, map_mul]
    have hdy : (splitXYZ R₀).symm (Polynomial.C ((dyMonic t₀) ^ (n - α))) = Dx t₀ ^ (n - α) := by
      apply (splitXYZ R₀).injective
      simp [map_pow, splitXYZ_Dx]
    rw [hdy, ← mul_assoc]
    have hpow : xVar ^ α * Dx t₀ ^ (n - α) ∈ Jx t₀ ^ n := by
      have h1 : xVar ^ α ∈ Jx t₀ ^ α := Ideal.pow_mem_pow hxmem α
      have h2 : Dx t₀ ^ (n - α) ∈ Jx t₀ ^ (n - α) := Ideal.pow_mem_pow hdxmem (n - α)
      have h3 : xVar ^ α * Dx t₀ ^ (n - α) ∈ Jx t₀ ^ α * Jx t₀ ^ (n - α) :=
        Ideal.mul_mem_mul h1 h2
      rwa [← pow_add, Nat.add_sub_of_le (le_of_lt hα)] at h3
    exact Ideal.mul_mem_right _ _ hpow
  · have hqα : Q.coeff α = 0 := by
      simp [Q, splitXYZ_nfX_coeff, hα]
    rw [hqα, sub_zero, hmon]
    have hle : n ≤ α := not_lt.mp hα
    have hpow : xVar ^ α ∈ Jx t₀ ^ n := by
      rw [← Nat.add_sub_of_le hle, pow_add]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxmem n)
    exact Ideal.mul_mem_right _ _ hpow

private noncomputable def kerIdeal {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) : Ideal (P3 R₀) :=
  { carrier := {f | ∀ α < n, (dyMonic t₀) ^ (n - α) ∣ (splitXYZ R₀ f).coeff α},
    zero_mem' := fun α _ => by simp, add_mem' := fun {f g} hf hg α hα => by
      rw [map_add, Polynomial.coeff_add]
      exact dvd_add (hf α hα) (hg α hα),
    smul_mem' := fun g {f} hf α hα => by
      rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
      refine Finset.dvd_sum fun p hp => ?_
      have hsum : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
      have hp2 : p.2 < n := by omega
      have hle : n - α ≤ n - p.2 := by omega
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans (hf p.2 hp2)) _ }

private theorem kerIdeal_mul_le {R₀ : Type} [CommRing R₀] (t₀ : R₀) (a b : ℕ) :
    kerIdeal t₀ a * kerIdeal t₀ b ≤ kerIdeal t₀ (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg α hα
  rw [map_mul, Polynomial.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  have hsum : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < a
  · by_cases h2 : p.2 < b
    · have hadd : a + b - α = (a - p.1) + (b - p.2) := by omega
      rw [hadd, pow_add]
      exact mul_dvd_mul (hf p.1 h1) (hg p.2 h2)
    · have hle : a + b - α ≤ a - p.1 := by omega
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hle).trans (hf p.1 h1)) _
  · have h2 : p.2 < b := by omega
    have hle : a + b - α ≤ b - p.2 := by omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans (hg p.2 h2)) _

private theorem Jx_le_kerIdeal_one {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    Jx t₀ ≤ kerIdeal t₀ 1 := by
  rw [Jx, Ideal.span_le]
  intro g hg
  rcases hg with rfl | rfl
  · intro α hα
    have hα0 : α = 0 := Nat.lt_one_iff.mp hα
    subst hα0
    simp
  · intro α hα
    have hα0 : α = 0 := Nat.lt_one_iff.mp hα
    subst hα0
    simp

private theorem Jx_pow_le_kerIdeal {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) :
    Jx t₀ ^ n ≤ kerIdeal t₀ n := by
  induction n with
  | zero =>
    intro f _ α hα
    exact absurd hα (Nat.not_lt_zero α)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (Jx_le_kerIdeal_one t₀)).trans (kerIdeal_mul_le t₀ n 1)

theorem mem_Jx_pow_iff_nfX_eq_zero {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    f ∈ Jx t₀ ^ n ↔ nfX t₀ n f = 0 := by
  constructor
  · intro hf
    have hker : f ∈ kerIdeal t₀ n := Jx_pow_le_kerIdeal t₀ n hf
    apply (splitXYZ R₀).injective
    rw [map_zero]
    apply poly_ext; intro α
    rw [splitXYZ_nfX_coeff, Polynomial.coeff_zero]
    split_ifs with hα
    · exact (Polynomial.modByMonic_eq_zero_iff_dvd (dyMonic_pow_monic t₀ (n - α))).mpr (hker α hα)
    · rfl
  · intro hzero
    have hmem := sub_nfX_mem_Jx_pow t₀ n f
    rwa [hzero, sub_zero] at hmem

theorem nfX_support_subset {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (nfX t₀ n f).support) :
    m 0 < n ∧ m 1 < 3 * (n - m 0) := by
  have hne : (nfX t₀ n f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [← splitXYZ_coeff_m] at hne
  have h0 : m 0 < n := by
    by_contra hge
    rw [splitXYZ_nfX_coeff, ite_eq_right hge] at hne
    simp at hne
  refine ⟨h0, ?_⟩
  have hnt : Nontrivial R₀ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (Subsingleton.elim _ _)
  have hcoeff_ne : ((splitXYZ R₀ (nfX t₀ n f)).coeff (m 0)).coeff (m 1) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.coeff_zero] at hne
    exact hne rfl
  have hdeg_le : (m 1 : WithBot ℕ) ≤ ((splitXYZ R₀ (nfX t₀ n f)).coeff (m 0)).degree :=
    Polynomial.le_degree_of_ne_zero hcoeff_ne
  have hdeg_lt : ((splitXYZ R₀ (nfX t₀ n f)).coeff (m 0)).degree <
      ((dyMonic t₀) ^ (n - m 0)).degree := by
    rw [splitXYZ_nfX_coeff, ite_eq_left h0]
    exact Polynomial.degree_modByMonic_lt _ (dyMonic_pow_monic t₀ (n - m 0))
  have hlt : (m 1 : WithBot ℕ) < (3 * (n - m 0) : ℕ) := by
    rw [← dyMonic_pow_degree t₀ (n - m 0)]
    exact lt_of_le_of_lt hdeg_le hdeg_lt
  exact WithBot.coe_lt_coe.mp hlt

theorem nfX_monomial_of_lt {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (m : Fin 3 →₀ ℕ)
    (h0 : m 0 < n) (h1 : m 1 < 3 * (n - m 0)) (c : R₀) :
    nfX t₀ n (MvPolynomial.monomial m c) = MvPolynomial.monomial m c := by
  rcases subsingleton_or_nontrivial R₀ with _ | _
  · exact Subsingleton.elim _ _
  · apply (splitXYZ R₀).injective
    apply poly_ext; intro α
    rw [splitXYZ_nfX_coeff, splitXYZ_monomial, Polynomial.coeff_monomial_apply]
    by_cases hα : m 0 = α
    · subst hα
      rw [ite_eq_left h0, ite_eq_left rfl]
      rw [Polynomial.modByMonic_eq_self_iff (dyMonic_pow_monic t₀ (n - m 0)),
        dyMonic_pow_degree]
      exact (Polynomial.degree_monomial_le (m 1) _).trans_lt (WithBot.coe_lt_coe.mpr h1)
    · rw [ite_eq_right hα]
      split_ifs
      · exact Polynomial.zero_modByMonic _
      · rfl

theorem nfX_idempotent {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    nfX t₀ n (nfX t₀ n f) = nfX t₀ n f := by
  conv_lhs => rw [(nfX t₀ n f).as_sum]
  rw [map_sum]
  conv_rhs => rw [(nfX t₀ n f).as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨h0, h1⟩ := nfX_support_subset t₀ n f hm
  exact nfX_monomial_of_lt t₀ n m h0 h1 _

private def IsYZHomog {R₀ : Type} [CommRing R₀] (d : ℕ) (p : Polynomial (Polynomial R₀)) : Prop :=
  ∀ β γ : ℕ, (p.coeff β).coeff γ ≠ 0 → β + γ = d

private theorem isYZHomog_zero {R₀ : Type} [CommRing R₀] (d : ℕ) :
    IsYZHomog d (0 : Polynomial (Polynomial R₀)) := by
  intro β γ h
  simp at h

private theorem isYZHomog_sub {R₀ : Type} [CommRing R₀] {d : ℕ}
    {p q : Polynomial (Polynomial R₀)} (hp : IsYZHomog d p) (hq : IsYZHomog d q) :
    IsYZHomog d (p - q) := by
  intro β γ h
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at h
  by_cases hp0 : (p.coeff β).coeff γ = 0
  · rw [hp0, zero_sub, neg_ne_zero] at h
    exact hq β γ h
  · exact hp β γ hp0

private theorem isYZHomog_mul {R₀ : Type} [CommRing R₀] {d₁ d₂ : ℕ}
    {p q : Polynomial (Polynomial R₀)} (hp : IsYZHomog d₁ p) (hq : IsYZHomog d₂ q) :
    IsYZHomog (d₁ + d₂) (p * q) := by
  intro β γ h
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at h
  obtain ⟨⟨b₁, b₂⟩, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hb_sum : b₁ + b₂ = β := Finset.mem_antidiagonal.mp hb
  rw [Polynomial.coeff_mul] at hne
  obtain ⟨⟨c₁, c₂⟩, hc, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hc_sum : c₁ + c₂ = γ := Finset.mem_antidiagonal.mp hc
  have h1 : b₁ + c₁ = d₁ := hp b₁ c₁ (left_ne_zero_of_mul hcne)
  have h2 : b₂ + c₂ = d₂ := hq b₂ c₂ (right_ne_zero_of_mul hcne)
  omega

private theorem isYZHomog_pow {R₀ : Type} [CommRing R₀] {d : ℕ}
    {p : Polynomial (Polynomial R₀)} (hp : IsYZHomog d p) (k : ℕ) :
    IsYZHomog (d * k) (p ^ k) := by
  induction k with
  | zero =>
    intro β γ h
    simp only [pow_zero, mul_zero] at h ⊢
    by_cases hβ : β = 0
    · subst hβ
      by_cases hγ : γ = 0
      · subst hγ; rfl
      · simp [Polynomial.coeff_one, hγ] at h
    · simp [Polynomial.coeff_one, hβ] at h
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact isYZHomog_mul ih hp

private theorem isYZHomog_dyMonic {R₀ : Type} [CommRing R₀] (t₀ : R₀) :
    IsYZHomog 3 (dyMonic t₀) := by
  intro β γ h
  unfold dyMonic at h
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_add] at h
  by_cases hβ3 : β = 3
  · subst hβ3
    simp only [ite_true, show (3 : ℕ) ≠ 0 by decide, ite_false,
      Polynomial.coeff_zero, add_zero] at h
    by_cases hγ0 : γ = 0
    · omega
    · simp [Polynomial.coeff_one, hγ0] at h
  · simp only [hβ3, ite_false, Polynomial.coeff_zero, zero_add] at h
    by_cases hβ0 : β = 0
    · subst hβ0
      simp only [ite_true, Polynomial.coeff_C_mul_X_pow] at h
      by_cases hγ3 : γ = 3
      · omega
      · simp [hγ3] at h
    · simp [hβ0] at h

private theorem isYZHomog_modByMonic_dyMonic_pow {R₀ : Type} [CommRing R₀]
    (t₀ : R₀) (k m : ℕ) :
    ∀ (N : ℕ) (p : Polynomial (Polynomial R₀)),
      p.natDegree ≤ N → IsYZHomog m p →
      IsYZHomog m (Polynomial.modByMonic p ((dyMonic t₀) ^ k)) := by
  intro N
  induction N with
  | zero =>
    intro p hdeg hp
    rcases subsingleton_or_nontrivial R₀ with _ | _
    · intro β γ h
      exact absurd (Subsingleton.elim _ _) h
    · by_cases hk : k = 0
      · subst hk
        simp only [pow_zero, Polynomial.modByMonic_one]
        exact isYZHomog_zero m
      · have hlt : p.degree < ((dyMonic t₀) ^ k).degree := by
          rw [dyMonic_pow_degree]
          have hple : p.degree ≤ (p.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
          have h0 : p.natDegree < 3 * k := by omega
          exact lt_of_le_of_lt hple (WithBot.coe_lt_coe.mpr h0)
        rw [(Polynomial.modByMonic_eq_self_iff (dyMonic_pow_monic t₀ k)).mpr hlt]
        exact hp
  | succ N ih =>
    intro p hdeg hp
    rcases subsingleton_or_nontrivial R₀ with _ | _
    · intro β γ h
      exact absurd (Subsingleton.elim _ _) h
    · by_cases hp0 : p = 0
      · subst hp0
        rw [Polynomial.zero_modByMonic]
        exact isYZHomog_zero m
      · set q := (dyMonic t₀) ^ k
        have hq : q.Monic := dyMonic_pow_monic t₀ k
        have hqdeg : q.natDegree = 3 * k := dyMonic_pow_natDegree t₀ k
        by_cases hlt : p.natDegree < 3 * k
        · have hdeglt : p.degree < q.degree := by
            rw [Polynomial.degree_eq_natDegree hp0, dyMonic_pow_degree]
            exact WithBot.coe_lt_coe.mpr hlt
          rw [(Polynomial.modByMonic_eq_self_iff hq).mpr hdeglt]
          exact hp
        · have hge : 3 * k ≤ p.natDegree := not_lt.mp hlt
          set s := Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree)
          set r := p - q * s
          have hmod_eq : Polynomial.modByMonic p q = Polynomial.modByMonic r q := by
            refine Polynomial.modByMonic_eq_of_dvd_sub hq ?_
            refine ⟨s, ?_⟩
            simp [r]
          rw [hmod_eq]
          have hq_le_p : q.degree ≤ p.degree := by
            rw [Polynomial.degree_eq_natDegree hp0, dyMonic_pow_degree]
            exact WithBot.coe_le_coe.mpr hge
          have hr_deg_lt : r.degree < p.degree :=
            Polynomial.div_wf_lemma ⟨hq_le_p, hp0⟩ hq
          have hr_hom : IsYZHomog m r := by
            have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
            have hm_ge : 3 * k ≤ m := by
              have hne : ∃ γ, (p.coeff p.natDegree).coeff γ ≠ 0 := by
                by_contra hall
                push Not at hall
                apply hlc_ne
                ext γ
                exact hall γ
              obtain ⟨γ, hγ⟩ := hne
              have heq := hp p.natDegree γ hγ
              omega
            have hs_hom : IsYZHomog (m - 3 * k) s := by
              intro β γ h
              simp only [s, Polynomial.coeff_C_mul_X_pow] at h
              split_ifs at h with hβ
              · have heq := hp p.natDegree γ h
                omega
              · simp at h
            have hqs_hom : IsYZHomog m (q * s) := by
              have h1 := isYZHomog_mul (isYZHomog_pow (isYZHomog_dyMonic t₀) k) hs_hom
              rwa [Nat.add_sub_of_le hm_ge] at h1
            exact isYZHomog_sub hp hqs_hom
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.zero_modByMonic]
            exact isYZHomog_zero m
          · have hr_nat_lt : r.natDegree < p.natDegree :=
              Polynomial.natDegree_lt_natDegree hr0 hr_deg_lt
            exact ih r (by omega) hr_hom

theorem nfX_isHomogeneous {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n d : ℕ) {f : P3 R₀}
    (hf : f.IsHomogeneous d) : (nfX t₀ n f).IsHomogeneous d := by
  intro m hm
  have hne : (nfX t₀ n f).coeff m ≠ 0 := hm
  rw [← splitXYZ_coeff_m, splitXYZ_nfX_coeff] at hne
  split_ifs at hne with h0
  · have hα_le : m 0 ≤ d := by
      by_contra hgt
      have hzero : (splitXYZ R₀ f).coeff (m 0) = 0 := by
        apply poly_ext; intro β
        apply poly_ext; intro γ
        rw [Polynomial.coeff_zero, Polynomial.coeff_zero, splitXYZ_coeff_coeff_coeff]
        by_contra hc
        have hdeg := hf hc
        rw [fin3_weight_one_cons] at hdeg
        omega
      rw [hzero, Polynomial.zero_modByMonic] at hne
      simp at hne
    have hcoeff_hom : IsYZHomog (d - m 0) ((splitXYZ R₀ f).coeff (m 0)) := by
      intro β γ hc
      rw [splitXYZ_coeff_coeff_coeff] at hc
      have hdeg := hf hc
      rw [fin3_weight_one_cons] at hdeg
      omega
    have hmod_hom := isYZHomog_modByMonic_dyMonic_pow t₀ (n - m 0) (d - m 0)
      ((splitXYZ R₀ f).coeff (m 0)).natDegree ((splitXYZ R₀ f).coeff (m 0)) le_rfl hcoeff_hom
    have h12 : m 1 + m 2 = d - m 0 := hmod_hom (m 1) (m 2) hne
    rw [fin3_weight_one]
    omega
  · simp at hne

theorem map_nfX {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁)
    (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    MvPolynomial.map φ (nfX t₀ n f) = nfX (φ t₀) n (MvPolynomial.map φ f) := by
  apply (splitXYZ R₁).injective
  apply poly_ext; intro α
  rw [splitXYZ_map, Polynomial.coeff_map, splitXYZ_nfX_coeff, splitXYZ_nfX_coeff,
    splitXYZ_map, Polynomial.coeff_map]
  split_ifs with hα
  · have hdy : Polynomial.map (Polynomial.mapRingHom φ) ((dyMonic t₀) ^ (n - α)) =
        (dyMonic (φ t₀)) ^ (n - α) := by
      simp [dyMonic, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul]
    rw [Polynomial.coe_mapRingHom,
      Polynomial.map_modByMonic (Polynomial.mapRingHom φ) (dyMonic_pow_monic t₀ (n - α)),
      hdy]
  · simp

private theorem coeff_modByMonic_X_pow {S : Type*} [CommRing S] (p : Polynomial S) (k β : ℕ) :
    (Polynomial.modByMonic p (Polynomial.X ^ k)).coeff β = if β < k then p.coeff β else 0 := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · set r : Polynomial S := ∑ i ∈ Finset.range k, Polynomial.monomial i (p.coeff i)
    have hr_coeff : ∀ j, r.coeff j = if j < k then p.coeff j else 0 := by
      intro j
      simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      by_cases hj : j < k
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; exact ite_eq_right hbj
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : b ≠ j := fun h => hj (h ▸ Finset.mem_range.mp hb)
        exact ite_eq_right hne
    have hdvd : Polynomial.X ^ k ∣ p - r := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, hr_coeff d, ite_eq_left hd, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hdeg_r : r.degree < (Polynomial.X ^ k : Polynomial S).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [hr_coeff j, ite_eq_right (not_lt.mpr hj)]
    have hmod : Polynomial.modByMonic p (Polynomial.X ^ k) = r :=
      (Polynomial.div_modByMonic_unique q r (Polynomial.monic_X_pow k)
        ⟨by rw [← hq]; ring, hdeg_r⟩).2
    rw [hmod, hr_coeff]

theorem nfX_zero_coeff_ring {R₀ : Type} [CommRing R₀] (n : ℕ) (f : P3 R₀) (m : Fin 3 →₀ ℕ) :
    (nfX (0 : R₀) n f).coeff m =
      if m 0 < n ∧ m 1 < 3 * (n - m 0) then f.coeff m else 0 := by
  rw [← splitXYZ_coeff_m, splitXYZ_nfX_coeff]
  by_cases h0 : m 0 < n
  · rw [ite_eq_left h0]
    have hdy0 : (dyMonic (0 : R₀)) ^ (n - m 0) = Polynomial.X ^ (3 * (n - m 0)) := by
      simp [dyMonic, ← pow_mul]
    rw [hdy0, coeff_modByMonic_X_pow]
    by_cases h1 : m 1 < 3 * (n - m 0)
    · rw [ite_eq_left h1, ite_eq_left ⟨h0, h1⟩, splitXYZ_coeff_m]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2), Polynomial.coeff_zero]
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1)]
    simp

theorem nfX_zero_coeff (n : ℕ) (f : P3 (ZMod 2)) (m : Fin 3 →₀ ℕ) :
    (nfX (0 : ZMod 2) n f).coeff m =
      if m 0 < n ∧ m 1 < 3 * (n - m 0) then f.coeff m else 0 :=
  nfX_zero_coeff_ring n f m

theorem nfX_mul_zVar_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n k : ℕ) (f : P3 R₀) :
    nfX t₀ n (zVar ^ k * f) = zVar ^ k * nfX t₀ n f := by
  have hz : splitXYZ R₀ (zVar ^ k) = Polynomial.C (Polynomial.C (Polynomial.X ^ k)) := by
    rw [map_pow, splitXYZ_zVar, ← Polynomial.C_pow, ← Polynomial.C_pow]
  apply (splitXYZ R₀).injective
  apply poly_ext; intro α
  simp only [splitXYZ_nfX_coeff, map_mul, hz, Polynomial.coeff_C_mul]
  split_ifs with hα
  · exact C_mul_modByMonic _ _ (dyMonic_pow_monic t₀ (n - α))
  · simp

/-!
### Cyclic counterparts for `nfY` and `nfZ`
-/

theorem sub_nfY_mem_Jy_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    f - nfY t₀ n f ∈ Jy t₀ ^ n := by
  rw [mem_Jy_pow_iff_symm_mem_Jx_pow, map_sub, nfY_apply, AlgEquiv.symm_apply_apply]
  exact sub_nfX_mem_Jx_pow t₀ n ((cyc R₀).symm f)

theorem sub_nfZ_mem_Jz_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    f - nfZ t₀ n f ∈ Jz t₀ ^ n := by
  rw [mem_Jz_pow_iff_symm_mem_Jy_pow, map_sub, nfZ_apply, AlgEquiv.symm_apply_apply]
  exact sub_nfY_mem_Jy_pow t₀ n ((cyc R₀).symm f)

theorem mem_Jy_pow_iff_nfY_eq_zero {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    f ∈ Jy t₀ ^ n ↔ nfY t₀ n f = 0 := by
  rw [mem_Jy_pow_iff_symm_mem_Jx_pow, mem_Jx_pow_iff_nfX_eq_zero, nfY_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => (cyc R₀).injective (by simpa using h)⟩

theorem mem_Jz_pow_iff_nfZ_eq_zero {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    f ∈ Jz t₀ ^ n ↔ nfZ t₀ n f = 0 := by
  rw [mem_Jz_pow_iff_symm_mem_Jy_pow, mem_Jy_pow_iff_nfY_eq_zero, nfZ_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => (cyc R₀).injective (by simpa using h)⟩

theorem nfY_isHomogeneous {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n d : ℕ) {f : P3 R₀}
    (hf : f.IsHomogeneous d) : (nfY t₀ n f).IsHomogeneous d := by
  rw [nfY_apply]
  exact cyc_isHomogeneous (nfX_isHomogeneous t₀ n d (cyc_symm_isHomogeneous hf))

theorem nfZ_isHomogeneous {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n d : ℕ) {f : P3 R₀}
    (hf : f.IsHomogeneous d) : (nfZ t₀ n f).IsHomogeneous d := by
  rw [nfZ_apply]
  exact cyc_isHomogeneous (nfY_isHomogeneous t₀ n d (cyc_symm_isHomogeneous hf))

theorem map_nfY {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁)
    (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    MvPolynomial.map φ (nfY t₀ n f) = nfY (φ t₀) n (MvPolynomial.map φ f) := by
  simp only [nfY_apply, cyc_map, map_nfX, cyc_symm_map]

theorem map_nfZ {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (φ : R₀ →+* R₁)
    (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    MvPolynomial.map φ (nfZ t₀ n f) = nfZ (φ t₀) n (MvPolynomial.map φ f) := by
  simp only [nfZ_apply, cyc_map, map_nfY, cyc_symm_map]

theorem nfY_support_subset {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (nfY t₀ n f).support) :
    m 1 < n ∧ m 2 < 3 * (n - m 1) := by
  have hm' : m.mapDomain fin3Cycle.symm ∈ (nfX t₀ n ((cyc R₀).symm f)).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rwa [nfY_apply, coeff_cyc] at hm
  have h := nfX_support_subset t₀ n ((cyc R₀).symm f) hm'
  simpa using h

theorem nfZ_support_subset {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (nfZ t₀ n f).support) :
    m 2 < n ∧ m 0 < 3 * (n - m 2) := by
  have hm' : m.mapDomain fin3Cycle.symm ∈ (nfY t₀ n ((cyc R₀).symm f)).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rwa [nfZ_apply, coeff_cyc] at hm
  have h := nfY_support_subset t₀ n ((cyc R₀).symm f) hm'
  simpa using h

theorem nfY_monomial_of_lt {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (m : Fin 3 →₀ ℕ)
    (h1 : m 1 < n) (h2 : m 2 < 3 * (n - m 1)) (c : R₀) :
    nfY t₀ n (MvPolynomial.monomial m c) = MvPolynomial.monomial m c := by
  rw [nfY_apply]
  have hsymm : (cyc R₀).symm (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m.mapDomain fin3Cycle.symm) c := by
    simp [cyc, MvPolynomial.rename_monomial]
  rw [hsymm, nfX_monomial_of_lt t₀ n (m.mapDomain fin3Cycle.symm) (by simpa using h1)
    (by simpa using h2) c, ← hsymm, AlgEquiv.apply_symm_apply]

theorem nfZ_monomial_of_lt {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (m : Fin 3 →₀ ℕ)
    (h2 : m 2 < n) (h0 : m 0 < 3 * (n - m 2)) (c : R₀) :
    nfZ t₀ n (MvPolynomial.monomial m c) = MvPolynomial.monomial m c := by
  rw [nfZ_apply]
  have hsymm : (cyc R₀).symm (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m.mapDomain fin3Cycle.symm) c := by
    simp [cyc, MvPolynomial.rename_monomial]
  rw [hsymm, nfY_monomial_of_lt t₀ n (m.mapDomain fin3Cycle.symm) (by simpa using h2)
    (by simpa using h0) c, ← hsymm, AlgEquiv.apply_symm_apply]

theorem nfY_idempotent {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    nfY t₀ n (nfY t₀ n f) = nfY t₀ n f := by
  simp only [nfY_apply, AlgEquiv.symm_apply_apply, nfX_idempotent]

theorem nfZ_idempotent {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n : ℕ) (f : P3 R₀) :
    nfZ t₀ n (nfZ t₀ n f) = nfZ t₀ n f := by
  simp only [nfZ_apply, AlgEquiv.symm_apply_apply, nfY_idempotent]

theorem nfY_zero_coeff (n : ℕ) (f : P3 (ZMod 2)) (m : Fin 3 →₀ ℕ) :
    (nfY (0 : ZMod 2) n f).coeff m =
      if m 1 < n ∧ m 2 < 3 * (n - m 1) then f.coeff m else 0 := by
  rw [nfY_apply, coeff_cyc, nfX_zero_coeff, coeff_cyc_symm]
  simp [mapDomain_fin3Cycle_symm_cancel]

theorem nfZ_zero_coeff (n : ℕ) (f : P3 (ZMod 2)) (m : Fin 3 →₀ ℕ) :
    (nfZ (0 : ZMod 2) n f).coeff m =
      if m 2 < n ∧ m 0 < 3 * (n - m 2) then f.coeff m else 0 := by
  rw [nfZ_apply, coeff_cyc, nfY_zero_coeff, coeff_cyc_symm]
  simp [mapDomain_fin3Cycle_symm_cancel]

theorem nfY_mul_xVar_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n k : ℕ) (f : P3 R₀) :
    nfY t₀ n (xVar ^ k * f) = xVar ^ k * nfY t₀ n f := by
  simp only [nfY_apply, map_mul, map_pow, cyc_symm_xVar, nfX_mul_zVar_pow, cyc_zVar]

theorem nfZ_mul_yVar_pow {R₀ : Type} [CommRing R₀] (t₀ : R₀) (n k : ℕ) (f : P3 R₀) :
    nfZ t₀ n (yVar ^ k * f) = yVar ^ k * nfZ t₀ n f := by
  simp only [nfZ_apply, map_mul, map_pow, cyc_symm_yVar, nfY_mul_xVar_pow, cyc_xVar]

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
