import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M017
import Conjectures.Erdos.MerelAllDimensions.M025

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Valuation.Place.Conjugate
section
theorem Ideal.exists_forall_smul_mem {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {𝔞 𝔭 : Ideal B} [𝔭.IsPrime]
    (le : ∀ a ∈ 𝔞, (∀ g : G, g • a = a) → a ∈ 𝔭) : ∃ g : G, ∀ b ∈ 𝔞, g • b ∈ 𝔭 := by
  let A := FixedPoints.subalgebra ℤ B G
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun b ↦ (locallyConstant b).range_finite
  let f := algebraMap B (AlgebraicClosure 𝔭.ResidueField)
  have zero_iff {b} : f b = 0 ↔ b ∈ 𝔭 :=
    (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero
  obtain ⟨f', agree⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := B ⧸ 𝔞)
    (f.comp (algebraMap A B)) fun a ha ↦ zero_iff.2 (le a (Ideal.Quotient.eq_zero_iff_mem.1 ha) a.2)
  obtain ⟨g, conjugate : ∀ b, f' (Ideal.Quotient.mk 𝔞 b) = f (g • b)⟩ :=
    RingHom.exists_eq_comp_smul_of_eqOn_invariants (f := f) (f' := f'.comp (Ideal.Quotient.mk 𝔞))
      locallyConstant fun a fixed ↦ congr($agree ⟨a, fixed⟩)
  refine ⟨g, fun b hb ↦ zero_iff.1 ?_⟩
  rw [← conjugate, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
namespace ValuationSubring
variable {E L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra E Ω] [IsAlgClosed Ω]
  {O : ValuationSubring Ω} {O' : ValuationSubring L}
section
open FunctionField MulSemiringAction
variable {K G : Type*} [Field K] [Algebra E K] [Group G] [MulSemiringAction G K]
  [SMulCommClass G E K] [Algebra.IsInvariant E K G] {A : ValuationSubring E}
instance : Algebra.IsInvariant A (integralClosure A K) G := .integralClosure E
theorem exists_comap_toRingHom_eq [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : K, IsLocallyConstant fun g : G ↦ g • b) {V V' : ValuationSubring K}
    (hV : V.LiesOver A) (hV' : V'.LiesOver A) : ∃ g : G, V.comap (toRingHom G K g) = V' := by
  obtain ⟨g, conjugate⟩ : ∃ g : G, ∀ c ∈ hV'.centre, g • c ∈ hV.centre := by
    refine Ideal.exists_forall_smul_mem
      (integralClosure.isLocallyConstant_smul locallyConstant) fun c mem fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) c fixed
    exact ((under_centre hV').trans (under_centre hV).symm).le mem
  have : Algebra.IsIntegral E K := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun b ↦ (locallyConstant b).range_finite
  have hg : (V.comap (toRingHom G K g)).LiesOver A := SetLike.ext (by simp [← hV])
  refine ⟨g, (eq_of_centre_le hV' hg fun c hc ↦ ?_).symm⟩
  rw [mem_centre, valuation_comap_lt_one_iff]
  exact (mem_centre _).1 (conjugate c hc)
end
theorem exists_algHom_comap_eq [CharZero E] [Algebra.IsAlgebraic E L]
    (agree : ∀ a : E, algebraMap E L a ∈ O' ↔ algebraMap E Ω a ∈ O) :
    ∃ φ : L →ₐ[E] Ω, O.comap (φ : L →+* Ω) = O' := by
  let N := AlgebraicClosure L
  let ι : N →ₐ[E] Ω := IsAlgClosed.lift
  obtain ⟨U', rfl⟩ := O'.exists_liesOver (L := N)
  obtain ⟨σ : Gal(N/E), conj : O.comap (ι.comp σ.toAlgHom : N →+* Ω) = U'⟩ :=
    exists_comap_toRingHom_eq (E := E) (V := O.comap (ι : N →+* Ω))
      (AlgEquiv.isLocallyConstant_smul E) rfl (SetLike.ext (by simpa using! agree))
  exact ⟨(ι.comp σ).comp (IsScalarTower.toAlgHom E L N), conj ▸ rfl⟩
end ValuationSubring
end

-- Lib.Valuation.AbsoluteValue.Real
section
open scoped NNReal
section
namespace FunctionField
end FunctionField
open FunctionField
universe u
variable {L K : Type*} [Field L] [Field K] [Algebra L K]
theorem FunctionField.exists_valuation_comap_eq_and_valuationSubring_eq (u : Valuation L ℝ≥0)
    (O : ValuationSubring K)
    (powers : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ c : L, O.valuation x ^ n = O.valuation (algebraMap L K c))
    (above : O.LiesOver u.valuationSubring) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.valuationSubring = O := by
  have below := above.comap_isEquiv
  have : MulArchimedean O.ValueGroup := by
    refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
    obtain ⟨m, hm, c, hc⟩ := powers x
    obtain ⟨n, hn, d, hd⟩ := powers y
    have one_lt : 1 < u d := below.one_lt_iff_one_lt.1 ((one_lt_pow₀ large hn.ne').trans_eq hd)
    obtain ⟨e, le : u c ≤ u d ^ e⟩ := MulArchimedean.arch _ one_lt
    refine ⟨n * e, le_of_pow_le_pow_left₀ hm.ne' zero_le ?_⟩
    calc O.valuation x ^ m ≤ O.valuation (algebraMap L K (d ^ e)) :=
          hc.trans_le ((below ..).2 (by simpa))
      _ = O.valuation y ^ (n * e) := by simp [pow_mul, hd]
      _ ≤ _ := le_self_pow (one_le_pow₀ large.le) hm.ne'
  obtain ⟨w, hw : w.IsEquiv O.valuation⟩ := O.valuation.exists_isEquiv_real
  obtain ⟨c, hc, power : (w.rpow hc).comap (algebraMap L K) = u⟩ :=
    ((hw.comap _).trans below).exists_rpow_eq
  have equiv : (w.rpow hc).IsEquiv O.valuation := (w.isEquiv_rpow hc).symm.trans hw
  exact ⟨w.rpow hc, power, by simpa using (Valuation.isEquiv_iff_valuationSubring ..).1 equiv⟩
section Values
variable {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {T : ι → K}
  (h : v.IsGaussFamily L T) (basis : IsTranscendenceBasis L T) (z : K)
include h basis
theorem Valuation.IsGaussFamily.exists_pow_eq :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, v z ^ n = v (algebraMap L K c) := by
  obtain ⟨n, a, pos, -, ha⟩ :=
    v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (basis.isAlgebraic_field.isAlgebraic z)
  obtain ⟨c, hc⟩ := h.exists_valuation_eq_valuation_algebraMap a.2
  exact ⟨n, pos, c, ha.trans hc⟩
theorem Valuation.IsGaussFamily.exists_map_eq_map_algebraMap [IsAlgClosed L] :
    ∃ c : L, v z = v (algebraMap L K c) := by
  obtain ⟨n, pos, c, hc⟩ := h.exists_pow_eq basis z
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
  exact ⟨b, (pow_left_inj₀ zero_le zero_le pos.ne').1 (by simpa using hc)⟩
end Values
theorem IsTranscendenceBasis.exists_isGaussFamily {ι : Type*} {T : ι → K}
    (hT : IsTranscendenceBasis L T) (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.IsGaussFamily L T := by
  obtain ⟨O, above, gauss⟩ := u.valuationSubring.exists_isGaussFamily hT.1
  obtain ⟨v, extension, rfl⟩ :=
    exists_valuation_comap_eq_and_valuationSubring_eq u O (gauss.exists_pow_eq hT) above
  exact ⟨v, extension, gauss.of_isEquiv v.isEquiv_valuation_valuationSubring.symm⟩
variable (K) in
theorem FunctionField.exists_valuation_comap_eq (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u :=
  let ⟨_, basis⟩ := exists_isTranscendenceBasis L K
  (basis.exists_isGaussFamily u).imp fun _ ↦ And.left
theorem FunctionField.exists_isAlgClosed_isGaussFamily {L : Type u} [Field L] (u : Valuation L ℝ≥0) (ι : Type) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω) (W : Valuation Ω ℝ≥0)
      (X : ι → Ω),
      W.comap (algebraMap L Ω) = u ∧ W.IsGaussFamily L X ∧ IsTranscendenceBasis L X := by
  let N := FractionRing (MvPolynomial ι L)
  have : Algebra.IsAlgebraic (MvPolynomial ι L) N :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have basis := ((IsTranscendenceBasis.mvPolynomial ι L).algebraMap_comp (A := N)).algebraMap_comp
    (A := AlgebraicClosure N)
  obtain ⟨W, comap_eq, gauss⟩ := basis.exists_isGaussFamily u
  exact ⟨_, _, inferInstance, _, W, _, comap_eq, gauss, basis⟩
end
end

-- Lib.Valuation.Inertia.Lift
section
open IsLocalRing
namespace ValuationSubring
variable {K Ω L : Type*} [Field K] [Field Ω] [Field L] [Algebra K Ω] {q : ℕ}
variable (K) in
theorem valuation_sub_pow_lt_one_of_isIntegral [Algebra.IsAlgebraic K Ω] (O : ValuationSubring L)
    (φ ψ : Ω →+* L) (integers : ∀ b, IsIntegral ((O.comap ψ).comap (algebraMap K Ω)) b →
      O.valuation (φ b - ψ b ^ q) < 1) (x : Ω) (hx : ψ x ∈ O) :
    O.valuation (φ x - ψ x ^ q) < 1 := by
  obtain ⟨b, hb, unit, hbx⟩ := (coe_localAt_integralClosure (F := K) (U := O.comap ψ) rfl).ge hx
  replace unit : O.valuation (ψ b) = 1 := (O.valuation_comap_eq_one_iff ψ).1 unit
  exact O.valuation.map_sub_lt_one_of_map_mul_sub_mul_lt_one (O.valuation_le_one ⟨_, pow_mem hx q⟩)
    (by simp [unit]) (integers b hb) (by simpa [mul_pow, mul_comm] using integers _ hbx)
theorem exists_valuation_smul_sub_pow_lt_one {G : Type*} [Group G] [MulSemiringAction G Ω]
    [SMulCommClass G K Ω] [Algebra.IsInvariant K Ω G] [Algebra.IsAlgebraic K Ω]
    [TopologicalSpace G] [CompactSpace G] (O : ValuationSubring L)
    (locallyConstant : ∀ b : Ω, IsLocallyConstant fun g : G ↦ g • b)
    (additive : ∀ a b : ResidueField O, (a + b) ^ q = a ^ q + b ^ q) (φ ψ : Ω →+* L)
    (congruent : ∀ a : K, ψ (algebraMap K Ω a) ∈ O →
      O.valuation (φ (algebraMap K Ω a) - ψ (algebraMap K Ω a) ^ q) < 1) :
    ∃ σ : G, ∀ x, ψ x ∈ O → O.valuation (φ (σ • x) - ψ x ^ q) < 1 := by
  let A := (O.comap ψ).comap (algebraMap K Ω)
  let value (χ : Ω →+* L) (mem : ∀ a : A, χ (algebraMap K Ω a) ∈ O) : integralClosure A Ω →+* O :=
    (χ.comp (algebraMap _ Ω)).codRestrict O fun b ↦ O.map_mem_of_isIntegral χ mem b.2
  have φ_mem (a : A) : φ (algebraMap K Ω a) ∈ O := by
    simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent a a.2).le)
      (pow_mem (S := O) a.2 q)
  let f := (residue O).comp (value φ φ_mem)
  let frobenius : ResidueField O →+* ResidueField O := .mk' (powMonoidHom q) additive
  let g := frobenius.comp ((residue O).comp (value ψ fun a ↦ a.2))
  have eq_iff (b c) : g c = f b ↔ O.valuation (φ b - ψ c ^ q) < 1 :=
    eq_comm.trans (O.residue_eq_iff_valuation_sub_lt_one (b := value ψ (fun a ↦ a.2) c ^ q))
  obtain ⟨σ, conjugate⟩ : ∃ σ : G, ∀ b, g b = f (σ • b) := by
    refine RingHom.exists_eq_comp_smul_of_eqOn_invariants
      (integralClosure.isLocallyConstant_smul locallyConstant) fun b fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) b fixed
    exact (eq_iff ..).2 (congruent a a.2)
  exact ⟨σ, O.valuation_sub_pow_lt_one_of_isIntegral K
    (φ.comp (MulSemiringAction.toRingHom G Ω σ)) ψ
    fun b hb ↦ (eq_iff ..).1 (conjugate ⟨b, hb⟩)⟩
def inertiaField (O : ValuationSubring Ω) (K : Type*) [Field K] [Algebra K Ω]
    (G : Type _ := Gal(Ω/K)) [Group G] [MulSemiringAction G Ω] [SMulCommClass G K Ω] :
    IntermediateField K Ω :=
  FixedPoints.intermediateField (O.inertia G)
theorem LiesOver.mem_inertiaField {F : Type*} [Field F] [Algebra F K] [Algebra F Ω]
    [IsScalarTower F K Ω] [IsGalois F Ω] {O : ValuationSubring Ω} {U : ValuationSubring K}
    (above : O.LiesOver U) {a : K} (fixed : algebraMap K Ω a ∈ O.inertiaField F) :
    a ∈ U.inertiaField F := by
  subst above
  rintro ⟨φ, hφ⟩
  have : IsGalois K Ω := .tower_top_of_isGalois F K Ω
  let θ := φ.liftNormal Ω
  obtain ⟨σ, inertial⟩ : ∃ σ : Gal(Ω/K), ∀ x ∈ O, O.valuation (θ (σ x) - x) < 1 := by
    simpa using O.exists_valuation_smul_sub_pow_lt_one (K := K) (q := 1)
      (AlgEquiv.isLocallyConstant_smul K) (by simp) (θ : Ω →+* Ω) (.id Ω)
      fun x hx ↦ by simpa [θ, O.valuation_comap_lt_one_iff] using hφ x hx
  have eq : θ (σ (algebraMap K Ω a)) = algebraMap K Ω a :=
    fixed ⟨θ * σ.restrictScalars F, inertial⟩
  exact (algebraMap K Ω).injective (by simpa [θ] using eq)
end ValuationSubring
end

-- Lib.Valuation.Inertia.Field
section
open FunctionField MulAction MulSemiringAction
universe u
variable {E : Type*} {Ω G : Type u} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω]
  [Group G] [MulSemiringAction G Ω]
namespace ValuationSubring
variable (O : ValuationSubring Ω) {y : Ω}
section
variable [SMulCommClass G E Ω] {H : Subgroup G}
omit [Algebra.IsAlgebraic E Ω]
variable (E) in
def inertiaIntegers (G : Type _ := Gal(Ω/E)) [Group G] [MulSemiringAction G Ω]
    [SMulCommClass G E Ω] : Subalgebra (O.comap (algebraMap E Ω)) Ω :=
  IsOver.toSubalgebra (O := O) (·.2) ⊓ (O.inertiaField E G).toSubalgebra.restrictScalars _
variable (E H) in
def fixedIntegralClosure : Subalgebra (O.comap (algebraMap E Ω)) Ω :=
  integralClosure _ Ω ⊓ FixedPoints.subalgebra _ Ω H
theorem valuation_smul_le_one (mem : y ∈ O.fixedIntegralClosure E H) (g : G) :
    O.valuation (g • y) ≤ 1 :=
  O.valuation_le_one ⟨_, mem_of_isIntegral_comap (g • (⟨y, mem.1⟩ : integralClosure _ Ω)).2⟩
variable (E) [Algebra.IsAlgebraic E Ω]
theorem mem_localAt_fixedIntegralClosure (mem : y ∈ O) (fixed : ∀ g : H, g • y = y) :
    y ∈ localAt (O.fixedIntegralClosure E H) O := by
  let K : IntermediateField E Ω := FixedPoints.intermediateField H
  obtain ⟨b, hb, unit, hby⟩ := (coe_localAt_integralClosure (F := E) rfl).ge
    (show ⟨y, fixed⟩ ∈ O.comap (algebraMap K Ω) from mem)
  have integers {z : K} (hz : IsIntegral (O.comap (algebraMap E Ω)) z) :
      z.1 ∈ O.fixedIntegralClosure E H := ⟨hz.algebraMap, z.2⟩
  exact ⟨b, integers hb, (O.valuation_comap_eq_one_iff _).1 unit, integers hby⟩
theorem exists_mem_fixedIntegralClosure_valuation_smul_le (mem : y ∈ O) (fixed : ∀ g : H, g • y = y)
    (ne : O.valuation y ≠ 0) : ∃ z : O.fixedIntegralClosure E H, O.valuation z = O.valuation y ∧
      ∀ g : G, O.valuation (g • z.1) ≤ O.valuation y := by
  obtain ⟨n, pos, c, hc⟩ := O.exists_valuation_pow_eq (Algebra.IsAlgebraic.isAlgebraic (R := E) y)
  have c_pos : 0 < O.valuation (algebraMap E Ω c) := hc ▸ pow_pos (zero_lt_iff.2 ne) n
  have quotient := O.mem_localAt_fixedIntegralClosure E (H := H)
    (y := y ^ n / algebraMap E Ω c) (O.mem_of_valuation_le_one _ (by simp [hc, div_self_le_one]))
    fun g ↦ by simp [smul_div₀', fixed g]
  obtain ⟨b, hb, unit, clears⟩ := exists_forall_mul_mem (Set.toFinite _)
    (Set.pair_subset (O.mem_localAt_fixedIntegralClosure E mem fixed) quotient)
  refine ⟨⟨b * y, clears y (by simp)⟩, by simp [unit], fun g ↦
    le_of_pow_le_pow_left₀ pos.ne' zero_le ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have integral : (b * y) ^ (m + 1) / algebraMap E Ω c ∈ O.fixedIntegralClosure E H := by
    convert Subalgebra.mul_mem _ (pow_mem hb m) (clears _ (.inr rfl)) using 1
    ring
  simpa [smul_div₀', hc, div_le_one₀ c_pos] using O.valuation_smul_le_one integral g
end
variable [TopologicalSpace G] [CompactSpace G]
  (locallyConstant : ∀ b : Ω, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant
variable [SMulCommClass G E Ω]
theorem mem_of_inertia_le {N : Subgroup G} (closed : IsClosed (N : Set G)) (le : O.inertia G ≤ N)
    {g : G} (close : ∀ c ∈ O.fixedIntegralClosure E N, O.valuation (g • c - c) < 1) : g ∈ N := by
  have subset := integralClosure_subset (O := O.comap (algebraMap E Ω)) rfl
  let 𝔪 := centre _ O subset
  have inertia : 𝔪.inertia G ≤ O.inertia G := fun τ keeps x hx ↦ by
    simpa using O.valuation_sub_pow_lt_one_of_isIntegral E (q := 1) (toRingHom G Ω τ) (.id Ω)
      (fun c hc ↦ by simpa using (mem_centre subset).1 (keeps ⟨c, hc⟩)) x hx
  have agree (c) (fixed : ∀ h : N, h • c = c) : g • c - c ∈ 𝔪 :=
    (mem_centre subset).2 (close c ⟨c.2, fun h ↦ congrArg Subtype.val (fixed h)⟩)
  exact 𝔪.mem_of_inertia_le (integralClosure.isLocallyConstant_smul locallyConstant) closed
    (inertia.trans le) agree
variable [Algebra.IsInvariant E Ω G] (fixed : y ∈ O.inertiaField E G)
include fixed
theorem exists_hasDualBases : let A := O.comap (algebraMap E Ω)
    let B := O.fixedIntegralClosure E (stabilizer G y)
    ∃ (τ : B →ₗ[A] A) (u : B), τ.HasDualBases u ∧ O.valuation u = 1 ∧
      ∀ b γ, (∀ g : G, O.valuation (g • b.1) ≤ γ) → O.valuation (algebraMap A Ω (τ b)) ≤ γ := by
  intro A B
  let C := integralClosure A Ω
  let H := stabilizer G y
  have closed : IsClosed (H : Set G) := (locallyConstant y).isClosed_fiber y
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have restricted (c : C) : IsLocallyConstant fun g : H ↦ g • c :=
    (integralClosure.isLocallyConstant_smul locallyConstant c).comp_continuous
      continuous_subtype_val
  let j : B →ₐ[A] C := Subalgebra.inclusion inf_le_left
  have le : H ≤ stabilizer G ⇑j := fun g hg ↦
    funext fun ⟨_, _, invariant⟩ ↦ Subtype.ext (invariant ⟨g, hg⟩)
  have subset : (C : Set Ω) ⊆ O := integralClosure_subset rfl
  let 𝔪 := centre C O subset
  let S := (𝔪.comap j).primeCompl
  have free (𝔮 : Ideal C) (_ : 𝔮.IsPrime) (off : ∀ u ∈ S, j u ∉ 𝔮) (g : G)
      (congruent : ∀ b, g • j b - j b ∈ 𝔮) : g • ⇑j = j := by
    have invariants (c : C) (mem : c ∈ 𝔮) (invariant : ∀ h : H, h • c = c) : c ∈ 𝔪 :=
      by_contra fun notMem ↦ off ⟨c, c.2, fun h ↦ (have eqStep1 := invariant h; congr(($eqStep1).1))⟩ notMem mem
    obtain ⟨k, moves⟩ : ∃ k : H, ∀ c ∈ 𝔮, k • c ∈ 𝔪 :=
      Ideal.exists_forall_smul_mem restricted invariants
    have close (b) (hb : b ∈ B) : O.valuation ((k * g) • b - b) < 1 := by
      have small : O.valuation (k • (g • b - b)) < 1 :=
        (mem_centre subset).1 (moves _ (congruent ⟨b, hb⟩))
      rwa [smul_sub, hb.2, Subgroup.smul_def, ← mul_smul] at small
    exact le ((mul_mem_cancel_left k.2).1
      (O.mem_of_inertia_le locallyConstant closed (Subtype.forall.1 fixed) close))
  obtain ⟨τ, ⟨u, hu : j u ∉ 𝔪, dual⟩, trace⟩ :=
    MulSemiringAction.exists_hasDualBases (Subalgebra.inclusion_injective _)
      (finite_orbit_of_stabilizer_le le (locallyConstant y).range_finite) free
  refine ⟨τ, u, dual, (notMem_centre subset).1 hu, fun b γ bound ↦ ?_⟩
  change O.valuation (algebraMap A C (τ b) : C) ≤ γ
  exact trace b ▸ finsum_induction (fun c : C ↦ O.valuation c ≤ γ) (by simp)
    (fun _ _ ↦ O.valuation.map_add_le) fun ⟨_, g, rfl⟩ ↦ bound g
theorem exists_valuation_eq_of_mem_inertiaField :
    ∃ a : E, O.valuation (algebraMap E Ω a) = O.valuation y := by
  wlog mem : y ∈ O generalizing y
  · obtain ⟨a, same⟩ := this (inv_mem fixed) ((O.mem_or_inv_mem y).resolve_left mem)
    exact ⟨a⁻¹, by simp [same]⟩
  by_contra! new
  have ne : O.valuation y ≠ 0 := by simpa using (new 0).symm
  obtain ⟨z, same, largest⟩ :=
    O.exists_mem_fixedIntegralClosure_valuation_smul_le E (H := stabilizer G y) mem (·.2) ne
  obtain ⟨τ, u, ⟨n, a, a', -, dual⟩, unit, bound⟩ := O.exists_hasDualBases locallyConstant fixed
  have traces (e) : O.valuation (algebraMap _ Ω (τ (e * z))) ≤ O.valuation y :=
    bound _ _ fun g ↦ by simpa using mul_le_mul' (O.valuation_smul_le_one e.2 g) (largest g)
  have term (i) : O.valuation (algebraMap _ Ω (τ (a' i * z)) * a i) < O.valuation y := by
    grw [map_mul, ← one_smul G (a i).1, O.valuation_smul_le_one (a i).2, mul_one]
    exact (traces _).lt_of_ne (new _)
  have expansion : ∑ i, algebraMap _ Ω (τ (a' i * z)) * a i = u * z := by
    simpa [Algebra.smul_def] using! (have eqStep1 := dual z; congr((($eqStep1)).1))
  have small : O.valuation (u * z) < O.valuation y :=
    expansion ▸ O.valuation.map_sum_lt ne fun i _ ↦ term i
  simp [unit, same] at small
omit fixed in
variable (E) in
theorem formallyUnramified_inertiaIntegers :
    Algebra.FormallyUnramified (O.comap (algebraMap E Ω)) (O.inertiaIntegers E G) := by
  let A := O.comap (algebraMap E Ω)
  let R := O.inertiaIntegers E G
  let d := KaehlerDifferential.D A R
  have dominates : Dominates O R := ⟨fun _ ↦ And.left, fun _ ha unit ↦
    ⟨O.mem_of_valuation_le_one _ (by simp [unit]), (O.inertiaField E G).inv_mem ha.2⟩⟩
  have isUnit {a : R} : O.valuation a = 1 → IsUnit a := dominates.isUnit_of_valuation_eq_one
  refine .of_derivation_eq_zero fun y ↦ show d y = 0 from ?_
  let H := stabilizer G y.1
  obtain ⟨mem : y.1 ∈ O, fixed : y.1 ∈ O.inertiaField E G⟩ := y.2
  obtain ⟨τ, u, dual : τ.HasDualBases u, u_unit : O.valuation u = 1, -⟩ :=
    O.exists_hasDualBases locallyConstant fixed
  have le : O.fixedIntegralClosure E H ≤ R := fun z ⟨integral, invariant⟩ ↦
    ⟨mem_of_isIntegral_comap integral, fun g ↦ invariant ⟨g, fixed g⟩⟩
  let j := Subalgebra.inclusion le
  have kills : ∀ z, d (j z) = 0 := dual.D_apply_eq_zero j (isUnit u_unit)
  obtain ⟨b, hb, unit, hby⟩ := O.mem_localAt_fixedIntegralClosure E (H := H) mem Subtype.prop
  have product : d (j ⟨b, hb⟩ * y) = 0 := kills ⟨_, hby⟩
  rwa [d.leibniz, kills, smul_zero, add_zero, (isUnit (a := j ⟨b, hb⟩) unit).smul_eq_zero]
    at product
end ValuationSubring
omit [Algebra.IsAlgebraic E Ω] in
theorem Valuation.derivation_le_of_mem_inertiaField {k Γ : Type*} [CommRing k] [Algebra k Ω]
    [LinearOrderedCommGroupWithZero Γ] [IsGalois E Ω] (v : Valuation Ω Γ) (D : Derivation k Ω Ω)
    (base : ∀ a : E, v (D (algebraMap E Ω a)) ≤ v (algebraMap E Ω a)) {y : Ω}
    (mem : y ∈ v.valuationSubring.inertiaField E) : v (D y) ≤ v y := by
  let O := v.valuationSubring
  have locallyConstant := AlgEquiv.isLocallyConstant_smul (Ω := Ω) E
  obtain ⟨a, same⟩ := O.exists_valuation_eq_of_mem_inertiaField locallyConstant mem
  set c := algebraMap E Ω a
  replace same : v c = v y := v.isEquiv_valuation_valuationSubring.eq_iff.2 same
  let w := y / c
  have eq : c * w = y := mul_div_cancel_of_imp' fun zero ↦ by simpa [zero] using same.symm
  have le : v w ≤ 1 := by simp [w, same, div_self_le_one]
  have fixed : w ∈ O.inertiaField E := div_mem mem (IntermediateField.algebraMap_mem _ a)
  have := O.formallyUnramified_inertiaIntegers E locallyConstant
  have integral : v (D w) ≤ 1 :=
    D.map_mem_of_formallyUnramified (O.comap (algebraMap E Ω)) (N := O)
      (O.inertiaIntegers E).val.toRingHom (stable := fun b _ ↦ O.mul_mem _ _ b.2.left)
      (const_mem := fun a ↦ (base a).trans a.2) ⟨w, le, fixed⟩
  calc v (D y) = v (c * D w + w * D c) := by simp [← eq]
    _ ≤ v c := v.map_add_le (by grw [map_mul, integral, mul_one])
        (by grw [map_mul, le, one_mul, base])
    _ = v y := same
end

-- Lib.NumberField.Place.ValuationRing
section
open Module Function Real IsDedekindDomain NumberField
theorem NumberField.exists_compositum {F E L : Type} [Field F] [Field E] [Field L] [NumberField F]
    [NumberField E] [NumberField L] (a : F →+* E) (b : F →+* L) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (i : E →+* M) (j : L →+* M),
      i.comp a = j.comp b := by
  algebraize [a, b]
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal (TensorProduct F E L)
  let M := TensorProduct F E L ⧸ 𝔪
  let : Field M := Ideal.Quotient.field 𝔪
  let j : L →ₐ[F] M := (Ideal.Quotient.mkₐ F 𝔪).comp Algebra.TensorProduct.includeRight
  exact ⟨M, _, .of_module_finite E M, algebraMap E M, j, j.comp_algebraMap.symm⟩
open IntermediateField in
theorem NumberField.exists_isGalois_mem (K : Type*) {L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (s : AlgebraicClosure L) :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M), IsGalois K M ∧ s ∈ M := by
  have := Module.Finite.trans (R := K) L L⟮s⟯
  have := IsAlgClosure.ofAlgebraic K L (AlgebraicClosure L)
  let N := normalClosure K L⟮s⟯ (AlgebraicClosure L)
  have le : L⟮s⟯.restrictScalars K ≤ N := le_normalClosure _
  exact ⟨N.toSubfield.toIntermediateField fun x => le (L⟮s⟯.algebraMap_mem x),
    .of_module_finite K N, inferInstanceAs (IsGalois K N), le (mem_adjoin_simple_self L s)⟩
theorem NumberField.exists_isGalois_isSquare (K : Type) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N),
      IsGalois ℚ N ∧ Fact (IsSquare (-1 : N)) ∧ Nonempty (K →+* N) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
  obtain ⟨N, _, galois, mem⟩ := exists_isGalois_mem ℚ i
  exact ⟨N, _, ‹_›, galois, ⟨⟨i, mem⟩, Subtype.ext hi⟩, ⟨algebraMap K N⟩⟩
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace ValuationSubring
variable {Ω : Type*} [Field Ω] {O : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 K)}
theorem exists_comap_eq_valuationRing {φ : K →+* Ω} {x : K} (notMem : φ x ∉ O) :
    ∃ v : HeightOneSpectrum (𝓞 K), O.comap φ = v.valuationRing :=
  (O.comap φ).exists_eq_valuationSubring_adic (fun top ↦ notMem (top.ge trivial)) fun a ↦
    O.map_mem_of_isIntegral φ (by simp) a.isIntegral_coe
variable [Algebra K Ω]
theorem LiesOver.algebraMap_mem_iff_ord_nonneg (hO : O.LiesOver v.valuationRing) {x : K} :
    algebraMap K Ω x ∈ O ↔ 0 ≤ v.ord x :=
  (SetLike.ext_iff.1 hO x).trans v.ord_nonneg_iff.symm
theorem LiesOver.valuation_natCast_eq_one_iff (hO : O.LiesOver v.valuationRing) {m : ℕ} :
    O.valuation m = 1 ↔ ¬v.p ∣ m := by
  rw [← map_natCast (algebraMap K Ω), hO.valuation_algebraMap_eq_one_iff,
    v.valuation_natCast_eq_one_iff]
theorem LiesOver.valuation_p_lt_one (hO : O.LiesOver v.valuationRing) :
    O.valuation v.p < 1 :=
  (O.valuation_le_one v.p).lt_of_ne (by simp [hO.valuation_natCast_eq_one_iff])
variable [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
theorem LiesOver.map_p_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {u : Valuation Ω Γ}
    (above : u.valuationSubring.LiesOver v.valuationRing) : u v.p < 1 :=
  u.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 above.valuation_p_lt_one
theorem LiesOver.under {w : HeightOneSpectrum (𝓞 L)} (hO : O.LiesOver w.valuationRing) :
    O.LiesOver (w.under (𝓞 K)).valuationRing := by
  rw [LiesOver, IsScalarTower.algebraMap_eq K L, ← O.comap_comap, hO]
  ext
  simp [← Place.abs_finite_le_one_iff]
variable (L) in
theorem LiesOver.exists_under_eq (hO : O.LiesOver v.valuationRing) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v ∧ O.LiesOver w.valuationRing := by
  obtain ⟨t, -, pole⟩ := v.exists_ord_eq K (-1)
  have notMem : algebraMap L Ω (algebraMap K L t) ∉ O := by
    simp [← IsScalarTower.algebraMap_apply, hO.algebraMap_mem_iff_ord_nonneg, pole]
  obtain ⟨w, hw⟩ := O.exists_comap_eq_valuationRing notMem
  have below : O.LiesOver (w.under (𝓞 K)).valuationRing := .under hw
  exact ⟨w, HeightOneSpectrum.valuationSubring_valuation_injective K (below.symm.trans hO), hw⟩
end ValuationSubring
namespace IsDedekindDomain.HeightOneSpectrum
variable [Algebra K L]
theorem valuation_algebraMap_eq_one_iff (w : HeightOneSpectrum (𝓞 L)) {x : K} :
    w.valuation L (algebraMap K L x) = 1 ↔ (w.under (𝓞 K)).valuation K x = 1 := by
  simp [← Place.abs_finite_eq_one_iff]
variable (K) in
theorem card_inertia (G : Type*) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia G) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under (𝓞 K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal G]
theorem ramificationIdx_dvd_finrank [IsGalois K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx (𝓞 K) ∣ finrank K L := by
  rw [← card_inertia K Gal(L/K), ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_subgroup_dvd_card _
end IsDedekindDomain.HeightOneSpectrum
namespace NumberField.Place
theorem eq_of_abs_lt_one_iff {v w : Place K} (ball_eq : ∀ x, v.abs x < 1 ↔ w.abs x < 1) :
    v = w := by
  have half (u : InfinitePlace K) (p : HeightOneSpectrum (𝓞 K)) :
      ¬((infinite u).abs 2⁻¹ < 1 ↔ (finite p).abs 2⁻¹ < 1) := by
    simpa [← u.norm_embedding_eq, map_ofNat, two_inv_lt_one, one_le_inv₀] using
      (finite p).abs.natCast_le_pow_arch 2
  obtain v | v := v <;> obtain w | w := w
  · exact congrArg infinite
      (InfinitePlace.eq_iff_isEquiv.2 (AbsoluteValue.isEquiv_iff_lt_one_iff.2 ball_eq))
  · exact absurd (ball_eq _) (half v w)
  · exact absurd (ball_eq _).symm (half w v)
  · exact congrArg finite <| HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := K) <|
      Valuation.isEquiv_iff_val_lt_one.2 (by simp [← abs_finite_lt_one_iff, ball_eq])
theorem abs_injective : Injective (Place.abs : Place K → AbsoluteValue K ℝ) :=
  fun _ _ eq ↦ eq_of_abs_lt_one_iff fun _ ↦ by rw [eq]
theorem under_under {F : Type*} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (w : Place L) : (w.under K).under F = w.under F :=
  abs_injective <| AbsoluteValue.ext fun x ↦ by
    simp only [← abs_algebraMap, ← IsScalarTower.algebraMap_apply]
end NumberField.Place
namespace IsDedekindDomain.HeightOneSpectrum
open scoped NNReal
variable (w : HeightOneSpectrum (𝓞 K))
noncomputable def realValuation : Valuation K ℝ≥0 :=
  (Place.finite w).abs.toValuation (Place.isNonarchimedean_abs_finite w)
theorem valuationSubring_realValuation : w.realValuation.valuationSubring = w.valuationRing :=
  SetLike.ext fun _ ↦ Place.abs_finite_le_one_iff w
end IsDedekindDomain.HeightOneSpectrum
end

-- Lib.NumberField.Discriminant.Different
section
open Module Function Real IsDedekindDomain NumberField
variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]
variable (K L) in
noncomputable abbrev NumberField.inverseDifferent : Submodule (𝓞 L) L :=
  Submodule.traceDual (𝓞 K) K 1
section
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable (K) in
noncomputable def IsDedekindDomain.HeightOneSpectrum.differentExponent (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L))
variable (K L) in
theorem IsDedekindDomain.HeightOneSpectrum.hasFiniteSupport_differentExponent :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦ (w.differentExponent K : ℝ) :=
  (Ideal.finite_factors differentIdeal_ne_bot).subset fun _ ne ↦
    dvd_of_multiplicity_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ne))
variable (w : HeightOneSpectrum (𝓞 L))
theorem IsDedekindDomain.HeightOneSpectrum.count_differentIdeal :
    FractionalIdeal.count L w (differentIdeal (𝓞 K) (𝓞 L)) = w.differentExponent K := by
  rw [FractionalIdeal.count_coeIdeal L w differentIdeal_ne_bot,
    Ideal.count_associates_factors_eq differentIdeal_ne_bot w.isPrime w.ne_bot,
    w.count_normalizedFactors_eq_multiplicity differentIdeal_ne_bot, differentExponent]
theorem IsDedekindDomain.HeightOneSpectrum.le_differentExponent_iff {n : ℕ} :
    n ≤ w.differentExponent K ↔ w.asIdeal ^ n ∣ differentIdeal (𝓞 K) (𝓞 L) :=
  (FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot).pow_dvd_iff_le_multiplicity.symm
omit [NumberField K] in
theorem IsDedekindDomain.HeightOneSpectrum.pow_ramificationIdx_dvd_map_under : w.asIdeal ^ w.asIdeal.ramificationIdx (𝓞 K) ∣
    (w.under (𝓞 K)).asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
  let v := w.under (𝓞 K)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal
    (Ideal.map_ne_bot_of_ne_bot v.ne_bot)]
  exact pow_multiplicity_dvd _ _
theorem IsDedekindDomain.HeightOneSpectrum.ramificationIdx_le_differentExponent_add_one :
    w.asIdeal.ramificationIdx (𝓞 K) ≤ w.differentExponent K + 1 := by
  rw [← Nat.sub_le_iff_le_add, le_differentExponent_iff]
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) w.asIdeal _ (w.under (𝓞 K)).ne_bot
    w.pow_ramificationIdx_dvd_map_under
theorem IsDedekindDomain.HeightOneSpectrum.ramificationIdx_mul_differentExponent_le [Algebra F K] [Algebra F L] [IsScalarTower F K L] :
    w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).differentExponent F ≤
      w.differentExponent F := by
  grw [le_differentExponent_iff, differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 K),
    pow_mul, w.pow_ramificationIdx_dvd_map_under, ← Ideal.map_pow, ← dvd_mul_left]
  exact map_dvd (Ideal.mapHom _) (pow_multiplicity_dvd _ _)
theorem NumberField.mem_inverseDifferent_iff_valuation_le {x : L} :
    x ∈ inverseDifferent K L ↔
      ∀ v : HeightOneSpectrum (𝓞 L), v.valuation L x ≤ .exp (v.differentExponent K : ℤ) := by
  let 𝔇 : FractionalIdeal (nonZeroDivisors (𝓞 L)) L := differentIdeal (𝓞 K) (𝓞 L)
  calc _ ↔ x ∈ 𝔇⁻¹ := by
        rw [show 𝔇 = _ from coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv,
          ← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_dual_one]
    _ ↔ _ := by
        rw [𝔇⁻¹.mem_iff_forall_valuation_le (by simp [𝔇, differentIdeal_ne_bot])]
        simp [FractionalIdeal.count_inv, 𝔇, count_differentIdeal]
open Classical in
variable {w} in
theorem IsDedekindDomain.HeightOneSpectrum.sum_embeddings_above_mem {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {O : ValuationSubring Ω} {u : L} (hu : w.valuation L u ≤ .exp (w.differentExponent K : ℤ)) :
    ∑ σ ∈ ({σ | O.comap σ = w.valuationRing} : Finset (L →ₐ[K] Ω)), σ u ∈ O := by
  set S : Finset (L →ₐ[K] Ω) := {σ | O.comap σ = w.valuationRing}
  obtain ⟨y, near⟩ := exists_valuation_sub_le (n := 0) hasFiniteSupport_zero (a := Pi.single w u)
    ((Filter.eventually_cofinite_ne w).mono fun v ne ↦ by simp [ne])
  have principal : w.valuation L (y - u) ≤ 1 := by simpa using near w
  have regular (v) (ne : v ≠ w) : v.valuation L y ≤ 1 := by simpa [ne] using near v
  have pole (v : HeightOneSpectrum (𝓞 L)) : v.valuation L y ≤ .exp (v.differentExponent K : ℤ) := by
    obtain rfl | ne := eq_or_ne v w
    · simpa using (v.valuation L).map_add_le (principal.trans (by simp)) hu
    · exact (regular v ne).trans (by simp)
  have above (σ) (hσ : σ ∈ S) : σ (y - u) ∈ O := by
    have ring_eq : O.comap σ = w.valuationRing := by simpa [S] using hσ
    exact ring_eq.ge principal
  have other (σ) (hσ : σ ∈ Sᶜ) : σ y ∈ O := by
    by_contra notMem
    obtain ⟨v, hv⟩ := O.exists_comap_eq_valuationRing (φ := σ) (x := y) notMem
    have ne : v ≠ w := fun eq ↦ by simp [S, hv, eq] at hσ
    exact notMem (hv.ge (regular v ne))
  have trace : ∑ σ ∈ S, σ y + ∑ σ ∈ Sᶜ, σ y ∈ O := by
    obtain ⟨c, eq⟩ : ∃ c : 𝓞 K, c = Algebra.trace K L y := by
      simpa using Submodule.mem_traceDual.1 (mem_inverseDifferent_iff_valuation_le.2 pole) 1
    rw [Finset.sum_add_sum_compl, ← trace_eq_sum_embeddings, ← eq]
    exact O.map_mem_of_isIntegral _ (by simp) c.isIntegral_coe
  simpa using sub_mem (sub_mem trace (sum_mem other)) (sum_mem above)
theorem IsDedekindDomain.HeightOneSpectrum.differentExponent_le_add_ord_lcmUpto : w.differentExponent K ≤
    w.asIdeal.ramificationIdx (𝓞 K) - 1 + w.ord ((finrank K L).lcmUpto : L) := by
  classical
  obtain ⟨O, hO⟩ := w.valuationRing.exists_liesOver (L := AlgebraicClosure L)
  let S : Finset (L →ₐ[K] AlgebraicClosure L) := {σ | O.comap σ = w.valuationRing}
  have pos : 0 < S.card :=
    Finset.card_pos.2 ⟨IsScalarTower.toAlgHom K L _, by simpa [S] using! hO⟩
  have ord_le : w.ord (S.card : L) ≤ w.ord ((finrank K L).lcmUpto : L) :=
    w.ord_natCast_le_of_dvd (Nat.lcmUpto_ne_zero _) <|
      Finset.dvd_lcm (Finset.mem_Icc.2 ⟨pos, S.card_le_univ.trans_eq (AlgHom.card ..)⟩)
  by_contra! large
  obtain ⟨c, ne, ord_c⟩ := (w.under (𝓞 K)).exists_ord_eq K (-1)
  have notMem : algebraMap K (AlgebraicClosure L) c ∉ O := by
    simp [(hO.under (K := K)).algebraMap_mem_iff_ord_nonneg, ord_c]
  let u := algebraMap K L c / S.card
  have ord_u : -w.ord u = w.ord (S.card : L) + w.asIdeal.ramificationIdx (𝓞 K) := by
    simp [u, Valuation.ord_div, w.ord_algebraMap, ord_c, ne, pos.ne']
  have pole_le : -w.ord u ≤ w.differentExponent K := by linarith
  have trace_mem : ∑ σ ∈ S, σ u ∈ O := sum_embeddings_above_mem <| by
    rwa [w.valuation_eq_exp_neg_ord (by simp [u, ne, pos.ne']), WithZero.exp_le_exp]
  have trace_eq : ∑ σ ∈ S, σ u = algebraMap K _ c := by simp [u, mul_div_cancel₀, pos.ne']
  exact notMem (by rwa [trace_eq] at trace_mem)
end
namespace NumberField
variable (K L) in
theorem log_rootDiscr_eq_add_primeAverage : log (rootDiscr L) = log (rootDiscr K) +
    primeAverage fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K := by
  have discr_eq : |(discr L : ℝ)| =
      Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) * |(discr K : ℝ)| ^ finrank K L := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ)
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L))
  have degree_eq : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K) =
      log (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))) / finrank ℚ L := by
    simpa [HeightOneSpectrum.count_differentIdeal, FractionalIdeal.coeIdeal_absNorm] using
      primeAverage_count (K := L) (differentIdeal (𝓞 K) (𝓞 L))
  have : 0 < finrank K L := finrank_pos
  rw [log_rootDiscr, log_rootDiscr, degree_eq, discr_eq,
    log_mul (by simp [Ideal.absNorm_eq_zero_iff, differentIdeal_ne_bot]) (by simp [discr_ne_zero]),
    log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field
variable (K) in
theorem log_rootDiscr_eq_primeAverage :
    log (rootDiscr K) = primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ v.differentExponent ℚ := by
  rw [log_rootDiscr_eq_add_primeAverage ℚ K, log_rootDiscr_rat, zero_add]
noncomputable abbrev Place.differentSize : Place K → ℝ := divisorSize (·.differentExponent ℚ)
theorem placeAverage_differentSize :
    placeAverage (Place.differentSize (K := K)) = log (rootDiscr K) := by
  simp [log_rootDiscr_eq_primeAverage]
theorem mem_inverseDifferent {z : F} :
    z ∈ inverseDifferent ℚ F ↔ ∀ x : 𝓞 F, ∃ c : ℤ, Algebra.trace ℚ F (z * x) = c := by
  simp [Submodule.mem_traceDual, Submodule.mem_one, eq_comm,
    Rat.ringOfIntegersEquiv.symm.surjective.exists]
theorem isIntegral_discr_mul {z : F} (hz : z ∈ inverseDifferent ℚ F) :
    IsIntegral ℤ (discr F * z) := by
  classical
  have integral : IsIntegral (𝓞 ℚ) (Algebra.discr ℚ (integralBasis F) • 1 * z) :=
    isIntegral_discr_mul_of_mem_traceDual 1
      (by simp [(RingOfIntegers.isIntegral_coe _).tower_top]) (by simp) hz
  simpa [← coe_discr] using isIntegral_trans (R := ℤ) _ integral
variable (F) in
theorem exists_mem_inverseDifferent_sum_mul_eq_ite (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [DecidableEq (F →+* Ω)] :
    ∃ β : Free.ChooseBasisIndex ℤ (𝓞 F) → F, (∀ i, β i ∈ inverseDifferent ℚ F) ∧
      ∀ σ τ : F →+* Ω, ∑ i, σ (RingOfIntegers.basis F i) * τ (β i) = if σ = τ then 1 else 0 := by
  classical
  refine ⟨(integralBasis F).traceDual, fun i ↦ mem_inverseDifferent.2 fun x ↦ ?_, fun σ τ ↦ ?_⟩
  · exact ⟨(RingOfIntegers.basis F).repr x i, by
      simpa [mul_comm] using ((integralBasis F).traceDual.traceDual_repr_apply x i).symm⟩
  · simpa using (integralBasis F).sum_apply_mul_apply_traceDual σ τ
end NumberField
end

-- Lib.NumberField.Galois.Inertia
section
open Module Function IsDedekindDomain NumberField
theorem ValuationSubring.valuation_sum_inertia {Ω G ι : Type*} [Field Ω] [Group G]
    [MulSemiringAction G Ω] {O : ValuationSubring Ω} {s : Finset ι} {σ : ι → G}
    (mem : ∀ i ∈ s, σ i ∈ O.inertia G) (tame : O.valuation s.card = 1) {u : Ω}
    (unit : O.valuation u = 1) : O.valuation (∑ i ∈ s, σ i • u) = 1 := by
  have multiple : O.valuation (∑ _ ∈ s, u) = 1 := by simp [unit, tame]
  rw [← multiple]
  refine O.valuation.map_eq_of_sub_lt ?_
  rw [multiple, ← Finset.sum_sub_distrib]
  exact O.valuation.map_sum_lt one_ne_zero fun i hi ↦
    mem i hi u (O.mem_of_valuation_le_one u unit.le)
namespace NumberField
variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L] {σ : G} {n : ℕ}
  {Q : HeightOneSpectrum (𝓞 L)}
def ActsAsPow (σ : G) (n : ℕ) (Q : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ n ∈ Q.asIdeal
@[simp] theorem actsAsPow_one_iff : ActsAsPow σ 1 Q ↔ σ ∈ Q.asIdeal.inertia G := by
  simp [ActsAsPow]
theorem ActsAsPow.pow (acts : ActsAsPow σ n Q) (j : ℕ) : ActsAsPow (σ ^ j) (n ^ j) Q := by
  intro x
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at acts ⊢
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, acts, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]
end NumberField
namespace IsDedekindDomain.HeightOneSpectrum
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (w : HeightOneSpectrum (𝓞 L)) {G : Type*} [Group G] [MulSemiringAction G L]
theorem valuation_smul_sub_pow_lt_one {σ : G} {q : ℕ} (hσ : ActsAsPow σ q w) {x : L}
    (hx : w.valuation L x ≤ 1) : w.valuation L (σ • x - x ^ q) < 1 := by
  have integral (a : 𝓞 L) : w.valuation L (σ • (a : L) - (a : L) ^ q) < 1 :=
    (w.valuation_lt_one_iff_mem (σ • a - a ^ q)).mpr (hσ a)
  obtain ⟨a, b, hab⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  have unit : w.valuation L (b.1 : L) = 1 := w.valuation_eq_one_iff_notMem.mpr b.2
  refine (w.valuation L).map_sub_lt_one_of_map_mul_sub_mul_lt_one
    (by simpa using pow_le_one' hx q) (by simp [unit])
    (integral b) ?_
  rw [← smul_mul', ← mul_pow, hab]
  exact integral a
variable [Algebra K L]
variable {w} in
theorem exists_abs_eq_of_mem_inertiaField [IsGalois K L] {x : L}
    (mem : x ∈ w.valuationRing.inertiaField K) :
    ∃ a : K, ((Place.finite w).under K).abs a = (Place.finite w).abs x := by
  obtain ⟨a, same⟩ := w.valuationRing.exists_valuation_eq_of_mem_inertiaField
    (AlgEquiv.isLocallyConstant_smul K) mem
  replace same : w.valuation L (algebraMap K L a) = w.valuation L x :=
    (w.valuation L).isEquiv_valuation_valuationSubring.eq_iff.2 same
  exact ⟨a, by simp only [← Place.abs_algebraMap, le_antisymm_iff, Place.abs_finite_le_iff, same.le,
    same.ge, and_self]⟩
section Above
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  {O : ValuationSubring Ω} (hO : O.LiesOver w.valuationRing)
include hO
theorem ramificationIdx_eq_one_of_valuation_eq
    (same : ∀ x, ∃ a, O.valuation (algebraMap L Ω x) = O.valuation (algebraMap K Ω a)) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨x, -, ord_x⟩ := w.exists_ord_eq L 1
  obtain ⟨a, eq⟩ := same x
  rw [IsScalarTower.algebraMap_apply K L] at eq
  have ord_a : w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord a = 1 := by
    rw [← ord_algebraMap, ← ord_x]
    exact Valuation.ord_congr _ (hO.comap_isEquiv.eq_iff.1 eq.symm)
  exact mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) ord_a
theorem ramificationIdx_eq_one_of_inertia_fixes [IsGalois K Ω] {T : Set L}
    (hT : IntermediateField.adjoin K T = ⊤) (mem : ∀ t ∈ T, algebraMap L Ω t ∈ O.inertiaField K) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have contains : ⊤ ≤ (O.inertiaField K).comap (IsScalarTower.toAlgHom K L Ω) :=
    hT ▸ IntermediateField.adjoin_le_iff.2 mem
  exact w.ramificationIdx_eq_one_of_valuation_eq hO fun x ↦
    (O.exists_valuation_eq_of_mem_inertiaField (AlgEquiv.isLocallyConstant_smul K)
      (contains trivial)).imp fun _ ↦ Eq.symm
end Above
theorem ramificationIdx_eq_one_of_dvd_ord {T : Set L}
    (hT : IntermediateField.adjoin K T = ⊤) {n : ℕ} (hn : ¬w.p ∣ n)
    (pow_eq : ∀ t ∈ T, ∃ a : K, (n : ℤ) ∣ (w.under (𝓞 K)).ord a ∧ t ^ n = algebraMap K L a) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let ι := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  obtain ⟨O, hO⟩ := w.valuationRing.exists_liesOver (L := AlgebraicClosure L)
  have tame : O.valuation (n : AlgebraicClosure L) = 1 := hO.valuation_natCast_eq_one_iff.2 hn
  refine w.ramificationIdx_eq_one_of_inertia_fixes hO hT fun t ht ⟨τ, hτ⟩ ↦ ?_
  obtain ⟨a, ⟨k, ord_a⟩, root⟩ := pow_eq t ht
  obtain rfl | ne := eq_or_ne t 0
  · simp
  obtain ⟨y, hy, ord_y⟩ := (w.under (𝓞 K)).exists_ord_eq K k
  let u := t / algebraMap K L y
  have a_ne : a ≠ 0 := by simpa [root] using pow_ne_zero n ne
  have power : ι u ^ n = ι (algebraMap K L (a / y ^ n)) := by simp [u, div_pow, ← map_pow, root]
  have unit : O.valuation (ι u ^ n) = 1 := by
    rw [power]
    refine hO.valuation_algebraMap_eq_one_iff.2 (w.valuation_algebraMap_eq_one_iff.2 ?_)
    simp [valuation_eq_exp_neg_ord, a_ne, hy, ord_a, ord_y]
  have fixed : τ (ι u) = ι u ^ 1 :=
    O.valuation.apply_eq_pow_of_pow (by simpa using! hτ) tame unit (by simp [power])
  simpa [u, hy] using! fixed
end IsDedekindDomain.HeightOneSpectrum
end

-- Lib.NumberField.Discriminant.Bounds
section
open Module Function Real IsDedekindDomain
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
section Relative
variable [Algebra K L] (K L)
theorem hasFiniteSupport_ramificationIdx_sub_one :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1 := by
  refine (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K))).subset fun w ramified ↦
    dvd_differentIdeal_iff.2 ?_
  simpa [sub_eq_zero, Ideal.ramificationIdx_eq_one_iff] using ramified
theorem log_rootDiscr_le_add_primeAverage : log (rootDiscr L) ≤ log (rootDiscr K) +
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1) +
      6 * finrank K L := by
  let m := (finrank K L).lcmUpto
  have hensel (w : HeightOneSpectrum (𝓞 L)) :
      (w.differentExponent K : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 K) - 1 + w.ord (m : L) := by
    simpa using (Int.cast_le (R := ℝ)).2 w.differentExponent_le_add_ord_lcmUpto
  have chebyshev : log m ≤ 6 * finrank K L := by
    grw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _),
      log_four_eq, log_le_sub_one_of_pos two_pos]
    norm_num
  have hd := HeightOneSpectrum.hasFiniteSupport_differentExponent K L
  have hr := hasFiniteSupport_ramificationIdx_sub_one K L
  have ho : HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦ (w.ord (m : L) : ℝ) :=
    (HeightOneSpectrum.hasFiniteSupport_ord (m : L)).subset fun _ ↦ mt fun zero ↦ by simp [zero]
  grw [log_rootDiscr_eq_add_primeAverage K L, primeAverage_mono hensel hd (by fun_prop),
    primeAverage_add hr ho,
    primeAverage_ord_natCast, chebyshev, add_assoc]
def IsUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1
variable {K L} {N : ℕ} {S S' : Set (HeightOneSpectrum (𝓞 K))}
omit [NumberField K] [NumberField L] in
theorem IsUnramifiedOutside.mono (h : IsUnramifiedOutside K L S) (le : S ⊆ S') :
    IsUnramifiedOutside K L S' :=
  fun w hw ↦ h w (mt (le ·) hw)
theorem IsUnramifiedOutside.log_rootDiscr_le (unramified : IsUnramifiedOutside K L S)
    (hS : S.Finite) :
    log (rootDiscr L) ≤ log (rootDiscr K) + truncatedCount S + 6 * finrank K L := by
  have finite : (S.indicator fun _ ↦ (1 : ℝ)).HasFiniteSupport :=
    hS.subset Set.support_indicator_subset
  have tame_le : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1) ≤ truncatedCount S := by
    rw [truncatedCount_eq_primeAverage, ← primeAverage_under L finite]
    refine primeAverage_mono (fun w ↦ ?_) (hasFiniteSupport_ramificationIdx_sub_one K L)
      (.fun_mul_right _ (finite_preimage_under L finite))
    by_cases mem : w.under (𝓞 K) ∈ S
    · simp [mem]
    · simp [mem, unramified w mem]
  grw [log_rootDiscr_le_add_primeAverage K L, tame_le]
theorem IsUnramifiedOutside.logDegreeRootDiscr_le (unramified : IsUnramifiedOutside K L S)
    (hS : S.Finite) :
    logDegreeRootDiscr L ≤ truncatedCount S + log (rootDiscr K) + 14 * finrank ℚ L := by
  grw [logDegreeRootDiscr, one_add_log_finrank_le, unramified.log_rootDiscr_le hS,
    finrank_top_le_finrank_of_isScalarTower ℚ K L]
  linarith
theorem IsUnramifiedOutside.degreeDiscrError_le
    (unramified : IsUnramifiedOutside K L (S ∪ primesDividing K N)) (hS : S.Finite) (hN : N ≠ 0)
    (B : ℕ) : degreeDiscrError L B ≤
      (finrank K L ^ B + N + 6 * finrank K L + 1) * (truncatedCount S + degreeDiscrError K B) := by
  set n := (finrank K L : ℝ)
  set A := 1 + log (finrank ℚ K)
  have one_le : 1 ≤ n := Nat.one_le_cast.2 finrank_pos
  have log_le : 1 + log (finrank ℚ L) ≤ n * A := by
    grw [← finrank_mul_finrank ℚ K L, Nat.cast_mul,
      log_mul (mod_cast finrank_pos.ne') (by positivity),
      log_le_sub_one_of_pos (x := n) (by positivity)]
    nlinarith [one_le_one_add_log_finrank K]
  have finite := hS.union (finite_setOf_p_dvd hN)
  have count_le : truncatedCount (S ∪ primesDividing K N) ≤ truncatedCount S + N := by
    grw [truncatedCount_union_le finite, truncatedCount_primesDividing_le hN,
      log_le_self N.cast_nonneg]
  set H := truncatedCount S + degreeDiscrError K B
  let Δ := log (rootDiscr K) + truncatedCount S
  obtain ⟨pow_le, discr_le, one_le_H⟩ : A ^ B ≤ H ∧ Δ ≤ H ∧ 1 ≤ H := by
    have one_le_pow : 1 ≤ A ^ B := one_le_pow₀ (one_le_one_add_log_finrank K)
    grind [degreeDiscrError, truncatedCount_nonneg, log_rootDiscr_nonneg]
  calc degreeDiscrError L B ≤ n ^ B * A ^ B + (Δ + N + 6 * n) := by
        grw [degreeDiscrError, log_le, mul_pow, unramified.log_rootDiscr_le finite, count_le,
          ← add_assoc (log _)]
    _ ≤ _ := by linear_combination n ^ B * pow_le + discr_le + (N + 6 * n) * one_le_H
end Relative
variable {N : ℕ}
theorem ramificationIdx_eq_one_of_not_dvd_discr {v : HeightOneSpectrum (𝓞 K)}
    (not_dvd : ¬(v.p : ℤ) ∣ discr K) : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have unramified : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.1 v.prime_p)).1
      not_dvd _ _ (by simp [v.natCast_mem_iff])
  exact Ideal.ramificationIdx_eq_one_iff.2 (.of_restrictScalars ℤ _)
theorem isUnramifiedOutside_discr :
    IsUnramifiedOutside ℚ K (primesDividing ℚ (discr K).natAbs) := fun _ off ↦
  ramificationIdx_eq_one_of_not_dvd_discr (by simpa [Int.natCast_dvd] using off)
theorem differentExponent_le_ramificationIdx_mul (v : HeightOneSpectrum (𝓞 K)) :
    v.differentExponent ℚ ≤
      v.asIdeal.ramificationIdx (𝓞 ℚ) * (1 + Nat.log v.p (finrank ℚ K)) := by
  have hensel := v.differentExponent_le_add_ord_lcmUpto (K := ℚ)
  rw [v.ord_natCast, Nat.factorization_lcmUpto _ v.prime_p] at hensel
  linarith
theorem IsUnramifiedOutside.natAbs_discr_le (h : IsUnramifiedOutside ℚ K (primesDividing ℚ N))
    (hN : N ≠ 0) : (discr K).natAbs ≤ (N * 3 ^ (6 * finrank ℚ K)) ^ finrank ℚ K := by
  have log_le : log (rootDiscr K) ≤ log N + 6 * finrank ℚ K := by
    grw [← truncatedCount_primesDividing_le (K := ℚ) hN]
    simpa using h.log_rootDiscr_le (finite_setOf_p_dvd hN)
  rify
  grw [le_exp_log |_|, ← finrank_mul_log_rootDiscr, log_le, ← exp_one_lt_three]
  simp [exp_nat_mul, exp_add, exp_log, hN.pos]
end NumberField
end

-- Lib.NumberField.Ideal.Kummer
section
open Module IsDedekindDomain IntermediateField
variable {K E : Type*} [Field K] [Field E] [Algebra K E] {l : ℕ}
theorem IntermediateField.finrank_adjoin_le_of_pow_eq (hl : 0 < l) {z : K} {θ : E}
    (pow_eq : θ ^ l = algebraMap K E z) : finrank K K⟮θ⟯ ≤ l := by
  have monic := Polynomial.monic_X_pow_sub_C z hl.ne'
  have root : Polynomial.aeval θ (.X ^ l - .C z : Polynomial K) = 0 := by simp [pow_eq]
  rw [adjoin.finrank ⟨_, monic, root⟩]
  simpa using Polynomial.natDegree_le_natDegree (minpoly.min K θ monic root)
theorem IntermediateField.cardLE_Iic [IsGalois K E] (L : IntermediateField K E)
    [FiniteDimensional K L] : (Set.Iic L).CardLE (2 ^ finrank K L) := by
  let fixing (F : IntermediateField K E) := {σ : L →ₐ[K] E | ∀ x : L, x.1 ∈ F → σ x = x}
  have le {F F'} (hF : F ≤ L) (subset : fixing F' ⊆ fixing F) : F ≤ F' := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F']
    intro x hx g
    have mem : g.1.toAlgHom.comp L.val ∈ fixing F' := fun y hy ↦ g.2 ⟨y, hy⟩
    exact subset mem ⟨x, hF hx⟩ hx
  refine Set.CardLE.of_injOn (f := fixing) ⟨Set.finite_univ, ?_⟩ (Set.mapsTo_univ ..)
    fun F hF F' hF' eq ↦ (le hF eq.ge).antisymm (le hF' eq.le)
  simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (card_algHom_le_finrank K L E)
theorem IsGalois.exists_eq_mul_pow_of_forall_div_eq [IsGalois K E] [NeZero l] {a b : K} {s t : E}
    (hs : s ^ l = algebraMap K E a) (ht : t ^ l = algebraMap K E b) (hb : b ≠ 0)
    (same : ∀ σ : Gal(E/K), σ s / s = σ t / t) : ∃ y, a = b * y ^ l := by
  have ne : t ≠ 0 := ne_zero_pow (NeZero.ne l) (by simpa [ht])
  have fixed (σ : Gal(E/K)) : σ (s / t) = s / t :=
    eq_of_div_eq_one (by simp [div_div_div_comm (σ s), same, ne])
  obtain ⟨y, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fixed
  exact ⟨y, (algebraMap K E).injective (by simp [eq, ← hs, ← ht, ← mul_pow, mul_div_cancel₀, ne])⟩
theorem NumberField.exists_kummerChar [NeZero l] {u : Kˣ} {t : E} (root : t ^ l = algebraMap K E u)
    {ζ : K} (hζ : IsPrimitiveRoot ζ l) (φ : E →+* ℂ) :
    ∃ ψ : Gal(E/K) →* ℂˣ, ψ ^ l = 1 ∧ (∀ σ, (ψ σ : ℂ) = φ (σ t / t)) ∧ ∀ σ, ψ σ = 1 ↔ σ t = t := by
  have ne : t ≠ 0 := fun zero => by simpa [zero, NeZero.ne l] using root.symm
  have power (σ : Gal(E/K)) : (σ t / t) ^ l = 1 := by simp [div_pow, ← map_pow σ, root]
  have fixed (σ τ : Gal(E/K)) : σ (τ t / t) = τ t / t := by
    obtain ⟨i, -, eq⟩ :=
      (hζ.map_of_injective (algebraMap K E).injective).eq_pow_of_pow_eq_one (power τ)
    simp [← eq]
  let ψ : Gal(E/K) →* ℂ :=
    { toFun σ := φ (σ t / t)
      map_one' := by simp [ne]
      map_mul' σ τ := by
        rw [← fixed σ τ]
        simp [field, ne] }
  have order (σ) : ψ σ ^ l = 1 := by simpa [ψ] using (have eqStep1 := power σ; congr(φ ($eqStep1)))
  refine ⟨ψ.toHomUnits, MonoidHom.ext fun σ => Units.ext (order σ), fun _ => rfl, fun σ => ?_⟩
  simp [ψ, Units.ext_iff, div_eq_one_iff_eq, ne, φ.injective.eq_iff]
theorem IntermediateField.cardLE_setOf_mem_of_pow_eq [IsGalois K E] (L : IntermediateField K E)
    [FiniteDimensional K L] (hl : 0 < l) {ι : Type*} {z : ι → K} {θ : ι → E} (hz : ∀ i, z i ≠ 0)
    (pow_eq : ∀ i, θ i ^ l = algebraMap K E (z i))
    (inj : ∀ i j (y : K), z i = z j * y ^ l → i = j) :
    {i | θ i ∈ L}.CardLE (l ^ finrank K L) := by
  have : NeZero l := ⟨hl.ne'⟩
  have ratio_pow (i : {i | θ i ∈ L}) (σ : L →ₐ[K] E) : (σ ⟨θ i, i.2⟩ / θ i) ^ l = 1 := by
    have pow_eq' : (⟨θ i, i.2⟩ : L) ^ l = algebraMap K L (z i) := Subtype.ext (pow_eq i)
    rw [div_pow, ← map_pow, pow_eq', pow_eq, σ.commutes, div_self (by simpa using hz i)]
  let ratio (i) (σ : L →ₐ[K] E) : rootsOfUnity l E := rootsOfUnity.mkOfPowEq _ (ratio_pow i σ)
  have ratio_injective : Function.Injective ratio := fun i j hij ↦ by
    obtain ⟨y, hy⟩ := IsGalois.exists_eq_mul_pow_of_forall_div_eq (pow_eq i) (pow_eq j) (hz j)
      fun g ↦ congr((($hij (g.toAlgHom.comp L.val) : Eˣ) : E))
    exact Subtype.ext (inj i j y hy)
  refine ⟨.of_injective ratio ratio_injective, mod_cast ?_⟩
  grw [← Nat.card_coe_set_eq, Nat.card_le_card_of_injective ratio ratio_injective, Nat.card_fun]
  exact pow_le_pow (card_rootsOfUnity E l) hl (card_algHom_le_finrank K L E)
namespace NumberField
variable [NumberField K]
theorem IsUnramifiedOutside.adjoin_of_pow_eq {N : ℕ}
    (hK : IsUnramifiedOutside ℚ K (primesDividing ℚ N)) {θ : E} {z : K}
    (pow_eq : θ ^ l = algebraMap K E z) (hl : 0 < l)
    (dvd_ord : ∀ v : HeightOneSpectrum (𝓞 K), ¬v.p ∣ N → (l : ℤ) ∣ v.ord z) :
    ∃ _ : NumberField K⟮θ⟯, finrank ℚ K⟮θ⟯ ≤ finrank ℚ K * l ∧
      IsUnramifiedOutside ℚ K⟮θ⟯ (primesDividing ℚ (l * N)) := by
  have := adjoin.finiteDimensional (IsIntegral.of_pow hl (pow_eq ▸ isIntegral_algebraMap))
  have : NumberField K⟮θ⟯ := .of_module_finite K _
  refine ⟨this, ?degree, fun w hw ↦ ?unramified⟩
  case degree => grw [← finrank_mul_finrank ℚ K K⟮θ⟯, finrank_adjoin_le_of_pow_eq hl pow_eq]
  case unramified =>
    have not_dvd : ¬w.p ∣ l * N := by simpa using hw
    have off : ¬(w.under (𝓞 K)).p ∣ N := by simpa using mt (·.mul_left l) not_dvd
    have relative : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      w.ramificationIdx_eq_one_of_dvd_ord (adjoin_preimage_val_eq_top K {θ})
        (mt (·.mul_right N) not_dvd)
        fun t (eq : t.1 = θ) ↦ ⟨z, dvd_ord _ off, Subtype.ext (by simp [eq, pow_eq])⟩
    rw [(w.under (𝓞 K)).asIdeal.ramificationIdx_tower, relative, hK _ (by simpa using off)]
variable (K) in
open FractionalIdeal nonZeroDivisors in
theorem exists_torsion_classGroup_representatives (hl : 0 < l) :
    ∃ z : {c : ClassGroup (𝓞 K) // c ^ l = 1} → K, (∀ c, z c ≠ 0) ∧
      (∀ c (v : HeightOneSpectrum (𝓞 K)), (l : ℤ) ∣ v.ord (z c)) ∧
      ∀ c c' (y : K), z c = z c' * y ^ l → c = c' := by
  choose I mk_eq using fun c : {c : ClassGroup (𝓞 K) // c ^ l = 1} ↦ ClassGroup.mk0_surjective c.1
  have principal (c) : ∃ z ≠ (0 : K), spanSingleton (𝓞 K)⁰ z = I c ^ l := by
    simpa [coeIdeal_pow] using (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K (I := 1)
      (J := I c ^ l)).1 (by simp [mk_eq, c.2])
  choose z z_ne pow_eq using principal
  refine ⟨z, z_ne, fun c v ↦ ?_, fun c c' y hy ↦ ?_⟩
  · simp [v.ord_eq_count, pow_eq, count_pow]
  ·
    have eq : spanSingleton (𝓞 K)⁰ y * I c' = I c :=
      pow_left_injective hl.ne' (by simp [mul_pow, ← pow_eq, hy, mul_comm])
    rw [Subtype.ext_iff, ← mk_eq, ← mk_eq, eq_comm,
      ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K]
    exact ⟨y, fun zero ↦ z_ne c (by simp [hy, zero, hl.ne']), eq⟩
end NumberField
end

-- New.Seed.Uncrossing.Grid
section
open Finset Classical
open Fintype (card)
namespace PlaneNet
open Circuit
variable {D : Type} [Fintype D] {n q : ℕ} {F : List D → ℤ}
abbrev IsPlanarCount := IsPlanarContraction (D := D) {0, 1}
theorem IsPlanarCount.sum_append {p : ℕ} (h : IsPlanarCount n (q + p) (F ∘ .ofFn)) :
    IsPlanarCount (n + p) q ((fun x => ∑ s : Fin p → D, F (x ++ .ofFn s)) ∘ .ofFn) := by
  induction p generalizing q with
  | zero => simpa using h
  | succ p ih =>
    rw [show q + (p + 1) = q + 1 + p by omega] at h
    refine (ih h).step (j' := 0) (k := 0) (T := fun _ _ => 1) (by omega) (by simp) ?_
    simp +contextual [← (Fin.consEquiv fun _ => D).sum_comp, Fintype.sum_prod_type]
variable {ι : Type} {X L Z us : List ι} {Φ : (ι → D) → ℤ} {u v : ι}
variable (n us Φ) in
def IsPlanarCountOn : Prop :=
  ∃ F : List D → ℤ, IsPlanarCount n us.length (F ∘ .ofFn) ∧ ∀ η, Φ η = F (us.map η)
namespace IsPlanarCountOn
theorem test_pair (h : IsPlanarCountOn n (X ++ L ++ Z) Φ) (hL : L = [v] ∨ L = [v, u])
    (p : D → D → Prop) :
    IsPlanarCountOn (n + 1) (X ++ [u, v] ++ Z) fun η => if p (η u) (η v) then Φ η else 0 := by
  obtain ⟨F, count, value⟩ := h
  let T (m l : List D) : ℤ := if l = m.reverse.take L.length ∧ m.Pairwise p then 1 else 0
  let i := X.length
  let G (s : List D) := ∑ l : Fin L.length → D,
    T ((s.drop i).take 2) (.ofFn l) * F (s.take i ++ .ofFn l ++ (s.drop i).drop 2)
  have cut {x m z : List D} (hx : x.length = i) (hm : m.length = 2) :
      G (x ++ m ++ z) = ∑ l : Fin L.length → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z) := by
    simp [G, ← hx, ← hm, -List.drop_drop]
  refine ⟨G, ?_, fun η => ?_⟩
  ·
    rw [List.length_append, List.length_append] at count ⊢
    exact count.step (T := T) (by grind) (fun _ _ => by unfold T; split_ifs <;> simp)
      fun _ _ _ hx hm _ => cut hx hm
  ·
    have passes (l : Fin L.length → D) : T [η u, η v] (.ofFn l) =
        if l = η ∘ L.get ∧ p (η u) (η v) then 1 else 0 := by
      obtain rfl | rfl := hL <;> simp [T, funext_iff, Fin.forall_fin_succ]
    have old : .ofFn (η ∘ L.get) = L.map η := by rw [← List.map_ofFn, List.ofFn_get]
    rw [List.map_append, List.map_append, cut (by simp [i]) rfl]
    simp [passes, ite_and, old, value]
theorem insert_strand (h : IsPlanarCountOn n (X ++ Z) Φ) (ne : Z ≠ []) (u : ι)
    (r : ι → D → D → Prop) : IsPlanarCountOn (n + Z.length) (X ++ u :: Z)
      fun η => if ∀ v ∈ Z, r v (η u) (η v) then Φ η else 0 := by
  induction Z, ne using List.recNeNil generalizing X with
  | singleton v =>
    simpa using test_pair (u := u) (Z := []) (by simpa using h) (.inl rfl) (r v)
  | cons v Z _ ih =>
    have near := ih (X := X ++ [v]) (by simpa)
    rw [show X ++ [v] ++ u :: Z = X ++ [v, u] ++ Z by simp] at near
    simpa [← ite_and] using! near.test_pair (.inr rfl) (r v)
theorem forall_pairs (ne : us ≠ []) (r : ι → ι → D → D → Prop) : IsPlanarCountOn (us.length ^ 2) us
    fun η => if ∀ u ∈ us, ∀ v ∈ us, r u v (η u) (η v) then 1 else 0 := by
  induction us, ne using List.recNeNil with
  | singleton u =>
    exact ⟨fun s => if ∀ a ∈ s, r u u a a then 1 else 0, .single (by simp) (by grind), by simp⟩
  | cons u us ne grid =>
    obtain ⟨F, count, value⟩ :=
      insert_strand (X := []) grid ne u fun v a b => r u u a a ∧ r u v a b ∧ r v u b a
    exact ⟨F, count.mono (by simp; lia), by grind [List.head_mem ne]⟩
end IsPlanarCountOn
theorem isPlanarCount_of_pairs {W Y : Type} [Fintype W] [Fintype Y] (hq : 0 < q) {var : W → Y → D}
    (injective : Function.Injective fun y w => var w y) (glue : IsCheckedOnPairs var)
    (test : Fin q → W → D → D → Prop) :
    IsPlanarCount ((q + card W + 1) ^ 2) q fun x => #{y | ∀ i w, test i w (x i) (var w y)} := by
  let r : Fin q ⊕ W → Fin q ⊕ W → D → D → Prop
    | .inl i, .inr w => test i w
    | .inr v, .inr w => fun a b => ∃ y, a = var v y ∧ b = var w y
    | _, .inl _ => ⊤
  have solutions (x : Fin q → D) : #{y | ∀ i w, test i w (x i) (var w y)} =
      #{s : W → D | ∀ u v, r u v (u.elim x s) (v.elim x s)} := by
    refine card_bij (fun y _ w => var w y) ?solves (fun _ _ _ _ eq => injective eq) ?onto <;>
      simp only [mem_filter_univ]
    case solves => simpa +contextual [r] using fun y _ _ _ => ⟨y, rfl, rfl⟩
    case onto =>
      intro s solves
      obtain ⟨y, values⟩ := glue s fun v w => solves (.inr v) (.inr w)
      obtain rfl : s = (var · y) := funext values
      exact ⟨y, fun i w => solves (.inl i) (.inr w), rfl⟩
  let number := (Fintype.equivFin W).symm
  let us : List (Fin q ⊕ W) := .ofFn .inl ++ .ofFn (.inr ∘ number)
  obtain ⟨F, grid, tests⟩ := IsPlanarCountOn.forall_pairs (us := us) (by simp [us, hq.ne']) r
  rw [show us.length = q + card W by simp [us]] at grid
  convert grid.sum_append.mono (k := (q + card W + 1) ^ 2) (by lia) using 2 with x
  rw [solutions, natCast_card_filter]
  refine Fintype.sum_bijective _ number.bijective.comp_right _ _ fun s => ?_
  have all (u) : u ∈ us := by cases u <;> simp [us, ← number.eq_symm_apply]
  have values : us.map (Sum.elim x s) = .ofFn x ++ .ofFn (s ∘ number) := by
    simp [us, Function.comp_def]
  simpa [values, all] using tests (Sum.elim x s)
theorem isPlanarCount_of_hasCircuitOfLevel {Ω : Type} [HasCode Ω] {ℓ s : ℕ}
    {σ : GrowthScale} {shown : Ω → Bits q} {p : Ω → Prop} (hq : 0 < q)
    (h : HasCircuitOfLevel ℓ σ s fun ω => (shown ω, p ω)) :
    IsPlanarCount ((q + (size Ω + (q + 1) + σ s) + 1) ^ 2) q fun x : Fin q → Bits (ℓ + 8) =>
      #{ω | (fun i _ => shown ω i) = x ∧ p ω} := by
  obtain ⟨G, few, finds⟩ := h
  let A := BitIndex (Ω × Bits q × Prop) ⊕ {w ∈ G | ∀ i, Computes G fun ω => w ω i}
  let var : A → Ω → Bits (ℓ + 8)
    | .inl b => fun ω _ => code (ω, shown ω, p ω) b
    | .inr w => w
  have count : card A ≤ size Ω + (q + 1) + σ s := by
    grw [Fintype.card_sum, Fintype.card_coe, card_filter_le, few]
    simp
  let bit (b) : A := .inl (.inl b)
  let output (b) : A := .inl (.inr b)
  let test (i w) (a d : Bits (ℓ + 8)) :=
    (w = output (.inl (i, ())) → d = a) ∧ (w = output (.inr ()) → d 0)
  have passes (x ω) : (fun i _ => shown ω i) = x ∧ p ω ↔ ∀ i w, test i w (x i) (var w ω) := by
    have := Fin.pos_iff_nonempty.1 hq
    simp only [test, forall_and, forall_eq, forall_const]
    exact and_congr funext_iff decide_eq_true_iff.symm
  simp only [passes]
  convert (isPlanarCount_of_pairs hq ?injective ?glue test).mono (by grw [count])
  case injective =>
    exact fun ω ω' eq => code_injective (funext fun b => congr($eq (bit b) 0))
  case glue =>
    refine isCheckedOnPairs_of_computes (G := G) ?computed ?inputs ?gates
    case computed =>
      rintro ((b | b) | ⟨w, hw⟩) j
      · exact .input b
      · exact finds b
      · exact (mem_filter.1 hw).2 j
    case inputs => exact fun b => ⟨bit b, 0, fun _ => rfl⟩
    case gates => exact fun w mem reads => ⟨.inr ⟨w, mem_filter.2 ⟨mem, reads⟩⟩, rfl⟩
end PlaneNet
end

-- Lib.Valuation.Divisorial.Basic
section
section
namespace FunctionField
end FunctionField
open FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} {n : ℕ}
  {E : ValuationSubring K}
theorem IntermediateField.trdeg_le (F : IntermediateField k K) :
    Algebra.trdeg F K ≤ Algebra.trdeg k K :=
  le_add_self.trans (trdeg_add_eq k F).le
theorem FunctionField.trdeg_le_card_add_one (hn : Algebra.trdeg k K = n) :
    Algebra.trdeg k K ≤ Fintype.card (Fin (n - 1)) + 1 := by
  rw [hn, Fintype.card_fin]
  exact_mod_cast le_tsub_add
theorem FunctionField.IsDivisorial.of_curve (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (hE : E.IsOver F) (ne_top : E ≠ ⊤) (curve : Algebra.trdeg F K ≤ 1) :
    IsDivisorial k E :=
  ⟨ne_top, .restrictScalars k (⊥ : IntermediateField F K), fun ⟨_, c, eq⟩ ↦ eq ▸ hE c,
    (IntermediateField.trdeg_le ⊥).trans curve⟩
theorem FunctionField.IsDivisorial.restrictScalars {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (hE : IsDivisorial F E) : IsDivisorial k E :=
  have ⟨F', constants, curve⟩ := hE.exists_curve
  ⟨hE.ne_top, F'.restrictScalars k, constants, curve⟩
theorem FunctionField.isDivisorial_of_isGaussFamily [Fintype ι] {u : ι → K} (hE : E.IsOver k) (ne_top : E ≠ ⊤)
    (hu : E.valuation.IsGaussFamily k u) (dim : Algebra.trdeg k K ≤ Fintype.card ι + 1) :
    IsDivisorial k E :=
  ⟨ne_top, _, hu.isOver_adjoin hE, hu.algebraicIndependent.trdeg_adjoin_le_one dim⟩
theorem FunctionField.isDivisorial_iff (hn : Algebra.trdeg k K = n) : IsDivisorial k E ↔
    E.IsOver k ∧ E ≠ ⊤ ∧ ∃ u : Fin (n - 1) → K, E.valuation.IsGaussFamily k u := by
  refine ⟨fun divisor ↦ ?_, fun ⟨hE, ne_top, u, hu⟩ ↦ ?_⟩
  ·
    obtain ⟨F, constants, curve⟩ := divisor.exists_curve
    have tower : n ≤ Algebra.trdeg k F + 1 := by grw [← hn, ← curve, trdeg_add_eq]
    have base : (n - 1 : ℕ) ≤ Algebra.trdeg k F := by cases n <;> simp_all
    obtain ⟨t, ht⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg base
    refine ⟨divisor.isOver, divisor.ne_top, algebraMap F K ∘ t,
      divisor.isOver.isGaussFamily_iff.2 fun P hP ↦ ?_⟩
    rw [MvPolynomial.aeval_algebraMap_apply]
    exact constants.valuation_algebraMap (mt (ht.eq_zero_of_aeval_eq_zero P) hP)
  · exact isDivisorial_of_isGaussFamily hE ne_top hu (trdeg_le_card_add_one hn)
theorem IsTranscendenceBasis.adjoin_ne {z : ι → K} (hz : IsTranscendenceBasis k z) (i : ι) :
    IsTranscendenceBasis (IntermediateField.adjoin k (.range fun j : {j // j ≠ i} ↦ z j))
      fun _ : Unit ↦ z i := by
  classical
  let e := (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i)
  have split :
      IsTranscendenceBasis k (Sum.elim (fun j : {j // j ≠ i} ↦ z j) fun _ : Unit ↦ z i) := by
    convert hz.comp_equiv e
    ext (j | j) <;> simp [e]
  exact split.adjoin_of_sumElim.2
theorem FunctionField.exists_place_ring_eq [CharZero k] [Algebra.EssFiniteType k K] {F : IntermediateField k K}
    (hE : E.IsOver F) (ne_top : E ≠ ⊤) (curve : Algebra.trdeg F K ≤ 1) :
    ∃ (_ : Curve.IsFunctionField F K) (P : Curve.Place F K), P.ring = E := by
  have := Algebra.charZero_of_charZero k F
  have := Algebra.EssFiniteType.of_comp k F K
  obtain ⟨a, pole⟩ : ∃ a, a ∉ E := by simpa [eq_top_iff, IsConcreteLE.le_iff] using ne_top
  have : Algebra.Transcendental F K := ⟨a, fun ha ↦ pole (hE.mem_of_isIntegral ha.isIntegral)⟩
  have : Curve.IsFunctionField F K :=
    .of_trdeg_eq_one (curve.antisymm (Cardinal.one_le_iff_pos.2 (trdeg_pos F K)))
  exact ⟨this, (Curve.eq_top_or_exists_ring_eq E hE).resolve_left ne_top⟩
theorem FunctionField.IsDivisorial.isDiscreteValuationRing [CharZero k] [Algebra.EssFiniteType k K]
    (hE : IsDivisorial k E) : IsDiscreteValuationRing E := by
  obtain ⟨F, constants, curve⟩ := hE.exists_curve
  obtain ⟨_, P, rfl⟩ := exists_place_ring_eq constants hE.ne_top curve
  infer_instance
open IntermediateField in
theorem IsTranscendenceBasis.exists_isDivisorial {z : ι → K}
    (hz : IsTranscendenceBasis k z) (i : ι) : ∃ E : ValuationSubring K, IsDivisorial k E := by
  let F := adjoin k (.range fun j : {j // j ≠ i} ↦ z j)
  have basis : IsTranscendenceBasis F fun _ : Unit ↦ z i := hz.adjoin_ne i
  obtain ⟨E, constants, pole⟩ : ∃ E : ValuationSubring K, E.IsOver F ∧ z i ∉ E := by
    simpa [isIntegral_iff_forall_mem_valuationSubring] using
      mt IsIntegral.isAlgebraic (basis.1.transcendental ())
  exact ⟨E, fun top ↦ pole (by simp [top]), F, constants, by simp [basis.trdeg_eq_fintypeCard]⟩
theorem FunctionField.IsDivisorial.of_liesOver {F K : Type} [Field F] [Field K] [Algebra k F] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [Algebra.IsAlgebraic F K] {E : ValuationSubring K}
    {P : ValuationSubring F} (hP : IsDivisorial k P) (above : E.LiesOver P) : IsDivisorial k E := by
  subst above
  obtain ⟨F₀, constants, curve⟩ := hP.exists_curve
  have ne_top : E ≠ ⊤ := fun top ↦ hP.ne_top (top ▸ rfl)
  have dim : Algebra.trdeg F₀ K ≤ 1 := by
    rwa [← trdeg_add_eq F₀ F, trdeg_eq_zero (R := F), add_zero]
  exact .of_curve F₀ constants ne_top dim
section Ramification
variable {L : Type*} [Field L] [Algebra K L]
structure FunctionField.HasRamificationIndex (O : ValuationSubring L) (P : ValuationSubring K) (e : ℕ) :
    Prop where
  liesOver : O.LiesOver P
  pos : 0 < e
  ord_eq (a : K) : ord O (algebraMap K L a) = e * ord P a
theorem FunctionField.exists_hasRamificationIndex_comap (O : ValuationSubring L) [IsDiscreteValuationRing O]
    [IsDiscreteValuationRing (O.comap (algebraMap K L))] :
    ∃ e, HasRamificationIndex O (O.comap (algebraMap K L)) e := by
  let j := algebraMap K L
  let P := O.comap j
  obtain ⟨π, -, hπ : ord P π = 1⟩ := exists_ord_eq P 1
  have equiv : P.discreteValuation.IsEquiv (O.discreteValuation.comap j) :=
    (P.isEquiv_discreteValuation.trans (O.isEquiv_valuation_comap j)).trans
      (O.isEquiv_discreteValuation.comap j).symm
  have pos : 0 < ord O (j π) := equiv.ord_pos hπ
  have ord_eq (a) : ord O (j a) = ord O (j π) * ord P a := equiv.ord_eq_mul hπ a
  lift ord O (j π) to ℕ using pos.le with e
  exact ⟨e, rfl, mod_cast pos, ord_eq⟩
end Ramification
theorem FunctionField.IsDivisorial.exists_hasRamificationIndex {K L : Type} [Field K] [Field L] [Algebra k K]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [CharZero k]
    [Algebra.EssFiniteType k K] {P : ValuationSubring K} (hP : IsDivisorial k P) :
    ∃ (O : ValuationSubring L) (e : ℕ), HasRamificationIndex O P e := by
  obtain ⟨O, rfl⟩ := P.exists_liesOver (L := L)
  have : Algebra.EssFiniteType k L := .comp k K L
  have := hP.isDiscreteValuationRing
  have := (hP.of_liesOver rfl).isDiscreteValuationRing
  exact ⟨O, exists_hasRamificationIndex_comap O⟩
end
end

-- Lib.Height.Roots
section
open Function Real NumberField
namespace MvPolynomial
variable {σ K : Type*} [Field K] [CharZero K]
noncomputable def coeffHeight (P : MvPolynomial σ K) : ℝ :=
  ∑ a ∈ P.support, absLogHeight₁ (P.coeff a)
theorem totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {φ : R →+* S}
    (P : MvPolynomial σ R) (hφ : Injective φ) : (map φ P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective P hφ]
end MvPolynomial
section
namespace Polynomial
end Polynomial
open Polynomial
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {α : K} {N : ℕ}
theorem Polynomial.absLogHeight₁_le_of_isRoot {P : K[X]} (hP : P ≠ 0) (root : P.IsRoot α)
    (degree_le : P.natDegree ≤ N) :
    absLogHeight₁ α ≤ affineAbsLogHeight (fun i : Fin (N + 1) ↦ P.coeff i) + log N := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero
    (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hP root)).ne'
  let A : Matrix (Fin 2) (Fin (n + 1)) K := ![fun i ↦ P.coeff i, Pi.single 0 (P.coeff (n + 1))]
  let v (i : Fin (n + 1)) := α ^ (i : ℕ)
  have ratio : A.mulVec v 0 / A.mulVec v 1 = -α ^ (n + 1) := by
    rw [IsRoot, eval_eq_sum_range, hn, Finset.sum_range_succ, Finset.sum_range, add_eq_zero_iff_eq_neg] at root
    simp [A, v, Matrix.mulVec, dotProduct, Pi.single_apply, root, neg_div, ← hn, hP]
  have entries_le : absLogHeight (fun p : _ × _ ↦ A p.1 p.2) ≤
      affineAbsLogHeight fun i : Fin (N + 1) ↦ P.coeff i :=
    absLogHeight_le_of_range_subset fun
      | (0, i) => .inr ⟨some ⟨i, by omega⟩, rfl⟩
      | (1, 0) => .inr ⟨some ⟨n + 1, by omega⟩, rfl⟩
      | (1, ⟨i + 1, _⟩) => .inl rfl
  have le : (n + 1 : ℕ) * absLogHeight₁ α ≤
      log N + affineAbsLogHeight (fun i : Fin (N + 1) ↦ P.coeff i) + n * absLogHeight₁ α := by
    grw [← absLogHeight₁_pow, ← absLogHeight₁_neg, ← ratio, absLogHeight₁_div_le_absLogHeight,
      absLogHeight_mulVec_le, entries_le, absLogHeight_powers_le α Fin.is_le, Fintype.card_fin,
      hn.ge.trans degree_le]
  push_cast at le
  linarith
theorem Polynomial.affineAbsLogHeight_coeff_prod_X_sub_C_le {ι : Type*} [Fintype ι] (α : ι → K) :
    affineAbsLogHeight (fun i : Fin N ↦ (∏ j, (X - C (α j))).coeff i) ≤
      Fintype.card ι * log 2 + ∑ j, absLogHeight₁ (α j) := by
  classical
  let m (t : Finset ι) := ∏ j ∈ t, -α j
  let A : Matrix (Option (Fin N)) (Finset ι) K
    | none, t => if t = ∅ then 1 else 0
    | some i, t => if i = tᶜ.card then 1 else 0
  have vieta : (·.elim 1 fun i : Fin N ↦ (∏ j, (X - C (α j))).coeff i) = A.mulVec m := by
    simp only [sub_eq_neg_add, ← C_neg, Fintype.prod_add, ← map_prod]
    ext (_ | i) <;> simp [A, m, Matrix.mulVec, dotProduct, coeff_X_pow, -map_prod]
  have A_eq : absLogHeight (fun p : _ × _ ↦ A p.1 p.2) = 0 :=
    absLogHeight_eq_zero_of_eq_zero_or_one (by rintro ⟨_ | _, t⟩ <;> simp [A, em'])
  have m_le : absLogHeight m ≤ ∑ j, absLogHeight₁ (α j) := by
    simpa [m] using absLogHeight_prod_finset_le (-α) id
  grw [affineAbsLogHeight, vieta, absLogHeight_mulVec_le, A_eq, m_le]
  simp
theorem NumberField.affineAbsLogHeight_coeff_minpoly_le {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [FiniteDimensional K L] (x : L) :
    affineAbsLogHeight (fun i : Fin N ↦ (minpoly K x).coeff i) ≤
      Module.finrank K L * (absLogHeight₁ x + 1) := by
  classical
  have nonneg := absLogHeight₁_nonneg x
  let roots := (minpoly K x).aroots (AlgebraicClosure K)
  have factor : (minpoly K x).map (algebraMap K _) = ∏ y : roots, (X - C y.1) :=
    ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((minpoly.monic (.of_finite K x)).map _)).trans
      (congrArg _ (roots.map_univ _).symm)
  have conjugate (y : roots) : absLogHeight₁ y.1 = absLogHeight₁ x := by
    obtain ⟨φ, eq : φ x = y.1⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly _ x).ge
      (mem_rootSet.2 (mem_aroots.1 (Multiset.coe_mem (x := y))))
    exact eq ▸ absLogHeight₁_map φ x
  calc _ ≤ (minpoly K x).natDegree * (log 2 + absLogHeight₁ x) := by
        simpa [← factor, conjugate, roots, IsAlgClosed.card_roots_eq_natDegree, mul_add] using
          affineAbsLogHeight_coeff_prod_X_sub_C_le (N := N) fun y : roots ↦ y.1
    _ ≤ _ := by grw [minpoly.natDegree_le, log_two_le_one, add_comm]
end
end

-- Lib.Abelian.Form.TopDegree
section
noncomputable section
section
namespace FunctionField
end FunctionField
open FunctionField
variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
theorem FunctionField.formIn_eq_smul_topWedge (m : TopFormModel L K g) (L' K' : Type) [Field L'] [Field K']
    [Algebra L' K'] [Algebra K K'] :
    m.formIn L' K' = algebraMap K K' m.coeff • topWedge L' fun j ↦ algebraMap K K' (m.coord j) :=
  rfl
theorem IsTranscendenceBasis.exists_topFormModel_coeff_eq_coord_eq
    [Algebra.EssFiniteType L K] {x : Fin g → K}
    (hx : IsTranscendenceBasis L x) {φ : K} (hφ : φ ≠ 0) :
    ∃ m : TopFormModel L K g, (m.coeff : K) = φ ∧ ∀ j, (m.coord j : K) = x j := by
  obtain ⟨T, hT⟩ := IntermediateField.fg_top L K
  let R := Algebra.adjoin L (insert φ (Set.range x) ∪ T)
  have isFractionRing : IsFractionRing R K :=
    Subalgebra.isFractionRing_of_adjoin_eq_top hT
      (Set.subset_union_right.trans Algebra.subset_adjoin)
  let m : TopFormModel L K g :=
    { ring := R
      ring_fg := Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩
      isFractionRing
      coord j := ⟨x j, Algebra.subset_adjoin (by simp)⟩
      isTranscendenceBasis := hx
      coeff := ⟨φ, Algebra.subset_adjoin (by simp)⟩
      coeff_ne_zero := Subtype.coe_ne_coe.1 hφ }
  exact ⟨m, rfl, fun _ => rfl⟩
section Map
variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {a : L →+* L'} {j : K →+* K'}
  (hj : j.comp (algebraMap L K) = (algebraMap L' K').comp a) {φ : K} {x : Fin g → K}
include hj
theorem FunctionField.exists_map_smul_topWedge_eq : ∃ F : ⋀[K]^g Ω[K⁄L] →+ ⋀[K']^g Ω[K'⁄L'],
    ∀ (φ : K) x, F (φ • topWedge L x) = j φ • topWedge L' (j ∘ x) := by
  algebraize [a, j, (algebraMap L' K').comp a]
  have : IsScalarTower L K K' := .of_algebraMap_eq' hj.symm
  let f := KaehlerDifferential.map L L' K K'
  let wedge := exteriorPower.ιMulti K' g (M := Ω[K'⁄L'])
  let F := exteriorPower.alternatingMapLinearEquiv <| AlternatingMap.compLinearMap
    { wedge.toMultilinearMap.restrictScalars K with map_eq_zero_of_eq' := wedge.map_eq_zero_of_eq' }
    f
  refine ⟨F.toAddMonoidHom, fun φ x ↦ ?_⟩
  calc F (φ • topWedge L x) = φ • wedge fun i ↦ f (KaehlerDifferential.D L K (x i)) := by
        rw [topWedge, map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        rfl
    _ = algebraMap K K' φ • wedge fun i ↦ KaehlerDifferential.D L' K' (algebraMap K K' (x i)) := by
        simp [f]
theorem FunctionField.RegularOn.map {R : Set K'} (h : RegularOn L (j ⁻¹' R) (φ • topWedge L x)) :
    RegularOn L' R (j φ • topWedge L' (j ∘ x)) := by
  obtain ⟨F, F_eq⟩ := exists_map_smul_topWedge_eq hj (g := g)
  obtain ⟨n, ψ, f, mem, eq_sum : _ = ∑ k, ψ k • topWedge L (f k)⟩ := h
  refine ⟨n, fun k => j (ψ k), fun k => j ∘ f k, mem, ?_⟩
  simpa only [map_sum, F_eq] using! congrArg F eq_sum
end Map
variable {S : Type} [SetLike S K] [SubringClass S K]
theorem FunctionField.regularOn_smul_topWedge {R : Set K} {φ : K} {x : Fin g → K} (hφ : φ ∈ R)
    (hx : ∀ i, x i ∈ R) : RegularOn L R (φ • topWedge L x) :=
  ⟨1, fun _ ↦ φ, fun _ ↦ x, fun _ ↦ ⟨hφ, hx⟩, by simp [topWedge]⟩
theorem FunctionField.regularOn_iff_mem_span {O : S} {ω : ⋀[K]^g Ω[K⁄L]} : RegularOn L (O : Set K) ω ↔
    ω ∈ Submodule.span O (topWedge L '' {x | ∀ i, x i ∈ O}) := by
  constructor
  · rintro ⟨n, a, f, mem, rfl⟩
    exact sum_mem fun k _ ↦
      Submodule.smul_mem _ (⟨a k, (mem k).1⟩ : O) (Submodule.subset_span ⟨f k, (mem k).2, rfl⟩)
  · rw [Submodule.mem_span_set']
    rintro ⟨n, a, x, rfl⟩
    choose f mem eq using fun k ↦ (x k).2
    exact ⟨n, (a ·), f, fun k ↦ ⟨(a k).2, mem k⟩, by simp only [← eq]; rfl⟩
theorem FunctionField.RegularOn.smul {O : S} {c : K} (hc : c ∈ O) {ω : ⋀[K]^g Ω[K⁄L]}
    (hω : RegularOn L (O : Set K) ω) : RegularOn L (O : Set K) (c • ω) :=
  regularOn_iff_mem_span.2 (Submodule.smul_mem _ (⟨c, hc⟩ : O) (regularOn_iff_mem_span.1 hω))
theorem FunctionField.RegularOn.mono {R R' : Set K} (h : R ⊆ R') {ω : ⋀[K]^g Ω[K⁄L]} (hω : RegularOn L R ω) :
    RegularOn L R' ω := by
  obtain ⟨n, a, f, mem, sum_eq⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (mem j).1, fun i => h ((mem j).2 i)⟩, sum_eq⟩
theorem FunctionField.RegularOn.formPairing_mem {O : S} {R : Set K} {ω : ⋀[K]^g Ω[K⁄L]}
    (hω : RegularOn L R ω) (subset : R ⊆ O) {D : Fin g → Derivation L K K}
    (hD : ∀ j, ∀ f ∈ R, D j f ∈ O) : formPairing D ω ∈ O := by
  obtain ⟨n, a, f, mem, rfl : ω = ∑ k, a k • topWedge L (f k)⟩ := hω
  simp only [map_sum, map_smul, formPairing_topWedge]
  exact sum_mem fun k _ ↦ mul_mem (subset (mem k).1) (jacobian_mem fun i j ↦ hD j _ ((mem k).2 i))
end
end
end

-- Lib.Complex.Variety.Finite
section
open AlgHom Filter
namespace ComplexPoint
variable {k A B : Type*} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
section Integral
variable [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.IsIntegral A B]
omit [Algebra.FiniteType k A] in
theorem surjective_domRestrict [FaithfulSMul A B] :
    (domRestrict A : ComplexPoint k B → _).Surjective := by
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := B)
    x.toRingHom (by simp)
  have restricts (a : A) : y (algebraMap A B a) = x a := RingHom.congr_fun hy a
  exact ⟨⟨y, by simp [IsScalarTower.algebraMap_apply k A B, restricts]⟩, AlgHom.ext restricts⟩
theorem isProperMap_domRestrict : IsProperMap (domRestrict A : ComplexPoint k B → _) := by
  refine isProperMap_of_norm_le (continuous_comp _) fun b ↦ ?_
  obtain ⟨n, a, le⟩ := (Algebra.IsIntegral.isIntegral (R := A) b).exists_norm_le ℂ
  exact ⟨fun x ↦ ∑ i ∈ .range n, ‖x (a i)‖,
    continuous_finsetSum _ (fun i _ ↦ (ComplexPoint.continuous_apply (k := k) (a i)).norm), (le ·)⟩
theorem dense_preimage_domRestrict [IsDomain A] [IsIntegrallyClosed A] [IsDomain B]
    [FaithfulSMul A B] {S : Set (ComplexPoint k A)} (dense : Dense S) :
    Dense (domRestrict A ⁻¹' S : Set (ComplexPoint k B)) := by
  let K := FractionRing A
  let Ω := AlgebraicClosure K
  let C := integralClosure A Ω
  have : FaithfulSMul A Ω := .trans A K Ω
  let j : B →ₐ[A] C :=
    IsAlgClosed.lift.codRestrict C fun b ↦ .map _ (Algebra.IsIntegral.isIntegral b)
  algebraize [j.toRingHom]
  have : IsScalarTower k B C := .of_algHom (j.restrictScalars k)
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective ..).2
    (Algebra.IsAlgebraic.injective_tower_top B (FaithfulSMul.algebraMap_injective A C))
  have : Algebra.IsIntegral B C := .tower_top A
  let π : ComplexPoint k C → _ := domRestrict A
  have tower (z) : domRestrict A (domRestrict B z) = π z :=
    AlgHom.ext fun a ↦ congrArg z (j.commutes a)
  suffices Dense (π ⁻¹' S) from surjective_domRestrict.denseRange.dense_of_mapsTo
    (continuous_comp _) this (by simp [Set.MapsTo, tower])
  intro y
  obtain ⟨y', limit, same : π y' = π y⟩ : π y ∈ π '' closure (π ⁻¹' S) := by
    refine isProperMap_domRestrict.isClosedMap.closure_image_subset _ ?_
    rw [surjective_domRestrict.image_preimage]
    exact dense _
  have : CharZero A := Algebra.charZero_of_charZero k A
  have agree (c) (fixed : ∀ g : Gal(Ω/K), g • c = c) : y c = y' c := by
    obtain ⟨a, rfl⟩ := (Algebra.IsInvariant.integralClosure K).isInvariant c fixed
    exact (AlgHom.congr_fun same a).symm
  obtain ⟨g, conjugate : ∀ c, y c = y' (g • c)⟩ := RingHom.exists_eq_comp_smul_of_eqOn_invariants
    (f := y'.toRingHom) (f' := y.toRingHom)
    (integralClosure.isLocallyConstant_smul (AlgEquiv.isLocallyConstant_smul K)) agree
  let ρ (z : ComplexPoint k C) := z.comp ((MulSemiringAction.toAlgHom A C g).restrictScalars k)
  have fibre (z) : π (ρ z) = π z := AlgHom.ext fun a ↦
    congrArg z ((MulSemiringAction.toAlgHom A C g).commutes a)
  rw [show y = ρ y' from AlgHom.ext conjugate]
  exact map_mem_closure (f := ρ) (continuous_comp _) limit (by simp [Set.MapsTo, fibre])
end Integral
variable [IsDomain A]
theorem dense_ne_zero {g : A} (hg : g ≠ 0) : Dense {x : ComplexPoint k A | x g ≠ 0} := by
  obtain ⟨s, f, injective, integral⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [f.toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective _ A).2 injective
  obtain ⟨N, hN, dvd⟩ : ∃ N ≠ 0, g ∣ f N :=
    (IsIntegral.isAlgebraic (integral g)).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  have dense : Dense {x : ComplexPoint k (MvPolynomial (Fin s) k) | x N ≠ 0} := by
    have ne := (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)).2 hN
    refine (isHomeomorph_aeval k _).homeomorph.isOpenQuotientMap.dense_preimage_iff.1 ?_
    simpa using! MvPolynomial.dense_eval_ne_zero ne
  exact (dense_preimage_domRestrict dense).mono fun x ne ↦
    ne_zero_of_dvd_ne_zero ne (map_dvd x dvd)
theorem dense_forall_eq_zero {S : Set A} (countable : S.Countable) :
    Dense {x : ComplexPoint k A | ∀ g ∈ S, x g = 0 → g = 0} :=
  have dense : Dense (⋂ g ∈ S \ {0}, {x : ComplexPoint k A | x g ≠ 0}) :=
    dense_biInter_of_isOpen (fun g _ ↦ isOpen_ne_fun (continuous_apply g) continuous_const)
      (countable.mono Set.sdiff_subset) fun _ hg ↦ dense_ne_zero hg.2
  dense.mono fun x ↦ by simp [not_imp_not]
end ComplexPoint
end

-- Lib.Birational.Growth
section
open Filter IntermediateField MvPolynomial Module Set Submodule
section
namespace FunctionField
end FunctionField
open FunctionField
variable {A k K σ τ : Type*} [CommRing A] [Field K] [Algebra A K] {x : σ → K} {y : τ → K} {a : K}
  {m : ℕ}
variable (A x m) in
def FunctionField.polesLE : Submodule A K where
  carrier := {a
    | ∀ O : ValuationSubring K, O.IsOver A → ∀ γ ∈ O, (∀ i, γ * x i ∈ O) → γ ^ m * a ∈ O}
  zero_mem' := (by simp); add_mem' ha hb O hO γ hγ cancels :=
    mul_add (γ ^ m) .. ▸ add_mem (ha O hO γ hγ cancels) (hb O hO γ hγ cancels)
  smul_mem' c _ ha O hO γ hγ cancels :=
    mul_smul_comm c (γ ^ m) _ ▸ hO.toSubalgebra.smul_mem (ha O hO γ hγ cancels) c
theorem FunctionField.one_mem_polesLE : 1 ∈ polesLE A x m := fun _ _ _ hγ _ ↦ by simpa using pow_mem hγ m
instance : SetLike.GradedMonoid (polesLE A x) where
  one_mem := one_mem_polesLE
  mul_mem _ _ _ _ ha hb O hO γ hγ cancels := by
    simpa only [pow_add, mul_mul_mul_comm] using
      mul_mem (ha O hO γ hγ cancels) (hb O hO γ hγ cancels)
theorem FunctionField.polesLE_mono : Monotone (polesLE A x) := monotone_nat_of_le_succ fun _ _ ha ↦ by
  simpa using SetLike.mul_mem_graded ha (one_mem_polesLE (m := 1))
theorem FunctionField.polesLE_comp_le (e : τ → σ) : polesLE A (x ∘ e) m ≤ polesLE A x m :=
  fun _ ha O hO γ hγ cancels ↦ ha O hO γ hγ (cancels <| e ·)
theorem FunctionField.pow_mem_polesLE (i : σ) : x i ^ m ∈ polesLE A x m :=
  fun _ _ γ _ cancels ↦ mul_pow γ .. ▸ pow_mem (cancels i) m
theorem FunctionField.self_mem_polesLE (i : σ) : x i ∈ polesLE A x 1 := pow_one (x i) ▸ pow_mem_polesLE i
theorem FunctionField.aeval_mem_polesLE {P : MvPolynomial σ A} (degree : P.totalDegree ≤ m) :
    aeval x P ∈ polesLE A x m :=
  aeval_mem_of_mem_weightLE _ polesLE_mono self_mem_polesLE
    (mem_weightLE_one_iff_totalDegree_le.2 degree)
theorem FunctionField.isIntegral_of_mem_polesLE (ha : a ∈ polesLE A x m) :
    IsIntegral (Algebra.adjoin A (range x)) a :=
  isIntegral_adjoin_iff_forall_valuationSubring.2 fun O hO subset ↦ by
    simpa using ha O hO 1 O.one_mem fun j ↦ by simpa using subset ⟨j, rfl⟩
theorem FunctionField.pow_mul_mem_polesLE {g : K} {e : ℕ} (hg : g ∈ polesLE A x e)
    (clears : ∀ i, g * y i ∈ polesLE A x e) (ha : a ∈ polesLE A y m) :
    g ^ m * a ∈ polesLE A x (e * m) := fun O hO γ hγ cancels ↦ by
  have on_y (i) : γ ^ e * g * y i ∈ O := mul_assoc _ g _ ▸ clears i O hO γ hγ cancels
  simpa only [mul_pow, pow_mul, mul_assoc] using ha O hO _ (hg O hO γ hγ cancels) on_y
theorem FunctionField.mem_polesLE_of_forall_valuation_le
    (h : ∀ O : ValuationSubring K, O.IsOver A → ∃ g ∈ polesLE A x m,
      O.valuation a ≤ O.valuation g) :
    a ∈ polesLE A x m := fun O hO γ hγ cancels ↦ by
  obtain ⟨g, hg, le⟩ := h O hO
  grw [← O.valuation_le_one_iff, map_mul, le, ← map_mul,
    O.valuation_le_one ⟨_, hg O hO γ hγ cancels⟩]
theorem FunctionField.valuation_le_pow_of_poles_le [Finite σ] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (ha : ∀ β ∈ v.valuationSubring, (∀ i, β * x i ∈ v.valuationSubring) →
      β ^ m * a ∈ v.valuationSubring) {γ : Γ} (hγ : 1 ≤ γ) (le : ∀ i, v (x i) ≤ γ) :
    v a ≤ γ ^ m := by
  obtain ⟨o, largest⟩ := Finite.exists_max fun o : Option σ ↦ v (o.elim 1 x)
  set c := o.elim 1 x
  have pos : 0 < v c := (largest none).trans_lt' (by simp)
  have cancels (o : Option σ) : c⁻¹ * o.elim 1 x ∈ v.valuationSubring := by
    simpa [inv_mul_le_iff₀ pos] using largest o
  have regular : c⁻¹ ^ m * a ∈ v.valuationSubring :=
    ha _ (by simpa using cancels none) (cancels <| some ·)
  calc v a ≤ v c ^ m := by simpa [inv_mul_le_iff₀, pos] using regular
    _ ≤ γ ^ m := pow_le_pow_left' (by cases o <;> simp [c, hγ, le]) m
theorem FunctionField.leadingCoeff_mul_mem_polesLE {p : Polynomial K} (mem : ∀ i, p.coeff i ∈ polesLE A x m)
    (root : p.IsRoot a) : p.leadingCoeff * a ∈ polesLE A x m :=
  mem_polesLE_of_forall_valuation_le fun O _ ↦ by
    obtain ⟨_, ⟨i, rfl⟩, largest⟩ :=
      exists_max_image _ O.valuation p.coeff.finite_range (range_nonempty _)
    have le : O.valuation p.leadingCoeff * O.valuation a ≤ O.valuation (p.coeff i) :=
      O.valuation.map_leadingCoeff_mul_root_le (φ := .id K) (largest _ ⟨·, rfl⟩) root
    exact ⟨_, mem i, (map_mul ..).trans_le le⟩
open Size in
theorem Size.exists_mul_mem_polesLE_of_mem_smallPolyRoots [Fintype τ] {S : Set A} {g d : ℕ}
    (hy : ∀ i, y i ∈ smallPolyRoots g (algebraMap A K '' S ∪ range x))
    (le : Fintype.card τ * g ≤ d) :
    ∃ H ∈ smallPolyValues d (algebraMap A K '' S ∪ range x), H ≠ 0 ∧ H ∈ polesLE A x d ∧
      ∀ i, H * y i ∈ polesLE A x d := by
  obtain ⟨Q, small, ne, root⟩ :=
    exists_forall_isRoot_of_mem_smallPolyRoots (I := .univ) (fun i _ ↦ hy i) le
  have coeff (i) : Q.coeff i ∈ smallPolyValues d (algebraMap A K '' S ∪ range x) :=
    polynomial_coeff_mem_smallPolyValues small i
  have bounded (i) : Q.coeff i ∈ polesLE A x d := by
    obtain ⟨P, hP, eq⟩ := mem_smallPolyValues_iff_exists_aeval.1 (coeff i)
    exact eq ▸ aeval_mem_polesLE (totalDegree_le_of_mem_smallPolysOver hP)
  exact ⟨_, coeff _, Polynomial.leadingCoeff_ne_zero.2 ne, bounded _,
    fun i ↦ leadingCoeff_mul_mem_polesLE bounded (root i (Finset.mem_univ i))⟩
open Size in
theorem FunctionField.exists_mul_mem_polesLE [Fintype τ]
    (hy : ∀ b, IsAlgebraic (Algebra.adjoin A (range x)) (y b)) :
    ∃ P : MvPolynomial σ A, aeval x P ≠ 0 ∧ ∃ e : ℕ, aeval x P ∈ polesLE A x e ∧
      ∀ b, aeval x P * y b ∈ polesLE A x e := by
  obtain ⟨g, size⟩ := exists_forall_mem_smallPolyRoots hy
  obtain ⟨H, small, ne, poles, clears⟩ := exists_mul_mem_polesLE_of_mem_smallPolyRoots size le_rfl
  obtain ⟨P, -, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 small
  exact ⟨P, ne, _, poles, clears⟩
variable [Field k] [Algebra A k] [Algebra k K] [IsScalarTower A k K]
theorem FunctionField.trace_mem_polesLE {F : IntermediateField k K} [FiniteDimensional F K] {ξ : σ → F}
    (ha : a ∈ polesLE A (ξ · : σ → K) m) :
    Algebra.trace F K a ∈ polesLE A ξ m := fun O hO γ hγ cancels ↦ by
  have integral : IsIntegral O (γ ^ m • a) := isIntegral_iff_forall_mem_valuationSubring.2
    fun V hV ↦ ha V (hV ⟨_, hO ·⟩) γ (hV ⟨γ, hγ⟩) fun j ↦ hV ⟨γ * ξ j, cancels j⟩
  simpa using O.isIntegral_iff_mem.1 (Algebra.isIntegral_trace (L := F) integral)
variable [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A k]
open scoped NNReal in
theorem FunctionField.exists_aeval_eq_of_mem_polesLE [Finite σ] (hx : AlgebraicIndependent k x)
    (top : adjoin k (range x) = ⊤)
    (ha : a ∈ polesLE A x m) : ∃ P : MvPolynomial σ A, P.totalDegree ≤ m ∧ aeval x P = a := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial σ A, aeval x P = a :=
    hx.exists_aeval_eq_of_isIntegral (isIntegral_of_mem_polesLE ha) (top.ge mem_top)
  let norm : Valuation (MvPolynomial σ A) ℝ≥0 :=
    { toFun Q := if Q = 0 then 0 else 2 ^ Q.totalDegree
      map_zero' := by simp
      map_one' := by simp
      map_mul' Q R := by
        by_cases Q = 0 <;> by_cases R = 0 <;> simp [*, totalDegree_mul_of_isDomain, pow_add]
      map_add_le_max' Q R := by
        have := totalDegree_add Q R
        split_ifs <;> simp_all [pow_le_pow_iff_right₀] }
  replace hx : AlgebraicIndependent A x := hx.restrictScalars (IsFractionRing.injective A k)
  let B := Algebra.adjoin A (range x)
  have : IsFractionRing B K := B.isFractionRing_of_adjoin_eq_top top Algebra.subset_adjoin
  obtain ⟨v, extension⟩ := Valuation.exists_comap_eq_of_isFractionRing K
    (norm.comap (hx.aevalEquiv.symm : B →+* MvPolynomial σ A)) (by ext; simp [norm])
  have value (Q : MvPolynomial σ A) : v (aeval x Q) = norm Q := by
    simpa using congr($extension (hx.aevalEquiv Q))
  have le_iff (Q : MvPolynomial σ A) (n : ℕ) : v (aeval x Q) ≤ 2 ^ n ↔ Q.totalDegree ≤ n := by
    by_cases Q = 0 <;> simp [norm, pow_le_pow_iff_right₀, *]
  have constants : v.valuationSubring.IsOver A := fun c ↦ by simpa using le_iff (C c) 0
  have bound : v (aeval x P) ≤ 2 ^ m := valuation_le_pow_of_poles_le v (ha _ constants) one_le_two
    fun i ↦ by simpa using le_iff (X i) 1
  exact ⟨P, (le_iff P m).1 bound, rfl⟩
theorem IsTranscendenceBasis.exists_aeval_eq_trace [Finite σ]
    (hx : IsTranscendenceBasis k x) [FiniteDimensional (adjoin k (range x)) K]
    (ha : a ∈ polesLE A x m) : ∃ P : MvPolynomial σ A, P.totalDegree ≤ m ∧
      aeval x P = Algebra.trace (adjoin k (range x)) K a := by
  let F := adjoin k (range x)
  let ξ (i) : F := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have poles : Algebra.trace F K a ∈ polesLE A ξ m := trace_mem_polesLE (ξ := ξ) ha
  obtain ⟨P, degree, trace⟩ := exists_aeval_eq_of_mem_polesLE (hx.1.of_comp (x := ξ) F.val)
    (adjoin_range_coord_eq_top k x) poles
  have value : aeval x P = (aeval ξ P : F) := (comp_aeval_apply ξ (F.val.restrictScalars A) P).symm
  exact ⟨P, degree, by rw [value, trace]⟩
variable [CharZero k] [IsNoetherianRing A]
theorem FunctionField.finrank_polesLE_le [Fintype σ] (hx : IsTranscendenceBasis k x) {c d e : ℕ}
    (b : Basis (Fin d) (adjoin k (range x)) K) (hb : ∀ i, b i ∈ polesLE A x c) {g : K} (ne : g ≠ 0)
    (hg : g ∈ polesLE A x e) (clears : ∀ i, g * y i ∈ polesLE A x e) (m : ℕ) :
    Module.Finite A (polesLE A y m) ∧ finrank A (polesLE A y m) ≤
      d * (e + c + 1) ^ Fintype.card σ * (m + 1) ^ Fintype.card σ := by
  have := b.finiteDimensional_of_finite
  let b' := Units.mk0 g ne ^ m • b
  let V := restrictTotalDegree σ A (e * m + c)
  let φ : (Fin d → V) →ₗ[A] K :=
    .lsum A _ A fun i ↦ .mulRight A (b'.traceDual i) ∘ₗ (aeval x).toLinearMap.domRestrict V
  have φ_apply (P) : φ P = ∑ i, aeval x (P i).1 * b'.traceDual i := by simp [φ]
  have le : polesLE A y m ≤ φ.range := fun a ha ↦ by
    have cleared (i) : a * b' i ∈ polesLE A x (e * m + c) := by
      simpa [b', Units.smul_def, mul_left_comm a, mul_assoc] using
        SetLike.mul_mem_graded (pow_mul_mem_polesLE hg clears ha) (hb i)
    choose P degree trace using fun i ↦ hx.exists_aeval_eq_trace (cleared i)
    use fun i ↦ ⟨P i, (mem_restrictTotalDegree ..).2 (degree i)⟩
    calc _ = ∑ i, b'.traceDual.repr a i • b'.traceDual i := by
          simp [φ_apply, trace, Algebra.smul_def]
      _ = a := b'.traceDual.sum_repr a
  have : Module.Free A V := .of_basis (basisRestrictSupport A _)
  have degree : e * m + c + 1 ≤ (e + c + 1) * (m + 1) := by grind
  refine ⟨.of_injective _ (inclusion_injective le), ?_⟩
  calc _ ≤ finrank A (Fin d → V) := (finrank_mono le).trans φ.finrank_range_le
    _ = d * finrank A V := by simp [finrank_pi_fintype]
    _ ≤ _ := by grw [finrank_restrictTotalDegree_le, degree, mul_pow, mul_assoc]
variable [Fintype τ] [Algebra.EssFiniteType k K] {n : ℕ} {z : Fin n → K}
variable (A y) in
theorem FunctionField.exists_finrank_polesLE_le (hz : IsTranscendenceBasis k z) : ∃ C : ℕ, ∀ m > 0,
    Module.Finite A (polesLE A y m) ∧ finrank A (polesLE A y m) ≤ C * m ^ n := by
  have := hz.finiteDimensional_adjoin
  let F := adjoin k (range z)
  let b := finBasis F K
  have := IsLocalization.isAlgebraic k (nonZeroDivisors A)
  have over_A : IsTranscendenceBasis A z := (Algebra.IsAlgebraic.isTranscendenceBasis_iff A k).2 hz
  obtain ⟨P, ne, e, poles, clears⟩ :=
    exists_mul_mem_polesLE (y := Sum.elim y b) fun _ ↦ over_A.isAlgebraic.isAlgebraic _
  refine ⟨finrank F K * (e + e + 1) ^ n * 2 ^ n, fun m pos ↦ ?_⟩
  obtain ⟨finite, bound⟩ := finrank_polesLE_le (y := y) hz (Units.mk0 _ ne • b) (clears <| .inr ·)
    ne poles (clears <| .inl ·) m
  use finite
  grw [bound, Fintype.card_fin, show m + 1 ≤ 2 * m by omega, mul_pow, ← mul_assoc]
omit [Algebra.EssFiniteType k K] [CharZero k] in
theorem FunctionField.isAlgebraic_of_finrank_lt {U S : Submodule k K} [FiniteDimensional k U]
    [FiniteDimensional k S] (lt : finrank k S < m * finrank k U)
    (mem : ∀ f ∈ U, ∀ j < m, f * a ^ j ∈ S) : IsAlgebraic (fieldOfRatios k (U : Set K)) a := by
  let φ : (Fin m → U) →ₗ[k] S := .lsum k _ k fun j ↦ .restrict (.mulRight k _) (mem · · j j.2)
  obtain ⟨f, kernel, ne⟩ := exists_mem_ne_zero_of_ne_bot
    (φ.ker_ne_bot_of_finrank_lt (by simpa [finrank_pi_fintype] using lt))
  have relation : ∑ j, f j * a ^ j.1 = 0 := by simpa [φ, Subtype.ext_iff] using! kernel
  obtain ⟨i, ne : f i ≠ 0⟩ := Function.ne_iff.1 ne
  let c (j) : fieldOfRatios k (U : Set K) := ⟨f j / f i, div_mem_fieldOfRatios (f j).2 (f i).2⟩
  have divided : ∑ j, c j • a ^ j.1 = 0 := by
    simp [c, Algebra.smul_def, div_mul_eq_mul_div, ← Finset.sum_div, relation]
  by_contra transcendental
  have independent : LinearIndependent _ fun j : Fin m ↦ a ^ j.1 :=
    (transcendental_iff_linearIndependent_pow.1 transcendental).comp _ Fin.val_injective
  have zero : c i = 0 := Fintype.linearIndependent_iff.1 independent c divided i
  simp [c, ne, Subtype.ext_iff] at zero
theorem FunctionField.exists_isAlgebraic_fieldOfRatios (hz : IsTranscendenceBasis k z) {W : ℕ → Set K}
    (hW : ∀ m : ℕ, W m ⊆ polesLE k y m) {c : ℝ} (hc : 0 < c)
    (big : ∃ᶠ m : ℕ in atTop, c * m ^ n ≤ finrank k (span k (W m))) :
    ∃ m, 0 < m ∧ (∃ g ∈ W m, g ≠ 0) ∧ Algebra.IsAlgebraic (fieldOfRatios k (W m)) K := by
  let b := Sum.elim y z
  obtain ⟨C, growth⟩ := exists_finrank_polesLE_le k b hz
  obtain ⟨m, large, lt : (C * 2 ^ n : ℝ) < m * c⟩ := (big.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hc).eventually_gt_atTop _)).exists
  have m_pos : 0 < m := Nat.cast_pos.1 (pos_of_mul_pos_left (lt.trans_le' (by positivity)) hc.le)
  let S := polesLE k b (m + m)
  obtain ⟨_, finrank_le : finrank k S ≤ C * (m + m) ^ n⟩ := growth (m + m) (by omega)
  set d := finrank k (span k (W m))
  have count : (finrank k S : ℝ) < m * d :=
    calc _ ≤ (C * 2 ^ n * m ^ n : ℝ) := by
          rw [mul_assoc, ← mul_pow, two_mul]
          exact_mod_cast finrank_le
      _ < m * c * m ^ n := by gcongr
      _ ≤ m * d := by grw [mul_assoc, large]
  have d_pos : 0 < d := Nat.cast_pos.1 (large.trans_lt' (by positivity))
  have := Module.finite_of_finrank_pos d_pos
  have nonzero : ∃ g ∈ W m, g ≠ 0 := by simpa using one_le_finrank_iff.1 d_pos
  refine ⟨m, m_pos, nonzero, ?_⟩
  rw [← fieldOfRatios_span]
  exact hz.isAlgebraic_iff.2 fun i ↦
    isAlgebraic_of_finrank_lt (S := S) (mod_cast count) fun f hf j lt ↦
      SetLike.mul_mem_graded (polesLE_comp_le (x := b) .inl (span_le.2 (hW m) hf))
        (polesLE_mono lt.le (pow_mem_polesLE (x := b) (.inr i)))
end
end

-- Lib.Projective.ZariskiMain
section
open Algebra IsLocalRing Set
namespace FunctionField
variable {A k K : Type*} [CommRing A] [Field k] [Field K] [Algebra A K] [Algebra k K]
  {U : ValuationSubring K} {B : Subalgebra A K} {s : Set K}
theorem Dominates.exists_centre_mem_minimalPrimes (hU : Dominates U B) {C : Subalgebra B K}
    (hCU : (C : Set K) ⊆ U) :
    ∃ (V : ValuationSubring K) (hCV : (C : Set K) ⊆ V) (𝔪 : Ideal B), Dominates V B ∧
      (localAt C U : Set K) ⊆ V ∧ centre C V hCV ∈ (𝔪.map (algebraMap B C)).minimalPrimes := by
  let 𝔪 := (centre C U hCU).under B
  obtain ⟨q, minimal, le⟩ : ∃ q ∈ (𝔪.map (algebraMap B C)).minimalPrimes, q ≤ centre C U hCU :=
    Ideal.exists_minimalPrimes_le Ideal.map_comap_le
  have : q.IsPrime := minimal.isPrime
  have fibre : 𝔪 ≤ q.under B := Ideal.map_le_iff_le_comap.1 minimal.le
  obtain ⟨V, hCV, rfl : q = centre C V hCV⟩ := exists_eq_centre q
  have small (b) (hb : b ∈ B) (lt : U.valuation b < 1) : V.valuation b < 1 :=
    (mem_centre hCV).1 (fibre (x := ⟨b, hb⟩) ((mem_centre hCU).2 lt))
  have hV : Dominates V B :=
    hU.of_valuation_lt_one (fun b hb ↦ hCV (C.algebraMap_mem ⟨b, hb⟩)) small
  exact ⟨V, hCV, 𝔪, hV, localAt_subset_of_centre_le hCU hCV le, minimal⟩
section Dominates
variable (constants : ∀ c : k, algebraMap k K c ∈ U → algebraMap k K c ∈ B) (hU : Dominates U B)
  (finite : s.Finite) (subset : s ⊆ U)
include constants hU finite subset
theorem exists_subset_localAt_integralOver :
    ∃ V, Dominates V B ∧ (localAt (adjoin A s) U : Set K) ⊆ V ∧
      ∃ T : Set s, V.valuation.IsGaussFamily k (fun t : T ↦ t) ∧
        s ⊆ localAt (integralOver B (range fun t : T ↦ (t : K))) V := by
  let C := adjoin B s
  have hCU : (C : Set K) ⊆ U := (adjoin_subset_iff fun b : B ↦ hU.subset b.2).2 subset
  obtain ⟨V, hCV, 𝔪, hV, near_C, minimal⟩ := hU.exists_centre_mem_minimalPrimes hCU
  have near : (localAt (adjoin A s) U : Set K) ⊆ V :=
    .trans (localAt_mono (B := C.restrictScalars A) (adjoin_le subset_adjoin) U) near_C
  let v := V.valuation
  let j : C →+* v.valuationSubring :=
    C.val.toRingHom.codRestrict _ fun a ↦ V.valuation_le_one ⟨a, hCV a.2⟩
  let χ : C →+* ResidueField v.valuationSubring := (residue _).comp j
  have kernel : centre C V hCV = RingHom.ker χ :=
    Ideal.ext fun a ↦ (mem_centre hCV).trans (v.residue_eq_zero_iff_lt_one (j a)).symm
  let κ := v.constantResidueField k
  let y (a : s) : C := ⟨a, subset_adjoin a.2⟩
  obtain ⟨T, free, algebraic⟩ : ∃ T : Set s, AlgebraicIndependent κ (fun t : T ↦ χ (y t)) ∧
      ∀ a, IsAlgebraic (adjoin κ (range fun t : T ↦ χ (y t))) (χ (y a)) :=
    exists_algebraicIndependent_restrict κ (χ ∘ y)
  have gauss : v.IsGaussFamily k fun t : T ↦ t :=
    (v.isGaussFamily_iff_algIndependent_residue rfl rfl fun t : T ↦ j (y t)).2 free
  refine ⟨V, hV, near, T, gauss, fun a ha ↦ ?_⟩
  let E : Subalgebra B C := (adjoin B (range fun t : T ↦ (t : K))).comap C.val
  have integers (c : k) (hc : v (algebraMap k K c) ≤ 1) : algebraMap k K c ∈ B :=
    constants c ((hU.comap_eq hV constants).le (V.mem_of_valuation_le_one _ hc))
  have κ_mem (c : κ) : algebraMap κ _ c ∈ E.toSubring.map χ := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨_, E.algebraMap_mem ⟨_, integers c c.2⟩, rfl⟩
  let S : Subalgebra κ _ := { E.toSubring.map χ with algebraMap_mem' := κ_mem }
  have values : adjoin κ (range fun t : T ↦ χ (y t)) ≤ S :=
    adjoin_le (forall_mem_range.2 fun t ↦ ⟨_, subset_adjoin ⟨t, rfl⟩, rfl⟩)
  have over_S (a : C) (ha : a.1 ∈ s) : IsAlgebraic S (χ a) :=
    (algebraic ⟨a, ha⟩).tower_top_of_subalgebra_le values
  have subset_E : algebraMap B C '' 𝔪 ⊆ E := image_subset_iff.2 fun b _ ↦ E.algebraMap_mem b
  obtain ⟨r, notMem, integral, cleared⟩ :
      ∃ r ∉ centre C V hCV, IsIntegral E r ∧ IsIntegral E (r * y ⟨a, ha⟩) :=
    Ideal.exists_isIntegral_mul_of_mem_minimalPrimes (finite.preimage Subtype.val_injective.injOn)
      adjoin_adjoin_coe_preimage E minimal subset_E kernel over_S _
  have unit : V.valuation r = 1 := (notMem_centre hCV).1 notMem
  exact mem_localAt.2 ⟨r, integral.map_of_comap, unit, cleared.map_of_comap⟩
theorem subset_or_exists_isGaussFamily [IsIntegrallyClosedIn B K] : s ⊆ B ∨
    ∃ V, Dominates V B ∧ s ⊆ V ∧ ∃ y ∈ s, V.valuation.IsGaussFamily k fun _ : Unit ↦ y := by
  obtain ⟨V, hV, near, T, free, main⟩ :=
    exists_subset_localAt_integralOver constants hU finite subset
  obtain empty | ⟨⟨t⟩⟩ := isEmpty_or_nonempty T
  · have normal {r} (hr : r ∈ integralOver B (range fun t : T ↦ (t : K))) : r ∈ B :=
      Subring.isIntegrallyClosedIn_iff.1 ‹_›
        (isIntegral_of_mem_integralOver (·.2) (range_subset_iff.2 empty.elim) hr)
    exact .inl (main.trans (localAt_subset @normal fun r hr ↦ hV.inv_mem r (normal hr)))
  · exact .inr ⟨V, hV, subset_localAt_adjoin.trans near, t, t.1.2,
      free.comp (f := fun _ ↦ t) (Function.injective_of_subsingleton _)⟩
end Dominates
theorem exists_isGaussFamily_subset [Algebra A k] [IsScalarTower A k K] (hU : U.IsOver A)
    (finite : s.Finite) (subset : s ⊆ U) {ι : Type*} [Fintype ι]
    (dim : Fintype.card ι ≤ pointDim k ((↑) : s → K)) :
    ∃ V : ValuationSubring K, V.comap (algebraMap k K) = U.comap (algebraMap k K) ∧
      (localAt (adjoin A s) U : Set K) ⊆ V ∧
        ∃ t : ι → K, range t ⊆ s ∧ V.valuation.IsGaussFamily k t := by
  let B := hU.toSubalgebra ⊓ (⊥ : IntermediateField k K).toSubalgebra.restrictScalars A
  have constants (c : k) (hc : algebraMap k K c ∈ U) : algebraMap k K c ∈ B :=
    ⟨hc, IntermediateField.algebraMap_mem _ c⟩
  have dominates : Dominates U B := ⟨inter_subset_left, fun a ha unit ↦
    ⟨U.mem_of_valuation_le_one _ (by simp [unit]), IntermediateField.inv_mem _ ha.2⟩⟩
  obtain ⟨V, hV, near, T, free, main⟩ :=
    exists_subset_localAt_integralOver constants dominates finite subset
  let E := IntermediateField.adjoin k (range fun t : T ↦ (t : K))
  have integral {r} (hr : r ∈ integralOver B (range fun t : T ↦ (t : K))) : IsIntegral E r :=
    isIntegral_of_mem_integralOver (fun ⟨_, _, constant⟩ ↦ bot_le (a := E) constant)
      (IntermediateField.subset_adjoin ..) hr
  have algebraic (a : s) : IsAlgebraic E a.1 := by
    obtain ⟨r, hr, unit, cleared⟩ := main a.2
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (V.ne_zero_of_valuation_eq_one unit))
      (integral hr).isAlgebraic (integral cleared).isAlgebraic
  have := finite.to_subtype
  have := Fintype.ofFinite T
  obtain ⟨e⟩ : Nonempty (ι ↪ T) := Function.Embedding.nonempty_of_card_le <| by
    grw [dim, pointDim_le_of_isAlgebraic algebraic, pointDim_le_fintypeCard]
  exact ⟨V, dominates.comap_eq hV constants, near, _, range_subset_iff.2 fun i ↦ (e i).1.2,
    free.comp e.injective⟩
end FunctionField
end
