import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S00GaloisAction
import Conjectures.PaperProblems.SerreTorsionUniform.S05Dickson
import Conjectures.PaperProblems.SerreTorsionUniform.S27Matrix

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Galois/TorsionRepresentation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Modular ModularForm Real WeierstrassCurve.Affine
open scoped MatrixGroups Classical

namespace WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F} {N : ℕ}

def torsionImage (e : (Fin 2 → ZMod N) →+ W.GeometricPoint) :
    Subgroup (GL (Fin 2) (ZMod N)) where
  carrier := {A | ∃ g, ∀ v, W.galoisAction g (e v) = e (A • v)}
  one_mem' := ⟨1, fun v => by
    rw [one_smul]
    cases e v <;> rfl⟩
  mul_mem' := fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, fun v => by
    rw [mul_smul, ← hg, ← hh]
    cases e v <;> rfl⟩
  inv_mem' {A} := fun ⟨g, hg⟩ => ⟨g⁻¹, (MulAction.surjective A).forall.2 fun v => by
    rw [inv_smul_smul, ← hg]
    cases e v <;> simp [galoisAction, Point.map_some, ← Point.zero_def]⟩

variable [Algebra F ℂ] (f : AlgebraicClosure F →ₐ[F] ℂ) [NeZero N]

theorem mem_range_map_of_countable {T : (W.baseChange ℂ).toAffine.Point} {s} (hs : Set.Countable s)
    (mem : ∀ σ : Gal(ℂ/F), Point.map (W' := W) (σ : ℂ →ₐ[F] ℂ) T ∈ s) :
    T ∈ (Point.map (W' := W) f).range := by
  rcases T with _ | @⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  let coord (i : Fin 2) : (W.baseChange ℂ).toAffine.Point → ℂ
    | .zero => 0
    | .some x y _ => ![x, y] i
  have coord_mem (i : Fin 2) : ![x, y] i ∈ f.range := by
    have algebraic : IsAlgebraic F (![x, y] i) :=
      Complex.isAlgebraic_of_countable_conjugates (hs.image (coord i))
        fun σ => ⟨_, mem σ, by fin_cases i <;> rfl⟩
    exact algebraic.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) f
  obtain ⟨x, rfl⟩ := coord_mem 0
  obtain ⟨y, rfl⟩ := coord_mem 1
  exact ⟨.some x y ((baseChange_nonsingular (W := W) f.injective x y).1 h), rfl⟩

theorem IsTorsionBasis.exists_map_eq {e₀ : (Fin 2 → ZMod N) →+ (W.baseChange ℂ).toAffine.Point}
    (he₀ : IsTorsionBasis e₀) :
    ∃ e, IsTorsionBasis e ∧ ∀ a, Point.map (W' := W) f (e a) = e₀ a := by

  obtain ⟨injective₀, mem_range₀⟩ := he₀
  have injective := Point.map_injective (W' := W) f
  have mem (a) : e₀ a ∈ (Point.map (W' := W) f).range :=
    mem_range_map_of_countable f (Set.countable_range e₀) fun σ => mem_range₀ _ <| by
      simp only [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  let e := (AddMonoidHom.ofInjective injective).symm.toAddMonoidHom.comp (e₀.codRestrict _ mem)
  have he (a) : Point.map (W' := W) f (e a) = e₀ a :=
    AddMonoidHom.apply_ofInjective_symm injective _
  refine ⟨e, ⟨fun a b hab => injective₀ (by rw [← he, hab, he]), fun T hT => ?_⟩, he⟩
  obtain ⟨a, ha⟩ := mem_range₀ (Point.map (W' := W) f T) (by rw [← map_nsmul, hT, map_zero])
  exact ⟨a, injective ((he a).trans ha)⟩

theorem map_torsionValue_div {τ : ℍ} {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W.baseChange ℂ) (hτ : NonCM τ) {σ : Gal(ℂ/F)} {M : MatMod N}
    (hM : IsGaloisMatrix σ τ τ M) (a) :
    σ (torsionValue N a τ / C.u.1 ^ 2) = torsionValue N (M *ᵥ a) τ / C.u.1 ^ 2 := by

  let κ := algebraMap F ℂ ((6 * N) ^ 2 * W.c₄ * W.c₆ / W.Δ)
  have κ_eq : κ = (6 * N) ^ 2 * (E₄ τ * E₆ τ) / discriminant τ * C.u.1 ^ 2 := by
    simp only [κ, map_div₀, map_mul, ← map_c₄, ← map_c₆, ← map_Δ]
    simp [← baseChange.eq_1, ← hC, variableChange_c₄, variableChange_c₆, variableChange_Δ,
      map_ofNat]
    field
  have κ_ne : κ ≠ 0 := by
    simp [κ_eq, NeZero.ne, discriminant_ne_zero, mul_ne_zero_iff.1 hτ.E₄_mul_E₆_ne_zero]
  obtain ⟨fricke, mem, fricke_eq⟩ :=
    (torsionForm_mem_arithmeticForms a).exists_apply_eq_mul_div 1 1 1 rfl
  have value (Y) : fricke Y τ = κ * (torsionValue N (Y *ᵥ a) τ / C.u.1 ^ 2) := by
    simp [fricke_eq, κ_eq, field, -mulVec_fin_two]
  have conj : σ (fricke 1 τ) = fricke M τ := hM _ mem
  rwa [value, value, one_mulVec, map_mul, σ.commutes, mul_right_inj' κ_ne] at conj

theorem exists_torsionRep [W.IsElliptic] (hW : ¬W.HasComplexMultiplication) {τ : ℍ}
    (j_eq : jInvariant τ = algebraMap F ℂ W.j) (N : ℕ) [NeZero N] :
    NonCM τ ∧ ∃ e : (Fin 2 → ZMod N) →+ W.GeometricPoint, IsTorsionBasis e ∧
      ∀ σ : Gal(ℂ/F), ∃ A ∈ torsionImage e, IsGaloisMatrix σ.toRingEquiv τ τ A.1 := by

  have : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  obtain ⟨C, hC⟩ := (weierstrassCurve τ).exists_variableChange_of_j_eq (W.baseChange ℂ)
    ((weierstrassCurve_j τ).trans (j_eq.trans (W.map_j _).symm))

  obtain ⟨L, periods, mem_iff⟩ := exists_isPeriodPair hC
  have hτ : NonCM τ := nonCM_of_mul_mem fun α hα => by
    by_contra! not_int
    refine hW ⟨algebraMap F ℂ, L, by simpa [baseChange] using periods.1,
      by simpa [baseChange] using periods.2, α, not_int, fun ω => ?_⟩
    obtain ⟨z, rfl⟩ := mul_left_surjective₀ (a := 2 * π * C.u.1) (by simp) ω
    simpa only [mul_left_comm α, mem_iff] using hα z
  obtain ⟨e₀, he₀, abscissa⟩ := exists_isTorsionBasis hC N

  let K := AlgebraicClosure F
  let f : K →ₐ[F] ℂ := IsAlgClosed.lift
  let _ := f.toAlgebra
  obtain ⟨e, he, map_e⟩ := he₀.exists_map_eq f
  refine ⟨hτ, e, he, fun σ => ?_⟩

  obtain ⟨M, hM⟩ : ∃ M : MatMod N, IsGaloisMatrix σ τ τ M :=
    exists_isGaloisMatrix (by simp [j_eq]) N
  let s := Point.map (W' := W) (σ : ℂ →ₐ[F] ℂ)
  have sign (a) : s (e₀ a) = e₀ (M *ᵥ a) ∨ s (e₀ a) = -e₀ (M *ᵥ a) := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    obtain ⟨y, hy, point⟩ := abscissa a ha
    obtain ⟨y', hy', point'⟩ := abscissa (M *ᵥ a) ((smul_ne_zero_iff_ne hM.isUnit.unit).2 ha)
    rw [point, point']
    exact Point.X_eq_iff.1 (by simp [↓map_torsionValue_div hC hτ hM, baseChange, map_ofNat])

  obtain ⟨A, hA, acts⟩ : ∃ A, IsGaloisMatrix σ τ τ A ∧ ∀ a, s (e₀ a) = e₀ (A *ᵥ a) := by
    obtain eq | eq := AddMonoidHom.eq_or_eq_neg (f := s.comp e₀)
      (g := e₀.comp M.mulVecLin.toAddMonoidHom) sign
    · exact ⟨M, hM, eq⟩
    · exact ⟨-M, by simpa using hM.smul (-1), by simpa only [neg_mulVec, map_neg] using! eq⟩
  have restricts (P) : Point.map f (W.galoisAction (σ.restrictNormal K) P) = s (P.map f) := by
    rw [galoisAction, Point.map_map, Point.map_map]
    congr 2
    exact AlgHom.ext fun x => σ.restrictNormal_commutes K x
  refine ⟨hA.isUnit.unit, ⟨σ.restrictNormal K, fun v => Point.map_injective f ?_⟩, hA⟩
  rw [restricts, map_e, map_e]
  exact acts v

end WeierstrassCurve

open NumberField Module

variable {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {p : ℕ} [Fact p.Prime] {τ τ' : ℍ}
  {G : Subgroup (GL (Fin 2) (ZMod p))}
  (hG : ∀ σ : Gal(ℂ/F), ∃ A ∈ G, IsGaloisMatrix σ.toRingEquiv τ τ A.1)
include hG

theorem Modular.eq_top_of_ker_det_le (contains : GeneralLinearGroup.det.ker ≤ G)
    (unramified : ¬(p : ℤ) ∣ discr F) : G = ⊤ := by

  refine (Subgroup.eq_top_iff' G).2 fun A => ?_
  have coprime : p.Coprime (discr F).natAbs :=
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (mt Int.natCast_dvd.2 unramified)
  obtain ⟨σ, exponent⟩ := ProfiniteInt.exists_reduce_cyclotomic_eq
    (irreducible_cyclotomic_of_coprime_discr coprime) (ZMod.val_coe_unit_coprime A.det)
  obtain ⟨B, hB, galois⟩ := hG σ
  have det_eq : B.det = A.det := Units.ext <| galois.det_eq.trans (by simpa using exponent)
  exact (Subgroup.comap_map_eq_self contains).le ⟨B, hB, det_eq⟩

theorem Modular.ker_det_le_of_isIsogeny (hτ : NonCM τ) (hF : 2 * finrank ℚ F < p)
    {X : MatInt} (hX : IsIsogeny X τ τ')
    (contains : GeneralLinearGroup.det.ker ≤ galoisImage p τ') :
    GeneralLinearGroup.det.ker ≤ G := by

  have prime : p.Prime := Fact.out
  obtain ⟨B, generator⟩ := hτ.exists_generatesIsogenies τ'
  have hB := generator.isIsogeny hX
  suffices ∀ i j (hij : i ≠ j), ∃ a ≠ 0, ∃ A ∈ G,
      (SpecialLinearGroup.transvection hij a).1 * reduce p B = reduce p B * A.1 from
    Dickson.ker_le_of_transvection_mul_eq (generator.reduce_ne_zero hB prime.one_lt) this
  intro i j hij
  let u := SpecialLinearGroup.transvection hij (1 : ZMod p)

  obtain ⟨σ, hσ⟩ : ∃ σ, (σ, u.toGL) ∈ galoisGraph p τ' := by
    simpa using contains (x := u.toGL) (Units.ext u.2)
  have index := Complex.index_range_toRingAut F
  obtain ⟨n, pos, le, g, hg : g.toRingEquiv = σ ^ n⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (index.trans_ne finrank_pos.ne') σ

  obtain ⟨A, hA, galois⟩ := hG g
  have power : IsGaloisMatrix g.toRingEquiv τ' τ' (u.1 ^ n) := hg ▸ pow_mem hσ n
  obtain ⟨B', hB', det_eq, comm : u.1 ^ n * reduce p B = reduce p B' * A⟩ :=
    galois.exists_isIsogeny_mul_eq power (hτ.of_isIsogeny hB) hB
  have square : (u ^ (n * 2)).1 * reduce p B = reduce p B * (A * A) := by
    obtain rfl | rfl := hτ.eq_or_eq_neg hB hB' det_eq.symm <;>
      simp [pow_mul, sq, comm, ← mul_assoc (u.1 ^ n), mul_assoc]

  have entry_ne : ((n * 2 : ℕ) : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff ..).not.2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [Dickson.transvection_pow, mul_one] at square
  exact ⟨(n * 2 : ℕ), entry_ne, A * A, mul_mem hA hA, square⟩
