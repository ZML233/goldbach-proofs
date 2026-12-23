import Conjectures.Goldbach.Ogp15Cyclic.CycControl

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from the work of Alpöge et al. with Claude, as simplified by Luke Sernau with Claude
in lsernau/abc-lean at revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Source module New.Shimura.CMTorsion.Main. See the package entry for acknowledgments.
-/


noncomputable section
namespace Cyc
open Matrix Module ProfiniteInt SiegelSpace AbelianVariety

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem controlled_bound (g d : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ],
      Module.finrank ℚ K ≤ d → ∀ A : AbelianVariety K, A.dim ≤ g →
      (Nontrivial A.PeriodIndex → Controlled A.periodMap.complexStructure) →
      ∀ P : A.points (algebraMap K ℂ), IsOfFinAddOrder P →
        (∀ σ : Gal(ℂ/K), ∃ n : ℤ, σ • P = n • P) → addOrderOf P ≤ B := by
  obtain ⟨B, bound⟩ := main_bound g d
  refine ⟨max 1 B, ?_⟩
  intro K _ _ _ degree A dim ctrl P torsion stable
  let n := addOrderOf P
  let : NeZero n := ⟨torsion.addOrderOf_pos.ne'⟩
  let point := A.torsionPoint n
  have period (a) : point (n • a) = 0 :=
    (map_nsmul ..).trans (nsmul_eq_zero_iff_exists_eq_torsionPoint.2 ⟨a, rfl⟩)
  obtain ⟨v, hv : P = point v⟩ :=
    nsmul_eq_zero_iff_exists_eq_torsionPoint.1 (addOrderOf_nsmul_eq_zero P)
  have card : Fintype.card A.PeriodIndex = 2 * A.dim := by simp [two_mul]
  by_cases hn : A.dim = 0
  · have : IsEmpty A.PeriodIndex := Fintype.card_eq_zero_iff.mp (by simp [hn])
    have hz : P = 0 := hv.trans ((congrArg point (Subsingleton.elim v 0)).trans (map_zero _))
    rw [hz, addOrderOf_zero]
    exact le_max_left _ _
  let : Nontrivial A.PeriodIndex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have exactp : HasExactPeriod n v := by
    rintro m ⟨w, hw⟩
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    calc
      m • P = point (m • v) := by rw [map_zsmul, ← hv]
      _ = 0 := hw ▸ period w
  let D := (AddSubgroup.zmultiples P).comap point
  have mem : v ∈ D := AddSubgroup.mem_zmultiples_iff.mpr ⟨1, (one_smul _ _).trans hv⟩
  have multiple (a) : n • a ∈ D := by simp only [D, AddSubgroup.mem_comap, period, zero_mem]
  have small (a) (ha : a ∈ D) : ∃ k : ℤ, ∃ y, a = k • v + n • y := by
    obtain ⟨k, hk : k • P = point a⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    have eq : point a = point (k • v) := by rw [map_zsmul, ← hv, hk]
    have res := torsionPoint_eq_iff.mp eq
    have step (i) : (n : ℤ) ∣ a i - (k • v) i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact congrFun res i
    choose y hy using step
    refine ⟨k,y,?_⟩
    ext i
    simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, add_comm] using sub_eq_iff_eq_add.mp (hy i)
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  let H := (MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).range
  have index_H : H.index ∈ Set.Icc 1 d :=
    Complex.index_range_toRingAut K ▸ ⟨finrank_pos, degree⟩
  obtain ⟨τ, red, fixed, copies, ⟨T⟩⟩ :
      ∃ τ : SiegelSpace (PairIndex A.PeriodIndex), τ.IsReduced ∧ H ≤ τ.levelStabilizer 1 ∧
      Copies A.periodMap.complexStructure τ.complexStructure ∧
      Nonempty (LatticeTest A.periodMap.complexStructure τ.complexStructure n v) := by
    refine pair_test f.ample.isRiemannForm mem multiple small ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨A.tateRepresentation σ, f.isTorusMarking σ, ?_⟩
    intro a ha
    obtain ⟨k, hk : k • P = point a⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    obtain ⟨r, hr⟩ := stable σ
    refine ⟨(k * r) • v, D.zsmul_mem mem _, smul_torsionPoint_eq_iff.mp ?_⟩
    change σ • point a = point _
    rw [← hk, smul_comm, hr, map_zsmul, ← hv, mul_smul]
  exact le_max_of_le_right (bound A.PeriodIndex (by omega) _ (ctrl inferInstance) n v exactp
    τ red (Subgroup.index_mem_Icc_of_le fixed index_H) copies T)

end Cyc
end
