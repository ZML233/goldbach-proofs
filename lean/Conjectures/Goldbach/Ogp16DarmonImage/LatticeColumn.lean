import Conjectures.Goldbach.Ogp16DarmonImage.DoublePair
import Conjectures.Goldbach.Ogp16DarmonImage.ResidueDefs

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
variable {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}
open Cyc.Copies
variable {J : Matrix I I ℝ} {C : Subring (Matrix I I ℤ)}
    {N p : ℕ} {D : AddSubgroup ((κ ⊕ κ) → ℤ)}

/- Projecting an arbitrary rank-one matrix across the two integral splittings produces
    an endomorphism column with values in the prescribed lattice. One chosen coordinate
    of any lattice vector is read off by the trace of the first component. -/
omit [IsTotallyReal L] [NumberField L] in
theorem BlockPair.column
    (T : BlockPair (fromBlocks j 0 0 j) J D)
    (den : HasTraceDenominator C N) (inc : RM.End J ≤ C)
    (cut : ∀ x ∈ C, T.first.b * x * T.first.a ∈ RM.End j)
    (e : R ≃+* RM.End j) {v : (κ ⊕ κ) → ℤ} (hv : v ∈ D) (i : κ) :
    ∃ z w : R, (e z).val.trace = (N : ℤ) * v (.inl i) ∧
      ∀ x : κ → ℤ, ∃ u ∈ D, (e z).val *ᵥ x = u ∘ Sum.inl ∧
        (e w).val *ᵥ x = u ∘ Sum.inr := by
  have hv' : v ∈ T.δ.mulVecLin.range := by rw [T.span]; exact hv
  obtain ⟨u, hu⟩ := hv'
  change T.δ *ᵥ u = v at hu
  let a := T.first.a
  let b := T.first.b
  have ba : b * a = 1 := T.first.split
  let X := vecMulVec u (Pi.single i (1 : ℤ))
  obtain ⟨y, hy, pr⟩ := den.exists_projection (T.c * X * b)
  let F : Matrix (κ ⊕ κ) κ ℤ := T.δ * T.d * y * a
  have mem {P : Matrix κ (κ ⊕ κ) ℤ}
      (hh : IsComplexTorusHom (fromBlocks j 0 0 j) j P) :
      a * P * T.δ * T.d ∈ C :=
    inc (((T.first.ha.mul hh).mul T.hδ).mul T.hd)
  have side {P : Matrix κ (κ ⊕ κ) ℤ}
      (hh : IsComplexTorusHom (fromBlocks j 0 0 j) j P) :
      P * F ∈ RM.End j := by
    have h := cut _ (C.mul_mem (mem hh) hy)
    change b * (a * P * T.δ * T.d * y) * a ∈ RM.End j at h
    simpa only [F, ← Matrix.mul_assoc, ba, Matrix.one_mul] using h
  obtain ⟨z, hz⟩ := e.surjective ⟨_, side (west_hom j j)⟩
  obtain ⟨w, hw⟩ := e.surjective ⟨_, side (south_hom j j)⟩
  have zz : (e z).val = west κ * F := congrArg Subtype.val hz
  have ww : (e w).val = south κ * F := congrArg Subtype.val hw
  refine ⟨z, w, ?_, ?_⟩
  · have eq := pr _ (mem (west_hom j j))
    rw [trace_mul_comm y, trace_mul_comm (T.c * X * b)] at eq
    have lhs : (a * west κ * T.δ * T.d * y).trace = (west κ * F).trace := by
      simp only [F, Matrix.mul_assoc]
      rw [trace_mul_comm a, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have rhs : (a * west κ * T.δ * T.d * (T.c * X * b)).trace = v (.inl i) := by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ T.d, T.dc, Matrix.mul_one]
      rw [trace_mul_comm _ b]
      simp only [← Matrix.mul_assoc, ba, Matrix.one_mul]
      unfold X
      rw [Matrix.mul_assoc, mul_vecMulVec, hu,
        mul_vecMulVec, trace_vecMulVec, dotProduct_single_one]
      simp only [west, fromCols_mulVec, one_mulVec, zero_mulVec, add_zero, Function.comp_apply]
    rw [lhs, rhs] at eq
    rw [zz, eq]
  · intro x
    refine ⟨F *ᵥ x, ?_, ?_, ?_⟩
    · change F *ᵥ x ∈ D.toIntSubmodule
      rw [← T.span]
      refine ⟨(T.d * y * a) *ᵥ x, ?_⟩
      simp only [F, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]
    · rw [zz, ← mulVec_mulVec]
      simp only [west, fromCols_mulVec, one_mulVec, zero_mulVec, add_zero]
    · rw [ww, ← mulVec_mulVec]
      simp only [south, fromCols_mulVec, one_mulVec, zero_mulVec, zero_add]

end Large
end
