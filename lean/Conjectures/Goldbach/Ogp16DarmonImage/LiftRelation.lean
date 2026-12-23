import Conjectures.Goldbach.Ogp16DarmonImage.LatticeColumn
import Conjectures.Goldbach.Ogp16DarmonImage.ProjectionBound
import Conjectures.Goldbach.Ogp16DarmonImage.ResidueDefs

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
variable {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}

/-- Reduction of two integral columns, keeping the two coordinates separate. -/
def pairRed (p : ℕ) (κ : Type) :
    ((κ ⊕ κ) → ℤ) →+ ((κ → ZMod p) × (κ → ZMod p)) where
  toFun a := (Int.cast ∘ a ∘ Sum.inl, Int.cast ∘ a ∘ Sum.inr)
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp

section
variable {p : ℕ} [Fact p.Prime]

omit [Fintype κ] [DecidableEq κ] in
theorem pairRed_lift (x y : κ → ZMod p) :
    ∃ a, pairRed p κ a = (x,y) := by
  refine ⟨Sum.elim (fun i => (x i).val) (fun i => (y i).val), ?_⟩
  ext <;> simp [pairRed]

omit [Fintype κ] [DecidableEq κ] in
theorem pairRed_multiple (a : (κ ⊕ κ) → ℤ) : pairRed p κ (p • a) = 0 := by
  ext <;> simp [pairRed]

omit [DecidableEq κ] in
theorem pairRed_move {U : Matrix κ κ ProfiniteInt} {a b : (κ ⊕ κ) → ℤ}
    (h : MulVecModEq p (fromBlocks U 0 0 U) a b) :
    pairRed p κ b =
    (U.map (reduce p) *ᵥ (pairRed p κ a).1, U.map (reduce p) *ᵥ (pairRed p κ a).2) := by
  rw [MulVecModEq, fromBlocks_map, fromBlocks_mulVec] at h
  ext i
  · simpa [pairRed, Function.comp_assoc] using! (congrFun h (.inl i)).symm
  · simpa [pairRed, Function.comp_assoc] using! (congrFun h (.inr i)).symm

omit [DecidableEq κ] in
theorem int_mulVec_red (p : ℕ) (M : Matrix κ κ ℤ) (u : κ → ℤ) :
    M.map (Int.cast : ℤ → ZMod p) *ᵥ Int.cast ∘ u = Int.cast ∘ (M *ᵥ u) := by
  exact funext fun i => ((Int.castRingHom (ZMod p)).map_mulVec M u i).symm

omit [NumberField L] [IsTotallyReal L] in
theorem lift_relation
    {J : Matrix I I ℝ}
    (V : AddSubgroup ((κ → ZMod p) × (κ → ZMod p)))
    (T : BlockPair (fromBlocks j 0 0 j) J (V.comap (pairRed p κ)))
    {N : ℕ} {C : Subring (Matrix I I ℤ)} (small : N < p)
    (den : HasTraceDenominator C N) (inc : RM.End J ≤ C)
    (cut : ∀ x ∈ C, T.first.b * x * T.first.a ∈ RM.End j)
    (e : R ≃+* RM.End j) {x y : κ → ZMod p} (hxy : (x,y) ∈ V) (hx : x ≠ 0) :
    ∃ z w : R, redMat p e z ≠ 0 ∧ ∀ t, (redMat p e z *ᵥ t, redMat p e w *ᵥ t) ∈ V := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨a, ha⟩ := pairRed_lift x y
  have hV : a ∈ V.comap (pairRed p κ) := AddSubgroup.mem_comap.mpr (ha.symm ▸ hxy)
  obtain ⟨z,w,htr, pair⟩ := T.column den inc cut e hV i
  refine ⟨z,w,?_,?_⟩
  · have nz : (N : ZMod p) ≠ 0 :=
      fun h => small.not_ge (Nat.le_of_dvd den.pos ((ZMod.natCast_eq_zero_iff ..).mp h))
    have coord : (a (.inl i) : ZMod p) = x i := congrArg (fun u => u.1 i) ha
    have eq : (redMat p e z).trace = (↑(e z).val.trace : ZMod p) := by
      simp only [redMat, trace, diag_apply, Matrix.map_apply, Int.cast_sum]
    intro h
    rw [htr, Int.cast_mul, Int.cast_natCast, coord, h, trace_zero] at eq
    exact (mul_ne_zero nz hi) eq.symm
  · intro t
    let b : κ → ℤ := fun i => (t i).val
    have h : (Int.cast : ℤ → ZMod p) ∘ b = t := by ext; simp [b]
    obtain ⟨u, hu, ez, ew⟩ := pair b
    unfold redMat
    rw [← h, int_mulVec_red, int_mulVec_red, ez, ew]
    exact AddSubgroup.mem_comap.mp hu

end
end Large
end
