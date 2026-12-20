import Conjectures.BenGreen.BinaryStepCount.Pack069

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/LocalToProductWitness.lean
section
open scoped BigOperators
namespace Green17
open Classical
set_option maxHeartbeats 300000 in
theorem ternary_restricted_swap_eq_optionExpectedSwap {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (f : (I → Sym3) → ℂ) :
    uniformRestrictionSwapMean a f = optionExpectedSwap a symUniform f := by
  let G (m : FinsetRestriction I Sym3) :=
    wordSwapEnergy symUniform (freezeOutside m.1 f m.2) (freezeOutside m.1 f m.2)
  have h := bernoulli_finset_expectation a (symUniform : I → Sym3 → ℝ) G
  refine h.symm.trans ?_
  unfold optionExpectedSwap
  apply Fintype.sum_equiv (optionRestrictionEquiv I Sym3).symm
  intro r
  have H := halfOutputMass_restrictionAsOption (symUniform : I → Sym3 → ℝ) a r
  change _ = (∏ i, halfOutputMass (symUniform i) a (restrictionAsOption r i)) * _
  refine congrArg₂ (· * ·) H.symm ?_
  let m := boolKeptFinset r.1
  let e : {i : I // r.1 i = true} ≃ ↥m :=
    Equiv.subtypeEquivRight (fun i => (mem_boolKeptFinset r.1 i).symm)
  let k (x : {i : I // r.1 i = true} → Sym3) := maskSlice (fun i => r.1 i = true) f r.2 x
  let y := (asFinsetRestriction r).2
  have heq : freezeOutside m f y = fun x => k ((wordReindex e).symm x) := by
    funext x
    unfold freezeOutside k maskSlice
    apply congrArg f
    funext i
    change (if hi : i ∈ m then x ⟨i,hi⟩ else y ⟨i,hi⟩) =
      (if hi : r.1 i = true then (wordReindex e).symm x ⟨i,hi⟩ else r.2 ⟨i,hi⟩)
    by_cases hi : i ∈ m
    · have hi' := (mem_boolKeptFinset r.1 i).mp hi
      rw [dite_eq_left hi,dite_eq_left hi']
      rfl
    · have hi' : ¬r.1 i = true := fun hz => hi ((mem_boolKeptFinset r.1 i).mpr hz)
      rw [dite_eq_right hi,dite_eq_right hi']
      rfl
  have hs := wordSwapEnergy_reindex e symUniform k k
  have hs' : wordSwapEnergy symUniform (freezeOutside m f y) (freezeOutside m f y) =
      wordSwapEnergy symUniform k k := by
    rewrite [heq]
    exact hs
  change wordSwapEnergy symUniform (freezeOutside m f y) (freezeOutside m f y) = _
  refine hs'.trans ?_


  let o := restrictionAsOption r
  have hpred (i : I) : (o i).isNone = true ↔ r.1 i = true := by
    unfold o restrictionAsOption
    by_cases hi : r.1 i = true <;> simp [hi]
  let e' : HalfActive o ≃ {i : I // r.1 i = true} :=
    Equiv.subtypeEquivRight hpred
  have hslice : k = fun x => halfActiveSlice o f ((wordReindex e').symm x) := by
    funext x
    unfold k halfActiveSlice maskSlice
    apply congrArg f
    funext i
    change (if hi : r.1 i = true then x ⟨i,hi⟩ else r.2 ⟨i,hi⟩) =
      (if hi : (o i).isNone = true then (wordReindex e').symm x ⟨i,hi⟩
        else optionOutsideLetter (o i) hi)
    by_cases hi : r.1 i = true
    · rw [dite_eq_left hi,dite_eq_left ((hpred i).2 hi)]
      rfl
    · have hn : ¬(o i).isNone = true := fun hz => hi ((hpred i).1 hz)
      rw [dite_eq_right hi,dite_eq_right hn]
      have ho : o i = some (r.2 ⟨i,hi⟩) := by simp [o,restrictionAsOption,hi]
      symm
      exact optionOutsideLetter_of_some hn ho
  rewrite [hslice]
  exact wordSwapEnergy_reindex e' symUniform (halfActiveSlice o f) (halfActiveSlice o f)



end Green17
end
