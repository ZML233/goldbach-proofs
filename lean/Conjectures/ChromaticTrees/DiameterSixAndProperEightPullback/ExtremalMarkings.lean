module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.StarBlocks

section

public section


namespace DiameterSix.ExtremalMarkings

open Classical Finset DiameterSix.BareWings
open scoped BigOperators
noncomputable section

abbrev Poly := Polynomial ℚ


abbrev Choice (k : ℕ) := Option (Fin (k+1))
abbrev chosen {k : ℕ} : Choice k → ℕ
  | none => 0
  | some _ => 1

abbrev PoolChoice {I : Type*} (k : I → ℕ) := (i : I) → Choice (k i)

abbrev poolCount {I : Type*} [Fintype I] {k : I → ℕ} (a : PoolChoice k) : ℕ :=
  ∑ i, chosen (a i)

abbrev emptyChoice {I : Type*} (k : I → ℕ) : PoolChoice k := fun _ => none

private theorem local_enumerator (k : ℕ) :
    ∑ a : Choice k, (Polynomial.X : Poly)^(chosen a) = clusterPoly k := by
  rw [Fintype.sum_option]
  simp [chosen, clusterPoly, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Polynomial.C_add]

private theorem pool_enumerator {I : Type*} [Fintype I] (k : I → ℕ) :
    (∑ a : PoolChoice k, (Polynomial.X : Poly)^(poolCount a)) =
      poolPoly (Finset.univ.val.map k) := by
  calc
    _ = ∑ a : PoolChoice k, ∏ i, (Polynomial.X : Poly)^(chosen (a i)) := by
      simp [poolCount, Finset.prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ a : Choice (k i), (Polynomial.X : Poly)^(chosen a) :=
      (Fintype.prod_sum (fun (i : I) (a : Choice (k i)) => (Polynomial.X : Poly)^(chosen a))).symm
    _ = ∏ i, clusterPoly (k i) := Finset.prod_congr rfl (fun i _ => local_enumerator (k i))
    _ = _ := by simp only [poolPoly, Finset.prod, Multiset.map_map, Function.comp_def]

private theorem nonempty_pool_enumerator {I : Type*} [Fintype I] (k : I → ℕ) :
    (∑ a : PoolChoice k, if a = emptyChoice k then 0 else (Polynomial.X : Poly)^(poolCount a)) =
      poolPoly (Finset.univ.val.map k) - 1 := by
  have h (a : PoolChoice k) :
      (if a = emptyChoice k then 0 else (Polynomial.X : Poly)^(poolCount a)) =
      (Polynomial.X : Poly)^(poolCount a) - (if a = emptyChoice k then 1 else 0) := by
    split_ifs with ha
    · subst a
      simp [emptyChoice, poolCount, chosen]
    · simp
  simp_rw [h]
  rw [Finset.sum_sub_distrib, pool_enumerator]
  simp

variable {b : ℕ} {I : Option (Fin b) → Type*} [∀ w, Fintype (I w)]


abbrev Marking (k : (w : Option (Fin b)) → I w → ℕ) := (w : Option (Fin b)) → PoolChoice (k w)

abbrev admissible {k : (w : Option (Fin b)) → I w → ℕ} (M : Marking k) : Prop :=
  ∀ i : Fin b, M (some i) ≠ emptyChoice (k (some i))

abbrev markCount {k : (w : Option (Fin b)) → I w → ℕ} (M : Marking k) : ℕ :=
  ∑ w, poolCount (M w)

private def localWeight (k : (w : Option (Fin b)) → I w → ℕ)
    (w : Option (Fin b)) (a : PoolChoice (k w)) : Poly :=
  if w.isSome ∧ a = emptyChoice (k w) then 0 else Polynomial.X^(poolCount a)

private theorem weight_marking (k : (w : Option (Fin b)) → I w → ℕ) (M : Marking k) :
    (∏ w, localWeight k w (M w)) =
      (if admissible M then (Polynomial.X : Poly)^(markCount M) else 0) := by
  by_cases h : admissible M
  · rw [if_pos h, markCount, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro w _
    cases w with
    | none => simp [localWeight]
    | some i => simp [localWeight, h i]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ (some i)) (by
      simp [localWeight, not_ne_iff.mp hi])


theorem extremal_enumerator (k : (w : Option (Fin b)) → I w → ℕ) :
    (∑ M : Marking k, if admissible M then (Polynomial.X : Poly)^(markCount M) else 0) =
      poolPoly (Finset.univ.val.map (k none)) *
        steinerWingProduct (fun i => Finset.univ.val.map (k (some i))) := by
  simp_rw [← weight_marking]
  rw [← Fintype.prod_sum, Fintype.prod_option]
  simp only [localWeight, Option.isSome_none, Bool.false_eq_true, false_and, if_false,
    Option.isSome_some, and_true, true_and, pool_enumerator, nonempty_pool_enumerator,
    steinerWingProduct]


theorem extremal_coefficient (k : (w : Option (Fin b)) → I w → ℕ) (j : ℕ) :
    (poolPoly (Finset.univ.val.map (k none)) *
      steinerWingProduct (fun i => Finset.univ.val.map (k (some i)))).coeff j =
      ((Finset.univ.filter (fun M : Marking k => admissible M ∧ markCount M = j)).card : ℚ) := by
  rw [← extremal_enumerator, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro M _
  by_cases ha : admissible M
  · rw [if_pos ha, Polynomial.coeff_X_pow]
    by_cases hj : j = markCount M
    · rw [if_pos hj, if_pos ⟨ha,hj.symm⟩]
      norm_num
    · rw [if_neg hj, if_neg (fun h => hj h.2.symm)]
      norm_num
  · rw [if_neg ha, if_neg (fun h => ha h.1)]
    simp


theorem recover_from_indexed_counts (hb : 0 < b)
    {J : Option (Fin b) → Type*} [∀ w, Fintype (J w)]
    (k : (w : Option (Fin b)) → I w → ℕ) (l : (w : Option (Fin b)) → J w → ℕ)
    (hBlocks : StarBlocks.classifiedTop (fun i => Finset.univ.val.map (k (some i))) =
               StarBlocks.classifiedTop (fun i => Finset.univ.val.map (l (some i))))
    (hTotal : poolPoly (Finset.univ.val.map (k none)) *
                totalWingProduct (fun i => Finset.univ.val.map (k (some i))) =
              poolPoly (Finset.univ.val.map (l none)) *
                totalWingProduct (fun i => Finset.univ.val.map (l (some i))))
    (hCounts : ∀ j : ℕ,
      (Finset.univ.filter (fun M : Marking k => admissible M ∧ markCount M = j)).card =
      (Finset.univ.filter (fun M : Marking l => admissible M ∧ markCount M = j)).card) :
    Finset.univ.val.map (fun i => Finset.univ.val.map (k (some i))) =
      Finset.univ.val.map (fun i => Finset.univ.val.map (l (some i))) ∧
    Finset.univ.val.map (k none) = Finset.univ.val.map (l none) := by
  apply StarBlocks.recover_bare_from_blocks hb _ _ _ _ hBlocks hTotal
  apply Polynomial.ext
  intro j
  rw [extremal_coefficient, extremal_coefficient, hCounts]

end
end DiameterSix.ExtremalMarkings
end
end
