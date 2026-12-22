import Mathlib

namespace ClosureExtAntiAux

open scoped Classical

private lemma neg_one_pow_add_self {K : Type*} [CommRing K] (n : ℕ) :
    (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma filter_lt_insert {Q : ℕ} {S : Finset (Fin Q)} {i j : Fin Q} (hi : i ∉ S) :
    ((insert i S).filter (· < j)).card =
      (S.filter (· < j)).card + if i < j then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with hij
  · rw [Finset.card_insert_of_notMem (by simp [hi])]
  · simp

private lemma filter_lt_erase {Q : ℕ} {S : Finset (Fin Q)} {i j : Fin Q} (hj : j ∈ S) :
    (S.filter (· < i)).card =
      ((S.erase j).filter (· < i)).card + if j < i then 1 else 0 := by
  have hS : insert j (S.erase j) = S := Finset.insert_erase hj
  have hnot : j ∉ S.erase j := Finset.notMem_erase j S
  conv_lhs => rw [← hS]
  exact filter_lt_insert hnot

end ClosureExtAntiAux

theorem Conjectures.Bsd.ClosureExteriorAnticommutator : (by classical exact ∀ (K : Type*) [CommRing K] {Q b : ℕ} (i j : Fin Q), Matrix.of (fun (R : {S : Finset (Fin Q) // S.card = b + 1}) (S : {S : Finset (Fin Q) // S.card = b + 2}) => if j ∈ S.val ∧ R.val = S.val.erase j then (-1 : K) ^ (S.val.filter (· < j)).card else 0) * Matrix.of (fun (U : {S : Finset (Fin Q) // S.card = b + 2}) (S : {S : Finset (Fin Q) // S.card = b + 1}) => if i ∉ S.val ∧ U.val = insert i S.val then (-1 : K) ^ (S.val.filter (· < i)).card else 0) + Matrix.of (fun (U : {S : Finset (Fin Q) // S.card = b + 1}) (S : {S : Finset (Fin Q) // S.card = b}) => if i ∉ S.val ∧ U.val = insert i S.val then (-1 : K) ^ (S.val.filter (· < i)).card else 0) * Matrix.of (fun (R : {S : Finset (Fin Q) // S.card = b}) (S : {S : Finset (Fin Q) // S.card = b + 1}) => if j ∈ S.val ∧ R.val = S.val.erase j then (-1 : K) ^ (S.val.filter (· < j)).card else 0) = (if i = j then 1 else 0 : Matrix {S : Finset (Fin Q) // S.card = b + 1} {S : Finset (Fin Q) // S.card = b + 1} K)) := by
  classical
  intro K _ Q b i j
  ext R S
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hterm1 :
      (∑ U : {S : Finset (Fin Q) // S.card = b + 2},
        (if j ∈ U.val ∧ R.val = U.val.erase j then (-1 : K) ^ (U.val.filter (· < j)).card else 0) *
        (if i ∉ S.val ∧ U.val = insert i S.val then (-1 : K) ^ (S.val.filter (· < i)).card else 0)) =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        (-1 : K) ^ ((insert i S.val).filter (· < j)).card * (-1 : K) ^ (S.val.filter (· < i)).card
      else 0 := by
    by_cases hiS : i ∉ S.val
    · have hcard : (insert i S.val).card = b + 2 := by
        rw [Finset.card_insert_of_notMem hiS, S.property]
      let U₀ : {S : Finset (Fin Q) // S.card = b + 2} := ⟨insert i S.val, hcard⟩
      rw [Finset.sum_eq_single U₀]
      · simp [U₀, hiS]
      · intro U _ hU
        have hne : U.val ≠ insert i S.val := fun h => hU (Subtype.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ U₀))
    · simp only [hiS, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hterm2 :
      (∑ T : {S : Finset (Fin Q) // S.card = b},
        (if i ∉ T.val ∧ R.val = insert i T.val then (-1 : K) ^ (T.val.filter (· < i)).card else 0) *
        (if j ∈ S.val ∧ T.val = S.val.erase j then (-1 : K) ^ (S.val.filter (· < j)).card else 0)) =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        (-1 : K) ^ ((S.val.erase j).filter (· < i)).card * (-1 : K) ^ (S.val.filter (· < j)).card
      else 0 := by
    by_cases hjS : j ∈ S.val
    · have hcard : (S.val.erase j).card = b := by
        rw [Finset.card_erase_of_mem hjS, S.property]; omega
      let T₀ : {S : Finset (Fin Q) // S.card = b} := ⟨S.val.erase j, hcard⟩
      rw [Finset.sum_eq_single T₀]
      · simp [T₀, hjS]
      · intro T _ hT
        have hne : T.val ≠ S.val.erase j := fun h => hT (Subtype.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ T₀))
    · simp only [hjS, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hterm1, hterm2]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases hiS : i ∈ S.val
    · have h1 : ¬ (i ∉ S.val ∧ i ∈ insert i S.val ∧ R.val = (insert i S.val).erase i) := by simp [hiS]
      have h2_iff : (i ∈ S.val ∧ i ∉ S.val.erase i ∧ R.val = insert i (S.val.erase i)) ↔ R = S := by
        simp [hiS, Finset.notMem_erase, Finset.insert_erase hiS]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [if_neg h1]
      by_cases hRS : R = S
      · rw [if_pos (h2_iff.mpr hRS), if_pos hRS, zero_add]
        have hflt := ClosureExtAntiAux.filter_lt_erase (i := i) hiS
        simp only [lt_irrefl, ↓reduceIte, add_zero] at hflt
        rw [← hflt]
        exact ClosureExtAntiAux.neg_one_pow_add_self _
      · rw [if_neg (mt h2_iff.mp hRS), if_neg hRS, add_zero]
    · have h2 : ¬ (i ∈ S.val ∧ i ∉ S.val.erase i ∧ R.val = insert i (S.val.erase i)) := by simp [hiS]
      have h1_iff : (i ∉ S.val ∧ i ∈ insert i S.val ∧ R.val = (insert i S.val).erase i) ↔ R = S := by
        simp only [hiS, not_false_eq_true, Finset.mem_insert_self, Finset.erase_insert hiS, true_and]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [if_neg h2, add_zero]
      by_cases hRS : R = S
      · rw [if_pos (h1_iff.mpr hRS), if_pos hRS]
        have hflt := ClosureExtAntiAux.filter_lt_insert (j := i) hiS
        simp only [lt_irrefl, ↓reduceIte, add_zero] at hflt
        rw [hflt]
        exact ClosureExtAntiAux.neg_one_pow_add_self _
      · rw [if_neg (mt h1_iff.mp hRS), if_neg hRS]
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    have heq_set : (insert i S.val).erase j = insert i (S.val.erase j) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hxS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hxS⟩
      · rintro (rfl | ⟨hxj, hxS⟩)
        · exact ⟨hij, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hxS⟩
    have hcond_iff : (i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j) ↔
        (j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j)) := by
      have hji : j ≠ i := Ne.symm hij
      rw [heq_set]
      simp [Finset.mem_insert, Finset.mem_erase, hij, hji]
      tauto
    by_cases hcond : i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j
    · rw [if_pos hcond, if_pos (hcond_iff.mp hcond)]
      have hiS : i ∉ S.val := hcond.1
      have hjS : j ∈ S.val := (hcond_iff.mp hcond).1
      have hflt1 := ClosureExtAntiAux.filter_lt_insert (j := j) hiS
      have hflt2 := ClosureExtAntiAux.filter_lt_erase (i := i) hjS
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hngt : ¬ (j < i) := not_lt.mpr hlt.le
        simp only [hlt, ↓reduceIte] at hflt1
        simp only [hngt, ↓reduceIte, add_zero] at hflt2
        rw [hflt1, ← hflt2, pow_succ]
        ring
      · have hnlt : ¬ (i < j) := not_lt.mpr hgt.le
        simp only [hnlt, ↓reduceIte, add_zero] at hflt1
        simp only [hgt, ↓reduceIte] at hflt2
        rw [hflt1, hflt2, pow_succ]
        ring
    · rw [if_neg hcond, if_neg (mt hcond_iff.mpr hcond), add_zero]
