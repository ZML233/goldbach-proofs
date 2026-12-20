import Mathlib

open scoped BigOperators symmDiff

namespace Hpz45vJointAux

/-- Sign attached to vertex i by the subset S: -1 on S, +1 off S. -/
def sgn (S : Finset ℕ) (i : ℕ) : ℚ := if i ∈ S then (-1 : ℚ) else 1

lemma sgn_mul_self (S : Finset ℕ) (i : ℕ) : sgn S i * sgn S i = 1 := by
  by_cases h : i ∈ S <;> simp [sgn, h]

lemma sgn_eq_prod (S : Finset ℕ) (i : ℕ) :
    sgn S i = ∏ x ∈ S, (if x = i then (-1 : ℚ) else 1) := by
  simp [sgn]

lemma chi_eq_prod_pair (S : Finset ℕ) {i j : ℕ} (hij : i ≠ j) :
    sgn S i * sgn S j =
      ∏ x ∈ S, (if x = i ∨ x = j then (-1 : ℚ) else 1) := by
  rw [sgn_eq_prod S i, sgn_eq_prod S j, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  by_cases hxi : x = i
  · subst hxi
    simp [hij]
  · by_cases hxj : x = j
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hxi, hxj, hji]
    · simp [hxi, hxj]

lemma chi_chi_eq_prod_symmDiff (S : Finset ℕ) {z w : ℕ × ℕ}
    (hz : z.1 ≠ z.2) (hw : w.1 ≠ w.2) :
    (sgn S z.1 * sgn S z.2) * (sgn S w.1 * sgn S w.2) =
      ∏ x ∈ S, (if x ∈ (({z.1, z.2} : Finset ℕ) ∆ ({w.1, w.2} : Finset ℕ))
        then (-1 : ℚ) else 1) := by
  rw [chi_eq_prod_pair S hz, chi_eq_prod_pair S hw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : x = z.1 ∨ x = z.2 <;>
    by_cases h2 : x = w.1 ∨ x = w.2 <;>
    simp [h1, h2]

/-- Average of a character of the Boolean cube over all subsets. -/
lemma sum_prod_ite (I U : Finset ℕ) :
    (∑ S ∈ I.powerset, ∏ x ∈ S, (if x ∈ U then (-1 : ℚ) else 1)) =
      if (I ∩ U).Nonempty then 0 else (I.powerset.card : ℚ) := by
  classical
  rw [← Finset.prod_one_add I]
  by_cases h : (I ∩ U).Nonempty
  · rw [if_pos h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.mem_inter] at hx
    exact Finset.prod_eq_zero hx.1 (by simp [hx.2])
  · rw [if_neg h]
    have hU : ∀ i ∈ I, i ∉ U := by
      intro i hiI hiU
      exact h ⟨i, Finset.mem_inter.mpr ⟨hiI, hiU⟩⟩
    have hprod : (∏ i ∈ I, (1 + (if i ∈ U then (-1 : ℚ) else 1))) =
        ∏ i ∈ I, (2 : ℚ) := by
      apply Finset.prod_congr rfl
      intro i hiI
      have hnot : i ∉ U := hU i hiI
      rw [if_neg hnot]
      norm_num
    rw [hprod, Finset.prod_const, Finset.card_powerset]
    simp

/-- Character orthogonality on the edges of the complete graph: equal edges
    give the full cardinality, distinct edges cancel. -/
lemma inner_sum (I : Finset ℕ) {z w : ℕ × ℕ}
    (hz : z ∈ (I ×ˢ I).filter (fun q => q.1 < q.2))
    (hw : w ∈ (I ×ˢ I).filter (fun q => q.1 < q.2)) :
    (∑ S ∈ I.powerset, (sgn S z.1 * sgn S z.2) * (sgn S w.1 * sgn S w.2)) =
      if z = w then (I.powerset.card : ℚ) else 0 := by
  classical
  have hz' := Finset.mem_filter.mp hz
  have hw' := Finset.mem_filter.mp hw
  have hzI : z.1 ∈ I ∧ z.2 ∈ I := Finset.mem_product.mp hz'.1
  have hwI : w.1 ∈ I ∧ w.2 ∈ I := Finset.mem_product.mp hw'.1
  have hzlt : z.1 < z.2 := hz'.2
  have hwlt : w.1 < w.2 := hw'.2
  have hzne : z.1 ≠ z.2 := by omega
  have hwne : w.1 ≠ w.2 := by omega
  simp_rw [chi_chi_eq_prod_symmDiff _ hzne hwne]
  rw [sum_prod_ite]
  by_cases hzw : z = w
  · subst hzw
    have hempty : (({z.1, z.2} : Finset ℕ) ∆ ({z.1, z.2} : Finset ℕ)) = ∅ := by simp
    rw [hempty]
    simp
  · rw [if_neg hzw]
    have hPne : ({z.1, z.2} : Finset ℕ) ≠ ({w.1, w.2} : Finset ℕ) := by
      intro hset
      have hmem1 : z.1 ∈ ({w.1, w.2} : Finset ℕ) := by
        rw [← hset]; simp
      have hmem2 : w.1 ∈ ({z.1, z.2} : Finset ℕ) := by
        rw [hset]; simp
      have hmem3 : z.2 ∈ ({w.1, w.2} : Finset ℕ) := by
        rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
      apply hzw
      ext <;> omega
    have hUne : (({z.1, z.2} : Finset ℕ) ∆ ({w.1, w.2} : Finset ℕ)).Nonempty :=
      Finset.symmDiff_nonempty.mpr hPne
    have hUsub : (({z.1, z.2} : Finset ℕ) ∆ ({w.1, w.2} : Finset ℕ)) ⊆ I := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hxP, _⟩ | ⟨hxQ, _⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact hzI.1
        · exact hzI.2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ
        rcases hxQ with rfl | rfl
        · exact hwI.1
        · exact hwI.2
    have hinter : (I ∩ (({z.1, z.2} : Finset ℕ) ∆ ({w.1, w.2} : Finset ℕ))).Nonempty := by
      obtain ⟨x, hx⟩ := hUne
      exact ⟨x, Finset.mem_inter.mpr ⟨hUsub hx, hx⟩⟩
    rw [if_pos hinter]

end Hpz45vJointAux

open Hpz45vJointAux

theorem Conjectures.Goldbach.Hpz45vJoint : (by
  classical
  exact
    ∀ (I T : Finset ℕ) (c : ℕ → ℕ → ℕ → ℚ),
      let E := (I ×ˢ I).filter (fun z => z.1 < z.2)
      ∃ s : ℕ → ℚ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧
        (∑ t ∈ T, (∑ z ∈ E, c t z.1 z.2 * s z.1 * s z.2)^2) ≤
          ∑ t ∈ T, ∑ z ∈ E, (c t z.1 z.2)^2) := by
  classical
  intro I T c
  dsimp only
  let E : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun z => z.1 < z.2)
  let F : Finset ℕ → ℚ := fun S =>
    ∑ t ∈ T, (∑ z ∈ E, c t z.1 z.2 * sgn S z.1 * sgn S z.2)^2
  have hsum : (∑ S ∈ I.powerset, F S) =
      (I.powerset.card : ℚ) * (∑ t ∈ T, ∑ z ∈ E, (c t z.1 z.2)^2) := by
    rw [Finset.mul_sum]
    simp only [F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    have hsq : ∀ S : Finset ℕ,
        (∑ z ∈ E, c t z.1 z.2 * sgn S z.1 * sgn S z.2)^2 =
          ∑ z ∈ E, ∑ w ∈ E,
            (c t z.1 z.2 * c t w.1 w.2) *
              ((sgn S z.1 * sgn S z.2) * (sgn S w.1 * sgn S w.2)) := by
      intro S
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro w hw
      ring
    simp_rw [hsq]
    calc
      (∑ S ∈ I.powerset, ∑ z ∈ E, ∑ w ∈ E,
          (c t z.1 z.2 * c t w.1 w.2) *
            ((sgn S z.1 * sgn S z.2) * (sgn S w.1 * sgn S w.2)))
        = ∑ z ∈ E, ∑ S ∈ I.powerset, ∑ w ∈ E,
            (c t z.1 z.2 * c t w.1 w.2) *
              ((sgn S z.1 * sgn S z.2) * (sgn S w.1 * sgn S w.2)) := Finset.sum_comm
      _ = ∑ z ∈ E, ∑ w ∈ E, ∑ S ∈ I.powerset,
            (c t z.1 z.2 * c t w.1 w.2) *
              ((sgn S z.1 * sgn S z.2) * (sgn S w.1 * sgn S w.2)) := by
            apply Finset.sum_congr rfl
            intro z hz
            exact Finset.sum_comm
      _ = ∑ z ∈ E, ∑ w ∈ E, (c t z.1 z.2 * c t w.1 w.2) *
            (if z = w then (I.powerset.card : ℚ) else 0) := by
            apply Finset.sum_congr rfl
            intro z hz
            apply Finset.sum_congr rfl
            intro w hw
            rw [← Finset.mul_sum]
            congr 1
            exact inner_sum I hz hw
      _ = ∑ z ∈ E, (c t z.1 z.2)^2 * (I.powerset.card : ℚ) := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [Finset.sum_eq_single z]
            · rw [if_pos rfl]
              ring
            · intro w hw hwz
              have hzw : z ≠ w := fun h => hwz h.symm
              simp [hzw]
            · intro hzE
              exact absurd hz hzE
      _ = (I.powerset.card : ℚ) * ∑ z ∈ E, (c t z.1 z.2)^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z hz
            ring
  have hne : I.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset I⟩
  obtain ⟨S0, hS0mem, hS0min⟩ := Finset.exists_min_image I.powerset F hne
  have hcardpos : (0 : ℚ) < (I.powerset.card : ℚ) := by
    rw [Finset.card_powerset]
    positivity
  have hminle : (I.powerset.card : ℚ) * F S0 ≤ (I.powerset.card : ℚ) *
      (∑ t ∈ T, ∑ z ∈ E, (c t z.1 z.2)^2) := by
    calc
      (I.powerset.card : ℚ) * F S0 = ∑ S ∈ I.powerset, F S0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ I.powerset, F S := Finset.sum_le_sum (fun S hS => hS0min S hS)
      _ = (I.powerset.card : ℚ) * (∑ t ∈ T, ∑ z ∈ E, (c t z.1 z.2)^2) := hsum
  have hle : F S0 ≤ ∑ t ∈ T, ∑ z ∈ E, (c t z.1 z.2)^2 :=
    le_of_mul_le_mul_left hminle hcardpos
  refine ⟨fun i => sgn S0 i, ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ S0 <;> simp [sgn, h]
  · exact hle
