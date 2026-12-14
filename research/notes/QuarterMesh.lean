import QuarterCrossing

namespace QuarterFifth.Recovery
open Finset
open scoped Classical

/-- The polynomial on the right uses only upper factors and local errors. -/
theorem mesh_sandwich (I : Finset ℕ) (x u e : ℕ → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hu : ∀ i ∈ I, x i ≤ u i)
    (he : ∀ i ∈ I, u i - x i ≤ e i) :
    0 ≤ I.prod u - I.prod x ∧
    I.prod u - I.prod x ≤ ∑ i ∈ I, e i * (I.erase i).prod u := by
  constructor
  · exact sub_nonneg.mpr (prod_le_prod₀ hx hu)
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hx' : ∀ i ∈ I, 0 ≤ x i := fun i h => hx i (mem_insert_of_mem h)
    have hu' : ∀ i ∈ I, x i ≤ u i := fun i h => hu i (mem_insert_of_mem h)
    have h := ih hx' hu' (fun i hi => he i (mem_insert_of_mem hi))
    have h0 := hx a (mem_insert_self _ _)
    have h1 := hu a (mem_insert_self _ _)
    have h2 := he a (mem_insert_self _ _)
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha]
    have hs : (∑ i ∈ I, e i * ((insert a I).erase i).prod u) =
        u a * ∑ i ∈ I, e i * (I.erase i).prod u := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hn : a ≠ i := by rintro rfl; contradiction
      have hh : (insert a I).erase i = insert a (I.erase i) := by
        ext j
        simp only [mem_erase,mem_insert]
        grind
      rw [hh,prod_insert (show a ∉ I.erase i from fun h => ha (mem_erase.mp h).2)]
      ring
    rw [hs]
    have ht := mul_le_mul_of_nonneg_left h (h0.trans h1)
    have hc := mul_le_mul_of_nonneg_right h2 (prod_nonneg hx')
    have hd := mul_le_mul_of_nonneg_left (prod_le_prod₀ hx' hu')
      (show 0 ≤ e a by linarith only [h1,h2])
    linarith only [ht,hc,hd]

/-- Two distinct first crossings cannot be prefixes of the same product. -/
theorem mesh_unique {d s u r v : ℕ} (h : d*u = r*v)
    (hdu : d ∣ r ∨ r ∣ d) (hd : s < d) (hr : s < r)
    (h1 : d ∣ r → d ≠ r → d ≤ s) (h2 : r ∣ d → r ≠ d → r ≤ s) :
    d = r ∧ u = v := by
  have hh : d = r := by
    by_contra hn
    exact hdu.elim (fun t => (not_le.mpr hd) (h1 t hn))
      (fun t => (not_le.mpr hr) (h2 t (Ne.symm hn)))
  subst r
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) h⟩

theorem mesh_budget {b rest tiny : ℝ}
    (ht : |tiny| ≤ 0.00000001 * b) (hr : rest ≤ 0.05844999 * b) :
    rest + tiny ≤ 0.05845 * b := by
  linarith only [ht,hr,le_abs_self tiny]

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.mesh_sandwich
#print axioms QuarterFifth.Recovery.mesh_unique
#print axioms QuarterFifth.Recovery.mesh_budget
