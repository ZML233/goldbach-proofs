import QuarterTwoBand
namespace QuarterFifth.Recovery
open Finset
open scoped Classical

/-- For a fixed least prime, exchange the row and rejected-prefix sums.
    w is the local odds. F is the set of larger primes. -/
theorem extras (F : Finset ℕ) (w : ℕ → ℝ) (bad : Finset ℕ → Prop)
    (f : Finset ℕ → ℝ) :
    (∑ t ∈ F.powerset, ((t.powerset.filter bad).card : ℝ) *
      ((∏ p ∈ t, w p) * f t)) =
    ∑ s ∈ F.powerset.filter bad, (∏ p ∈ s, w p) *
      ∑ u ∈ (F \ s).powerset, (∏ p ∈ u, w p) * f (s ∪ u) := by
  let R := fun t : Finset ℕ => (∏ p ∈ t, w p) * f t
  let B := F.powerset.filter bad
  calc
    _ = ∑ t ∈ F.powerset, ∑ s ∈ B, if s ⊆ t then R t else 0 := by
      apply sum_congr rfl
      intro t ht
      have he : B.filter (fun s => s ⊆ t) = t.powerset.filter bad := by
        ext s
        simp only [B,mem_filter,mem_powerset]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powerset.mp ht),h.2⟩,h.1⟩⟩
      rw [← sum_filter,he,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have hsf := mem_powerset.mp (mem_filter.mp hs).1
      rw [← sum_filter,mul_sum]
      symm
      apply sum_bij (fun u _ => s ∪ u)
      · intro u hu
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsf
          ((mem_powerset.mp hu).trans sdiff_subset)),subset_union_left⟩
      · intro u hu v hv he
        have aux (a : Finset ℕ) (ha : a ∈ (F \ s).powerset) :
            (s ∪ a) \ s = a := by
          ext x
          simp only [mem_sdiff,mem_union]
          exact ⟨fun h => h.1.resolve_left h.2,fun h =>
            ⟨Or.inr h,(mem_sdiff.mp (mem_powerset.mp ha h)).2⟩⟩
        rw [← aux u hu,he,aux v hv]
      · intro t ht
        obtain ⟨hf,hst⟩ := mem_filter.mp ht
        refine ⟨t \ s,mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hf) (Subset.refl _)),?_⟩
        ext x
        simp only [mem_union,mem_sdiff]
        by_cases hx : x ∈ s
        · simp [hx,hst hx]
        · simp [hx]
      · intro u hu
        have hd : Disjoint s u := disjoint_left.mpr fun x h h' =>
          (mem_sdiff.mp (mem_powerset.mp hu h')).2 h
        unfold R
        rw [prod_union hd,mul_assoc]

/-- Exponential moment of the optional factors. -/
theorem tilted (F : Finset ℕ) (w t : ℕ → ℝ) :
    (∑ u ∈ F.powerset, (∏ p ∈ u, w p) * ∏ p ∈ u, t p) =
      ∏ p ∈ F, (w p * t p + 1) := by
  rw [prod_add]
  simp [prod_mul_distrib]

/-- Subtract the empty-product baseline before bounding a tail. -/
theorem extras_tail (F : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ p ∈ F, 0 ≤ w p) (ht : ∀ p ∈ F, 1 ≤ t p)
    (y : ℝ) :
    (y-1) * (∑ u ∈ F.powerset with y < ∏ p ∈ u, t p, ∏ p ∈ u, w p) ≤
      (∏ p ∈ F, (w p * t p + 1)) - ∏ p ∈ F, (w p + 1) := by
  have he := tilted F w (fun _ => 1)
  simp only [prod_const_one,mul_one] at he
  rw [← tilted,← he,← sum_sub_distrib,mul_sum,sum_filter]
  apply sum_le_sum
  intro u hu
  have h := mem_powerset.mp hu
  have ha := prod_nonneg (s := u) (f := w) (fun p hp => hw p (h hp))
  have hb := one_le_prod₀ (s := u) (f := t) (fun p hp => ht p (h hp))
  split <;> nlinarith
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.extras
#print axioms QuarterFifth.Recovery.extras_tail
