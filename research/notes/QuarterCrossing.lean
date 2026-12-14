import QuarterBlock

namespace QuarterFifth.Recovery
open Finset
open scoped Classical

/-- Pair high divisors by toggling a fixed factor p. For p the least prime
    of n, the surviving pairs are exactly the first crossings at p. -/
theorem crossing_toggle (p Y : ℕ) (F : Finset ℕ) (hp : p ∉ F) (h : 0 < p) :
    (∑ u ∈ (insert p F).powerset,
      if Y < u.prod id then -((-1 : ℝ)^u.card) else 0) =
    ∑ u ∈ F.powerset, if u.prod id ≤ Y ∧ Y < p * u.prod id then
      (-1 : ℝ)^u.card else 0 := by
  rw [sum_powerset_insert hp, ← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  have hn : p ∉ u := fun hx => hp (mem_powerset.mp hu hx)
  rw [prod_insert hn, id_eq, card_insert_of_notMem hn, pow_succ]
  by_cases ht : Y < u.prod id
  · have hm := ht.trans_le (Nat.le_mul_of_pos_left (u.prod id) h)
    rw [ite_eq_left ht, ite_eq_left hm, ite_eq_right (fun h' => (not_le.mpr ht) h'.1)]
    ring
  · rw [ite_eq_right ht, zero_add]
    by_cases hm : Y < p * u.prod id
    · rw [ite_eq_left hm, ite_eq_left (And.intro (le_of_not_gt ht) hm)]
      ring
    · rw [ite_eq_right hm, ite_eq_right (fun h' => hm h'.2)]

/-- The low parent excludes every proper subproduct obtained by removing
    a factor at least as large as the final factor. -/
theorem crossing_delete {s r m Y : ℕ} (hs : s ≤ r) (hl : r*m ≤ Y) :
    s*m ≤ Y := (Nat.mul_le_mul_right m hs).trans hl

noncomputable def crossingWeight (Y : ℕ) (u : Finset ℕ) : ℝ :=
  if Y < u.prod id then -((-1 : ℝ)^u.card) else 0

/-- Exact reindexing of the high inclusion-exclusion sum by the
    eligible factors of each support element. No distribution hypothesis. -/
theorem crossing_support (T P : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    (∑ u ∈ P.powerset, crossingWeight Y u *
      ∑ n ∈ T with u.prod id ∣ n, w n) =
    ∑ n ∈ T, w n * ∑ u ∈ (P.filter (fun p => p ∣ n)).powerset, crossingWeight Y u := by
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have he : (P.filter (fun p => p ∣ n)).powerset =
      P.powerset.filter (fun u => u.prod id ∣ n) := by
    ext u
    rw [mem_powerset, mem_filter, mem_powerset]
    constructor
    · intro hu
      have hsub := hu.trans (filter_subset _ _)
      exact ⟨hsub,(prod_divides_iff u n (fun p hx => hp p (hsub hx))).mpr
        (fun p hx => (mem_filter.mp (hu hx)).2)⟩
    · rintro ⟨hu,hd⟩ p hx
      exact mem_filter.mpr ⟨hu hx,
        (prod_divides_iff u n (fun q hq => hp q (hu hq))).mp hd p hx⟩
  rw [he, sum_filter]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp [mul_comm]

/-- Drop only the actual even contribution in the certified band. -/
theorem crossing_budget {b low narrow rest evenModel evenActual triples : ℝ}
    (hl : low ≤ 0.00001*b) (hn : narrow ≤ 0.00004*b)
    (hm : evenModel ≤ 0.012*b) (ha : 0 ≤ evenActual)
    (ht : triples ≤ 0.001*b) (hr : rest ≤ 0.05845*b) :
    low + narrow + rest + triples + (evenModel - evenActual) ≤ 0.0715*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.crossing_toggle
#print axioms QuarterFifth.Recovery.crossing_support
#print axioms QuarterFifth.Recovery.crossing_delete
#print axioms QuarterFifth.Recovery.crossing_budget
