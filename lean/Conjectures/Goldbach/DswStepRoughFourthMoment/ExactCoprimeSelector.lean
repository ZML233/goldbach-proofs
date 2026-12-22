import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- ExactCoprimeSelector
open Finset Polynomial UniqueFactorizationMonoid
namespace Score5Markers
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def distinctRows (S : Fin 4→Finset ι) := ∀ i j:Fin 4, i≠j → Disjoint (S i) (S j)
theorem multiplicity_bound_iff (S:Fin 4→Finset ι) :
     (∀ p,multiplicity S p≤1) ↔ distinctRows S := by
  have hm (p:ι) : multiplicity S p = (univ.filter (fun i=>p∈S i)).card := by
    rw [card_filter];rfl
  constructor
  · intro h i j hj
    rw [Finset.disjoint_left]
    intro p hip hjp
    have hh := h p
    rw [hm,card_le_one] at hh
    exact hj (hh i (mem_filter.mpr ⟨mem_univ _,hip⟩) j (mem_filter.mpr ⟨mem_univ _,hjp⟩))
  · intro h p
    rw [hm,card_le_one]
    intro i hi j hj
    by_contra ne
    exact (Finset.disjoint_left.mp (h i j ne)) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem exact_selector (S:Fin 4→Finset ι) (w:ι→ℂ) :
    (∏ p, if multiplicity S p=0 then 1 else if multiplicity S p=1 then w p else 0) =
      if distinctRows S then ∏ i:Fin 4,∏p∈S i,w p else 0 := by
  classical
  split_ifs with h
  · rw [defactor S]
    apply prod_congr rfl
    intro p _
    have hp := (multiplicity_bound_iff S).mpr h p
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hz | ho
    · simp [hz]
    · simp [ho]
  · have hn := mt (multiplicity_bound_iff S).1 h
    obtain ⟨p,hp⟩ := not_forall.mp hn
    apply prod_eq_zero (mem_univ p)
    simp [show multiplicity S p≠0 by omega,show multiplicity S p≠1 by omega]
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem poly_disjoint_iff (A B:K[X]) (ha:A≠0) (hb:B≠0) :
    Disjoint (normalizedFactors A).toFinset (normalizedFactors B).toFinset ↔ IsCoprime A B := by
  constructor
  · intro h
    apply IsRelPrime.isCoprime
    intro x hxA hxB
    by_contra hu
    have hx : x ≠ 0 := by intro e;simpa [e,ha] using hxA
    obtain ⟨p,hp,hpi,hpx⟩ := Polynomial.exists_monic_irreducible_factor x hu
    have hpA := (Polynomial.mem_normalizedFactors_iff ha).mpr ⟨hpi,hp,dvd_trans hpx hxA⟩
    have hpB := (Polynomial.mem_normalizedFactors_iff hb).mpr ⟨hpi,hp,dvd_trans hpx hxB⟩
    exact Finset.disjoint_left.mp h (Multiset.mem_toFinset.mpr hpA) (Multiset.mem_toFinset.mpr hpB)
  · intro h
    exact Multiset.disjoint_toFinset.mpr (disjoint_normalizedFactors h.isRelPrime)
end
end Score5Markers
end
