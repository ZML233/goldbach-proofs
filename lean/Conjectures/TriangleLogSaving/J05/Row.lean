import Conjectures.TriangleLogSaving.J05.RowTest

namespace JFive
open Finset

lemma kid_contacts_small {x y i j : ℕ} (hx : x < 951) (hy : y < 951)
    (ne : x ≠ y) (xi : i ∈ kids x) (yi : i ∈ col y)
    (xj : j ∈ col x) (yj : j ∈ col y) : j = i ∨ j = par i := by
  have h := checked pair_check hx
  simp only [commonKidsB,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  exact ((h i xi y (covers hy yi)).resolve_left ne j yj).resolve_left (by simp [xj])

lemma sameKidContact {x y i j : ℕ} (ne : x ≠ y) (xi : i ∈ kids x) (yi : i ∈ col y)
    (xj : j ∈ col x) (yj : j ∈ col y) : j = i ∨ j = par i := by
  by_cases small : x < 911
  · have hl : y < 951 := by
      by_contra! high
      have w := (kid_only (kid_bound xi).1).mp yi
      have t := late_kid (by omega : 896 ≤ y) w
      have := new_limits t yi
      have := new_limits t (mk_kid xi)
      omega
    exact kid_contacts_small (by omega) hl ne xi yi xj yj
  obtain ⟨x₀,d,h1,h2,rfl⟩ := reduce_at (by omega : 911 ≤ x)
  have hitI := late_kid (by omega) xi
  have bx := new_limits hitI (mk_kid xi)
  have ly := new_limits hitI yi
  obtain ⟨y₀,hy0,yb,rfl⟩ : ∃ y₀, 896 ≤ y₀ ∧ y₀ < 951 ∧ y=y₀+20*d :=
    ⟨y-20*d,by omega,by omega,by omega⟩
  rw [kids_shift x₀ d (by omega),List.mem_map] at xi
  obtain ⟨i,hi,rfl⟩ := xi
  rw [col_shift x₀ d (by omega),List.mem_map] at xj
  obtain ⟨j,hj,rfl⟩ := xj
  have back (k : ℕ) (h : advance (20*d) k ∈ col (y₀+20*d)) : k ∈ col y₀ := by
    rw [col_shift _ _ hy0,List.mem_map] at h
    obtain ⟨a,ha,he⟩ := h
    exact adv_inj _ he ▸ ha
  rcases kid_contacts_small (by omega : x₀ < 951) yb (by omega) hi (back _ yi) hj (back _ yj)
    with rfl|rfl
  · exact Or.inl rfl
  right
  have ai : 895 ≤ i := late_kid (by omega) hi
  have ip := par_lt i
  simp only [advance,ite_eq_left (by omega : par i < 895),ite_eq_right (by omega : ¬i<895)]
  exact (par_add _ _ ai).symm

end JFive
