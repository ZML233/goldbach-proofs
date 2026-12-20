import Mathlib

open scoped BigOperators

private theorem capacity_cmp (d t f g : ℤ) (hf : f ≤ d) (hg : g ≤ d)
    (h : (d ≤ t ∧ f = d) ∨ (f = t ∨ f = t+1)) :
    f^2+(2*t+1)*g ≤ g^2+(2*t+1)*f := by
  rcases h with ⟨hd, rfl⟩ | H
  · have hh : 0 ≤ (f-g)*(2*t+1-f-g) := mul_nonneg (by omega) (by omega)
    nlinarith only [hh]
  · have hh : 0 ≤ (g-t)*(g-t-1) := by
      by_cases hgt : g ≤ t
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    rcases H with rfl | rfl <;> nlinarith only [hh]

theorem Conjectures.Goldbach.Hpi18aCapacityFloor : (by
  classical
  exact
    ∀ (F : Finset ℤ) (D : ℤ → ℕ) (m : ℕ), m ≤ (∑ z ∈ F, D z) →
    let b := fun t : ℕ => ∑ z ∈ F, min (D z) t
    let ok := fun f : ℤ → ℕ => (∀ z ∈ F, f z ≤ D z) ∧ (∑ z ∈ F, f z) = m
    let cost := fun f : ℤ → ℕ => ∑ z ∈ F, (f z)^2
    ∃ t : ℕ, b t ≤ m ∧ m ≤ b (t+1) ∧
      ∃ f : ℤ → ℕ, ok f ∧
        cost f = (∑ z ∈ F, (min (D z) t)^2) + (m-b t)*(2*t+1) ∧
        ∀ g : ℤ → ℕ, ok g → cost f ≤ cost g) := by
  classical
  intro F D m hm
  dsimp only
  let b := fun t : ℕ => ∑ z ∈ F, min (D z) t
  let ok := fun f : ℤ → ℕ => (∀ z ∈ F, f z ≤ D z) ∧ (∑ z ∈ F, f z) = m
  let cost := fun f : ℤ → ℕ => ∑ z ∈ F, (f z)^2
  change ∃ t, b t ≤ m ∧ m ≤ b (t+1) ∧
    ∃ f, ok f ∧ cost f = (∑ z ∈ F, (min (D z) t)^2) + (m-b t)*(2*t+1) ∧
      ∀ g, ok g → cost f ≤ cost g
  have hex : ∃ t, m ≤ b (t+1) := by
    let M := ∑ z ∈ F, D z
    use M
    have hM : b (M+1) = M := by
      apply Finset.sum_congr rfl
      intro z hz
      apply min_eq_left
      have hzM : D z ≤ M := Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) hz
      omega
    rwa [hM]
  let t := Nat.find hex
  have hhi : m ≤ b (t+1) := Nat.find_spec hex
  have hlo : b t ≤ m := by
    by_cases ht : t = 0
    · simp [b,ht]
    · have hlt : t-1 < Nat.find hex := by change t-1 < t; omega
      have hnot := Nat.find_min hex hlt
      have ht' : t-1+1 = t := by omega
      rw [ht'] at hnot
      omega
  let E := F.filter (fun z => t < D z)
  have hdelta : b (t+1) = b t + E.card := by
    dsimp only [b,E]
    calc
      _ = ∑ z ∈ F, (min (D z) t + if t < D z then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z hz
        by_cases h : t < D z
        · simp [h, min_eq_right h.le]
        · simp [h, min_eq_left (show D z ≤ t by omega), min_eq_left (show D z ≤ t+1 by omega)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp
  have hcard : m-b t ≤ E.card := by omega
  obtain ⟨S,hSE,hS⟩ := Finset.exists_subset_card_eq hcard
  let u := fun z => min (D z) t
  let e := fun z => if z ∈ S then (1 : ℕ) else 0
  let f := fun z => u z + e z
  have hSF : S ⊆ F := hSE.trans (Finset.filter_subset _ _)
  have hE (z : ℤ) (hz : z ∈ S) : t < D z := (Finset.mem_filter.mp (hSE hz)).2
  have heSum : (∑ z ∈ F, e z) = S.card := by
    dsimp only [e]
    rw [← Finset.sum_filter]
    have hfilter : F.filter (fun z => z ∈ S) = S := by
      ext z
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hz; exact hSF hz
    rw [hfilter]
    simp
  have hfD : ∀ z ∈ F, f z ≤ D z := by
    intro z _
    by_cases hz : z ∈ S
    · have hh := hE z hz
      simpa [f,u,e,hz,min_eq_right hh.le] using (show t+1 ≤ D z by omega)
    · simp [f,u,e,hz]
  have hfSum : (∑ z ∈ F, f z) = m := by
    dsimp only [f]
    rw [Finset.sum_add_distrib, heSum, hS]
    change b t + (m-b t) = m
    omega
  have hfCost : cost f = (∑ z ∈ F, (u z)^2) + (m-b t)*(2*t+1) := by
    calc
      _ = ∑ z ∈ F, ((u z)^2 + (2*t+1)*e z) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z ∈ S
        · have hh := hE z hz
          simp [f,u,e,hz,min_eq_right hh.le]
          ring
        · simp [f,e,hz]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, heSum, hS, mul_comm (2*t+1)]
  refine ⟨t,hlo,hhi,f,⟨hfD,hfSum⟩,hfCost,?_⟩
  intro g hg
  let c : ℤ := 2*(t : ℤ)+1
  have hpoint (z : ℤ) (hz : z ∈ F) :
      (f z : ℤ)^2+c*(g z : ℤ) ≤ (g z : ℤ)^2+c*(f z : ℤ) := by
    apply capacity_cmp (D z)
    · exact_mod_cast hfD z hz
    · exact_mod_cast hg.1 z hz
    · by_cases hd : D z ≤ t
      · have hn : z ∉ S := fun hz' => (Nat.not_lt_of_ge hd) (hE z hz')
        left
        constructor
        · exact_mod_cast hd
        · simp [f,u,e,hn,min_eq_left hd]
      · right
        have ht : t ≤ D z := by omega
        by_cases hz' : z ∈ S
        · right; simp [f,u,e,hz',min_eq_right ht]
        · left; simp [f,u,e,hz',min_eq_right ht]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hEqSum : (∑ z ∈ F, (f z : ℤ)) = ∑ z ∈ F, (g z : ℤ) := by
    exact_mod_cast hfSum.trans hg.2.symm
  rw [hEqSum] at hsum
  have hfinal := le_of_add_le_add_right hsum
  exact_mod_cast hfinal
