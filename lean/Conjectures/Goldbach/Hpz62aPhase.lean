import Mathlib

theorem Conjectures.Goldbach.Hpz62aPhase : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (A B : ZMod n → ℤ),
      let x := fun i => B i - A i
      let y := fun i => A (i+1) - B i
      (∀ i, |x i| = 1 ∧ |y i| = 1) →
      ∃ c : ℤ, |c| = 1 ∧
        let d := ((Finset.univ.filter (fun i => x i ≠ c)).card : ℤ) +
          ((Finset.univ.filter (fun i => y i ≠ -c)).card : ℤ)
        d ≤ (n : ℤ) ∧ d * (2 * (n : ℤ) - d) ≤
          ∑ i, ∑ j, ((A i - A j)^2 + (B i - B j)^2)) := by
  classical
  intro n hn A B x y H
  have unit (a : ℤ) (h : |a| = 1) : a = 1 ∨ a = -1 := by
    by_cases h' : 0 ≤ a
    · left
      rwa [abs_of_nonneg h'] at h
    · right
      rw [abs_of_neg (lt_of_not_ge h')] at h
      omega
  have hx (i : ZMod n) : x i = 1 ∨ x i = -1 := unit _ (H i).1
  have hy (i : ZMod n) : y i = 1 ∨ y i = -1 := unit _ (H i).2
  let s : ℤ := ∑ i, x i
  have hcyc : (∑ i : ZMod n, A (i+1)) = ∑ i, A i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) A
  have hsy : (∑ i, y i) = -s := by
    dsimp [s, x, y]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcyc]
    ring
  let c : ℤ := if 0 ≤ s then 1 else -1
  have hc : c = 1 ∨ c = -1 := by
    dsimp [c]
    split <;> simp
  have hcs : 0 ≤ c*s := by
    dsimp [c]
    split <;> simp_all <;> omega
  have hc2 : c^2 = 1 := by
    rcases hc with h | h <;> norm_num [h]
  have hca : |c|=1 := by
    rcases hc with h | h <;> norm_num [h]
  have hnc : -c = 1 ∨ -c = -1 := by
    rcases hc with h | h <;> norm_num [h]
  have ind (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      2*(if a ≠ b then (1 : ℤ) else 0) = 1-b*a := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have count (u : ZMod n → ℤ) (b : ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1)
      (hb : b = 1 ∨ b = -1) :
      2*((Finset.univ.filter (fun i => u i ≠ b)).card : ℤ) =
        (n : ℤ)-b*(∑ i, u i) := by
    have hfilter : ((Finset.univ.filter (fun i => u i ≠ b)).card : ℤ) =
        ∑ i, (if u i ≠ b then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp
    rw [hfilter, Finset.mul_sum]
    simp_rw [ind _ _ (hu _) hb]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [ZMod.card]
  refine ⟨c,hca,?_⟩
  intro d
  have hd : d = (n : ℤ)-c*s := by
    have h1 := count x c hx hc
    have h2 := count y (-c) hy hnc
    rw [hsy] at h2
    change 2*((Finset.univ.filter (fun i => x i ≠ c)).card : ℤ) = (n : ℤ)-c*s at h1
    dsimp only [d]
    nlinarith
  refine ⟨by rw [hd]; linarith, ?_⟩
  have hsq (i : ZMod n) : (x i)^2 = 1 := by
    rcases hx i with h | h <;> norm_num [h]
  have hrow (i : ZMod n) :
      (∑ j, (x i-x j)^2) = 2*(n : ℤ)-(2*s)*x i := calc
    _ = ∑ j, ((2 : ℤ)-(2*x i)*x j) := by
      apply Finset.sum_congr rfl
      intro j _
      nlinarith [hsq i, hsq j]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ _j : ZMod n, (2 : ℤ)) - (2*x i)*s = _
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
  have hsquare :
      (∑ i, ∑ j, (x i-x j)^2) = 2*((n : ℤ)^2-s^2) := by
    simp only [hrow, Finset.sum_sub_distrib]
    have hfac : (∑ i : ZMod n, (2*s)*x i) = (2*s)*s := by
      rw [← Finset.mul_sum]
    rw [hfac]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hcompare :
      (∑ i, ∑ j, (x i-x j)^2) ≤
        2*(∑ i, ∑ j, ((A i-A j)^2+(B i-B j)^2)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    dsimp [x]
    nlinarith [sq_nonneg ((A i-A j)+(B i-B j))]
  have hds : d*(2*(n : ℤ)-d) = (n : ℤ)^2 - s^2 := by
    rw [hd]
    calc
      ((n : ℤ)-c*s)*(2*(n : ℤ)-((n : ℤ)-c*s)) =
          (n : ℤ)^2 - c^2*s^2 := by ring
      _ = _ := by rw [hc2, one_mul]
  rw [hds]
  rw [hsquare] at hcompare
  linarith
