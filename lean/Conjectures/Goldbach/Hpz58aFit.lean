import Mathlib

private theorem hpz58aFitPaths : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (r L : ℕ) (f : ZMod n → ℤ),
      0 < L → ((L*r : ℕ) : ZMod n) = 0 →
      (∑ x : ZMod n, ∑ j ∈ Finset.range L, |f x - f (x - ((j*r : ℕ) : ZMod n))|) ≤
        ((L^2 / 4 : ℕ) : ℤ) * (∑ x : ZMod n, |f x - f (x - (r : ZMod n))|)) := by
  classical
  intro n hn r L f _hL hreturn
  -- Removing the two ends leaves the same distance profile, raised by one.
  have arcSum (m : ℕ) :
      (∑ j ∈ Finset.range m, min j (m - j)) = m ^ 2 / 4 := by
    induction m using Nat.twoStepInduction with
    | zero => norm_num
    | one => norm_num
    | more k ih _ =>
      have mid :
          (∑ j ∈ Finset.range k, min (j + 1) (k + 2 - (j + 1))) =
            ∑ j ∈ Finset.range k, (min j (k - j) + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk := Finset.mem_range.mp hj
        omega
      have sq : (k + 2) ^ 2 = k ^ 2 + 4 * (k + 1) := by ring
      rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k,
        mid, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, sq]
      omega
  let D (a : ZMod n) : ℤ := ∑ x : ZMod n, |f x - f (x - a)|
  have shift (a b : ZMod n) :
      (∑ x : ZMod n, |f (x - a) - f (x - a - b)|) = D b :=
    (Equiv.subRight a).sum_comp (fun x => |f x - f (x - b)|)
  have triangle (a b : ZMod n) : D (a + b) ≤ D a + D b := by
    calc
      D (a + b) ≤ ∑ x : ZMod n, (|f x - f (x - a)| + |f (x - a) - f (x - a - b)|) := by
        unfold D
        apply Finset.sum_le_sum
        intro x _
        rw [sub_add_eq_sub_sub]
        exact abs_sub_le _ _ _
      _ = D a + D b := by rw [Finset.sum_add_distrib, shift a b]
  have steps (k : ℕ) : D ((k * r : ℕ) : ZMod n) ≤ (k : ℤ) * D (r : ZMod n) := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
      exact (triangle _ _).trans (add_le_add ih (le_refl _))
  -- Reversing the endpoints changes the stride to the complementary arc.
  have reverseArc (a b : ZMod n) (hab : a + b = 0) : D a = D b := by
    calc
      D a = ∑ x : ZMod n, |f (x - a) - f (x - a - b)| := by
        unfold D
        apply Finset.sum_congr rfl
        intro x _
        rw [← sub_add_eq_sub_sub, hab, sub_zero, abs_sub_comm]
      _ = D b := shift a b
  rw [Finset.sum_comm]
  calc
    (∑ j ∈ Finset.range L, D ((j * r : ℕ) : ZMod n)) ≤
        ∑ j ∈ Finset.range L, ((min j (L - j) : ℕ) : ℤ) * D (r : ZMod n) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j ≤ L - j
      · rw [min_eq_left h]
        exact steps j
      · have hjL := (Finset.mem_range.mp hj).le
        have close : ((j * r : ℕ) : ZMod n) + (((L - j) * r : ℕ) : ZMod n) = 0 := by
          rw [← Nat.cast_add, ← Nat.add_mul, Nat.add_sub_of_le hjL, hreturn]
        rw [min_eq_right (le_of_not_ge h), reverseArc _ _ close]
        exact steps (L - j)
    _ = ((L ^ 2 / 4 : ℕ) : ℤ) * D (r : ZMod n) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, arcSum]

private theorem hpz58aFitWindow (n : ℕ) [NeZero n] (r : ℕ) (f : ZMod n → ℤ) (q : ℤ) :
    let S := fun x : ZMod n => (∑ j ∈ Finset.range r, f (x - (j : ZMod n))) - q
    (∑ x : ZMod n, |f x - f (x - (r : ZMod n))|) ≤ 2 * ∑ x : ZMod n, |S x| := by
  intro S
  have window (x : ZMod n) : S x - S (x - 1) = f x - f (x - (r : ZMod n)) := by
    have step (j : ℕ) : x - ((j + 1 : ℕ) : ZMod n) = x - 1 - (j : ZMod n) := by
      rw [Nat.cast_succ, add_comm, sub_add_eq_sub_sub]
    have h := (Finset.sum_range_succ (fun j : ℕ => f (x - (j : ZMod n))) r).symm.trans
      (Finset.sum_range_succ' (fun j : ℕ => f (x - (j : ZMod n))) r)
    simp only [step, Nat.cast_zero, sub_zero] at h
    dsimp only [S]
    omega
  have shift : (∑ x : ZMod n, |S (x - 1)|) = ∑ x : ZMod n, |S x| :=
    (Equiv.subRight (1 : ZMod n)).sum_comp (fun x => |S x|)
  calc
    _ ≤ ∑ x : ZMod n, (|S x| + |S (x - 1)|) := by
      apply Finset.sum_le_sum
      intro x _
      rw [← window x]
      exact abs_sub _ _
    _ = _ := by rw [Finset.sum_add_distrib, shift, two_mul]

private theorem hpz58aFitOrbit (n : ℕ) [NeZero n] (r L : ℕ) (f : ZMod n → ℤ)
    (hL : 0 < L) (hreturn : ((L * r : ℕ) : ZMod n) = 0) :
    ∃ c : ZMod n → ℤ, (∀ x, c (x - (r : ZMod n)) = c x) ∧
      (∀ x, ∃ j < L, c x = f (x - ((j * r : ℕ) : ZMod n))) ∧
      (L : ℤ) * (∑ x : ZMod n, |f x - c x|) ≤
        ∑ x : ZMod n, ∑ j ∈ Finset.range L, |f x - f (x - ((j * r : ℕ) : ZMod n))| := by
  classical
  let v (x : ZMod n) (j : ℕ) := f (x - ((j * r : ℕ) : ZMod n))
  have start (x : ZMod n) : v x 0 = f x := by simp [v]
  have ends (x : ZMod n) : v x L = v x 0 := by
    rw [start]
    dsimp only [v]
    rw [hreturn, sub_zero]
  have nextPos (x : ZMod n) (j : ℕ) : v (x - (r : ZMod n)) j = v x (j + 1) := by
    dsimp only [v]
    rw [Nat.succ_mul, Nat.cast_add, add_comm ((j * r : ℕ) : ZMod n), sub_add_eq_sub_sub]
  -- Only the possible values are deduplicated. The cost counts all L visits.
  let seen (x : ZMod n) := (Finset.range L).image (v x)
  let cost (x : ZMod n) (z : ℤ) := ∑ j ∈ Finset.range L, |v x j - z|
  have seen_eq (x : ZMod n) : seen (x - (r : ZMod n)) = seen x := by
    ext z
    simp only [seen, Finset.mem_image, Finset.mem_range, nextPos]
    constructor
    · rintro ⟨j, hj, hz⟩
      by_cases h : j + 1 < L
      · exact ⟨j + 1, h, hz⟩
      · rw [show j + 1 = L by omega, ends x] at hz
        exact ⟨0, hL, hz⟩
    · rintro ⟨j, hj, hz⟩
      cases j with
      | zero =>
        refine ⟨L - 1, by omega, ?_⟩
        rw [show L - 1 + 1 = L by omega, ends x]
        exact hz
      | succ j => exact ⟨j, by omega, hz⟩
  have cost_eq (x : ZMod n) : cost (x - (r : ZMod n)) = cost x := by
    funext z
    have h := (Finset.sum_range_succ (fun j => |v x j - z|) L).symm.trans
      (Finset.sum_range_succ' (fun j => |v x j - z|) L)
    rw [ends x] at h
    simp only [cost, nextPos]
    exact (add_right_cancel h).symm
  -- A single choice function on invariant data resolves ties consistently.
  let pick (T : Finset ℤ) (d : ℤ → ℤ) :=
    Classical.epsilon (fun z => z ∈ T ∧ ∀ w ∈ T, d z ≤ d w)
  let c (x : ZMod n) := pick (seen x) (cost x)
  have hzero (x : ZMod n) : f x ∈ seen x :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, start x⟩
  have best (x : ZMod n) : c x ∈ seen x ∧ ∀ w ∈ seen x, cost x (c x) ≤ cost x w :=
    Classical.epsilon_spec (Finset.exists_min_image (seen x) (cost x) ⟨f x, hzero x⟩)
  have inv (x : ZMod n) : c (x - (r : ZMod n)) = c x := by
    dsimp only [c]
    rw [seen_eq, cost_eq]
  have along (x : ZMod n) (j : ℕ) : c (x - ((j * r : ℕ) : ZMod n)) = c x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_add, sub_add_eq_sub_sub, inv, ih]
  refine ⟨c, inv, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj, hz⟩ := Finset.mem_image.mp (best x).1
    exact ⟨j, Finset.mem_range.mp hj, hz.symm⟩
  calc
    _ = ∑ _j ∈ Finset.range L, ∑ x : ZMod n, |f x - c x| := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ j ∈ Finset.range L, ∑ x : ZMod n, |v x j - c x| := by
      apply Finset.sum_congr rfl
      intro j _
      have h := (Equiv.subRight ((j * r : ℕ) : ZMod n)).sum_comp (fun x => |f x - c x|)
      simp only [Equiv.subRight_apply, along] at h
      exact h.symm
    _ = ∑ x : ZMod n, cost x (c x) := by
      unfold cost
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      refine ((best x).2 (f x) (hzero x)).trans ?_
      unfold cost
      apply Finset.sum_le_sum
      intro j _
      exact le_of_eq (abs_sub_comm (v x j) (f x))

theorem Conjectures.Goldbach.Hpz58aFit : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (r L : ℕ) (f : ZMod n → ℤ) (q : ℤ),
      0 < L → ((L*r : ℕ) : ZMod n) = 0 →
      let S := fun x : ZMod n => (∑ j ∈ Finset.range r, f (x - (j : ZMod n))) - q
      ∃ c : ZMod n → ℤ, (∀ x, c (x - (r : ZMod n)) = c x) ∧
        (∀ x, ∃ j < L, c x = f (x - ((j*r : ℕ) : ZMod n))) ∧
        (L : ℤ) * (∑ x : ZMod n, |f x - c x|) ≤
          2 * ((L^2 / 4 : ℕ) : ℤ) * (∑ x : ZMod n, |S x|)) := by
  classical
  intro n hn r L f q hL hreturn S
  obtain ⟨c, hc, hseen, hcost⟩ := hpz58aFitOrbit n r L f hL hreturn
  refine ⟨c, hc, hseen, hcost.trans ?_⟩
  refine (hpz58aFitPaths n r L f hL hreturn).trans ?_
  calc
    _ ≤ ((L ^ 2 / 4 : ℕ) : ℤ) * (2 * ∑ x : ZMod n, |S x|) :=
      mul_le_mul_of_nonneg_left (hpz58aFitWindow n r f q) (by positivity)
    _ = _ := by ring
