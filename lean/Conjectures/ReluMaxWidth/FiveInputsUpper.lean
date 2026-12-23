import Mathlib

-- Numerical weights from J. P. Zimmermann's Max_Caterpillar, revision
-- f46e7c73ff56588649416d1edb09b60d10799fc4, research/sN/best5/netB_10_6.json.
-- The scalar identities below verify the weights for all real inputs.
private theorem pairIdentity (r u v z : ℝ) :
    r + (1/2) * max 0 (-r + u - v + z) + (1/2) * max 0 (-r + u + v - z) =
    max r u + max 0 ((max v z - max r u) + (r + u - v - z) / 2) := by
  simp only [max_def]
  split_ifs <;> linarith

private theorem rectIdentity (R S r u v z : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hx : max r u = max 0 R) (hy : max v z = max 0 S) :
    max 0 (S - R) - max 0 (S - R + (r + u - v - z) / 2) =
    max 0 (max v z - max r u) - max 0 (max v z - max r u + (r + u - v - z) / 2) := by
  have a := le_max_left r u
  have b := le_max_right r u
  have c := le_max_left v z
  have d := le_max_right v z
  by_cases hR : 0 ≤ R
  · rw [max_eq_right hR] at hx
    by_cases hS : 0 ≤ S
    · rw [max_eq_right hS] at hy
      rw [hx, hy]
    · rw [max_eq_left (le_of_not_ge hS)] at hy
      rw [hx, hy]
      simp only [max_def]
      split_ifs <;> linarith
  · rw [max_eq_left (le_of_not_ge hR)] at hx
    by_cases hS : 0 ≤ S
    · rw [max_eq_right hS] at hy
      rw [hx, hy]
      simp only [max_def]
      split_ifs <;> linarith
    · rw [max_eq_left (le_of_not_ge hS)] at hy
      have er : r = 0 := by linarith
      have eu : u = 0 := by linarith
      have ev : v = 0 := by linarith
      have ez : z = 0 := by linarith
      simp [er, eu, ev, ez]

private theorem posSub (a b : ℝ) : max 0 (a - b) = max a b - b := by
  simp only [max_def]
  split_ifs <;> linarith

private theorem diffPos (a : ℝ) : max 0 a - max 0 (-a) = a := by
  simp only [max_def]
  split_ifs <;> linarith

private theorem fiveScalar (a b c d e : ℝ) :
    let r := max 0 (a - b)
    let s := max 0 (a - c)
    let t := max 0 (b - c)
    let u := max 0 (c - b)
    let v := max 0 (d - b)
    let w := max 0 (b - e)
    let z := max 0 (e - b)
    let h := max 0 (d - e)
    max 0 (r + max 0 b - max 0 (-b)) - max 0 (-r - max 0 b + max 0 (-b)) +
      max 0 (-s+t-u-w+z+h) - max 0 (r/2-s+t-u/2-v/2-w+z/2+h) +
      (1/2) * max 0 (-r+u-v+z) + (1/2) * max 0 (-r+u+v-z) =
      max (max b (max a c)) (max d e) := by
  intro r s t u v w z h
  let R := max a c - b
  let S := max d e - b
  have hx : max r u = max 0 R := by
    dsimp [r, u, R]
    simp only [max_def]
    split_ifs <;> linarith
  have hy : max v z = max 0 S := by
    dsimp [v, z, S]
    simp only [max_def]
    split_ifs <;> linarith
  have h1 : r + max 0 b - max 0 (-b) = r + b := by linarith only [diffPos b]
  have h2 : -r - max 0 b + max 0 (-b) = -(r+b) := by linarith only [diffPos b]
  have h3 : -s+t-u-w+z+h = S-R := by
    dsimp [s, t, u, w, z, h, R, S]
    rw [posSub a c, posSub d e, posSub b c, posSub c b, posSub b e, posSub e b,
        max_comm c b, max_comm e b]
    ring
  have h4 : r/2-s+t-u/2-v/2-w+z/2+h = S-R + (r+u-v-z)/2 := by linarith only [h3]
  have h5 : b + max r u + max 0 (max v z - max r u) = max (max b (max a c)) (max d e) := by
    rw [hx, hy]
    have xx : max a c = R + b := by dsimp [R]; ring
    have yy : max d e = S + b := by dsimp [S]; ring
    rw [xx, yy]
    simp only [max_def]
    split_ifs <;> linarith
  rw [h1,h2,h3,h4,diffPos]
  have h6 := rectIdentity R S r u v z (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) hx hy
  linarith only [h5, h6, pairIdentity r u v z]

private theorem maxWitness (x : Fin 5 → ℝ) :
    ∃ i, (∀ j, x j ≤ x i) ∧ max (max (x 1) (max (x 0) (x 2))) (max (x 3) (x 4)) = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine ⟨i, fun j => hi j (Finset.mem_univ j), le_antisymm ?_ ?_⟩
  · simp only [max_le_iff]
    exact ⟨⟨hi _ (Finset.mem_univ _), hi _ (Finset.mem_univ _), hi _ (Finset.mem_univ _)⟩,
      hi _ (Finset.mem_univ _), hi _ (Finset.mem_univ _)⟩
  · fin_cases i <;> simp [le_max_iff]

theorem Conjectures.ReluMaxWidth.FiveInputsUpper : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    Rep 5 10 6) := by
  dsimp only
  refine ⟨![![1, -1, 0, 0, 0],
      ![1, 0, -1, 0, 0],
      ![0, 1, -1, 0, 0],
      ![0, -1, 1, 0, 0],
      ![0, -1, 0, 1, 0],
      ![0, 1, 0, 0, -1],
      ![0, -1, 0, 0, 1],
      ![0, 0, 0, 1, -1],
      ![0, 1, 0, 0, 0],
      ![0, -1, 0, 0, 0]], fun _ => 0,
    ![![1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
      ![-1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
      ![0, -1, 1, -1, 0, -1, 1, 1, 0, 0],
      ![1/2, -1, 1, -1/2, -1/2, -1, 1/2, 1, 0, 0],
      ![-1, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      ![-1, 0, 0, 1, 1, 0, -1, 0, 0, 0]], fun _ => 0,
    ![1, -1, 1, -1, 1/2, 1/2], 0, ?_⟩
  intro x
  have h := maxWitness x
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, ?_⟩
  rw [← he]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, one_mul, neg_mul,
    zero_add, add_zero]
  have hs := fiveScalar (x 0) (x 1) (x 2) (x 3) (x 4)
  dsimp only at hs
  rw [← hs]
  ring_nf
  rfl
