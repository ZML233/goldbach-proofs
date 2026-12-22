import Mathlib

theorem Conjectures.Bsd.ClosureSupbsdLinearOfAddOn : (by classical exact ∀ {a : ℝ}, 0 < a → ∀ (f : ℝ → ℝ), (∀ x ∈ Set.Icc 0 a, 0 ≤ f x) → (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → x + y ≤ a → f (x + y) = f x + f y) → ∀ {x : ℝ}, x ∈ Set.Icc 0 a → f x = f a * (x / a)) := by
  intro a ha f pos add x hx
  have fa := pos a ⟨ha.le,le_rfl⟩
  have mul (y : ℝ) (hy : 0 ≤ y) (n : ℕ) (hn : n * y ≤ a) :
      f (n * y) = n * f y := by
    induction n with
    | zero =>
      have z := add (le_refl 0) (le_refl 0) (by linarith)
      simpa using z.symm
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      rw [Nat.cast_succ,add_mul,one_mul,add (by positivity) hy hn,
        ih (by linarith),add_mul,one_mul]
  have lower (u : ℝ) (hu : u ∈ Set.Icc 0 a) : f a * (u / a) ≤ f u := by
    by_contra! fail
    obtain ⟨n,hn⟩ := exists_nat_gt (f a / (f a * (u / a) - f u))
    have hn0 : 0 < (n:ℝ) := (div_nonneg fa (sub_nonneg.mpr fail.le)).trans_lt hn
    rw [div_lt_iff₀ (by linarith)] at hn
    let m := ⌊(n:ℝ) * (u / a)⌋₊
    have lo : (m:ℝ) ≤ n * (u / a) :=
      Nat.floor_le (mul_nonneg hn0.le (div_nonneg hu.1 ha.le))
    have hi : (n:ℝ) * (u / a) < m + 1 := Nat.lt_floor_add_one _
    have e : (n:ℝ) * (a / n) = a := by field_simp
    have l : (m:ℝ) * (a / n) ≤ u := by
      calc
        _ ≤ n * (u / a) * (a / n) := mul_le_mul_of_nonneg_right lo (by positivity)
        _ = u := by field_simp
    have lb : f ((m:ℝ) * (a / n)) ≤ f u := by
      have d := sub_nonneg.mpr l
      have w := add (by positivity) d (show m * (a/n) + (u - m * (a/n)) ≤ a by simpa using hu.2)
      rw [add_sub_cancel] at w
      linarith [pos _ ⟨d,by linarith [hu.2,show 0 ≤ (m:ℝ) * (a/n) by positivity]⟩]
    rw [mul _ (by positivity) _ (l.trans hu.2)] at lb
    have v := mul _ (by positivity) _ e.le
    rw [e] at v
    have w : (m:ℝ) * f a ≤ n * f u := by
      rw [v]
      nlinarith [mul_le_mul_of_nonneg_left lb hn0.le]
    linarith [mul_le_mul_of_nonneg_right hi.le fa]
  have comp := add hx.1 (sub_nonneg.mpr hx.2) (by simp)
  rw [add_sub_cancel] at comp
  have l := lower (a-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  rw [sub_div,div_self ha.ne'] at l
  linarith [lower x hx]
