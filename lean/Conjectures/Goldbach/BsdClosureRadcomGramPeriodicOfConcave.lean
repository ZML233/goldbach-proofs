import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomGramPeriodicOfConcave : (by classical exact ∀ {G : Type*} [AddCommGroup G] {f : G → ℝ} {x : G}, (∀ a, 0 ≤ f a) → (∀ a, f (a + x) + f (a - x) - 2 * f a ≤ 0) → Function.Periodic f x) := by
  intro G _ f x hf h
  have slope (F : ℕ → ℝ) (hF : ∀ n, F (n+1) + F (n+1) ≤ F n + F (n+2))
      (hb : ∀ n, F n ≤ 0) : F 1 ≤ F 0 := by
    have hd (n : ℕ) : F 1 - F 0 ≤ F (n+1) - F n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => linarith only [ih,hF n]
    have ht (n : ℕ) : F 0 + n*(F 1 - F 0) ≤ F n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        linarith only [ih,hd n]
    by_contra! hf
    obtain ⟨n,hn⟩ := exists_nat_gt ((0-F 0)/(F 1-F 0))
    have := (div_lt_iff₀ (sub_pos.mpr hf)).mp hn
    linarith only [this,ht n,hb n]
  intro a
  have claim (b u : G) (hu : ∀ t, f (t+u) + f (t-u) - 2*f t ≤ 0) :
      f b ≤ f (b+u) := by
    have hh := slope (fun i => -f (b+i • u)) (by
      intro n
      have h1 := hu (b+(n+1) • u)
      rw [show b+(n+1) • u+u=b+(n+2) • u by simp only [succ_nsmul]; abel,
        show b+(n+1) • u-u=b+n • u by simp only [succ_nsmul]; abel] at h1
      linarith only [h1]) (fun i => neg_nonpos.mpr (hf _))
    simpa using hh
  have hneg : ∀ t, f (t+ -x) + f (t- -x) - 2*f t ≤ 0 := by
    intro t
    simpa [sub_eq_add_neg,add_comm] using h t
  exact le_antisymm (by simpa using claim (a+x) (-x) hneg) (claim a x h)
