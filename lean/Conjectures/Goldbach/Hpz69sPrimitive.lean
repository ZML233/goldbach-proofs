import Mathlib

theorem Conjectures.Goldbach.Hpz69sPrimitive : (by
  classical
  exact
    ∀ (n : ℕ) (z T : ZMod (n+2) → ℝ),
      (∑ t, z t) = 0 →
      (∀ t, T t - T (t-1) = ∑ a, z a * z (t-a)) →
      let m := (∑ t, T t) / ((n : ℝ)+2)
      ∃ C : ZMod (n+2) → ℝ, (∑ t, C t) = 0 ∧
        (∀ t, C t - C (t-1) = ∑ a, z a * z (a+t)) ∧
        (∑ t, (C t)^2) = ∑ t, (T t-m)^2) := by
  classical
  intro n z T hz hT
  haveI : NeZero (n + 2) := ⟨by omega⟩
  dsimp only
  set m : ℝ := (∑ t, T t) / ((n : ℝ) + 2) with hmdef
  set g : ZMod (n + 2) → ℝ := fun t => ∑ i ∈ Finset.range t.val, z ((i + 1 : ℕ) : ZMod (n + 2)) with hgdef
  have hz_range : ∑ i ∈ Finset.range (n + 2), z ((i : ℕ) : ZMod (n + 2)) = 0 := by
    let e : Fin (n + 2) ≃ ZMod (n + 2) :=
      { toFun := fun i => ((i : ℕ) : ZMod (n + 2))
        invFun := fun t => ⟨t.val, ZMod.val_lt t⟩
        left_inv := by
          intro i
          apply Fin.ext
          exact ZMod.val_cast_of_lt i.isLt
        right_inv := by
          intro t
          exact ZMod.natCast_zmod_val t }
    have h := Equiv.sum_comp e z
    rw [Finset.sum_range]
    exact h.trans hz
  have hgm1 : g (-1 : ZMod (n + 2)) = - z 0 := by
    simp only [hgdef]
    rw [show (-1 : ZMod (n + 2)).val = n + 1 from ZMod.val_neg_one (n + 1)]
    have hzr := hz_range
    rw [Finset.sum_range_succ'] at hzr
    have h0 : z (((0 : ℕ) : ZMod (n + 2))) = z 0 := by simp
    rw [h0] at hzr
    linarith
  have hval_sub : ∀ t : ZMod (n + 2), t ≠ 0 → (t - 1).val = t.val - 1 := by
    intro t ht
    have hk0 : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).mp h)
    have hkpos : 1 ≤ t.val := by omega
    have hklt : t.val < n + 2 := ZMod.val_lt t
    have h1 : (t - 1).val = (((t.val : ℕ) : ZMod (n + 2)) - 1).val := by
      rw [ZMod.natCast_zmod_val]
    have hcast : (((t.val : ℕ) : ZMod (n + 2)) - 1) = (((t.val - 1 : ℕ)) : ZMod (n + 2)) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hkpos]
    rw [h1, hcast, ZMod.val_cast_of_lt (by omega : t.val - 1 < n + 2)]
  have hg : ∀ t : ZMod (n + 2), g t - g (t - 1) = z t := by
    intro t
    by_cases ht : t = 0
    · rw [ht]
      have h0 : g (0 : ZMod (n + 2)) = 0 := by simp [hgdef]
      rw [zero_sub, h0, hgm1]
      ring
    · have hkpos : 1 ≤ t.val := by
        have hk0 : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).mp h)
        omega
      have hgt : g t = (∑ i ∈ Finset.range (t.val - 1), z ((i + 1 : ℕ) : ZMod (n + 2))) + z ((t.val : ℕ) : ZMod (n + 2)) := by
        simp only [hgdef]
        conv_lhs => rw [show t.val = (t.val - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
        rw [show t.val - 1 + 1 = t.val by omega]
      have hgt1 : g (t - 1) = ∑ i ∈ Finset.range (t.val - 1), z ((i + 1 : ℕ) : ZMod (n + 2)) := by
        simp only [hgdef]
        rw [hval_sub t ht]
      rw [hgt, hgt1, ZMod.natCast_zmod_val]
      ring
  set h : ZMod (n + 2) → ℝ := fun t => ∑ a : ZMod (n + 2), z a * g (t - a) with hhdef
  set C : ZMod (n + 2) → ℝ := fun t => ∑ a : ZMod (n + 2), z a * g (a + t) with hCdef
  set K : ZMod (n + 2) → ℝ := fun d => ∑ s : ZMod (n + 2), g (s + d) * g s with hKdef
  have htrans : ∀ (f : ZMod (n + 2) → ℝ) (a : ZMod (n + 2)), (∑ t, f (a + t)) = ∑ t, f t := by
    intro f a
    let e : ZMod (n + 2) ≃ ZMod (n + 2) :=
      { toFun := fun t => a + t
        invFun := fun s => s - a
        left_inv := by intro t; ring
        right_inv := by intro s; ring }
    exact Equiv.sum_comp e f
  have hCsum : ∑ t, C t = 0 := by
    simp only [hCdef]
    calc ∑ t : ZMod (n + 2), ∑ a : ZMod (n + 2), z a * g (a + t)
        = ∑ a : ZMod (n + 2), ∑ t : ZMod (n + 2), z a * g (a + t) := Finset.sum_comm
      _ = ∑ a : ZMod (n + 2), z a * ∑ t : ZMod (n + 2), g (a + t) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
      _ = ∑ a : ZMod (n + 2), z a * ∑ t : ZMod (n + 2), g t := by
            apply Finset.sum_congr rfl
            intro a _
            rw [htrans g a]
      _ = (∑ a : ZMod (n + 2), z a) * ∑ t : ZMod (n + 2), g t := by
            rw [Finset.sum_mul]
      _ = 0 := by rw [hz, zero_mul]
  have hCdiff : ∀ t : ZMod (n + 2), C t - C (t - 1) = ∑ a : ZMod (n + 2), z a * z (a + t) := by
    intro t
    simp only [hCdef]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have harg : a + (t - 1) = (a + t) - 1 := by ring
    rw [harg, ← mul_sub, hg (a + t)]
  have hhsum : ∑ t, h t = 0 := by
    simp only [hhdef]
    calc ∑ t : ZMod (n + 2), ∑ a : ZMod (n + 2), z a * g (t - a)
        = ∑ a : ZMod (n + 2), ∑ t : ZMod (n + 2), z a * g (t - a) := Finset.sum_comm
      _ = ∑ a : ZMod (n + 2), z a * ∑ t : ZMod (n + 2), g (t - a) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
      _ = ∑ a : ZMod (n + 2), z a * ∑ t : ZMod (n + 2), g t := by
            apply Finset.sum_congr rfl
            intro a _
            congr 1
            have h1 := htrans g (-a)
            rw [← h1]
            apply Finset.sum_congr rfl
            intro t _
            congr 1
            ring
      _ = (∑ a : ZMod (n + 2), z a) * ∑ t : ZMod (n + 2), g t := by
            rw [Finset.sum_mul]
      _ = 0 := by rw [hz, zero_mul]
  have hh_diff : ∀ t, h t - h (t - 1) = ∑ a, z a * z (t - a) := by
    intro t
    simp only [hhdef]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have harg : t - 1 - a = (t - a) - 1 := by ring
    rw [harg, ← mul_sub, hg (t - a)]
  have hconst : ∀ t : ZMod (n + 2), T t - h t = T 0 - h 0 := by
    have hstep : ∀ s : ZMod (n + 2), T s - h s = T (s - 1) - h (s - 1) := by
      intro s
      have h1 := hT s
      have h2 := hh_diff s
      linarith
    have hind : ∀ k : ℕ, k ≤ n + 1 → T ((k : ℕ) : ZMod (n + 2)) - h ((k : ℕ) : ZMod (n + 2)) = T 0 - h 0 := by
      intro k
      induction k with
      | zero =>
          intro _
          simp
      | succ m ih =>
          intro hk
          have hsm := hstep (((m + 1 : ℕ)) : ZMod (n + 2))
          have hcast : (((m + 1 : ℕ)) : ZMod (n + 2)) - 1 = ((m : ℕ) : ZMod (n + 2)) := by
            rw [Nat.cast_add, Nat.cast_one]
            ring
          rw [hcast] at hsm
          rw [hsm]
          exact ih (by omega)
    intro t
    have hlt := ZMod.val_lt t
    have htv : ((t.val : ℕ) : ZMod (n + 2)) = t := ZMod.natCast_zmod_val t
    have ht := hind t.val (by omega)
    rwa [htv] at ht
  have hT_eq : ∀ t : ZMod (n + 2), T t = h t + (T 0 - h 0) := by
    intro t
    have h1 := hconst t
    linarith
  have hsumT : ∑ t, T t = ((n : ℝ) + 2) * (T 0 - h 0) := by
    calc ∑ t, T t = ∑ t, (h t + (T 0 - h 0)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hT_eq t]
      _ = ∑ t, h t + ∑ t, (T 0 - h 0) := Finset.sum_add_distrib
      _ = ((n : ℝ) + 2) * (T 0 - h 0) := by
            rw [hhsum, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card]
            push_cast
            ring
  have hm : m = T 0 - h 0 := by
    rw [hmdef, hsumT]
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    exact mul_div_cancel_left₀ _ hne
  have hTm : ∀ t, T t - m = h t := by
    intro t
    rw [hm, hT_eq t]
    ring
  have hK1 : ∀ a b : ZMod (n + 2), (∑ t : ZMod (n + 2), g (a + t) * g (b + t)) = K (a - b) := by
    intro a b
    simp only [hKdef]
    let e : ZMod (n + 2) ≃ ZMod (n + 2) :=
      { toFun := fun t => b + t
        invFun := fun s => s - b
        left_inv := by intro t; ring
        right_inv := by intro s; ring }
    rw [← Equiv.sum_comp e (fun s => g (s + (a - b)) * g s)]
    apply Finset.sum_congr rfl
    intro t _
    show g (a + t) * g (b + t) = g ((b + t) + (a - b)) * g (b + t)
    have harg : (b + t) + (a - b) = a + t := by ring
    rw [harg]
  have hK2 : ∀ a b : ZMod (n + 2), (∑ t : ZMod (n + 2), g (t - a) * g (t - b)) = K (b - a) := by
    intro a b
    simp only [hKdef]
    let e : ZMod (n + 2) ≃ ZMod (n + 2) :=
      { toFun := fun t => t - b
        invFun := fun s => s + b
        left_inv := by intro t; ring
        right_inv := by intro s; ring }
    rw [← Equiv.sum_comp e (fun s => g (s + (b - a)) * g s)]
    apply Finset.sum_congr rfl
    intro t _
    show g (t - a) * g (t - b) = g ((t - b) + (b - a)) * g (t - b)
    have harg : (t - b) + (b - a) = t - a := by ring
    rw [harg]
  have hC_energy : ∑ t, (C t)^2 = ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), z a * z b * K (a - b) := by
    simp only [hCdef]
    calc ∑ t : ZMod (n + 2), (∑ a : ZMod (n + 2), z a * g (a + t))^2
        = ∑ t : ZMod (n + 2), ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), (z a * g (a + t)) * (z b * g (b + t)) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [pow_two, Fintype.sum_mul_sum]
      _ = ∑ a : ZMod (n + 2), ∑ t : ZMod (n + 2), ∑ b : ZMod (n + 2), (z a * g (a + t)) * (z b * g (b + t)) := Finset.sum_comm
      _ = ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), ∑ t : ZMod (n + 2), (z a * g (a + t)) * (z b * g (b + t)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
      _ = ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), z a * z b * K (a - b) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            rw [← hK1 a b, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
  have hh_energy : ∑ t, (h t)^2 = ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), z a * z b * K (b - a) := by
    simp only [hhdef]
    calc ∑ t : ZMod (n + 2), (∑ a : ZMod (n + 2), z a * g (t - a))^2
        = ∑ t : ZMod (n + 2), ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), (z a * g (t - a)) * (z b * g (t - b)) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [pow_two, Fintype.sum_mul_sum]
      _ = ∑ a : ZMod (n + 2), ∑ t : ZMod (n + 2), ∑ b : ZMod (n + 2), (z a * g (t - a)) * (z b * g (t - b)) := Finset.sum_comm
      _ = ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), ∑ t : ZMod (n + 2), (z a * g (t - a)) * (z b * g (t - b)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
      _ = ∑ a : ZMod (n + 2), ∑ b : ZMod (n + 2), z a * z b * K (b - a) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            rw [← hK2 a b, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
  have henergy : ∑ t, (C t)^2 = ∑ t, (h t)^2 := by
    rw [hC_energy, hh_energy]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  refine ⟨C, hCsum, hCdiff, ?_⟩
  rw [henergy]
  apply Finset.sum_congr rfl
  intro t _
  rw [hTm t]
