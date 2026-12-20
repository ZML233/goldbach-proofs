import Mathlib

open Finset

namespace Hpz74mDev

noncomputable def Yfun (w : ℂ) (T : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ i ∈ T.filter (fun i => k ≤ i), (a i : ℂ) * w ^ (i - k)

lemma norm_sum_sq {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (c i * (starRingEnd ℂ) (c j)).re := by
  have h1 : ‖∑ i ∈ s, c i‖ ^ 2 = Complex.normSq (∑ i ∈ s, c i) := by
    rw [Complex.normSq_eq_norm_sq]
  rw [h1]
  have h2 : Complex.normSq (∑ i ∈ s, c i)
      = ((∑ i ∈ s, c i) * (starRingEnd ℂ) (∑ i ∈ s, c i)).re := by
    rw [Complex.mul_conj]; simp
  rw [h2, map_sum, Finset.sum_mul_sum]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.re_sum]

lemma norm_Y_sq (w : ℂ) (T : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    ‖Yfun w T a k‖ ^ 2
      = ∑ i ∈ T, ∑ j ∈ T,
          if k ≤ i ∧ k ≤ j then a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
          else 0 := by
  unfold Yfun
  rw [norm_sum_sq]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hki : k ≤ i
  · rw [if_pos hki]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hkj : k ≤ j
    · rw [if_pos hkj, if_pos (And.intro hki hkj)]
      have hstar : (starRingEnd ℂ) ((a j : ℂ) * w ^ (j - k))
          = (a j : ℂ) * (starRingEnd ℂ) (w ^ (j - k)) := by
        rw [map_mul, Complex.conj_ofReal]
      rw [hstar]
      have hsplit : (a i : ℂ) * w ^ (i - k) * ((a j : ℂ) * (starRingEnd ℂ) (w ^ (j - k)))
          = ((a i * a j : ℝ) : ℂ) * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))) := by
        push_cast; ring
      rw [hsplit, Complex.re_ofReal_mul]
    · simp [hkj]
  · simp [hki]

lemma core_id (w : ℂ) (i j : ℕ) (hij : j ≤ i) :
    (∑ k ∈ Finset.range (j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)))
      - ((‖w‖ ^ 2 : ℝ) : ℂ) * (∑ k ∈ Finset.Icc 1 j, w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)))
      = w ^ (i - j) := by
  set q : ℂ := ((‖w‖ ^ 2 : ℝ) : ℂ) with hq
  have hq_eq : q = w * (starRingEnd ℂ) w := by
    rw [hq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hterm : ∀ k ≤ j, w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)) = w ^ (i - j) * q ^ (j - k) := by
    intro k hk
    have hik : i - k = (i - j) + (j - k) := by omega
    rw [hik, pow_add, map_pow, hq_eq, mul_pow]
    ring
  have hA : (∑ k ∈ Finset.range (j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)))
      = w ^ (i - j) * ∑ t ∈ Finset.range (j + 1), q ^ t := by
    rw [Finset.sum_congr rfl (fun k hk => hterm k (by rw [Finset.mem_range] at hk; omega))]
    rw [Finset.mul_sum]
    have hrefl := Finset.sum_range_reflect (fun t => w ^ (i - j) * q ^ t) (j + 1)
    rw [← hrefl]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < j + 1 := Finset.mem_range.mp hk
    have h1 : j + 1 - 1 - k = j - k := by omega
    rw [h1]
  have hIcc : Finset.Icc 1 j = (Finset.range (j + 1)).erase 0 := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have h0 : w ^ (i - 0) * (starRingEnd ℂ) (w ^ (j - 0)) = w ^ (i - j) * q ^ j := by
    simpa using hterm 0 (Nat.zero_le j)
  have hB : (∑ k ∈ Finset.Icc 1 j, w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)))
      = w ^ (i - j) * ∑ t ∈ Finset.range j, q ^ t := by
    rw [hIcc, Finset.sum_erase_eq_sub (by simp : (0:ℕ) ∈ Finset.range (j + 1))]
    rw [hA, h0, Finset.sum_range_succ (fun t => q ^ t) j]
    ring
  rw [hA, hB]
  have hgeo := geom_sum_succ (x := q) (n := j)
  have hf : w ^ (i - j) * (∑ t ∈ Finset.range (j + 1), q ^ t)
        - q * (w ^ (i - j) * ∑ t ∈ Finset.range j, q ^ t) = w ^ (i - j) := by
    have h2 : w ^ (i - j) * (∑ t ∈ Finset.range (j + 1), q ^ t)
        - q * (w ^ (i - j) * ∑ t ∈ Finset.range j, q ^ t)
        = w ^ (i - j) * ((∑ t ∈ Finset.range (j + 1), q ^ t) - q * ∑ t ∈ Finset.range j, q ^ t) := by ring
    rw [h2, hgeo]; ring
  exact hf

lemma pair_core (w : ℂ) (i j : ℕ) :
    (∑ k ∈ Finset.range (Nat.min i j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
      - ‖w‖ ^ 2 * (∑ k ∈ Finset.Icc 1 (Nat.min i j), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
      = (w ^ (Nat.dist i j)).re := by
  rcases le_total j i with hji | hij
  · have hmin : Nat.min i j = j := Nat.min_eq_right hji
    have hdist : Nat.dist i j = i - j := Nat.dist_eq_sub_of_le_right hji
    rw [hmin, hdist]
    have hc := congrArg Complex.re (core_id w i j hji)
    rw [Complex.sub_re, Complex.re_ofReal_mul] at hc
    exact hc
  · have hmin : Nat.min i j = i := Nat.min_eq_left hij
    have hdist : Nat.dist i j = j - i := Nat.dist_eq_sub_of_le hij
    rw [hmin, hdist]
    have hsym : (∑ k ∈ Finset.range (i + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
        = (∑ k ∈ Finset.range (i + 1), w ^ (j - k) * (starRingEnd ℂ) (w ^ (i - k))).re := by
      rw [Complex.re_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hcon : (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
          = ((starRingEnd ℂ) (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)))).re := by
        rw [Complex.conj_re]
      rw [hcon, map_mul, Complex.conj_conj, mul_comm]
    have hsym2 : (∑ k ∈ Finset.Icc 1 i, w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
        = (∑ k ∈ Finset.Icc 1 i, w ^ (j - k) * (starRingEnd ℂ) (w ^ (i - k))).re := by
      rw [Complex.re_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hcon : (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
          = ((starRingEnd ℂ) (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k)))).re := by
        rw [Complex.conj_re]
      rw [hcon, map_mul, Complex.conj_conj, mul_comm]
    have hc := congrArg Complex.re (core_id w j i hij)
    rw [Complex.sub_re, Complex.re_ofReal_mul] at hc
    rw [hsym, hsym2]
    exact hc

lemma Yfun_step (w : ℂ) (T : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    Yfun w T a k = (if k ∈ T then (a k : ℂ) else 0) + w * Yfun w T a (k + 1) := by
  unfold Yfun
  by_cases hk : k ∈ T
  · rw [if_pos hk]
    have hset : T.filter (fun i => k ≤ i) = insert k (T.filter (fun i => k + 1 ≤ i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hiT, hki⟩
        rcases Nat.eq_or_lt_of_le hki with h | h
        · left; exact h.symm
        · right; exact ⟨hiT, by omega⟩
      · intro h
        rcases h with h | ⟨hiT, hki⟩
        · subst h; exact ⟨hk, le_refl _⟩
        · exact ⟨hiT, by omega⟩
    rw [hset, Finset.sum_insert (by simp)]
    have hterm : (a k : ℂ) * w ^ (k - k) = (a k : ℂ) := by
      rw [Nat.sub_self, pow_zero, mul_one]
    rw [hterm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    have hik : i - k = (i - (k + 1)) + 1 := by omega
    rw [hik, pow_succ]
    ring
  · rw [if_neg hk, zero_add]
    have hset : T.filter (fun i => k ≤ i) = T.filter (fun i => k + 1 ≤ i) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hiT, hki⟩
        have hne : i ≠ k := fun h => hk (h ▸ hiT)
        exact ⟨hiT, by omega⟩
      · intro ⟨hiT, hki⟩; exact ⟨hiT, by omega⟩
    rw [hset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    have hik : i - k = (i - (k + 1)) + 1 := by omega
    rw [hik, pow_succ]
    ring
lemma tail_identity (w : ℂ) (T : Finset ℕ) (a : ℕ → ℝ) (n : ℕ)
    (hn : ∀ i ∈ T, i ≤ n) :
    (∑ i ∈ T, ∑ j ∈ T, a i * a j * (w ^ (Nat.dist i j)).re)
      = ‖Yfun w T a 0‖ ^ 2
        + (1 - ‖w‖ ^ 2) * ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2 := by
  have hS1 : (∑ k ∈ Finset.range (n + 1), ‖Yfun w T a k‖ ^ 2)
      = ∑ i ∈ T, ∑ j ∈ T, a i * a j *
          (∑ k ∈ Finset.range (Nat.min i j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re := by
    have h1 : ∀ k, ‖Yfun w T a k‖ ^ 2 = ∑ i ∈ T, ∑ j ∈ T,
        (if k ≤ i ∧ k ≤ j then a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re else 0) :=
      fun k => norm_Y_sq w T a k
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    have hfilter : (Finset.range (n + 1)).filter (fun k => k ≤ i ∧ k ≤ j)
        = Finset.range (Nat.min i j + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, hi', hj'⟩
        have : k ≤ Nat.min i j := le_min hi' hj'
        omega
      · intro hk
        have hi' := hn i hi
        have hj' := hn j hj
        have hmi : Nat.min i j ≤ i := min_le_left _ _
        have hmj : Nat.min i j ≤ j := min_le_right _ _
        have hk' : k ≤ Nat.min i j := by omega
        exact ⟨by omega, le_trans hk' hmi, le_trans hk' hmj⟩
    have hstep : (∑ k ∈ Finset.range (n + 1),
          (if k ≤ i ∧ k ≤ j then a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re else 0))
        = ∑ k ∈ Finset.range (Nat.min i j + 1),
            a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re := by
      rw [← Finset.sum_filter, hfilter]
    rw [hstep, Complex.re_sum, Finset.mul_sum]
  have hS2 : (∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2)
      = ∑ i ∈ T, ∑ j ∈ T, a i * a j *
          (∑ k ∈ Finset.Icc 1 (Nat.min i j), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re := by
    have h1 : ∀ k, ‖Yfun w T a k‖ ^ 2 = ∑ i ∈ T, ∑ j ∈ T,
        (if k ≤ i ∧ k ≤ j then a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re else 0) :=
      fun k => norm_Y_sq w T a k
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    have hfilter : (Finset.Icc 1 n).filter (fun k => k ≤ i ∧ k ≤ j)
        = Finset.Icc 1 (Nat.min i j) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hi', hj'⟩
        exact ⟨hk1, le_min hi' hj'⟩
      · rintro ⟨hk1, hk⟩
        have hi' := hn i hi; have hj' := hn j hj
        have hmi : Nat.min i j ≤ i := min_le_left _ _
        have hmj : Nat.min i j ≤ j := min_le_right _ _
        exact ⟨⟨hk1, by omega⟩, le_trans hk hmi, le_trans hk hmj⟩
    have hstep : (∑ k ∈ Finset.Icc 1 n,
          (if k ≤ i ∧ k ≤ j then a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re else 0))
        = ∑ k ∈ Finset.Icc 1 (Nat.min i j),
            a i * a j * (w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re := by
      rw [← Finset.sum_filter, hfilter]
    rw [hstep, Complex.re_sum, Finset.mul_sum]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplit : (∑ k ∈ Finset.range (n + 1), ‖Yfun w T a k‖ ^ 2)
      = ‖Yfun w T a 0‖ ^ 2 + ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2 := by
    rw [hrange, Finset.sum_insert (by simp)]
  have hp : ∀ i ∈ T, ∀ j ∈ T,
      (w ^ (Nat.dist i j)).re
        = (∑ k ∈ Finset.range (Nat.min i j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
          - ‖w‖ ^ 2 * (∑ k ∈ Finset.Icc 1 (Nat.min i j),
              w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re := by
    intro i _ j _
    exact (pair_core w i j).symm
  calc (∑ i ∈ T, ∑ j ∈ T, a i * a j * (w ^ (Nat.dist i j)).re)
      = ∑ i ∈ T, ∑ j ∈ T, a i * a j *
          ((∑ k ∈ Finset.range (Nat.min i j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re
            - ‖w‖ ^ 2 * (∑ k ∈ Finset.Icc 1 (Nat.min i j),
                w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re) := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        rw [hp i hi j hj]
    _ = (∑ i ∈ T, ∑ j ∈ T, a i * a j *
            (∑ k ∈ Finset.range (Nat.min i j + 1), w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re)
          - ‖w‖ ^ 2 * (∑ i ∈ T, ∑ j ∈ T, a i * a j *
            (∑ k ∈ Finset.Icc 1 (Nat.min i j),
                w ^ (i - k) * (starRingEnd ℂ) (w ^ (j - k))).re) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        ring
    _ = ‖Yfun w T a 0‖ ^ 2
          + (1 - ‖w‖ ^ 2) * ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2 := by
        rw [← hS1, ← hS2, hsplit]; ring

lemma tail_bound (w : ℂ) (T : Finset ℕ) (a : ℕ → ℝ) (n : ℕ)
    (hn : ∀ i ∈ T, i ≤ n) (hw : ‖w‖ ≤ 1) (ha : ∀ i ∈ T, 0 ≤ a i) :
    ((1 - ‖w‖) / (1 + ‖w‖)) * (∑ i ∈ T, (a i) ^ 2)
      ≤ ∑ i ∈ T, ∑ j ∈ T, a i * a j * (w ^ (Nat.dist i j)).re := by
  set r : ℝ := ‖w‖ with hr
  set b : ℕ → ℝ := fun k => if k ∈ T then a k else 0 with hb
  have hbT : ∀ k ∈ T, b k = a k := by intro k hk; simp [hb, hk]
  have hb0 : ∀ k, k ∉ T → b k = 0 := by intro k hk; simp [hb, hk]
  have hstep : ∀ k, Yfun w T a k = ((b k : ℝ) : ℂ) + w * Yfun w T a (k + 1) := by
    intro k
    rw [Yfun_step]
    by_cases hk : k ∈ T <;> simp [hb, hk]
  have hnorm : ∀ k, ‖Yfun w T a k - w * Yfun w T a (k + 1)‖ ^ 2 = (b k) ^ 2 := by
    intro k
    have h1 : Yfun w T a k - w * Yfun w T a (k + 1) = ((b k : ℝ) : ℂ) := by
      rw [hstep k]; ring
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal, sq]
  have hsub : T ⊆ Finset.range (n + 1) := by
    intro i hi; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hn i hi)
  have hHn : (∑ k ∈ Finset.range (n + 1), (b k) ^ 2) = ∑ i ∈ T, (a i) ^ 2 := by
    rw [← Finset.sum_subset hsub (fun x hx hxT => by rw [hb0 x hxT]; ring)]
    apply Finset.sum_congr rfl; intro i hi; rw [hbT i hi]
  have hstep_bound : ∀ k, ‖Yfun w T a k - w * Yfun w T a (k + 1)‖ ^ 2
      ≤ (1 + r) * (‖Yfun w T a k‖ ^ 2 + r * ‖Yfun w T a (k + 1)‖ ^ 2) := by
    intro k
    have hle : ‖Yfun w T a k - w * Yfun w T a (k + 1)‖
        ≤ ‖Yfun w T a k‖ + r * ‖Yfun w T a (k + 1)‖ := by
      calc ‖Yfun w T a k - w * Yfun w T a (k + 1)‖
          ≤ ‖Yfun w T a k‖ + ‖w * Yfun w T a (k + 1)‖ := norm_sub_le _ _
        _ = ‖Yfun w T a k‖ + r * ‖Yfun w T a (k + 1)‖ := by rw [norm_mul, ← hr]
    have h1 : ‖Yfun w T a k - w * Yfun w T a (k + 1)‖ ^ 2
        ≤ (‖Yfun w T a k‖ + r * ‖Yfun w T a (k + 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg w
    have h2 : (‖Yfun w T a k‖ + r * ‖Yfun w T a (k + 1)‖) ^ 2
        ≤ (1 + r) * (‖Yfun w T a k‖ ^ 2 + r * ‖Yfun w T a (k + 1)‖ ^ 2) := by
      nlinarith [mul_nonneg hr0 (sq_nonneg (‖Yfun w T a k‖ - ‖Yfun w T a (k + 1)‖)),
        sq_nonneg ‖Yfun w T a k‖, sq_nonneg ‖Yfun w T a (k + 1)‖]
    linarith
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplitF : (∑ k ∈ Finset.range (n + 1), ‖Yfun w T a k‖ ^ 2)
      = ‖Yfun w T a 0‖ ^ 2 + ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2 := by
    rw [hrange, Finset.sum_insert (by simp)]
  have hYlast : ‖Yfun w T a (n + 1)‖ ^ 2 = 0 := by
    have hemp : T.filter (fun i => n + 1 ≤ i) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi hle; have := hn i hi; omega
    have hzero : Yfun w T a (n + 1) = 0 := by unfold Yfun; rw [hemp, Finset.sum_empty]
    rw [hzero]; simp
  have hshift : (∑ k ∈ Finset.range (n + 1), ‖Yfun w T a (k + 1)‖ ^ 2)
      = ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2 := by
    have h2 := Finset.sum_range_succ' (fun k => ‖Yfun w T a k‖ ^ 2) (n + 1)
    have h4 := Finset.sum_range_succ (fun k => ‖Yfun w T a k‖ ^ 2) (n + 1)
    linarith [h2, h4, hsplitF, hYlast]
  have hHs : (∑ i ∈ T, (a i) ^ 2)
      ≤ (1 + r) * ((∑ k ∈ Finset.range (n + 1), ‖Yfun w T a k‖ ^ 2)
          + r * (∑ k ∈ Finset.range (n + 1), ‖Yfun w T a (k + 1)‖ ^ 2)) := by
    rw [← hHn]
    calc (∑ k ∈ Finset.range (n + 1), (b k) ^ 2)
        = ∑ k ∈ Finset.range (n + 1), ‖Yfun w T a k - w * Yfun w T a (k + 1)‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro k hk; rw [hnorm k]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (1 + r) * (‖Yfun w T a k‖ ^ 2 + r * ‖Yfun w T a (k + 1)‖ ^ 2) :=
            Finset.sum_le_sum (fun k _ => hstep_bound k)
      _ = (1 + r) * (∑ k ∈ Finset.range (n + 1),
            (‖Yfun w T a k‖ ^ 2 + r * ‖Yfun w T a (k + 1)‖ ^ 2)) := by
            rw [Finset.mul_sum]
      _ = (1 + r) * ((∑ k ∈ Finset.range (n + 1), ‖Yfun w T a k‖ ^ 2)
            + r * (∑ k ∈ Finset.range (n + 1), ‖Yfun w T a (k + 1)‖ ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (∑ i ∈ T, (a i) ^ 2) ≤ (1 + r) *
      ((‖Yfun w T a 0‖ ^ 2 + ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2)
        + r * ∑ k ∈ Finset.Icc 1 n, ‖Yfun w T a k‖ ^ 2) := by
    have := hHs; rw [hshift, hsplitF] at this; exact this
  have hF := tail_identity w T a n hn
  rw [← hr] at hF
  have hw' : r ≤ 1 := by rw [hr]; exact hw
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg w
  have hrpos : 0 < 1 + r := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hrpos]
  nlinarith [h1, hF, hr0, hw', mul_nonneg (sub_nonneg.mpr hw') hr0,
    sq_nonneg ‖Yfun w T a 0‖, mul_nonneg (sub_nonneg.mpr (sq_nonneg r)) (sq_nonneg ‖Yfun w T a 0‖)]

lemma sum_ordered_split (T : Finset ℕ) (f : ℕ → ℕ → ℝ) (hsym : ∀ i j, f i j = f j i) :
    (∑ i ∈ T, ∑ j ∈ T, f i j)
      = (∑ i ∈ T, f i i)
        + 2 * ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j := by
  have hpoint : ∀ i j, f i j
      = (if j = i then f i j else 0) + (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have h1 : ¬ j = i := by omega
      have h2 : ¬ j < i := by omega
      simp [h, h1, h2]
    · subst h; simp
    · have h1 : ¬ j = i := by omega
      have h2 : ¬ i < j := by omega
      simp [h, h1, h2]
  have hB : (∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0)
      = (∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    apply Finset.sum_congr rfl; intro i hi
    by_cases hji : j < i
    · rw [if_pos hji, if_pos hji, hsym i j]
    · rw [if_neg hji, if_neg hji]
  have hinner : ∀ i ∈ T, (∑ j ∈ T, f i j)
      = f i i + (∑ j ∈ T.filter (fun j => i < j), f i j)
          + (∑ j ∈ T.filter (fun j => j < i), f i j) := by
    intro i hi
    calc (∑ j ∈ T, f i j)
        = ∑ j ∈ T, ((if j = i then f i j else 0) + (if i < j then f i j else 0)
              + (if j < i then f i j else 0)) := Finset.sum_congr rfl (fun j hj => hpoint i j)
      _ = (∑ j ∈ T, if j = i then f i j else 0) + (∑ j ∈ T, if i < j then f i j else 0)
            + (∑ j ∈ T, if j < i then f i j else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = f i i + (∑ j ∈ T.filter (fun j => i < j), f i j)
            + (∑ j ∈ T.filter (fun j => j < i), f i j) := by
            rw [Finset.sum_ite_eq' T i (fun j => f i j), if_pos hi]
            rw [← Finset.sum_filter, ← Finset.sum_filter]
  calc (∑ i ∈ T, ∑ j ∈ T, f i j)
      = ∑ i ∈ T, (f i i + (∑ j ∈ T.filter (fun j => i < j), f i j)
          + (∑ j ∈ T.filter (fun j => j < i), f i j)) := Finset.sum_congr rfl hinner
    _ = (∑ i ∈ T, f i i) + (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j)
          + (∑ i ∈ T, ∑ j ∈ T.filter (fun j => j < i), f i j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i ∈ T, f i i) + 2 * ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j := by
        have hEq : (∑ i ∈ T, ∑ j ∈ T.filter (fun j => j < i), f i j)
            = (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j) := by
          calc (∑ i ∈ T, ∑ j ∈ T.filter (fun j => j < i), f i j)
              = ∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0 := by
                  apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_filter]
            _ = ∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0 := hB
            _ = ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j := by
                  apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_filter]
        rw [hEq]; ring

lemma sum_erase_split (T : Finset ℕ) (f : ℕ → ℕ → ℝ) (hsym : ∀ i j, f i j = f j i) :
    (∑ i ∈ T, ∑ j ∈ T.erase i, f i j)
      = 2 * ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j := by
  have hpoint : ∀ i j, j ≠ i → f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : ¬ i < j := by omega
      simp [h, h']
    · have h' : ¬ j < i := by omega
      simp [h, h']
  have hB : (∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0)
      = (∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    apply Finset.sum_congr rfl; intro i hi
    by_cases hji : j < i
    · rw [if_pos hji, if_pos hji, hsym i j]
    · rw [if_neg hji, if_neg hji]
  have hinner : ∀ i ∈ T, (∑ j ∈ T.erase i, f i j)
      = (∑ j ∈ T, if i < j then f i j else 0) + (∑ j ∈ T, if j < i then f i j else 0) := by
    intro i hi
    calc (∑ j ∈ T.erase i, f i j)
        = ∑ j ∈ T.erase i, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
            apply Finset.sum_congr rfl; intro j hj
            exact hpoint i j (Finset.mem_erase.mp hj).1
      _ = (∑ j ∈ T.erase i, if i < j then f i j else 0)
            + (∑ j ∈ T.erase i, if j < i then f i j else 0) := Finset.sum_add_distrib
      _ = (∑ j ∈ T, if i < j then f i j else 0) + (∑ j ∈ T, if j < i then f i j else 0) := by
            rw [Finset.sum_erase (s := T) (a := i) (f := fun j => if i < j then f i j else 0) (by simp),
              Finset.sum_erase (s := T) (a := i) (f := fun j => if j < i then f i j else 0) (by simp)]
  calc (∑ i ∈ T, ∑ j ∈ T.erase i, f i j)
      = ∑ i ∈ T, ((∑ j ∈ T, if i < j then f i j else 0)
            + (∑ j ∈ T, if j < i then f i j else 0)) := Finset.sum_congr rfl hinner
    _ = (∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0)
          + (∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0) := Finset.sum_add_distrib
    _ = 2 * ∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0 := by rw [hB]; ring
    _ = 2 * ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), f i j := by
        congr 1
        apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_filter]

end Hpz74mDev

open Hpz74mDev

theorem Conjectures.Goldbach.Hpz74mTolerance : ((by
  classical
  exact
    ∀ (d : ℕ) (z : Fin d → ℂ) (T : Finset ℕ) (a e : ℕ → ℝ) (c : ℝ),
      (∀ l, ‖z l‖ ≤ 1) → (∃ u, ‖z u‖ = 1) →
      (∀ i ∈ T, ∀ j ∈ T, (∑ l, (z l)^(Nat.dist i j)).im = 0) →
      (∀ i ∈ T, 0 ≤ a i) → (∀ k, 0 ≤ e k) → c ≤ 1 →
      let W := ∑ i ∈ T, a i
      let H := ∑ i ∈ T, (a i)^2
      let G := ∑ l, (1-‖z l‖)/(1+‖z l‖)
      let E := ∑ i ∈ T, ∑ j ∈ T.erase i, a i*a j*e (Nat.dist i j)
      2*((d:ℝ)-c-G)*H + 2*E < (1-c)*W^2 →
      ∃ i ∈ T, ∃ j ∈ T, i < j ∧ c + e (j-i) < (∑ l, (z l)^(j-i)).re)) := by
  classical
  intro d z T a e c hnorm hunit him ha he hc
  dsimp only
  intro hprem
  by_contra hcon
  push_neg at hcon
  rcases hunit with ⟨u, hu⟩
  have hd1 : 1 ≤ d := by have := u.isLt; omega
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  set n : ℕ := T.sup id with hn_def
  have hn : ∀ i ∈ T, i ≤ n := fun i hi => Finset.le_sup (f := id) hi
  set W : ℝ := ∑ i ∈ T, a i with hW
  set H : ℝ := ∑ i ∈ T, (a i) ^ 2 with hH
  set G : ℝ := ∑ l, (1 - ‖z l‖) / (1 + ‖z l‖) with hG
  set E : ℝ := ∑ i ∈ T, ∑ j ∈ T.erase i, a i * a j * e (Nat.dist i j) with hE
  set t : ℕ → ℕ → ℝ := fun i j => (∑ l, (z l) ^ (Nat.dist i j)).re with ht
  set p : ℕ → ℕ → ℝ := fun i j => ((z u) ^ (Nat.dist i j)).re with hp
  have hpb : ∀ i j, -1 ≤ p i j ∧ p i j ≤ 1 := by
    intro i j
    have h1 : |p i j| ≤ 1 := by
      rw [hp]
      calc |((z u) ^ (Nat.dist i j)).re| ≤ ‖(z u) ^ (Nat.dist i j)‖ := Complex.abs_re_le_norm _
        _ = ‖z u‖ ^ (Nat.dist i j) := Complex.norm_pow _ _
        _ = 1 := by rw [hu]; simp
    exact abs_le.mp h1
  have htii : ∀ i, t i i = (d : ℝ) := by
    intro i; rw [ht]; simp [Nat.dist_self]
  have hpii : ∀ i, p i i = 1 := by
    intro i; rw [hp]; simp [Nat.dist_self]
  have hcon' : ∀ i ∈ T, ∀ j ∈ T, i < j → t i j ≤ c + e (j - i) := by
    intro i hi j hj hij
    have h1 := hcon i hi j hj hij
    have hd : Nat.dist i j = j - i := Nat.dist_eq_sub_of_le (le_of_lt hij)
    rw [ht]
    simp only [hd]
    exact h1
  -- E lower bound
  have hE1 : 2 * (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j * max (t i j - c) 0) ≤ E := by
    have hsym : ∀ i j, a i * a j * e (Nat.dist i j) = a j * a i * e (Nat.dist j i) := by
      intro i j; rw [Nat.dist_comm]; ring
    rw [hE, sum_erase_split T (fun i j => a i * a j * e (Nat.dist i j)) hsym]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
    have hlt := hcon' i hi j hjT hij
    have hmax : max (t i j - c) 0 ≤ e (j - i) := max_le (by linarith) (he (j - i))
    have hd : Nat.dist i j = j - i := Nat.dist_eq_sub_of_le (le_of_lt hij)
    calc a i * a j * max (t i j - c) 0 ≤ a i * a j * e (j - i) :=
          mul_le_mul_of_nonneg_left hmax (mul_nonneg (ha i hi) (ha j hjT))
      _ = a i * a j * e (Nat.dist i j) := by rw [hd]
  -- bounds on the two kernel families
  have hFbound : ∀ l, ((1 - ‖z l‖) / (1 + ‖z l‖)) * H
      ≤ ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re := by
    intro l
    have h := tail_bound (z l) T a n hn (hnorm l) ha
    rw [← hH] at h
    exact h
  have hGbound : ∀ l, ((1 - ‖z l‖) / (1 + ‖z l‖)) * H
      ≤ ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re := by
    intro l
    have hnw : ‖z l * (starRingEnd ℂ) (z u)‖ = ‖z l‖ := by
      rw [norm_mul, Complex.norm_conj, hu, mul_one]
    have hw : ‖z l * (starRingEnd ℂ) (z u)‖ ≤ 1 := by rw [hnw]; exact hnorm l
    have h := tail_bound (z l * (starRingEnd ℂ) (z u)) T a n hn hw ha
    rw [← hH, hnw] at h
    exact h
  -- set the aggregate quantities
  set K : ℝ := ∑ i ∈ T, ∑ j ∈ T, a i * a j * p i j with hK
  set D1 : ℝ := ∑ i ∈ T, ∑ j ∈ T, a i * a j * t i j with hD1
  set D2 : ℝ := ∑ i ∈ T, ∑ j ∈ T, a i * a j * (t i j * p i j) with hD2
  set Zo : ℝ := ∑ i ∈ T, ∑ j ∈ T, a i * a j * max (t i j) c with hZo
  set Z1 : ℝ := ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j * max (t i j - c) 0 with hZ1
  have hFsum : (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re) = D1 := by
    rw [hD1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    rw [← Finset.mul_sum, ht]
    simp only [Complex.re_sum]
  have hGsum : (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re) = D2 := by
    rw [hD2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    have h2 : (∑ l, ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)
        = ((∑ l, (z l) ^ (Nat.dist i j)) * (starRingEnd ℂ) ((z u) ^ (Nat.dist i j))).re := by
      rw [← Complex.re_sum]
      apply congrArg Complex.re
      rw [Finset.sum_congr rfl (fun l _ => by rw [mul_pow, ← map_pow (starRingEnd ℂ) (z u) (Nat.dist i j)]), Finset.sum_mul]
    have hS : (∑ l, (z l) ^ (Nat.dist i j)) = (t i j : ℂ) := by
      apply Complex.ext
      · simp [ht]
      · simpa using him i hi j hj
    have h3 : ((t i j : ℂ) * (starRingEnd ℂ) ((z u) ^ (Nat.dist i j))).re = t i j * p i j := by
      rw [Complex.re_ofReal_mul, Complex.conj_re]
    calc (∑ l, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)
        = a i * a j * (∑ l, ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re) := by
            rw [Finset.mul_sum]
      _ = a i * a j * ((∑ l, (z l) ^ (Nat.dist i j)) * (starRingEnd ℂ) ((z u) ^ (Nat.dist i j))).re := by
            rw [h2]
      _ = a i * a j * (t i j * p i j) := by rw [hS, h3]
  have hFuG : (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u) ^ (Nat.dist i j)).re) = K := by
    rw [hK]
  have hGuW : (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re) = W ^ 2 := by
    have h1 : ∀ i j, ((z u * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re = 1 := by
      intro i j
      have h0 : z u * (starRingEnd ℂ) (z u) = (1 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
      rw [h0]; simp
    simp only [h1, mul_one]
    rw [← Finset.sum_mul_sum, ← hW]; ring
  have hrot : W ^ 2 + K + 2 * G * H ≤ ∑ i ∈ T, ∑ j ∈ T, a i * a j * t i j * (1 + p i j) := by
    have hsumFG : (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
        + (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)
        = ∑ i ∈ T, ∑ j ∈ T, a i * a j * t i j * (1 + p i j) := by
      rw [hFsum, hGsum, hD1, hD2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      ring
    have hErase : 2 * G * H
        ≤ ∑ l ∈ Finset.univ.erase u,
            ((∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
              + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)) := by
      have h1 : ∀ l ∈ Finset.univ.erase u,
          2 * (((1 - ‖z l‖) / (1 + ‖z l‖)) * H)
            ≤ (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
              + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re) := by
        intro l _
        have := hFbound l
        have := hGbound l
        linarith
      have hGeq : (∑ l ∈ Finset.univ.erase u, 2 * (((1 - ‖z l‖) / (1 + ‖z l‖)) * H)) = 2 * G * H := by
        have hgu : (1 - ‖z u‖) / (1 + ‖z u‖) = 0 := by rw [hu]; norm_num
        have hGE : (∑ l ∈ Finset.univ.erase u, (1 - ‖z l‖) / (1 + ‖z l‖)) = G := by
          rw [hG, ← Finset.add_sum_erase Finset.univ (fun l => (1 - ‖z l‖) / (1 + ‖z l‖)) (Finset.mem_univ u)]
          rw [hgu, zero_add]
        calc (∑ l ∈ Finset.univ.erase u, 2 * (((1 - ‖z l‖) / (1 + ‖z l‖)) * H))
            = 2 * (∑ l ∈ Finset.univ.erase u, ((1 - ‖z l‖) / (1 + ‖z l‖)) * H) := by
                rw [Finset.mul_sum]
          _ = 2 * ((∑ l ∈ Finset.univ.erase u, (1 - ‖z l‖) / (1 + ‖z l‖)) * H) := by
                rw [Finset.sum_mul]
          _ = 2 * G * H := by rw [hGE]; ring
      rw [← hGeq]
      exact Finset.sum_le_sum h1
    have hsplit : (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
        + (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)
        = ((∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u) ^ (Nat.dist i j)).re)
            + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re))
          + ∑ l ∈ Finset.univ.erase u,
              ((∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
                + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)) := by
      rw [← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ
        (fun l => (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
          + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re))
        (Finset.mem_univ u)]
    calc W ^ 2 + K + 2 * G * H
        = ((∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u) ^ (Nat.dist i j)).re)
            + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re))
            + 2 * G * H := by rw [hFuG, hGuW]; ring
      _ ≤ ((∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u) ^ (Nat.dist i j)).re)
            + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z u * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re))
            + ∑ l ∈ Finset.univ.erase u,
              ((∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
                + (∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re)) := by
            linarith [hErase]
      _ = (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l) ^ (Nat.dist i j)).re)
          + (∑ l, ∑ i ∈ T, ∑ j ∈ T, a i * a j * ((z l * (starRingEnd ℂ) (z u)) ^ (Nat.dist i j)).re) :=
            hsplit.symm
      _ = ∑ i ∈ T, ∑ j ∈ T, a i * a j * t i j * (1 + p i j) := hsumFG
  -- pointwise inequality
  have hgp : ∀ i j, p i j * (1 - c) ≤ 2 * max (t i j) c - t i j - t i j * p i j + p i j - c := by
    intro i j
    have hp1 := hpb i j
    by_cases hct : c ≤ t i j
    · rw [max_eq_left hct]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t i j - c) (by linarith : (0:ℝ) ≤ 1 - p i j), hp1.2]
    · push_neg at hct
      rw [max_eq_right (le_of_lt hct)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + p i j) (by linarith : (0:ℝ) ≤ c - t i j), hp1.1]
  have hsumg : (1 - c) * K ≤ ∑ i ∈ T, ∑ j ∈ T,
      a i * a j * (2 * max (t i j) c - t i j - t i j * p i j + p i j - c) := by
    have h1 : (∑ i ∈ T, ∑ j ∈ T, a i * a j * (p i j * (1 - c))) = (1 - c) * K := by
      rw [hK, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      ring
    rw [← h1]
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro j hj
    exact mul_le_mul_of_nonneg_left (hgp i j) (mul_nonneg (ha i hi) (ha j hj))
  have hsumR : (∑ i ∈ T, ∑ j ∈ T,
        a i * a j * (2 * max (t i j) c - t i j - t i j * p i j + p i j - c))
      = 2 * Zo - D1 - D2 + K - c * W ^ 2 := by
    have hW2 : W ^ 2 = ∑ i ∈ T, ∑ j ∈ T, a i * a j := by
      rw [← Finset.sum_mul_sum, ← hW]; ring
    rw [hZo, hD1, hD2, hK, hW2]
    have hA' : ∀ i j, a i * a j * (2 * max (t i j) c - t i j - t i j * p i j + p i j - c)
        = 2 * (a i * a j * max (t i j) c) - a i * a j * t i j - a i * a j * (t i j * p i j)
          + a i * a j * p i j - c * (a i * a j) := by
      intro i j; ring
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hA' i j))]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hKnonneg : 0 ≤ K := by
    have h := hFbound u
    have hz : (1 - ‖z u‖) / (1 + ‖z u‖) = 0 := by rw [hu]; norm_num
    rw [hz, zero_mul] at h
    rwa [hFuG] at h
  have hD12 : D1 + D2 = ∑ i ∈ T, ∑ j ∈ T, a i * a j * t i j * (1 + p i j) := by
    rw [hD1, hD2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    ring
  have hrot' : W ^ 2 + K + 2 * G * H ≤ D1 + D2 := by
    rw [hD12]; exact hrot
  have hZo_ge : (1 + c) * W ^ 2 + 2 * G * H ≤ 2 * Zo := by
    have h1 := hsumg
    rw [hsumR] at h1
    have h2 := hrot'
    nlinarith [h1, h2, hKnonneg, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - c) hKnonneg]
  have hsymZ : ∀ i j, a i * a j * max (t i j) c = a j * a i * max (t j i) c := by
    intro i j
    have htd : t i j = t j i := by
      rw [ht]; simp only; rw [Nat.dist_comm]
    rw [htd]; ring
  have hZoid : Zo = (d : ℝ) * H + 2 * Z1 + c * (W ^ 2 - H) := by
    have hsplit := sum_ordered_split T (fun i j => a i * a j * max (t i j) c) hsymZ
    have hdiag : (∑ i ∈ T, a i * a i * max (t i i) c) = (d : ℝ) * H := by
      have h1 : ∀ i ∈ T, a i * a i * max (t i i) c = a i ^ 2 * (d : ℝ) := by
        intro i _
        rw [htii i, max_eq_left (by linarith [hc, hd1r] : c ≤ (d:ℝ))]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      rw [hH]; ring
    have htri : (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j * max (t i j) c)
        = Z1 + c * (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j) := by
      rw [hZ1]
      rw [show c * (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j)
          = ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), c * (a i * a j) from by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mul_sum]]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hm : max (t i j) c = max (t i j - c) 0 + c := by
        rcases le_total c (t i j) with h | h
        · rw [max_eq_left h, max_eq_left (by linarith : (0:ℝ) ≤ t i j - c)]; ring
        · rw [max_eq_right h, max_eq_right (by linarith : t i j - c ≤ 0)]; ring
      rw [hm]; ring
    have hPW : 2 * (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j) = W ^ 2 - H := by
      have h1 := sum_ordered_split T (fun i j => a i * a j) (fun i j => by ring)
      have hW2 : (∑ i ∈ T, ∑ j ∈ T, a i * a j) = W ^ 2 := by
        rw [← Finset.sum_mul_sum, ← hW]; ring
      have hH2 : (∑ i ∈ T, a i * a i) = H := by
        rw [hH]; apply Finset.sum_congr rfl; intro i hi; ring
      linarith [h1, hW2, hH2]
    calc Zo = (∑ i ∈ T, a i * a i * max (t i i) c)
          + 2 * (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j * max (t i j) c) := hsplit
      _ = (d : ℝ) * H + 2 * (Z1 + c * (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), a i * a j)) := by
            rw [hdiag, htri]
      _ = (d : ℝ) * H + 2 * Z1 + c * (W ^ 2 - H) := by rw [← hPW]; ring
  have hZ1low : (1 - c) * W ^ 2 - 2 * ((d : ℝ) - c - G) * H ≤ 4 * Z1 := by
    have h := hZo_ge
    rw [hZoid] at h
    nlinarith [h]
  have hE2 : 4 * Z1 ≤ 2 * E := by linarith [hE1]
  linarith [hZ1low, hE2, hprem]

