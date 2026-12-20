import Mathlib

private lemma int_mul_sub_one_nonneg (k : ℤ) : 0 ≤ k * (k - 1) := by
  by_cases h : k ≤ 0
  · have h1 : k - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h h1
  · have h0 : 0 ≤ k := by omega
    have h1 : 0 ≤ k - 1 := by omega
    exact mul_nonneg h0 h1

private lemma cubic_envelope_key (a b t s : ℤ) (ha : 0 ≤ a) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hlo : (t - 1) * a ≤ b) (hhi : b ≤ t * a) :
    (b - 2 * a * t) * s * (s + 1) ≤ (b - 2 * a * s) * t * (t + 1) := by
  have hD : (b - 2 * a * s) * t * (t + 1) - (b - 2 * a * t) * s * (s + 1)
      = (t - s) * (b * (t + s + 1) - 2 * a * s * t) := by ring
  rw [← sub_nonneg, hD]
  rcases lt_trichotomy t s with hlt | heq | hgt
  · have hts : t + 1 ≤ s := by omega
    have hbracket : b * (t + s + 1) - 2 * a * s * t ≤ 0 := by
      have hb : b * (t + s + 1) ≤ (t * a) * (t + s + 1) := by
        apply mul_le_mul_of_nonneg_right hhi
        omega
      have hcomp : (t * a) * (t + s + 1) ≤ 2 * a * s * t := by
        have hnon : 0 ≤ a * t * (s - t - 1) := by
          apply mul_nonneg
          · apply mul_nonneg ha
            omega
          · omega
        have heq2 : 2 * a * s * t - (t * a) * (t + s + 1) = a * t * (s - t - 1) := by ring
        linarith
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (by omega : t - s ≤ 0) hbracket
  · subst heq
    simp
  · have hts : s + 1 ≤ t := by omega
    have hbracket : 0 ≤ b * (t + s + 1) - 2 * a * s * t := by
      have hb : (t - 1) * a * (t + s + 1) ≤ b * (t + s + 1) := by
        apply mul_le_mul_of_nonneg_right hlo
        omega
      have hcomp : 2 * a * s * t ≤ (t - 1) * a * (t + s + 1) := by
        have hnon : 0 ≤ a * (t * (t - s) - (s + 1)) := by
          apply mul_nonneg ha
          have h1 : 1 ≤ t - s := by omega
          have h2 : t * 1 ≤ t * (t - s) := by
            apply mul_le_mul_of_nonneg_left h1
            omega
          linarith
        have heq2 : (t - 1) * a * (t + s + 1) - 2 * a * s * t = a * (t * (t - s) - (s + 1)) := by ring
        linarith
      linarith
    exact mul_nonneg (by omega : 0 ≤ t - s) hbracket

theorem Conjectures.Goldbach.Hpg18aCubicEnvelope : (by
  classical
  exact
    ∀ (T : Finset ℤ) (r : ℤ → ℕ) (M : ℕ), 0 < M → (∀ x ∈ T, r x ≤ M) →
    let w := fun x : ℤ => (M : ℤ) - r x
    let a := ∑ x ∈ T, w x * r x
    let b := ∑ x ∈ T, w x * r x * ((r x : ℤ) - 1)
    let U := fun s : ℤ => ∑ x ∈ T, w x * ((r x : ℤ) - s) * ((r x : ℤ) - s - 1)
    ∀ t : ℤ, 1 ≤ t → (t-1)*a ≤ b → b ≤ t*a →
    ((T.filter (fun x => r x = 0)).card : ℤ) * M * t * (t+1) ≤ U t ∧
      ∀ s : ℤ, 1 ≤ s → U t * s * (s+1) ≤ U s * t * (t+1)) := by
  intro T r M hM hle
  dsimp only
  intro t ht hlo hhi
  let w : ℤ → ℤ := fun x => (M : ℤ) - (r x : ℤ)
  let a : ℤ := ∑ x ∈ T, w x * (r x : ℤ)
  let b : ℤ := ∑ x ∈ T, w x * (r x : ℤ) * ((r x : ℤ) - 1)
  let U : ℤ → ℤ := fun s : ℤ => ∑ x ∈ T, w x * ((r x : ℤ) - s) * ((r x : ℤ) - s - 1)
  let W : ℤ := ∑ x ∈ T, w x
  change ((T.filter (fun x => r x = 0)).card : ℤ) * (M : ℤ) * t * (t + 1) ≤ U t ∧
    ∀ s : ℤ, 1 ≤ s → U t * s * (s + 1) ≤ U s * t * (t + 1)
  have hlo' : (t - 1) * a ≤ b := hlo
  have hhi' : b ≤ t * a := hhi
  have hw_nonneg : ∀ x ∈ T, 0 ≤ w x := by
    intro x hx
    have hxle : (r x : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle x hx
    dsimp [w]
    linarith
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (hw_nonneg x hx) (Int.natCast_nonneg _)
  have hUseq : ∀ s : ℤ, U s = W * (s * (s + 1)) - 2 * a * s + b := by
    intro s
    dsimp only [U, a, b, W]
    have h1 : (∑ x ∈ T, w x * ((r x : ℤ) - s) * ((r x : ℤ) - s - 1))
        = ∑ x ∈ T, (w x * (r x : ℤ) * ((r x : ℤ) - 1) - (2 * s) * (w x * (r x : ℤ)) + (s * (s + 1)) * w x) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  constructor
  · have hsplit := Finset.sum_filter_add_sum_filter_not (s := T) (p := fun x => r x = 0)
        (f := fun x => w x * ((r x : ℤ) - t) * ((r x : ℤ) - t - 1))
    have hzero : (∑ x ∈ T with r x = 0, w x * ((r x : ℤ) - t) * ((r x : ℤ) - t - 1))
        = ((T.filter (fun x => r x = 0)).card : ℤ) * (M : ℤ) * t * (t + 1) := by
      have hunit : ∀ x ∈ T.filter (fun x => r x = 0),
          w x * ((r x : ℤ) - t) * ((r x : ℤ) - t - 1) = (M : ℤ) * t * (t + 1) := by
        intro x hx
        have hr : r x = 0 := (Finset.mem_filter.mp hx).2
        dsimp [w]
        rw [hr]
        simp only [Nat.cast_zero, sub_zero]
        ring
      rw [Finset.sum_congr rfl hunit]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hnonneg : 0 ≤ ∑ x ∈ T with ¬ r x = 0, w x * ((r x : ℤ) - t) * ((r x : ℤ) - t - 1) := by
      apply Finset.sum_nonneg
      intro x hx
      have hw0 : 0 ≤ w x := hw_nonneg x (Finset.mem_filter.mp hx).1
      have hq : 0 ≤ ((r x : ℤ) - t) * ((r x : ℤ) - t - 1) := int_mul_sub_one_nonneg ((r x : ℤ) - t)
      have hm : w x * ((r x : ℤ) - t) * ((r x : ℤ) - t - 1) = w x * (((r x : ℤ) - t) * ((r x : ℤ) - t - 1)) := by ring
      rw [hm]
      exact mul_nonneg hw0 hq
    have hUt : U t = ∑ x ∈ T, w x * ((r x : ℤ) - t) * ((r x : ℤ) - t - 1) := rfl
    rw [hUt, ← hsplit, hzero]
    linarith
  · intro s hs
    rw [hUseq t, hUseq s]
    have hW : (W * (s * (s + 1)) - 2 * a * s + b) * t * (t + 1)
        - (W * (t * (t + 1)) - 2 * a * t + b) * s * (s + 1)
        = (b - 2 * a * s) * t * (t + 1) - (b - 2 * a * t) * s * (s + 1) := by ring
    have hkey := cubic_envelope_key a b t s ha_nonneg ht hs hlo' hhi'
    rw [← sub_nonneg, hW]
    exact sub_nonneg.mpr hkey
