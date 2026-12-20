import Mathlib

open scoped BigOperators

namespace EndpointSpanAux

private lemma sum_range_sub' (P : ℕ → ℤ) : ∀ n : ℕ,
    (∑ t ∈ Finset.range n, (P (t + 1) - P t)) = P n - P 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end EndpointSpanAux

theorem Conjectures.Goldbach.Hpl18sEndpointSpan : (by
  classical
  exact
    ∀ (q : ℕ) (I : Finset ℕ) (a b : ℕ → ℕ) (w : ℕ → ℤ), 0 < q →
    (∀ i ∈ I, a i < q ∧ b i < q) →
    let R := Finset.range q
    let d := fun x : ℕ => (∑ i ∈ I, if b i = x then w i else 0) -
      (∑ i ∈ I, if a i = x then w i else 0)

    ∀ M : ℕ,
    let F := fun (f : ℕ → ℤ) (x : ℕ) => ∑ t ∈ Finset.range x, f t
    let ok := fun f : ℕ → ℤ => F f q = 0 ∧ ∀ x ∈ R, ∀ y ∈ R, F f x - F f y ≤ (M : ℤ)
    let W := fun f : ℕ → ℤ => ∑ i ∈ I, w i * (F f (b i) - F f (a i))
    let B := (M : ℤ) * ∑ x ∈ R, max 0 (d x)
    (∀ f : ℕ → ℤ, ok f → |W f| ≤ B) ∧ ∃ f : ℕ → ℤ, ok f ∧ W f = B) := by
  classical
  intro q I a b w hq hab
  dsimp only
  set R : Finset ℕ := Finset.range q with hR
  set d : ℕ → ℤ := fun x => (∑ i ∈ I, if b i = x then w i else 0) -
    (∑ i ∈ I, if a i = x then w i else 0) with hd
  intro M
  set F : (ℕ → ℤ) → ℕ → ℤ := fun f x => ∑ t ∈ Finset.range x, f t with hF
  set ok : (ℕ → ℤ) → Prop := fun f =>
    F f q = 0 ∧ ∀ x ∈ R, ∀ y ∈ R, F f x - F f y ≤ (M : ℤ) with hok
  set W : (ℕ → ℤ) → ℤ := fun f =>
    ∑ i ∈ I, w i * (F f (b i) - F f (a i)) with hW
  set B : ℤ := (M : ℤ) * ∑ x ∈ R, max 0 (d x) with hB
  change (∀ f : ℕ → ℤ, ok f → |W f| ≤ B) ∧ ∃ f : ℕ → ℤ, ok f ∧ W f = B
  have hRne : R.Nonempty := ⟨0, Finset.mem_range.mpr hq⟩
  have haR : ∀ i ∈ I, a i ∈ R := fun i hi => Finset.mem_range.mpr (hab i hi).1
  have hbR : ∀ i ∈ I, b i ∈ R := fun i hi => Finset.mem_range.mpr (hab i hi).2
  have hsum_b : (∑ x ∈ R, ∑ i ∈ I, if b i = x then w i else 0) = ∑ i ∈ I, w i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hbi : b i ∈ R := hbR i hi
    rw [Finset.sum_eq_single (b i)]
    · simp
    · intro x hx hxb
      have hne : b i ≠ x := fun h => hxb h.symm
      simp [hne]
    · intro hnot
      exact absurd hbi hnot
  have hsum_a : (∑ x ∈ R, ∑ i ∈ I, if a i = x then w i else 0) = ∑ i ∈ I, w i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a i ∈ R := haR i hi
    rw [Finset.sum_eq_single (a i)]
    · simp
    · intro x hx hxa
      have hne : a i ≠ x := fun h => hxa h.symm
      simp [hne]
    · intro hnot
      exact absurd hai hnot
  have hd0 : (∑ x ∈ R, d x) = 0 := by
    rw [hd]
    rw [Finset.sum_sub_distrib, hsum_b, hsum_a]
    ring
  have hb_term : ∀ f : ℕ → ℤ,
      (∑ x ∈ R, (∑ i ∈ I, if b i = x then w i else 0) * F f x) =
        ∑ i ∈ I, w i * F f (b i) := by
    intro f
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hbi : b i ∈ R := hbR i hi
    rw [Finset.sum_eq_single (b i)]
    · simp
    · intro x hx hxb
      have hne : b i ≠ x := fun h => hxb h.symm
      simp [hne]
    · intro hnot
      exact absurd hbi hnot
  have ha_term : ∀ f : ℕ → ℤ,
      (∑ x ∈ R, (∑ i ∈ I, if a i = x then w i else 0) * F f x) =
        ∑ i ∈ I, w i * F f (a i) := by
    intro f
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a i ∈ R := haR i hi
    rw [Finset.sum_eq_single (a i)]
    · simp
    · intro x hx hxa
      have hne : a i ≠ x := fun h => hxa h.symm
      simp [hne]
    · intro hnot
      exact absurd hai hnot
  have hW_eq : ∀ f : ℕ → ℤ, W f = ∑ x ∈ R, d x * F f x := by
    intro f
    rw [hW]
    dsimp only
    have hsub : (∑ i ∈ I, w i * (F f (b i) - F f (a i))) =
        (∑ i ∈ I, w i * F f (b i)) - (∑ i ∈ I, w i * F f (a i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hsub]
    have hRHS : (∑ x ∈ R, d x * F f x) =
        (∑ x ∈ R, (∑ i ∈ I, if b i = x then w i else 0) * F f x) -
          (∑ x ∈ R, (∑ i ∈ I, if a i = x then w i else 0) * F f x) := by
      rw [hd]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
    rw [hRHS, hb_term f, ha_term f]
  have hMnonneg : (0 : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.zero_le M
  constructor
  · intro f hf
    rw [hok] at hf
    obtain ⟨hFq, hFdiff⟩ := hf
    obtain ⟨xmin, hxminR, hmin⟩ := Finset.exists_min_image R (F f) hRne
    obtain ⟨xmax, hxmaxR, hmax⟩ := Finset.exists_max_image R (F f) hRne
    let m : ℤ := F f xmin
    let Mx : ℤ := F f xmax
    have hmin0 : ∀ x ∈ R, 0 ≤ F f x - m := by
      intro x hx
      have := hmin x hx
      dsimp only [m]
      linarith
    have hminM : ∀ x ∈ R, F f x - m ≤ (M : ℤ) := by
      intro x hx
      dsimp only [m]
      exact hFdiff x hx xmin hxminR
    have hmax0 : ∀ x ∈ R, F f x - Mx ≤ 0 := by
      intro x hx
      have := hmax x hx
      dsimp only [Mx]
      linarith
    have hmaxM : ∀ x ∈ R, -(M : ℤ) ≤ F f x - Mx := by
      intro x hx
      have h1 := hFdiff xmax hxmaxR x hx
      dsimp only [Mx]
      linarith
    have hshift_min : (∑ x ∈ R, d x * F f x) =
        ∑ x ∈ R, d x * (F f x - m) := by
      have hcalc : (∑ x ∈ R, d x * (F f x - m)) =
          (∑ x ∈ R, d x * F f x) - m * (∑ x ∈ R, d x) := by
        have hterm : ∀ x, d x * (F f x - m) = d x * F f x - m * d x := by
          intro x
          ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib]
        rw [Finset.mul_sum]
      rw [hcalc, hd0]
      ring
    have hshift_max : (∑ x ∈ R, d x * F f x) =
        ∑ x ∈ R, d x * (F f x - Mx) := by
      have hcalc : (∑ x ∈ R, d x * (F f x - Mx)) =
          (∑ x ∈ R, d x * F f x) - Mx * (∑ x ∈ R, d x) := by
        have hterm : ∀ x, d x * (F f x - Mx) = d x * F f x - Mx * d x := by
          intro x
          ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib]
        rw [Finset.mul_sum]
      rw [hcalc, hd0]
      ring
    have hupper : W f ≤ B := by
      rw [hW_eq f, hshift_min]
      calc
        (∑ x ∈ R, d x * (F f x - m))
            ≤ ∑ x ∈ R, max 0 (d x) * (M : ℤ) := by
              apply Finset.sum_le_sum
              intro x hx
              by_cases hdx : 0 ≤ d x
              · rw [max_eq_right hdx]
                have hle := hminM x hx
                have hnon := hmin0 x hx
                nlinarith
              · have hdxn : d x < 0 := by linarith
                rw [max_eq_left (le_of_lt hdxn)]
                have hnon := hmin0 x hx
                nlinarith
        _ = B := by
              rw [hB, ← Finset.sum_mul]
              ring
    have hlower : -B ≤ W f := by
      rw [hW_eq f, hshift_max]
      have hstep : -(∑ x ∈ R, max 0 (d x) * (M : ℤ)) ≤
          ∑ x ∈ R, d x * (F f x - Mx) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro x hx
        by_cases hdx : 0 ≤ d x
        · rw [max_eq_right hdx]
          have hle := hmaxM x hx
          nlinarith
        · have hdxn : d x < 0 := by linarith
          rw [max_eq_left (le_of_lt hdxn)]
          have hnon := hmax0 x hx
          nlinarith
      have hBform : B = ∑ x ∈ R, max 0 (d x) * (M : ℤ) := by
        rw [hB, ← Finset.sum_mul]
        ring
      rw [hBform]
      exact hstep
    exact abs_le.mpr ⟨hlower, hupper⟩
  · let c0 : ℤ := if 0 < d 0 then (M : ℤ) else 0
    let P : ℕ → ℤ := fun x =>
      if x < q then ((if 0 < d x then (M : ℤ) else 0) - c0) else 0
    let f : ℕ → ℤ := fun t => if t < q then P (t + 1) - P t else 0
    have hP0 : P 0 = 0 := by
      dsimp only [P]
      rw [if_pos hq]
      dsimp only [c0]
      ring
    have hFtelescope : ∀ x ≤ q, F f x = P x := by
      intro x hx
      rw [hF]
      dsimp only
      have hfx : ∀ t ∈ Finset.range x, f t = P (t + 1) - P t := by
        intro t ht
        have htq : t < q := lt_of_lt_of_le (Finset.mem_range.mp ht) hx
        simp [f, htq]
      rw [Finset.sum_congr rfl hfx, EndpointSpanAux.sum_range_sub' P x, hP0]
      ring
    have hokf : ok f := by
      rw [hok]
      constructor
      · have hqle : q ≤ q := le_rfl
        rw [hFtelescope q hqle]
        dsimp only [P]
        rw [if_neg (lt_irrefl q)]
      · intro x hx y hy
        have hxq : x < q := Finset.mem_range.mp hx
        have hyq : y < q := Finset.mem_range.mp hy
        rw [hFtelescope x (le_of_lt hxq), hFtelescope y (le_of_lt hyq)]
        dsimp only [P]
        rw [if_pos hxq, if_pos hyq]
        split_ifs <;> linarith
    have hWf : W f = B := by
      rw [hW_eq f]
      have hPval : ∀ x ∈ R, F f x = P x := by
        intro x hx
        exact hFtelescope x (le_of_lt (Finset.mem_range.mp hx))
      have hPform : ∀ x ∈ R, P x =
          (if 0 < d x then (M : ℤ) else 0) - c0 := by
        intro x hx
        dsimp only [P]
        rw [if_pos (Finset.mem_range.mp hx)]
      calc
        (∑ x ∈ R, d x * F f x)
            = ∑ x ∈ R, d x * P x := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hPval x hx]
        _ = ∑ x ∈ R, (d x * (if 0 < d x then (M : ℤ) else 0) - c0 * d x) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hPform x hx]
              ring
        _ = (∑ x ∈ R, d x * (if 0 < d x then (M : ℤ) else 0)) -
              c0 * (∑ x ∈ R, d x) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ x ∈ R, max 0 (d x) * (M : ℤ) := by
              rw [hd0]
              ring_nf
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hpos : 0 < d x
              · rw [if_pos hpos, max_eq_right (le_of_lt hpos)]
              · have hle : d x ≤ 0 := le_of_not_gt hpos
                rw [if_neg hpos, max_eq_left hle, zero_mul]
                ring
        _ = B := by
              rw [hB, ← Finset.sum_mul]
              ring
    exact ⟨f, hokf, hWf⟩

