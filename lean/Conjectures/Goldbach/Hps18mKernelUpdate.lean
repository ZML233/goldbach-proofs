import Mathlib

theorem Conjectures.Goldbach.Hps18mKernelUpdate : (by
  classical
  exact
    ∀ (S : Finset ℚ) (d : ℕ) (w : ℚ → ℚ) (K : ℚ → Polynomial ℚ),
      (∀ z ∈ S, 0 ≤ w z) → (∀ t, (K t).natDegree ≤ d) →
      (∀ t : ℚ, ∀ p : Polynomial ℚ, p.natDegree ≤ d →
        (∑ z ∈ S, w z * (K t).eval z * p.eval z) = p.eval t) →

    ∀ x ∈ S, ∀ a : ℚ, 0 < a → a ≤ w x → a * (K x).eval x < 1 →
      let r := fun z => w z - (if z = x then a else 0)
      ∀ t : ℚ,
        let Q := K t + (a * (K t).eval x / (1 - a * (K x).eval x)) • K x
        ∀ q : Polynomial ℚ,
          ((q.natDegree ≤ d ∧ ∀ p : Polynomial ℚ, p.natDegree ≤ d →
            (∑ z ∈ S, r z * q.eval z * p.eval z) = p.eval t) ↔ q = Q)) := by
  classical
  intro S d w K hw hKdeg hKrepr
  intro x hxS a ha0 ha_w haK
  let r : ℚ → ℚ := fun z => w z - (if z = x then a else 0)
  change ∀ t : ℚ,
    let Q := K t + (a * (K t).eval x / (1 - a * (K x).eval x)) • K x
    ∀ q : Polynomial ℚ,
      ((q.natDegree ≤ d ∧ ∀ p : Polynomial ℚ, p.natDegree ≤ d →
        (∑ z ∈ S, r z * q.eval z * p.eval z) = p.eval t) ↔ q = Q)
  intro t
  let c : ℚ := a * (K t).eval x / (1 - a * (K x).eval x)
  let Q : Polynomial ℚ := K t + c • K x
  change ∀ q : Polynomial ℚ,
    ((q.natDegree ≤ d ∧ ∀ p : Polynomial ℚ, p.natDegree ≤ d →
      (∑ z ∈ S, r z * q.eval z * p.eval z) = p.eval t) ↔ q = Q)
  have hden : 1 - a * (K x).eval x ≠ 0 := by
    have hpos : 0 < 1 - a * (K x).eval x := by linarith
    linarith
  have hc : c * (1 - a * (K x).eval x) = a * (K t).eval x := by
    dsimp only [c]
    field_simp [hden]
  have hdegQ : Q.natDegree ≤ d := by
    dsimp only [Q]
    exact le_trans (Polynomial.natDegree_add_le (K t) (c • K x))
      (max_le (hKdeg t) (le_trans (Polynomial.natDegree_smul_le c (K x)) (hKdeg x)))
  have hQ_eval : ∀ z : ℚ, Q.eval z = (K t).eval z + c * (K x).eval z := by
    intro z
    dsimp only [Q]
    rw [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
  have hQrepr : ∀ p : Polynomial ℚ, p.natDegree ≤ d →
      (∑ z ∈ S, r z * Q.eval z * p.eval z) = p.eval t := by
    intro p hp
    have hsum_r : (∑ z ∈ S, r z * Q.eval z * p.eval z) =
        (∑ z ∈ S, w z * Q.eval z * p.eval z) -
          (∑ z ∈ S, (if z = x then a else 0) * (Q.eval z * p.eval z)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [r]
      ring
    have hite_sum : (∑ z ∈ S, (if z = x then a else 0) * (Q.eval z * p.eval z))
        = a * (Q.eval x * p.eval x) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro z hz hzx
        simp [hzx]
      · intro hxnot
        exact (hxnot hxS).elim
    have hsum_w : (∑ z ∈ S, w z * Q.eval z * p.eval z) = p.eval t + c * p.eval x := by
      have hstep : ∀ z ∈ S, w z * Q.eval z * p.eval z =
          w z * (K t).eval z * p.eval z + c * (w z * (K x).eval z * p.eval z) := by
        intro z hz
        rw [hQ_eval z]
        ring
      calc
        (∑ z ∈ S, w z * Q.eval z * p.eval z)
            = ∑ z ∈ S, (w z * (K t).eval z * p.eval z +
                c * (w z * (K x).eval z * p.eval z)) := by
                exact Finset.sum_congr rfl hstep
        _ = (∑ z ∈ S, w z * (K t).eval z * p.eval z) +
              c * (∑ z ∈ S, w z * (K x).eval z * p.eval z) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = p.eval t + c * p.eval x := by
                rw [hKrepr t p hp, hKrepr x p hp]
    have hQx : Q.eval x = (K t).eval x + c * (K x).eval x := hQ_eval x
    calc
      (∑ z ∈ S, r z * Q.eval z * p.eval z)
          = (∑ z ∈ S, w z * Q.eval z * p.eval z) -
              (∑ z ∈ S, (if z = x then a else 0) * (Q.eval z * p.eval z)) := hsum_r
      _ = (∑ z ∈ S, w z * Q.eval z * p.eval z) - a * (Q.eval x * p.eval x) := by
              rw [hite_sum]
      _ = (p.eval t + c * p.eval x) - a * (Q.eval x * p.eval x) := by
              rw [hsum_w]
      _ = p.eval t := by
              rw [hQx]
              have hcP : c * p.eval x -
                  a * (((K t).eval x + c * (K x).eval x) * p.eval x) = 0 := by
                have hmul : c * p.eval x * (1 - a * (K x).eval x) =
                    a * (K t).eval x * p.eval x := by
                  calc
                    c * p.eval x * (1 - a * (K x).eval x)
                        = (c * (1 - a * (K x).eval x)) * p.eval x := by ring
                    _ = a * (K t).eval x * p.eval x := by rw [hc]
                linear_combination hmul
              linear_combination hcP
  intro q
  constructor
  · intro hq
    rcases hq with ⟨hqdeg, hqrepr⟩
    let p0 : Polynomial ℚ := q - Q
    have hp0deg : p0.natDegree ≤ d := by
      dsimp only [p0]
      exact le_trans (Polynomial.natDegree_sub_le q Q) (max_le hqdeg hdegQ)
    have hBr : ∀ p : Polynomial ℚ, p.natDegree ≤ d →
        (∑ z ∈ S, r z * p0.eval z * p.eval z) = 0 := by
      intro p hp
      have h1 := hqrepr p hp
      have h2 := hQrepr p hp
      have hsub : (∑ z ∈ S, r z * p0.eval z * p.eval z) =
          (∑ z ∈ S, r z * q.eval z * p.eval z) -
            (∑ z ∈ S, r z * Q.eval z * p.eval z) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        dsimp only [p0]
        rw [Polynomial.eval_sub]
        ring
      rw [hsub, h1, h2, sub_self]
    have hkey : ∀ u : ℚ, p0.eval u = a * (p0.eval x * (K u).eval x) := by
      intro u
      have hzu := hBr (K u) (hKdeg u)
      have hsplit : (∑ z ∈ S, r z * p0.eval z * (K u).eval z) =
          (∑ z ∈ S, w z * p0.eval z * (K u).eval z) -
            (∑ z ∈ S, (if z = x then a else 0) * (p0.eval z * (K u).eval z)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        dsimp only [r]
        ring
      have hite : (∑ z ∈ S, (if z = x then a else 0) * (p0.eval z * (K u).eval z))
          = a * (p0.eval x * (K u).eval x) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z hz hzx
          simp [hzx]
        · intro hxnot
          exact (hxnot hxS).elim
      have hwold : (∑ z ∈ S, w z * p0.eval z * (K u).eval z) = p0.eval u := by
        have h := hKrepr u p0 hp0deg
        calc
          (∑ z ∈ S, w z * p0.eval z * (K u).eval z)
              = ∑ z ∈ S, w z * (K u).eval z * p0.eval z := by
                  apply Finset.sum_congr rfl
                  intro z hz
                  ring
          _ = p0.eval u := h
      have hzero : p0.eval u - a * (p0.eval x * (K u).eval x) = 0 := by
        have hz := hzu
        rw [hsplit, hite, hwold] at hz
        exact hz
      linear_combination hzero
    have hpx : p0.eval x = 0 := by
      have hx := hkey x
      have hzero : p0.eval x - a * (p0.eval x * (K x).eval x) = 0 := sub_eq_zero.mpr hx
      have hmul : p0.eval x * (1 - a * (K x).eval x) = 0 := by
        linear_combination hzero
      exact (mul_eq_zero.mp hmul).resolve_right hden
    have hpzero : ∀ u : ℚ, p0.eval u = 0 := by
      intro u
      rw [hkey u, hpx]
      ring
    have hp0zero : p0 = 0 := Polynomial.funext fun u => by
      rw [hpzero u]
      simp
    dsimp only [p0] at hp0zero
    exact sub_eq_zero.mp hp0zero
  · intro hqQ
    refine ⟨?_, ?_⟩
    · rw [hqQ]
      exact hdegQ
    · intro p hp
      rw [hqQ]
      exact hQrepr p hp

