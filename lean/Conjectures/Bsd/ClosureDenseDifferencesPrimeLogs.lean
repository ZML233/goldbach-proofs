import Mathlib

theorem Conjectures.Bsd.ClosureDenseDifferencesPrimeLogs : (
by classical exact ∀ (P : ℝ → Prop), (∀ {x : ℝ}, P x → 0 ≤ x) → (∀ {x y : ℝ}, P x → P y → y ≤ x → P (x - y)) → (∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ P (Real.log p.val)) → ∀ {x : ℝ}, 0 ≤ x → x ∈ closure {z : ℝ | x ≤ z ∧ P z}
) := by
  intro P nn sub logs x hx
  obtain ⟨p0, -, hp0⟩ := logs 0
  have P0 : P 0 := by
    have := sub hp0 hp0 le_rfl
    simpa using this
  have hadd : ∀ {y z : ℝ}, P y → P z → P (y + z) := by
    intro y z hy hz
    obtain ⟨r, hr, hPr⟩ := logs ⌈Real.exp (y + z)⌉₊
    have hpos : (0 : ℝ) < r.val := by exact_mod_cast r.prop.pos
    have hr' : y + z < Real.log r.val := by
      have h1 : Real.exp (y + z) < (r.val : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hr)
      rw [Real.lt_log_iff_exp_lt hpos]
      exact h1
    have hy0 := nn hy
    have hz0 := nn hz
    have h1 := sub hPr hy (by linarith)
    have h2 := sub h1 hz (by linarith)
    have h3 := sub hPr h2 (by linarith)
    have e : Real.log r.val - (Real.log r.val - y - z) = y + z := by ring
    rw [e] at h3
    exact h3
  have hAm : ∀ {u v : ℝ}, u ∈ {w : ℝ | ∃ a b, P a ∧ P b ∧ w = a - b} →
      v ∈ {w : ℝ | ∃ a b, P a ∧ P b ∧ w = a - b} →
      u + v ∈ {w : ℝ | ∃ a b, P a ∧ P b ∧ w = a - b} := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a + c, b + d, hadd ha hc, hadd hb hd, by ring⟩
  have hNm : ∀ {u : ℝ}, u ∈ {w : ℝ | ∃ a b, P a ∧ P b ∧ w = a - b} →
      -u ∈ {w : ℝ | ∃ a b, P a ∧ P b ∧ w = a - b} := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, by ring⟩
  let H : AddSubgroup ℝ := ⟨⟨⟨{w | ∃ a b, P a ∧ P b ∧ w = a - b}, hAm⟩, ⟨0, 0, P0, P0, by ring⟩⟩, hNm⟩
  have hnoeq : ∀ (p q : Nat.Primes), p.val < q.val → ∀ N M : ℕ, 0 < M →
      (N : ℝ) * Real.log p.val = M * Real.log q.val → False := by
    intro p q hpq N M hM h
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    have hq : (0 : ℝ) < q.val := by exact_mod_cast q.prop.pos
    rw [← Real.log_pow, ← Real.log_pow] at h
    have h2 : ((p.val : ℝ)) ^ N = (q.val : ℝ) ^ M :=
      Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos hp N)) (Set.mem_Ioi.2 (pow_pos hq M)) h
    have h3 : p.val ^ N = q.val ^ M := by exact_mod_cast h2
    have h4 : q.val ∣ p.val ^ N := by
      rw [h3]
      exact dvd_pow_self _ hM.ne'
    have h5 := q.prop.dvd_of_dvd_pow h4
    have h6 := (Nat.prime_dvd_prime_iff_eq q.prop p.prop).1 h5
    omega
  have hdense : Dense (H : Set ℝ) := by
    rcases AddSubgroup.dense_or_isCyclic H with h | h
    · exact h
    · exfalso
      obtain ⟨p, -, hp⟩ := logs 0
      obtain ⟨q, hpq, hq⟩ := logs p.val
      have mp : Real.log p.val ∈ H := ⟨_, 0, hp, P0, by ring⟩
      have mq : Real.log q.val ∈ H := ⟨_, 0, hq, P0, by ring⟩
      obtain ⟨g, hg⟩ := h.exists_generator
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨_, mp⟩)
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨_, mq⟩)
      have hm' : (m : ℝ) * (g : ℝ) = Real.log p.val := by
        have := congrArg Subtype.val hm
        simpa [zsmul_eq_mul] using this
      have hn' : (n : ℝ) * (g : ℝ) = Real.log q.val := by
        have := congrArg Subtype.val hn
        simpa [zsmul_eq_mul] using this
      have lp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
      have lq : 0 < Real.log q.val := Real.log_pos (by exact_mod_cast q.prop.one_lt)
      have key : (n : ℝ) * Real.log p.val = m * Real.log q.val := by
        rw [← hm', ← hn']
        ring
      rcases lt_trichotomy (g : ℝ) 0 with hg0 | hg0 | hg0
      · have hm0 : m < 0 := by
          by_contra hc
          have : (0 : ℝ) ≤ m := by exact_mod_cast (not_lt.1 hc)
          nlinarith
        have hn0 : n < 0 := by
          by_contra hc
          have : (0 : ℝ) ≤ n := by exact_mod_cast (not_lt.1 hc)
          nlinarith
        apply hnoeq p q hpq (-n).toNat (-m).toNat (by omega)
        have e1 : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by
          rw [show (((-n).toNat : ℕ) : ℝ) = (((-n).toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)]
          push_cast
          ring
        have e2 : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
          rw [show (((-m).toNat : ℕ) : ℝ) = (((-m).toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)]
          push_cast
          ring
        rw [e1, e2]
        linarith
      · rw [hg0, mul_zero] at hm'
        linarith
      · have hm0 : 0 < m := by
          by_contra hc
          have : (m : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 hc)
          nlinarith
        have hn0 : 0 < n := by
          by_contra hc
          have : (n : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 hc)
          nlinarith
        apply hnoeq p q hpq n.toNat m.toNat (by omega)
        have e1 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
          rw [show ((n.toNat : ℕ) : ℝ) = ((n.toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg hn0.le]
        have e2 : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          rw [show ((m.toNat : ℕ) : ℝ) = ((m.toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg hm0.le]
        rw [e1, e2]
        exact key
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hzH, hz⟩ := hdense.exists_between (show x < x + ε by linarith)
  obtain ⟨a, b, ha, hb, rfl⟩ := hzH
  rw [Set.mem_Ioo] at hz
  refine ⟨a - b, ⟨hz.1.le, sub ha hb (by linarith)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
