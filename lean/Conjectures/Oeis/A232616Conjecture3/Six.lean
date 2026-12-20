import Mathlib
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_3, The Formal Conjectures Authors.
-- Adapted from the A232616Conjecture2 candidate by the Catalan cousins project,
-- and from zhilizeng6648's TwoStepPowers (Refute53d65134bcfa19ecf7e7df20).
-- The spectral estimates are from socool1345's Oai14Beal, based on OpenAI/math.

namespace PowerPlus

theorem gcd_valuation_props {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 1 < n)
    (he : x ^ n + n = y ^ m) :
    let g := Nat.gcd (x ^ n) n
    g ∣ x ^ n ∧ g ∣ y ^ m ∧ g ∣ n ∧
    (x ^ n / g) + (n / g) = y ^ m / g ∧
    Nat.Coprime (x ^ n / g) (n / g) ∧
    (∀ l : ℕ, l.Prime → l ∣ y ^ m / g → m ≤ (y ^ m / g).factorization l) ∧
    (∀ l : ℕ, l.Prime → l ∣ x ^ n / g → n ≤ (x ^ n / g).factorization l + n.factorization l) := by
  intro g
  have hgx : g ∣ x ^ n := Nat.gcd_dvd_left _ _
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hgy : g ∣ y ^ m := by
    rw [← he]
    exact dvd_add hgx hgn
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hdiv_add : x ^ n / g + n / g = y ^ m / g := by
    rw [← he, Nat.add_div_of_dvd_right hgx]
  have hcop : Nat.Coprime (x ^ n / g) (n / g) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  -- Key: for any prime l dividing x, n.factorization l < n <= (x^n).factorization l
  have hlt_n (l : ℕ) (hl : l.Prime) : n.factorization l < n := by
    have h2 : l ^ n.factorization l ∣ n := Nat.ordProj_dvd n l
    have hle : l ^ n.factorization l ≤ n := Nat.le_of_dvd (by omega) h2
    have hpow2 : 2 ^ n.factorization l ≤ l ^ n.factorization l :=
      Nat.pow_le_pow_left hl.two_le _
    have hlt2 : n.factorization l < 2 ^ n.factorization l := Nat.lt_two_pow_self
    omega
  refine ⟨hgx, hgy, hgn, hdiv_add, hcop, ?_, ?_⟩
  · intro l hl hdl
    have hnl_g : ¬ l ∣ g := by
      intro hlg
      have hlx : l ∣ x ^ n := dvd_trans hlg hgx
      have hlx' : l ∣ x := hl.dvd_of_dvd_pow hlx
      have hvx : n ≤ (x ^ n).factorization l := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have h1 : 1 ≤ x.factorization l :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (Nat.mem_primeFactors.mpr ⟨hl, hlx', by omega⟩))
        nlinarith
      have hvn_lt : n.factorization l < (x ^ n).factorization l :=
        lt_of_lt_of_le (hlt_n l hl) hvx
      have hvg : g.factorization l = n.factorization l := by
        rw [Nat.factorization_gcd (pow_pos (by omega) n).ne' (by omega), Finsupp.inf_apply]
        exact min_eq_right hvn_lt.le
      -- Since l | y^m / g, we get v_l(y^m) >= v_l(g) + 1 = v_l(n) + 1
      have hvy : n.factorization l + 1 ≤ (y ^ m).factorization l := by
        have h1 : (y ^ m / g).factorization l + g.factorization l = (y ^ m).factorization l := by
          rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos).ne' hgpos.ne',
            Nat.div_mul_cancel hgy]
        have h2 : 1 ≤ (y ^ m / g).factorization l :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (Nat.mem_primeFactors.mpr ⟨hl, hdl, (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos).ne'⟩))
        omega
      -- Then l^(v_l(n) + 1) divides both x^n and y^m, hence divides n = y^m - x^n, contradiction!
      have hd_x : l ^ (n.factorization l + 1) ∣ x ^ n := by
        rw [hl.pow_dvd_iff_le_factorization (pow_pos (by omega) n).ne']
        omega
      have hd_y : l ^ (n.factorization l + 1) ∣ y ^ m := by
        rw [hl.pow_dvd_iff_le_factorization (pow_pos (by omega) m).ne']
        omega
      have hd_sub : l ^ (n.factorization l + 1) ∣ y ^ m - x ^ n := Nat.dvd_sub hd_y hd_x
      have hd_n : l ^ (n.factorization l + 1) ∣ n := by
        rwa [show y ^ m - x ^ n = n by omega] at hd_sub
      have hle_n := (hl.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hd_n
      omega
    have hvg0 : g.factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hnl_g
    have hvy_eq : (y ^ m / g).factorization l = (y ^ m).factorization l := by
      have h1 : (y ^ m / g).factorization l + g.factorization l = (y ^ m).factorization l := by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos).ne' hgpos.ne',
          Nat.div_mul_cancel hgy]
      omega
    rw [hvy_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hly : l ∣ y := hl.dvd_of_dvd_pow (dvd_trans hdl (Nat.div_dvd_of_dvd hgy))
    have h1 : 1 ≤ y.factorization l :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hl, hly, by omega⟩))
    nlinarith
  · intro l hl hdl
    have h1 : (x ^ n / g).factorization l + g.factorization l = (x ^ n).factorization l := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) n) hgx) hgpos).ne' hgpos.ne',
        Nat.div_mul_cancel hgx]
    have h2 : g.factorization l ≤ n.factorization l :=
      (Nat.factorization_le_iff_dvd hgpos.ne' (by omega)).mpr hgn l
    have hlx : l ∣ x := hl.dvd_of_dvd_pow (dvd_trans hdl (Nat.div_dvd_of_dvd hgx))
    have h3 : n ≤ (x ^ n).factorization l := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h1' : 1 ≤ x.factorization l :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Nat.mem_primeFactors.mpr ⟨hl, hlx, by omega⟩))
      nlinarith
    omega

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private lemma htPay (l : Nat.Primes) (z : ℤ) (n : ℕ)
    (hz : z.natAbs = n) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r)
    (h : (n.factorization l.val : ℝ) = 0 ∨ 1 ≤ r + (n.factorization l.val : ℝ) / 6) :
    Fiber.six.Pays (z : PadicAlgCl l.val) (n.factorization l.val : ℝ) r := by
  have he := DegreeSix.int_exact l hz hn
  refine ⟨by positivity, he, ?_⟩
  rw [Fiber.d_six]
  rcases h with h | h
  · exact ((JBound.intCast (p := l.val) z).exact he.val).mono (by linarith only [hr, h])
  · exact he.mono (by linarith only [h])

private lemma htInput {M J : ℝ} (l : Nat.Primes) (u v w : ℕ) (c : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hcop_uw : Nat.Coprime u w) (hd : ((u : ℤ) - v).natAbs = w)
    (hc : 0 ≤ c)
    (hx : (u.factorization l.val : ℝ) = 0 ∨
      1 ≤ c * (u.factorization l.val : ℝ) + (u.factorization l.val : ℝ) / 6)
    (ht : (v.factorization l.val : ℝ) = 0 ∨ M ≤ (v.factorization l.val : ℝ)) :
    Fiber.six.Input M J ((u : ℤ) : PadicAlgCl l.val)
      (((u : ℤ) - v : ℤ) : PadicAlgCl l.val)
      (J * (v.factorization l.val : ℝ) -
        (c * (u.factorization l.val : ℝ) + (5 / 6) * (w.factorization l.val : ℝ))) := by
  let x := (u.factorization l.val : ℝ)
  let y := (w.factorization l.val : ℝ)
  let r := c * x + (5 / 6) * y
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hr : 0 ≤ r := by unfold r; positivity
  have hu' := htPay l (u : ℤ) u (by simp) hu r hr (by
    apply Or.imp_right _ hx
    intro he
    change 1 ≤ c * x + x / 6 at he
    change 1 ≤ (c * x + (5 / 6) * y) + x / 6
    linarith only [he, hy0])
  have hd' := htPay l ((u : ℤ) - v) w hd hw r hr (by
    by_cases hy : w.factorization l.val = 0
    · exact Or.inl (by rw [hy, Nat.cast_zero])
    · right
      have h1 : 1 ≤ y := by
        unfold y
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
      change 1 ≤ (c * x + (5 / 6) * y) + y / 6
      linarith only [mul_nonneg hc hx0, h1])
  have hcop : min x y = 0 := by
    by_cases hl : l.val ∣ w
    · have hndvd : ¬ l.val ∣ u := by
        intro hlu
        have h1 := Nat.dvd_gcd hlu hl
        rw [hcop_uw.gcd_eq_one] at h1
        exact l.property.not_dvd_one h1
      have hz : x = 0 := by
        unfold x
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
      rw [hz, min_eq_left hy0]
    · have hz : y = 0 := by
        unfold y
        rw [Nat.factorization_eq_zero_of_not_dvd hl, Nat.cast_zero]
      rw [hz, min_eq_right hx0]
  refine Fiber.Input.mk (t := (v.factorization l.val : ℝ)) hu' hd' hcop ?_ ht hr le_rfl
  rw [← Int.cast_sub, sub_sub_cancel]
  exact DegreeSix.int_exact l (X := (v : ℤ)) (by simp) hv

/-- General `Fiber.six` spectral height bound for `|u - v| = w` with `gcd(u, w) = 1`. -/
theorem fiber_general {M J : ℝ} (hvalid : Fiber.six.Valid M J) (u v w : ℕ) (c : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hcop_uw : Nat.Coprime u w) (hd : ((u : ℤ) - v).natAbs = w)
    (hc : 0 ≤ c)
    (hx : ∀ l : ℕ, (u.factorization l : ℝ) = 0 ∨
      1 ≤ c * (u.factorization l : ℝ) + (u.factorization l : ℝ) / 6)
    (ht : ∀ l : ℕ, (v.factorization l : ℝ) = 0 ∨ M ≤ (v.factorization l : ℝ)) :
    J * Real.log v - (c * Real.log u + (5 / 6) * Real.log w) ≤
      max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (w : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  have hg : Global Shape.Local :=
    global_of_spectral Spectral.inequality localBridge
  let X : Unit → Qbar := fun _ => ((u : ℤ) : Qbar)
  let Y : Unit → Qbar := fun _ => (((u : ℤ) - v : ℤ) : Qbar)
  have hf : Fiber.six.Family X Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; unfold X; exact Int.cast_ne_zero.mpr (by omega)
    · intro _; unfold Y; exact Int.cast_ne_zero.mpr (by omega)
    · intro _ he
      have he' : (u : ℤ) = (u : ℤ) - v := Int.cast_injective (α := Qbar) he
      omega
    · intro he; cases he
    · intro σ _; exact ⟨(), by simp only [X, Y, map_div₀, map_intCast]⟩
  let H := max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (w : ℝ) ^ (2 / 6 : ℝ)))
  have ha (σ : Qbar →+* ℂ) (_ : Unit) : Fiber.six.arch (σ (X ())) (σ (Y ())) ≤ H := by
    have e : ‖(((u : ℤ) - v : ℤ) : ℂ)‖ = w := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, hd]
    simp only [Fiber.arch, Fiber.d_six, X, Y, map_intCast, e, Int.cast_natCast,
      map_natCast, Complex.norm_natCast]
    exact le_max_right _ _
  let g := fun l : Nat.Primes => J * (v.factorization l.val : ℝ) -
    (c * (u.factorization l.val : ℝ) + (5 / 6) * (w.factorization l.val : ℝ))
  have hs : HasPrimeSum g (J * Real.log v - (c * Real.log u + (5 / 6) * Real.log w)) :=
    ((HasPrimeSum.factorization v).const_mul J).sub
      (((HasPrimeSum.factorization u).const_mul c).add
        ((HasPrimeSum.factorization w).const_mul (5 / 6)))
  refine le_trans (Fiber.bound hg hvalid hf hs (show 9 ≤ H from le_max_left _ _) ha ?_) ?_
  · intro l σ
    refine ⟨fun _ => g l, ?_, ?_⟩
    · intro _
      simp only [X, Y, map_intCast]
      exact htInput l u v w c hu hv hw hcop_uw hd hc (hx l.val) (ht l.val)
    · simp
  · rw [Fintype.card_unit]
    exact add_le_add le_rfl Fiber.expense_six

/-- Direct specialization to `x^n + n = y^m` for `m ≥ 3` and any `c ≥ 0`
satisfying `1 ≤ (c + 1/6) * (n - v_l(n))` for all primes `l ∣ x^n / g`. -/
theorem height_general {M J : ℝ} (hvalid : Fiber.six.Valid M J) {x y n m : ℕ} {c : ℝ}
    (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hm : M ≤ (m:ℝ))
    (he : x ^ n + n = y ^ m) (hc : 0 ≤ c)
    (hord : ∀ l : ℕ, l.Prime → l ∣ x ^ n / Nat.gcd (x ^ n) n →
      (1 : ℝ) ≤ (c + 1 / 6) * ((x ^ n / Nat.gcd (x ^ n) n).factorization l : ℝ)) :
    let g := Nat.gcd (x ^ n) n
    let u := x ^ n / g
    let v := y ^ m / g
    let w := n / g
    J * Real.log v - (c * Real.log u + (5 / 6) * Real.log w) ≤
      max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (w : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  intro g u v w
  obtain ⟨hgx, hgy, hgn, hsub, hcop, hvm, _⟩ :=
    gcd_valuation_props hx hy hn he
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) n) hgx) hgpos
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hgpos
  have hsub' : u + w = v := hsub
  have hd : ((u : ℤ) - v).natAbs = w := by
    have hzw : (u : ℤ) - v = -(w : ℤ) := by omega
    rw [hzw]
    simp
  refine fiber_general hvalid u v w c hu hv hw hcop hd hc ?_ ?_
  · intro l
    by_cases hdl : l.Prime ∧ l ∣ u
    · right
      have h1 := hord l hdl.1 hdl.2
      linarith only [h1]
    · left
      by_cases hp : l.Prime
      · have hnd : ¬ l ∣ u := fun h => hdl ⟨hp, h⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime u hp, Nat.cast_zero]
  · intro l
    by_cases hdl : l.Prime ∧ l ∣ v
    · right
      have h1 := hvm l hdl.1 hdl.2
      exact hm.trans (by exact_mod_cast h1)
    · left
      by_cases hp : l.Prime
      · have hnd : ¬ l ∣ v := fun h => hdl ⟨hp, h⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime v hp, Nat.cast_zero]

/-- Direct `Fiber.six` specialization to `n = 3, m ≥ 5` (`x^3 + 3 = y^m`), swapping
`u = y^m`, `v = x^3`, `w = 3` (with `c = 0` for `m ≥ 6` and `c = 1 / 30` for `m = 5`). -/
theorem height_a232616_n3 {x y m : ℕ} {c : ℝ}
    (hx : 1 < x) (hy : 1 < y) (hm : 5 ≤ m)
    (he : x ^ 3 + 3 = y ^ m) (hc : 0 ≤ c)
    (hcm : (1 : ℝ) ≤ (c + 1 / 6) * (m : ℝ)) :
    0.40026 * Real.log (x ^ 3 : ℕ) - (c * Real.log (y ^ m : ℕ) + (5 / 6) * Real.log (3 : ℕ)) ≤
      max 9 (Real.log (((y ^ m : ℕ) : ℝ) ^ (2 / 6 : ℝ) + ((3 : ℕ) : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  have hndvd3 : ¬ 3 ∣ y := by
    intro h3y
    have h9y : 9 ∣ y ^ m := by
      obtain ⟨k, rfl⟩ := h3y
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_trans (by decide : 9 ∣ 3 ^ 2) (pow_dvd_pow 3 (by omega))) _
    have h3x : 3 ∣ x ^ 3 := by omega
    have h3x' : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow h3x
    have h9x : 9 ∣ x ^ 3 := by
      obtain ⟨k, rfl⟩ := h3x'
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (by decide : 9 ∣ 3 ^ 3) _
    omega
  have hcop : Nat.Coprime (y ^ m) 3 :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hndvd3).symm).pow_left m
  have hd : (((y ^ m : ℕ) : ℤ) - (x ^ 3 : ℕ)).natAbs = 3 := by
    have hzw : ((y ^ m : ℕ) : ℤ) - (x ^ 3 : ℕ) = (3 : ℤ) := by omega
    rw [hzw]
    decide
  refine fiber_general Fiber.valid_six (y ^ m) (x ^ 3) 3 c
    (pow_pos (by omega) m) (pow_pos (by omega) 3) (by decide) hcop hd hc ?_ ?_
  · intro l
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : y.factorization l = 0
    · left; rw [h0, Nat.mul_zero, Nat.cast_zero]
    · right
      have h1 : (m : ℝ) ≤ ((m * y.factorization l : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h0)
      have hnonneg : (0 : ℝ) ≤ c + 1 / 6 := by linarith only [hc]
      nlinarith only [hcm, h1, hnonneg]
  · intro l
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : x.factorization l = 0
    · left; rw [h0, Nat.mul_zero, Nat.cast_zero]
    · right
      exact_mod_cast Nat.le_mul_of_pos_right 3 (Nat.pos_of_ne_zero h0)

end PowerPlus
