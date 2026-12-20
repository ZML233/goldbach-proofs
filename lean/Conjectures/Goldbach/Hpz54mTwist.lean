import Mathlib

theorem Conjectures.Goldbach.Hpz54mTwist : (by
  classical
  exact
    ∀ (n s t : ℕ) (ω u : ℂ), 0 < s → s < n → 0 < t → t < n →
      IsPrimitiveRoot ω n → ‖u‖ = 1 → u^n = Complex.I →
      let v := fun j : ℕ => u * ω^j
      (∑ j ∈ Finset.range n, ((v j)^s + star ((v j)^s)) * star ((v j)^t)).re =
        if s = t then (n:ℝ) else 0) := by
  classical
  intro n s t ω u hs hs' ht ht' hω hu hui v
  have hn : n ≠ 0 := by omega
  have hωN : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hn
  have hunit (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj', hz]
    norm_num
  have hωU := hunit ω hωN
  have huU := hunit u hu
  have hp (z : ℂ) (a b : ℕ) : (z^a)^b = (z^b)^a := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm a b]
  have hgeom (z : ℂ) (hz : z^n = 1) :
      (∑ j ∈ Finset.range n, z^j) = if z = 1 then (n : ℂ) else 0 := by
    by_cases h : z = 1
    · simp [h, nsmul_eq_mul]
    · rw [if_neg h]
      have he := geom_sum_mul z n
      rw [hz, sub_self] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)
  let z := ω^s * star (ω^t)
  let z' := star (ω^(s+t))
  have hzN : z^n = 1 := by
    dsimp only [z]
    rw [mul_pow, ← star_pow, hp ω s n, hp ω t n, hω.pow_eq_one, one_pow, one_pow, star_one, mul_one]
  have hz'N : z'^n = 1 := by
    dsimp only [z']
    rw [← star_pow, hp ω (s+t) n, hω.pow_eq_one, one_pow, star_one]
  have htU : ω^t * star (ω^t) = 1 := by
    rw [star_pow, ← mul_pow, hωU, one_pow]
  have hz1 : z = 1 ↔ s = t := by
    constructor
    · intro hz
      apply hω.pow_inj hs' ht'
      calc
        ω^s = (ω^s * star (ω^t)) * ω^t := by
          rw [mul_assoc, mul_comm (star (ω^t)) _, htU, mul_one]
        _ = _ := by change z * ω^t = ω^t; rw [hz,one_mul]
    · intro h
      simpa only [z,h] using htU
  have hz'1 (hz : z' = 1) : s+t = n := by
    have hh : ω^(s+t) = 1 := by
      simpa only [z',star_star,star_one] using congrArg (fun w : ℂ => star w) hz
    obtain ⟨k,hk⟩ := hω.dvd_of_pow_eq_one _ hh
    have hk₀ : k ≠ 0 := by
      intro he
      rw [he,mul_zero] at hk
      omega
    have hk₂ : k < 2 := by
      have he : n*k < n*2 := by rw [← hk]; omega
      exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hn)).mp he
    have he : k = 1 := by omega
    simpa [he] using hk
  have hA : (∑ j ∈ Finset.range n, (v j)^s * star ((v j)^t)) =
      (u^s * star (u^t)) * ∑ j ∈ Finset.range n, z^j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v,z,mul_pow,star_mul,star_pow]
    rw [hp ω j s, hp (star ω) j t]
    ring
  have hB : (∑ j ∈ Finset.range n, star ((v j)^s) * star ((v j)^t)) =
      star (u^(s+t)) * ∑ j ∈ Finset.range n, z'^j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : star ((v j)^s) * star ((v j)^t) = star ((v j)^(s+t)) := by
      simp only [star_pow,pow_add,star_mul]
      ring
    rw [he]
    simp only [v,z',mul_pow,star_mul,star_pow]
    rw [hp (star ω) j (s+t)]
    ring
  have hAre : ((u^s * star (u^t)) * ∑ j ∈ Finset.range n,z^j).re =
      if s=t then (n:ℝ) else 0 := by
    rw [hgeom z hzN]
    by_cases h : s=t
    · subst t
      have he : u^s * star (u^s) = 1 := by rw [star_pow, ← mul_pow, huU, one_pow]
      rw [if_pos (hz1.mpr rfl),he,one_mul]
      simp
    · simp [show z ≠ 1 from fun hh => h (hz1.mp hh),h]
  have hBre : (star (u^(s+t)) * ∑ j ∈ Finset.range n,z'^j).re = 0 := by
    rw [hgeom z' hz'N]
    by_cases h : z'=1
    · have he := hz'1 h
      rw [if_pos h,he,hui]
      simp [Complex.mul_re]
    · simp [h]
  simp only [add_mul,Finset.sum_add_distrib,hA,hB,Complex.add_re,hAre,hBre,add_zero]

