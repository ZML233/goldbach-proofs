import Mathlib

open Finset

private def lf (p r : ℕ) : ℚ :=
  if p ∣ r then 1 + 1/(p : ℚ) else 1 - 1/((p : ℚ)*((p : ℚ)-1))

private lemma lf_add_p (p x : ℕ) : lf p (x + p) = lf p x := by
  unfold lf
  have h : p ∣ x + p ↔ p ∣ x :=
    (Nat.dvd_add_iff_left (k := p) (m := x) (n := p) (dvd_refl p)).symm
  simp only [h]

private lemma per_mul {f : ℕ → ℚ} {p : ℕ} (hf : ∀ x, f (x + p) = f x) (t x : ℕ) :
    f (x + p * t) = f x := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h : x + p * (t + 1) = (x + p * t) + p := by ring
      rw [h, hf, ih]

private lemma lf_mod (p x : ℕ) : lf p (x % p) = lf p x := by
  unfold lf
  have h : p ∣ x % p ↔ p ∣ x := (Nat.mod_modEq x p).dvd_iff (dvd_refl p)
  simp only [h]

private lemma lf_form (p x : ℕ) (hp : 2 < p) :
    lf p x = (1 - 1/((p:ℚ)*((p:ℚ)-1))) + (1/((p:ℚ)-1)) * (if p ∣ x then (1:ℚ) else 0) := by
  unfold lf
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 : (p:ℚ) - 1 ≠ 0 := by
    have h3 : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
    linarith
  by_cases h : p ∣ x
  · rw [if_pos h, if_pos h]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    ring

private lemma sum_range_mul (m n : ℕ) (h : ℕ → ℚ) :
    ∑ r ∈ range (m * n), h r = ∑ k ∈ range n, ∑ c ∈ range m, h (c + m * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc ∑ r ∈ range (m * (n + 1)), h r
          = ∑ r ∈ range (m * n + m), h r := by rw [Nat.mul_succ]
        _ = ∑ r ∈ range (m * n), h r + ∑ x ∈ range m, h (m * n + x) := by
              rw [sum_range_add]
        _ = (∑ k ∈ range n, ∑ c ∈ range m, h (c + m * k)) +
              ∑ x ∈ range m, h (m * n + x) := by rw [ih]
        _ = (∑ k ∈ range n, ∑ c ∈ range m, h (c + m * k)) +
              ∑ c ∈ range m, h (c + m * n) := by
              congr 1
              apply sum_congr rfl
              intro c hc
              rw [add_comm]
        _ = ∑ k ∈ range (n + 1), ∑ c ∈ range m, h (c + m * k) := by
              rw [sum_range_succ]

private lemma sum_affine (p : ℕ) (hp : 0 < p) (a b : ℕ) (hcop : Nat.Coprime a p)
    (f : ℕ → ℚ) (hf : ∀ x, f (x + p) = f x) :
    ∑ k ∈ range p, f (b + a * k) = ∑ x ∈ range p, f x := by
  have hper : ∀ t x, f (x + p * t) = f x := fun t => per_mul hf t
  have hmod : ∀ x, f x = f (x % p) := by
    intro x
    have h := hper (x / p) (x % p)
    rw [Nat.mod_add_div x p] at h
    exact h
  have hinj : ∀ k1 ∈ range p, ∀ k2 ∈ range p,
      (b + a * k1) % p = (b + a * k2) % p → k1 = k2 := by
    intro k1 hk1 k2 hk2 h
    simp only [mem_range] at hk1 hk2
    have hm1 : (b + a * k1) % p ≡ b + a * k1 [MOD p] := Nat.mod_modEq _ p
    have hm2 : (b + a * k2) % p ≡ b + a * k2 [MOD p] := Nat.mod_modEq _ p
    have h1 : b + a * k1 ≡ b + a * k2 [MOD p] := by
      rw [h] at hm1
      exact hm1.symm.trans hm2
    have h2 : a * k1 ≡ a * k2 [MOD p] := Nat.ModEq.add_left_cancel' b h1
    have hc : Nat.gcd p a = 1 := by
      rw [Nat.gcd_comm]
      exact hcop
    have h3 : k1 ≡ k2 [MOD p] := Nat.ModEq.cancel_left_of_coprime hc h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 hk1 hk2
  have hsub : (range p).image (fun k => (b + a * k) % p) ⊆ range p := by
    intro y hy
    rcases mem_image.mp hy with ⟨k, hk, rfl⟩
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hinjOn : Set.InjOn (fun k => (b + a * k) % p) (range p) := by
    intro x hx y hy hxy
    exact hinj x hx y hy hxy
  have hcard : ((range p).image (fun k => (b + a * k) % p)).card = (range p).card :=
    Finset.card_image_of_injOn hinjOn
  have himage : (range p).image (fun k => (b + a * k) % p) = range p :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  calc ∑ k ∈ range p, f (b + a * k)
      = ∑ k ∈ range p, f ((b + a * k) % p) := by
          apply sum_congr rfl
          intro k hk
          rw [hmod]
    _ = ∑ y ∈ (range p).image (fun k => (b + a * k) % p), f y :=
          (Finset.sum_image hinjOn).symm
    _ = ∑ x ∈ range p, f x := by rw [himage]

private lemma sum_ind_dvd_zero (p : ℕ) (hp : 0 < p) :
    ∑ c ∈ range p, (if p ∣ c then (1:ℚ) else 0) = 1 := by
  have hcongr : ∀ c ∈ range p,
      (if p ∣ c then (1:ℚ) else 0) = (if c = 0 then (1:ℚ) else 0) := by
    intro c hc
    simp only [mem_range] at hc
    have hiff : p ∣ c ↔ c = 0 := by
      constructor
      · intro hd
        rcases hd with ⟨m, rfl⟩
        have : m = 0 := by
          by_contra hm
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          have h2 : p * 1 ≤ p * m := Nat.mul_le_mul_left p hm1
          simp only [Nat.mul_one] at h2
          omega
        simp [this]
      · intro h
        rw [h]
        exact dvd_zero p
    by_cases hpc : p ∣ c
    · rw [if_pos hpc, if_pos (hiff.mp hpc)]
    · have hc0 : c ≠ 0 := fun h0 => hpc (hiff.mpr h0)
      rw [if_neg hpc, if_neg hc0]
  rw [sum_congr rfl hcongr]
  simp [hp]

private lemma sum_ind_shift (p : ℕ) (hp : 2 < p) (a : ℕ) :
    ∑ c ∈ range p, (if p ∣ c + a then (1:ℚ) else 0) = 1 := by
  have hper : ∀ x, (if p ∣ x + p then (1:ℚ) else 0) = (if p ∣ x then (1:ℚ) else 0) := by
    intro x
    have h : p ∣ x + p ↔ p ∣ x :=
      (Nat.dvd_add_iff_left (k := p) (m := x) (n := p) (dvd_refl p)).symm
    by_cases hx : p ∣ x
    · rw [if_pos (h.mpr hx), if_pos hx]
    · rw [if_neg (fun hxp => hx (h.mp hxp)), if_neg hx]
  have h := sum_affine p (by omega : 0 < p) 1 a (by simp)
    (fun x => if p ∣ x then (1:ℚ) else 0) hper
  rw [sum_ind_dvd_zero p (by omega : 0 < p)] at h
  have h2 : ∑ k ∈ range p, (if p ∣ a + 1 * k then (1:ℚ) else 0)
      = ∑ c ∈ range p, (if p ∣ c + a then (1:ℚ) else 0) := by
    apply sum_congr rfl
    intro c hc
    rw [one_mul, add_comm]
  exact h2.symm.trans h

private lemma sum_ind_pair (p : ℕ) (hp : 2 < p) (a b : ℕ) :
    ∑ c ∈ range p,
        (if p ∣ c + a then (1:ℚ) else 0) * (if p ∣ c + b then (1:ℚ) else 0)
      = (if a % p = b % p then (1:ℚ) else 0) := by
  by_cases h : a % p = b % p
  · rw [if_pos h]
    have h2 : ∀ c, p ∣ c + a ↔ p ∣ c + b := by
      intro c
      exact (Nat.ModEq.add_left c (h : a ≡ b [MOD p])).dvd_iff (dvd_refl p)
    have hsq : ∀ c, (if p ∣ c + a then (1:ℚ) else 0) * (if p ∣ c + b then (1:ℚ) else 0)
        = (if p ∣ c + a then (1:ℚ) else 0) := by
      intro c
      by_cases hc : p ∣ c + a
      · rw [if_pos hc, if_pos ((h2 c).mp hc)]
        norm_num
      · rw [if_neg hc, if_neg (fun hcb => hc ((h2 c).mpr hcb))]
        ring
    rw [sum_congr rfl (fun c _ => hsq c)]
    exact sum_ind_shift p hp a
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro c hc
    have hno : ¬ (p ∣ c + a ∧ p ∣ c + b) := by
      intro ⟨hca, hcb⟩
      have h1 : c + a ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hca
      have h2 : c + b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hcb
      have h3 : c + a ≡ c + b [MOD p] := h1.trans h2.symm
      have h4 : a ≡ b [MOD p] := Nat.ModEq.add_left_cancel' c h3
      exact h h4
    by_cases hca : p ∣ c + a
    · have hcb : ¬ p ∣ c + b := fun h2 => hno ⟨hca, h2⟩
      rw [if_pos hca, if_neg hcb]
      ring
    · rw [if_neg hca]
      ring

private lemma sum_lf (p : ℕ) (hp : 2 < p) :
    ∑ c ∈ range p, lf p c = (p : ℚ) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 : (p:ℚ) - 1 ≠ 0 := by
    have h3 : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
    linarith
  have hterm : ∀ c ∈ range p,
      lf p c = (1 - 1/((p:ℚ)*((p:ℚ)-1))) + (1/((p:ℚ)-1)) * (if p ∣ c then (1:ℚ) else 0) :=
    fun c _ => lf_form p c hp
  rw [sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_ind_dvd_zero p (by omega : 0 < p)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

private def BB (p : ℕ) : ℚ := 1 - 1/((p:ℚ)^2 * ((p:ℚ)-1)^2)
private def CC (p : ℕ) : ℚ := 1/((p:ℚ) * ((p:ℚ)-1)^2)

private lemma local_sum (p : ℕ) (hp : 2 < p) (a b : ℕ) :
    ∑ c ∈ range p, lf p (c + a) * lf p (c + b)
      = (p:ℚ) * (BB p + CC p * (if a % p = b % p then (1:ℚ) else 0)) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 : (p:ℚ) - 1 ≠ 0 := by
    have h3 : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
    linarith
  have hp2 : (p:ℚ) * ((p:ℚ)-1) ≠ 0 := mul_ne_zero hp0 hp1
  set A : ℚ := 1 - 1/((p:ℚ)*((p:ℚ)-1)) with hA
  set D : ℚ := 1/((p:ℚ)-1) with hD
  have hpt : ∀ c, lf p (c + a) * lf p (c + b)
      = A * A
        + A * D * (if p ∣ c + a then (1:ℚ) else 0)
        + A * D * (if p ∣ c + b then (1:ℚ) else 0)
        + D^2 * ((if p ∣ c + a then (1:ℚ) else 0) * (if p ∣ c + b then (1:ℚ) else 0)) := by
    intro c
    rw [lf_form p (c + a) hp, lf_form p (c + b) hp, hA, hD]
    ring
  rw [sum_congr rfl (fun c _ => hpt c)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS1 : ∑ c ∈ range p, A * A = (p:ℚ) * (A * A) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS2 : ∑ c ∈ range p, A * D * (if p ∣ c + a then (1:ℚ) else 0) = A * D := by
    rw [← Finset.mul_sum, sum_ind_shift p hp a, mul_one]
  have hS3 : ∑ c ∈ range p, A * D * (if p ∣ c + b then (1:ℚ) else 0) = A * D := by
    rw [← Finset.mul_sum, sum_ind_shift p hp b, mul_one]
  have hS4 : ∑ c ∈ range p,
        D^2 * ((if p ∣ c + a then (1:ℚ) else 0) * (if p ∣ c + b then (1:ℚ) else 0))
      = D^2 * (if a % p = b % p then (1:ℚ) else 0) := by
    rw [← Finset.mul_sum, sum_ind_pair p hp a b]
  rw [hS1, hS2, hS3, hS4]
  by_cases h : a % p = b % p
  · rw [if_pos h]
    simp only [hA, hD, BB, CC]
    field_simp
    ring
  · rw [if_neg h]
    simp only [hA, hD, BB, CC]
    field_simp
    ring

private lemma crt_sum_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (f : ℕ → ℕ → ℚ) (hf : ∀ p ∈ P, ∀ x, f p (x + p) = f p x) :
    ∑ r ∈ range (∏ p ∈ P, p), (∏ p ∈ P, f p r)
      = ∏ p ∈ P, ∑ c ∈ range p, f p c := by
  revert hP hf
  induction P using Finset.induction_on with
  | empty =>
      intro hP hf
      simp
  | insert p Q hpq ih =>
      intro hP hf
      have hP' : ∀ q ∈ Q, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
      have hf' : ∀ q ∈ Q, ∀ x, f q (x + q) = f q x :=
        fun q hq => hf q (mem_insert_of_mem hq)
      have hih : ∑ r ∈ range (∏ q ∈ Q, q), (∏ q ∈ Q, f q r)
          = ∏ q ∈ Q, ∑ c ∈ range q, f q c := ih hP' hf'
      have hW : ∏ q ∈ insert p Q, q = p * ∏ q ∈ Q, q := by rw [Finset.prod_insert hpq]
      have hR : ∏ q ∈ insert p Q, ∑ c ∈ range q, f q c
          = (∑ c ∈ range p, f p c) * ∏ q ∈ Q, ∑ c ∈ range q, f q c := by
        rw [Finset.prod_insert hpq]
      rw [hW, hR]
      have h1 : ∀ r, ∏ q ∈ insert p Q, f q r = f p r * ∏ q ∈ Q, f q r := by
        intro r
        rw [Finset.prod_insert hpq]
      rw [Finset.sum_congr rfl (fun r hr => h1 r)]
      rw [Nat.mul_comm p (∏ q ∈ Q, q)]
      rw [sum_range_mul (∏ q ∈ Q, q) p (fun r => f p r * ∏ q ∈ Q, f q r)]
      have hstep : ∀ k ∈ range p, ∀ c ∈ range (∏ q ∈ Q, q),
          f p (c + (∏ q ∈ Q, q) * k) * ∏ q ∈ Q, f q (c + (∏ q ∈ Q, q) * k)
            = f p (c + (∏ q ∈ Q, q) * k) * ∏ q ∈ Q, f q c := by
        intro k hk c hc
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        have hqW : q ∣ ∏ q ∈ Q, q := Finset.dvd_prod_of_mem (fun x => x) hq
        rcases hqW with ⟨t, ht⟩
        have heq : c + (∏ q ∈ Q, q) * k = c + q * (t * k) := by rw [ht]; ring
        rw [heq]
        exact per_mul (hf q (mem_insert_of_mem hq)) (t * k) c
      rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun c hc => hstep k hk c hc))]
      have hpp : Nat.Prime p := hP p (mem_insert_self p Q)
      have hcop : Nat.Coprime (∏ q ∈ Q, q) p := by
        rw [Nat.coprime_prod_left_iff]
        intro q hq
        have hqprime : Nat.Prime q := hP' q hq
        have hne : q ≠ p := by
          intro he
          exact hpq (he ▸ hq)
        exact (Nat.coprime_primes hqprime hpp).mpr hne
      have haff : ∀ c ∈ range (∏ q ∈ Q, q),
          ∑ k ∈ range p, f p (c + (∏ q ∈ Q, q) * k) = ∑ x ∈ range p, f p x := by
        intro c hc
        exact sum_affine p hpp.pos (∏ q ∈ Q, q) c hcop (f p) (hf p (mem_insert_self p Q))
      calc ∑ k ∈ range p, ∑ c ∈ range (∏ q ∈ Q, q),
              f p (c + (∏ q ∈ Q, q) * k) * ∏ q ∈ Q, f q c
          = ∑ c ∈ range (∏ q ∈ Q, q), ∑ k ∈ range p,
              f p (c + (∏ q ∈ Q, q) * k) * ∏ q ∈ Q, f q c := by
              rw [Finset.sum_comm]
        _ = ∑ c ∈ range (∏ q ∈ Q, q),
              (∑ k ∈ range p, f p (c + (∏ q ∈ Q, q) * k)) * ∏ q ∈ Q, f q c := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [Finset.sum_mul]
        _ = ∑ c ∈ range (∏ q ∈ Q, q),
              (∑ x ∈ range p, f p x) * ∏ q ∈ Q, f q c := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [haff c hc]
        _ = (∑ x ∈ range p, f p x) * ∑ c ∈ range (∏ q ∈ Q, q), ∏ q ∈ Q, f q c := by
              rw [Finset.mul_sum]
        _ = (∑ x ∈ range p, f p x) * ∏ q ∈ Q, ∑ c ∈ range q, f q c := by rw [hih]

private lemma prod_ind_eq (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (a b : ℕ) :
    ∏ p ∈ S, (if a % p = b % p then (1:ℚ) else 0)
      = (if a % (∏ p ∈ S, p) = b % (∏ p ∈ S, p) then 1 else 0) := by
  have key : ∀ (T : Finset ℕ), (∀ p ∈ T, Nat.Prime p) → (∀ p ∈ T, a % p = b % p) →
      a % (∏ p ∈ T, p) = b % (∏ p ∈ T, p) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro hT h
        rw [Finset.prod_empty, Nat.mod_one, Nat.mod_one]
    | insert p Q hpq ih =>
        intro hT h
        have hpp : Nat.Prime p := hT p (mem_insert_self p Q)
        have hQp : ∀ q ∈ Q, Nat.Prime q := fun q hq => hT q (mem_insert_of_mem hq)
        have h1 : a ≡ b [MOD p] := h p (mem_insert_self p Q)
        have h2 : a ≡ b [MOD ∏ q ∈ Q, q] := ih hQp (fun q hq => h q (mem_insert_of_mem hq))
        have hcop : p.Coprime (∏ q ∈ Q, q) := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          have hne : p ≠ q := by
            intro he
            exact hpq (he ▸ hq)
          exact (Nat.coprime_primes hpp (hQp q hq)).mpr hne
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        rw [Finset.prod_insert hpq]
        exact hm
  have hiff : a % (∏ p ∈ S, p) = b % (∏ p ∈ S, p) ↔ ∀ p ∈ S, a % p = b % p := by
    constructor
    · intro h p hp
      have hmod : a ≡ b [MOD ∏ p ∈ S, p] := h
      exact hmod.of_dvd (Finset.dvd_prod_of_mem (fun x => x) hp)
    · intro h
      exact key S hS h
  by_cases h : a % (∏ p ∈ S, p) = b % (∏ p ∈ S, p)
  · rw [if_pos h]
    have hh : ∀ p ∈ S, a % p = b % p := hiff.mp h
    have h1 : ∏ p ∈ S, (if a % p = b % p then (1:ℚ) else 0) = ∏ p ∈ S, (1:ℚ) :=
      Finset.prod_congr rfl (fun p hp => if_pos (hh p hp))
    rw [h1]
    simp
  · rw [if_neg h]
    have hex : ∃ p ∈ S, a % p ≠ b % p := by
      by_contra hc
      push_neg at hc
      exact h (hiff.mpr hc)
    obtain ⟨p, hp, hne⟩ := hex
    exact Finset.prod_eq_zero hp (if_neg hne)

private def dS (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

private def cS (P S : Finset ℕ) : ℚ := (∏ p ∈ S, CC p) * (∏ p ∈ P \ S, BB p)

private def Fp (P : Finset ℕ) (r : ℕ) : ℚ := ∏ p ∈ P, lf p r

private lemma corr_formula (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (a b : ℕ) :
    ∑ r ∈ range (∏ p ∈ P, p), Fp P (r + a) * Fp P (r + b)
      = ((∏ p ∈ P, p : ℕ) : ℚ) *
          ∑ S ∈ P.powerset, cS P S * (if a % dS S = b % dS S then (1:ℚ) else 0) := by
  unfold Fp
  have h1 : ∀ r, (∏ p ∈ P, lf p (r + a)) * (∏ p ∈ P, lf p (r + b))
      = ∏ p ∈ P, (lf p (r + a) * lf p (r + b)) := by
    intro r
    exact (Finset.prod_mul_distrib).symm
  rw [Finset.sum_congr rfl (fun r hr => h1 r)]
  have hcrt : ∑ r ∈ range (∏ p ∈ P, p), (∏ p ∈ P, lf p (r + a) * lf p (r + b))
      = ∏ p ∈ P, ∑ c ∈ range p, lf p (c + a) * lf p (c + b) :=
    crt_sum_prod P (fun p hp => (hP p hp).1) (fun p r => lf p (r + a) * lf p (r + b)) (by
      intro p hp x
      rw [show x + p + a = (x + a) + p by ring,
        show x + p + b = (x + b) + p by ring, lf_add_p, lf_add_p])
  rw [hcrt]
  have hloc : ∀ p ∈ P,
      ∑ c ∈ range p, lf p (c + a) * lf p (c + b)
        = (p:ℚ) * (BB p + CC p * (if a % p = b % p then (1:ℚ) else 0)) := by
    intro p hp
    exact local_sum p (hP p hp).2 a b
  rw [Finset.prod_congr rfl hloc]
  rw [Finset.prod_mul_distrib]
  have hcast : ∏ p ∈ P, (p:ℚ) = ((∏ p ∈ P, p : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast]
  have hprod : ∏ p ∈ P, (BB p + CC p * (if a % p = b % p then (1:ℚ) else 0))
      = ∑ S ∈ P.powerset, cS P S * (if a % dS S = b % dS S then (1:ℚ) else 0) := by
    rw [show ∏ p ∈ P, (BB p + CC p * (if a % p = b % p then (1:ℚ) else 0))
        = ∏ p ∈ P, (CC p * (if a % p = b % p then (1:ℚ) else 0) + BB p) from
      Finset.prod_congr rfl (fun p hp => add_comm _ _)]
    rw [Finset.prod_add (fun p => CC p * (if a % p = b % p then (1:ℚ) else 0))
      (fun p => BB p) P]
    apply Finset.sum_congr rfl
    intro S hS
    have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (hP p (hSsub hp)).1
    rw [Finset.prod_mul_distrib, prod_ind_eq S hSprime a b]
    unfold cS dS
    ring
  rw [hprod]

private lemma sum_FF (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (a : ℕ) :
    ∑ r ∈ range (∏ p ∈ P, p), Fp P (r + a) = ((∏ p ∈ P, p : ℕ) : ℚ) := by
  unfold Fp
  have hcrt : ∑ r ∈ range (∏ p ∈ P, p), (∏ p ∈ P, lf p (r + a))
      = ∏ p ∈ P, ∑ c ∈ range p, lf p (c + a) :=
    crt_sum_prod P (fun p hp => (hP p hp).1) (fun p r => lf p (r + a)) (by
      intro p hp x
      rw [show x + p + a = (x + a) + p by ring, lf_add_p])
  rw [hcrt]
  have haff : ∀ p ∈ P, ∑ c ∈ range p, lf p (c + a) = (p:ℚ) := by
    intro p hp
    have hp2 : 2 < p := (hP p hp).2
    have hsh : ∑ c ∈ range p, lf p (c + a) = ∑ c ∈ range p, lf p c := by
      have h := sum_affine p (by omega : 0 < p) 1 a (by simp) (lf p) (lf_add_p p)
      have h2 : ∑ k ∈ range p, lf p (a + 1 * k) = ∑ c ∈ range p, lf p (c + a) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [one_mul, add_comm]
      rw [← h2]
      exact h
    rw [hsh, sum_lf p hp2]
  rw [Finset.prod_congr rfl haff]
  have hcast : ∏ p ∈ P, (p:ℚ) = ((∏ p ∈ P, p : ℕ) : ℚ) := by push_cast; rfl
  exact hcast
private lemma V_formula (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p)
    (n : ℕ) (y : Fin n → ℕ) :
    ∑ r ∈ range (∏ p ∈ P, p), ((∑ i : Fin n, Fp P (r + y i)) - (n : ℚ))^2
      = ((∏ p ∈ P, p : ℕ) : ℚ) *
          (∑ S ∈ P.powerset, cS P S *
            ∑ i : Fin n, ∑ j : Fin n, (if y i % dS S = y j % dS S then (1:ℚ) else 0))
        - ((∏ p ∈ P, p : ℕ) : ℚ) * (n : ℚ)^2 := by
  have h1 : ∀ r, ((∑ i : Fin n, Fp P (r + y i)) - (n : ℚ))
      = ∑ i : Fin n, (Fp P (r + y i) - 1) := by
    intro r
    rw [Finset.sum_sub_distrib]
    simp
  have h2 : ∀ r, ((∑ i : Fin n, Fp P (r + y i)) - (n : ℚ))^2
      = ∑ i : Fin n, ∑ j : Fin n, (Fp P (r + y i) - 1) * (Fp P (r + y j) - 1) := by
    intro r
    rw [h1 r, pow_two, Finset.sum_mul_sum]
  have h3 : ∑ r ∈ range (∏ p ∈ P, p), ((∑ i : Fin n, Fp P (r + y i)) - (n : ℚ))^2
      = ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ range (∏ p ∈ P, p),
          (Fp P (r + y i) - 1) * (Fp P (r + y j) - 1) := by
    rw [Finset.sum_congr rfl (fun r hr => h2 r)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  rw [h3]
  have hinner : ∀ (a b : ℕ),
      ∑ r ∈ range (∏ p ∈ P, p), (Fp P (r + a) - 1) * (Fp P (r + b) - 1)
        = ((∏ p ∈ P, p : ℕ) : ℚ) *
            (∑ S ∈ P.powerset, cS P S * (if a % dS S = b % dS S then (1:ℚ) else 0))
          - ((∏ p ∈ P, p : ℕ) : ℚ) := by
    intro a b
    have hpt : ∀ r, (Fp P (r + a) - 1) * (Fp P (r + b) - 1)
        = Fp P (r + a) * Fp P (r + b) - Fp P (r + a) - Fp P (r + b) + 1 := by
      intro r
      ring
    rw [Finset.sum_congr rfl (fun r hr => hpt r)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [corr_formula P hP a b, sum_FF P hP a, sum_FF P hP b]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hstep : ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ range (∏ p ∈ P, p),
          (Fp P (r + y i) - 1) * (Fp P (r + y j) - 1)
      = ∑ i : Fin n, ∑ j : Fin n,
          (((∏ p ∈ P, p : ℕ) : ℚ) *
              (∑ S ∈ P.powerset, cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0))
            - ((∏ p ∈ P, p : ℕ) : ℚ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hinner (y i) (y j)
  rw [hstep]
  have hA : ∑ i : Fin n, ∑ j : Fin n,
        (((∏ p ∈ P, p : ℕ) : ℚ) *
          (∑ S ∈ P.powerset, cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0)))
      = ((∏ p ∈ P, p : ℕ) : ℚ) *
          ∑ S ∈ P.powerset, cS P S *
            ∑ i : Fin n, ∑ j : Fin n, (if y i % dS S = y j % dS S then (1:ℚ) else 0) := by
    simp only [← Finset.mul_sum]
    congr 1
    calc ∑ i : Fin n, ∑ j : Fin n,
          (∑ S ∈ P.powerset, cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0))
        = ∑ i : Fin n, ∑ S ∈ P.powerset, ∑ j : Fin n,
            cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
      _ = ∑ S ∈ P.powerset, ∑ i : Fin n, ∑ j : Fin n,
            cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ S ∈ P.powerset, cS P S *
            ∑ i : Fin n, ∑ j : Fin n, (if y i % dS S = y j % dS S then (1:ℚ) else 0) := by
            apply Finset.sum_congr rfl
            intro S hS
            simp only [← Finset.mul_sum]
  have hB : ∑ i : Fin n, ∑ j : Fin n, ((∏ p ∈ P, p : ℕ) : ℚ)
      = ((∏ p ∈ P, p : ℕ) : ℚ) * (n : ℚ)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc ∑ i : Fin n, ∑ j : Fin n,
        (((∏ p ∈ P, p : ℕ) : ℚ) *
            (∑ S ∈ P.powerset, cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0))
          - ((∏ p ∈ P, p : ℕ) : ℚ))
      = (∑ i : Fin n, ∑ j : Fin n,
            (((∏ p ∈ P, p : ℕ) : ℚ) *
              (∑ S ∈ P.powerset, cS P S * (if y i % dS S = y j % dS S then (1:ℚ) else 0))))
        - (∑ i : Fin n, ∑ j : Fin n, ((∏ p ∈ P, p : ℕ) : ℚ)) := by
            simp only [Finset.sum_sub_distrib]
    _ = ((∏ p ∈ P, p : ℕ) : ℚ) *
          (∑ S ∈ P.powerset, cS P S *
            ∑ i : Fin n, ∑ j : Fin n, (if y i % dS S = y j % dS S then (1:ℚ) else 0))
        - ((∏ p ∈ P, p : ℕ) : ℚ) * (n : ℚ)^2 := by
            rw [hA, hB]

private lemma N_eq_sqcount (n : ℕ) (y : Fin n → ℕ) (d : ℕ) (hd : 0 < d) :
    ∑ i : Fin n, ∑ j : Fin n, (if y i % d = y j % d then (1:ℚ) else 0)
      = ∑ r ∈ range d, ((univ.filter (fun i : Fin n => y i % d = r)).card : ℚ)^2 := by
  have hcard : ∀ r : ℕ,
      ((univ.filter (fun i : Fin n => y i % d = r)).card : ℚ)
        = ∑ i : Fin n, (if y i % d = r then (1:ℚ) else 0) := by
    intro r
    have h1 : (univ.filter (fun i : Fin n => y i % d = r)).card
        = ∑ i : Fin n, (if y i % d = r then 1 else 0) := by
      rw [Finset.card_filter]
    rw [h1]
    push_cast
    rfl
  have hA : ∑ i : Fin n, ∑ j : Fin n, (if y i % d = y j % d then (1:ℚ) else 0)
      = ∑ i : Fin n, ((univ.filter (fun j : Fin n => y j % d = y i % d)).card : ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcard (y i % d)]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : y i % d = y j % d
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h2 => h h2.symm)]
  have hB : ∑ i : Fin n, ((univ.filter (fun j : Fin n => y j % d = y i % d)).card : ℚ)
      = ∑ r ∈ range d, ((univ.filter (fun i : Fin n => y i % d = r)).card : ℚ)^2 := by
    have hC : ∀ i : Fin n,
        ((univ.filter (fun j : Fin n => y j % d = y i % d)).card : ℚ)
          = ∑ r ∈ range d,
              (if y i % d = r then ((univ.filter (fun j : Fin n => y j % d = r)).card : ℚ) else 0) := by
      intro i
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_range.mpr (Nat.mod_lt (y i) hd))]
    calc ∑ i : Fin n, ((univ.filter (fun j : Fin n => y j % d = y i % d)).card : ℚ)
        = ∑ i : Fin n, ∑ r ∈ range d,
            (if y i % d = r then ((univ.filter (fun j : Fin n => y j % d = r)).card : ℚ) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hC i
      _ = ∑ r ∈ range d, ∑ i : Fin n,
            (if y i % d = r then ((univ.filter (fun j : Fin n => y j % d = r)).card : ℚ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ r ∈ range d, ((univ.filter (fun i : Fin n => y i % d = r)).card : ℚ) *
            ∑ i : Fin n, (if y i % d = r then (1:ℚ) else 0) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hpt : ∀ i : Fin n,
                (if y i % d = r then ((univ.filter (fun j : Fin n => y j % d = r)).card : ℚ) else 0)
                  = ((univ.filter (fun j : Fin n => y j % d = r)).card : ℚ) *
                    (if y i % d = r then (1:ℚ) else 0) := by
              intro i
              by_cases h : y i % d = r
              · rw [if_pos h, if_pos h]; ring
              · rw [if_neg h, if_neg h]; ring
            rw [Finset.sum_congr rfl (fun i hi => hpt i)]
            rw [← Finset.mul_sum]
      _ = ∑ r ∈ range d, ((univ.filter (fun i : Fin n => y i % d = r)).card : ℚ)^2 := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [← hcard r]
            ring
  exact hA.trans hB

private lemma count_mod_eq (n d r : ℕ) (hd : 0 < d) (hr : r < d) :
    Nat.count (fun k => k % d = r) n = n / d + (if r < n % d then 1 else 0) := by
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hrem : n % d < d := Nat.mod_lt n hd
  have hmodk : ∀ (q k : ℕ), k < d → (d * q + k) % d = k := by
    intro q k hk
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have hblock : ∀ q : ℕ, Nat.count (fun k => k % d = r) (d * q) = q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have h1 : d * (q + 1) = d * q + d := by ring
        rw [h1, Nat.count_add, ih]
        have h2 : Nat.count (fun k => (d * q + k) % d = r) d = 1 := by
          rw [Nat.count_eq_card_filter_range]
          have hset : (range d).filter (fun k => (d * q + k) % d = r) = {r} := by
            ext k
            simp only [mem_filter, mem_range, mem_singleton]
            constructor
            · intro hk
              have h2 := hk.2
              rw [hmodk q k hk.1] at h2
              exact h2
            · intro hk
              rw [hk]
              exact ⟨hr, by rw [hmodk q r hr]⟩
          rw [hset, card_singleton]
        rw [h2]
  have hcnt := Nat.count_add (p := fun k => k % d = r) (d * (n / d)) (n % d)
  rw [hdiv] at hcnt
  rw [hcnt, hblock (n / d)]
  have hlast : Nat.count (fun k => (d * (n / d) + k) % d = r) (n % d)
      = if r < n % d then 1 else 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (range (n % d)).filter (fun k => (d * (n / d) + k) % d = r)
        = if r < n % d then {r} else ∅ := by
      split_ifs with hlt
      · ext k
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · intro hk
          have h2 := hk.2
          rw [hmodk (n / d) k (lt_trans hk.1 hrem)] at h2
          exact h2
        · intro hk
          rw [hk]
          exact ⟨hlt, by rw [hmodk (n / d) r (lt_trans hlt hrem)]⟩
      · ext k
        simp only [mem_filter, mem_range, Finset.notMem_empty]
        constructor
        · rintro ⟨hk1, hk2⟩
          have h2 := hk2
          rw [hmodk (n / d) k (lt_trans hk1 hrem)] at h2
          exact hlt (h2 ▸ hk1)
        · intro h
          exact h.elim
    rw [hset]
    split_ifs with hlt
    · rw [card_singleton]
    · rw [card_empty]
  rw [hlast]

private lemma z_counts (n d r : ℕ) (hd : 0 < d) (hr : r < d) :
    (univ.filter (fun i : Fin n => (i:ℕ) % d = r)).card
      = n / d + (if r < n % d then 1 else 0) := by
  have h1 : (univ.filter (fun i : Fin n => (i:ℕ) % d = r)).card
      = Nat.count (fun k => k % d = r) n := by
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun (i : Fin n) _ => (i:ℕ)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
    · intro a ha b hb h
      exact Fin.ext h
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      refine ⟨⟨b, Finset.mem_range.mp hb'.1⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.2⟩
  rw [h1]
  exact count_mod_eq n d r hd hr
private lemma BB_pos (p : ℕ) (hp : 2 < p) : 0 < BB p := by
  unfold BB
  have hp3 : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
  have h1 : (0:ℚ) < (p:ℚ)^2 * ((p:ℚ)-1)^2 := by nlinarith
  have h2 : (1:ℚ) < (p:ℚ)^2 * ((p:ℚ)-1)^2 := by nlinarith
  have h3 : 1/((p:ℚ)^2 * ((p:ℚ)-1)^2) < 1 := by
    rw [div_lt_one h1]
    exact h2
  linarith

private lemma CC_pos (p : ℕ) (hp : 2 < p) : 0 < CC p := by
  unfold CC
  have hp0 : (0:ℚ) < (p:ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (0:ℚ) < (p:ℚ) - 1 := by
    have : (2:ℚ) < (p:ℚ) := by exact_mod_cast hp
    linarith
  exact div_pos one_pos (mul_pos hp0 (pow_pos hp1 2))

private lemma sum_counts (n : ℕ) (x : Fin n → ℕ) (d : ℕ) (hd : 0 < d) :
    ∑ r ∈ range d, (univ.filter (fun i : Fin n => x i % d = r)).card = n := by
  have h1 : ∀ r : ℕ, (univ.filter (fun i : Fin n => x i % d = r)).card
      = ∑ i : Fin n, (if x i % d = r then 1 else 0) := by
    intro r
    rw [Finset.card_filter]
  calc ∑ r ∈ range d, (univ.filter (fun i : Fin n => x i % d = r)).card
      = ∑ r ∈ range d, ∑ i : Fin n, (if x i % d = r then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro r hr
          exact h1 r
    _ = ∑ i : Fin n, ∑ r ∈ range d, (if x i % d = r then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin n, 1 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_ite_eq]
          rw [if_pos (Finset.mem_range.mpr (Nat.mod_lt (x i) hd))]
    _ = n := by simp

private lemma balanced_cases (d n : ℕ) (hd : 0 < d) (c : ℕ → ℕ)
    (hsum : ∑ r ∈ range d, c r = n)
    (hbal : ∀ r ∈ range d, ∀ s ∈ range d, c r ≤ c s + 1) :
    ∀ r ∈ range d, c r = n / d ∨ c r = n / d + 1 := by
  have hqrem : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hremlt : n % d < d := Nat.mod_lt n hd
  intro r hr
  have hle : c r ≤ n / d + 1 := by
    by_contra h
    push_neg at h
    have hge : ∀ s ∈ range d, n / d + 1 ≤ c s := by
      intro s hs
      have := hbal r hr s hs
      omega
    have hsumge : d * (n / d + 1) ≤ ∑ s ∈ range d, c s := by
      calc d * (n / d + 1) = ∑ s ∈ range d, (n / d + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              simp
        _ ≤ ∑ s ∈ range d, c s := Finset.sum_le_sum hge
    have hdist : d * (n / d + 1) = d * (n / d) + d := by rw [Nat.mul_add, Nat.mul_one]
    rw [hsum, hdist] at hsumge
    omega
  have hge2 : n / d ≤ c r := by
    by_contra h
    push_neg at h
    have hle' : ∀ s ∈ range d, c s ≤ n / d := by
      intro s hs
      have := hbal s hs r hr
      omega
    have hsumle : ∑ s ∈ range d, c s ≤ d * (n / d) := by
      calc ∑ s ∈ range d, c s ≤ ∑ s ∈ range d, (n / d) := Finset.sum_le_sum hle'
        _ = d * (n / d) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              simp
    rw [hsum] at hsumle
    have hrem0 : n % d = 0 := by omega
    have hsumEq : ∑ s ∈ range d, c s = ∑ s ∈ range d, (n / d) := by
      rw [hsum]
      have hq : ∑ s ∈ range d, (n / d) = d * (n / d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp
      omega
    have hall := (Finset.sum_eq_sum_iff_of_le (fun s hs => hle' s hs)).mp hsumEq
    have := hall r hr
    omega
  omega
private lemma comb_ineq (d n : ℕ) (hd : 0 < d) (c : ℕ → ℕ)
    (hsum : ∑ r ∈ range d, c r = n) :
    (∑ r ∈ range d, (c r : ℚ)^2 ≥
        ∑ r ∈ range d, ((n / d + (if r < n % d then 1 else 0) : ℕ) : ℚ)^2) ∧
    ((∑ r ∈ range d, (c r : ℚ)^2 =
        ∑ r ∈ range d, ((n / d + (if r < n % d then 1 else 0) : ℕ) : ℚ)^2) ↔
      ∀ r ∈ range d, ∀ s ∈ range d, c r ≤ c s + 1) := by
  have hqrem : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hremlt : n % d < d := Nat.mod_lt n hd
  have hqremZ : (d:ℤ) * ((n / d : ℕ) : ℤ) + ((n % d : ℕ) : ℤ) = (n:ℤ) := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hqrem
    push_cast at h
    exact h
  have hsumZ : ∑ r ∈ range d, (c r : ℤ) = (n : ℤ) := by
    exact_mod_cast hsum
  have hesum : ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ)) = ((n % d : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, hsumZ]
    have hq : ∑ r ∈ range d, ((n / d : ℕ) : ℤ) = (d:ℤ) * ((n / d : ℕ) : ℤ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hq]
    omega
  have hsq : ∑ r ∈ range d, (c r : ℤ)^2
      = (d:ℤ) * ((n / d : ℕ) : ℤ)^2 + 2 * ((n / d : ℕ) : ℤ) * ((n % d : ℕ) : ℤ)
        + ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 := by
    have hpt : ∀ r ∈ range d, (c r : ℤ)^2
        = ((n / d : ℕ) : ℤ)^2 + 2 * ((n / d : ℕ) : ℤ) * ((c r : ℤ) - ((n / d : ℕ) : ℤ))
          + ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 := by
      intro r hr
      ring
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    rw [hesum]
  have hbal_sq : ∑ r ∈ range d, (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2
      = (d:ℤ) * ((n / d : ℕ) : ℤ)^2 + 2 * ((n / d : ℕ) : ℤ) * ((n % d : ℕ) : ℤ) + ((n % d : ℕ) : ℤ) := by
    have hpt : ∀ r ∈ range d,
        (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2
          = ((n / d : ℕ) : ℤ)^2 + (2 * ((n / d : ℕ) : ℤ) + 1) *
              (if r < n % d then (1:ℤ) else 0) := by
      intro r hr
      by_cases h : r < n % d
      · rw [if_pos h, if_pos h]
        push_cast
        ring
      · rw [if_neg h, if_neg h]
        push_cast
        ring
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hremcount : ∑ r ∈ range d, (if r < n % d then (1:ℤ) else 0) = ((n % d : ℕ) : ℤ) := by
      rw [Finset.sum_boole]
      have hset : (range d).filter (fun r => r < n % d) = range (n % d) := by
        ext x
        simp only [mem_filter, mem_range]
        omega
      rw [hset, Finset.card_range]
    rw [hremcount]
    ring
  have hsingle : ∀ r, (c r : ℤ) - ((n / d : ℕ) : ℤ) ≤ ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 := by
    intro r
    set e : ℤ := (c r : ℤ) - ((n / d : ℕ) : ℤ)
    have hmul : 0 ≤ e * (e - 1) := by
      by_cases h0 : 0 ≤ e
      · by_cases h1 : 1 ≤ e
        · exact mul_nonneg (by omega) (by omega)
        · have he0 : e = 0 := by omega
          simp [he0]
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have heq : e^2 - e = e * (e - 1) := by ring
    linarith
  have hineqZ : ∑ r ∈ range d, (c r : ℤ)^2 ≥
      ∑ r ∈ range d, (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2 := by
    rw [hsq, hbal_sq]
    have hle : ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ))
        ≤ ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 :=
      Finset.sum_le_sum (fun r hr => hsingle r)
    rw [hesum] at hle
    linarith
  have hcastL : ((∑ r ∈ range d, (c r : ℤ)^2 : ℤ) : ℚ)
      = ∑ r ∈ range d, (c r : ℚ)^2 := by
    push_cast
    apply Finset.sum_congr rfl
    intro r hr
    push_cast
    ring
  have hcastR : ((∑ r ∈ range d, (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2 : ℤ) : ℚ)
      = ∑ r ∈ range d, ((n / d + (if r < n % d then 1 else 0) : ℕ) : ℚ)^2 := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Int.cast_pow]
    norm_num
    rw [← Int.natCast_div n d]
    simp only [Int.cast_natCast]
  have hiffZ : (∑ r ∈ range d, (c r : ℤ)^2 =
        ∑ r ∈ range d, (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2) ↔
      ∀ r ∈ range d, ∀ s ∈ range d, c r ≤ c s + 1 := by
    constructor
    · intro hEq
      have hE : ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 = ((n % d : ℕ) : ℤ) := by
        linarith [hsq, hbal_sq, hEq, hesum]
      have hdiff : ∑ r ∈ range d,
          (((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 - ((c r : ℤ) - ((n / d : ℕ) : ℤ))) = 0 := by
        rw [Finset.sum_sub_distrib, hE, hesum]
        ring
      have hnonneg : ∀ r ∈ range d,
          0 ≤ ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 - ((c r : ℤ) - ((n / d : ℕ) : ℤ)) := by
        intro r hr
        have := hsingle r
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
      have he01 : ∀ r ∈ range d, (c r : ℤ) = ((n / d : ℕ) : ℤ) ∨ (c r : ℤ) = ((n / d : ℕ) : ℤ) + 1 := by
        intro r hr
        have h0 := hall r hr
        have hmul : ((c r : ℤ) - ((n / d : ℕ) : ℤ)) * (((c r : ℤ) - ((n / d : ℕ) : ℤ)) - 1) = 0 := by
          have hee : ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 - ((c r : ℤ) - ((n / d : ℕ) : ℤ))
              = ((c r : ℤ) - ((n / d : ℕ) : ℤ)) * (((c r : ℤ) - ((n / d : ℕ) : ℤ)) - 1) := by ring
          rw [← hee]
          exact h0
        rcases mul_eq_zero.mp hmul with h1 | h1
        · left
          omega
        · right
          omega
      intro r hr s hs
      rcases he01 r hr with h1 | h1 <;> rcases he01 s hs with h2 | h2 <;> omega
    · intro hbal
      have he01 := balanced_cases d n hd c hsum hbal
      have hE : ∀ r ∈ range d,
          ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2 = ((c r : ℤ) - ((n / d : ℕ) : ℤ)) := by
        intro r hr
        rcases he01 r hr with h | h
        · rw [h]; push_cast; ring
        · rw [h]; push_cast; ring
      have hsumE : ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ))^2
          = ∑ r ∈ range d, ((c r : ℤ) - ((n / d : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hE r hr
      rw [hesum] at hsumE
      linarith [hsq, hbal_sq, hsumE]
  constructor
  · have h3 : ((∑ r ∈ range d, (c r : ℤ)^2 : ℤ) : ℚ) ≥
        ((∑ r ∈ range d, (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2 : ℤ) : ℚ) := by
      exact_mod_cast hineqZ
    linarith [h3, hcastL, hcastR]
  · constructor
    · intro h
      have h' : ((∑ r ∈ range d, (c r : ℤ)^2 : ℤ) : ℚ)
          = ((∑ r ∈ range d, (((n / d + (if r < n % d then 1 else 0) : ℕ)) : ℤ)^2 : ℤ) : ℚ) := by
        rw [hcastL, hcastR]
        exact h
      exact hiffZ.mp (by exact_mod_cast h')
    · intro cond
      have hZ := hiffZ.mpr cond
      rw [← hcastL, ← hcastR]
      exact_mod_cast hZ
theorem Conjectures.Goldbach.Hpz66vFlat : ((by
  classical
  exact
    ∀ (P : Finset ℕ) (n : ℕ) (x : Fin n → ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
      let W := ∏ p ∈ P, p
      let F := fun r : ℕ => ∏ p ∈ P, (if p ∣ r then 1 + 1/(p : ℚ) else 1 - 1/((p : ℚ)*((p : ℚ)-1)))
      let V := fun y : Fin n → ℕ => ∑ r ∈ Finset.range W, ((∑ i, F (r+y i)) - (n : ℚ))^2
      let C := fun (d r : ℕ) => (Finset.univ.filter (fun i => x i % d = r)).card
      let z := fun i : Fin n => i.val
      V z ≤ V x ∧ (V z = V x ↔ ∀ S ∈ P.powerset,
        let d := ∏ p ∈ S, p
        ∀ r < d, ∀ s < d, C d r ≤ C d s + 1))) := by
  intro P n x hP
  dsimp only
  have hxV := V_formula P hP n x
  have hzV := V_formula P hP n (fun i : Fin n => (i:ℕ))
  simp only [Fp, lf] at hxV hzV
  rw [hzV, hxV]
  have hWpos : (0:ℚ) < ((∏ p ∈ P, p : ℕ) : ℚ) := by
    rw [Nat.cast_pos]
    exact Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have hterm : ∀ S ∈ P.powerset,
      0 ≤ cS P S *
        ((∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          - (∑ i : Fin n, ∑ j : Fin n, (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) := by
    intro S hS
    have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hdSpos : 0 < dS S := Finset.prod_pos (fun p hp => (hP p (hSsub hp)).1.pos)
    have hcS : 0 < cS P S := by
      unfold cS
      apply mul_pos
      · apply Finset.prod_pos
        intro p hp
        exact CC_pos p (hP p (hSsub hp)).2
      · apply Finset.prod_pos
        intro p hp
        exact BB_pos p (hP p ((Finset.mem_sdiff.mp hp).1)).2
    have hNsq : (∑ i : Fin n, ∑ j : Fin n,
          (if x i % dS S = x j % dS S then (1:ℚ) else 0))
        = ∑ r ∈ range (dS S), ((univ.filter (fun i : Fin n => x i % dS S = r)).card : ℚ)^2 :=
      N_eq_sqcount n x (dS S) hdSpos
    have hNsqz : (∑ i : Fin n, ∑ j : Fin n,
          (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))
        = ∑ r ∈ range (dS S), ((n / dS S + (if r < n % dS S then 1 else 0) : ℕ) : ℚ)^2 := by
      rw [N_eq_sqcount n (fun i : Fin n => (i:ℕ)) (dS S) hdSpos]
      apply Finset.sum_congr rfl
      intro r hr
      rw [z_counts n (dS S) r hdSpos (Finset.mem_range.mp hr)]
    have hsumc : ∑ r ∈ range (dS S),
        (univ.filter (fun i : Fin n => x i % dS S = r)).card = n :=
      sum_counts n x (dS S) hdSpos
    have hcomb := comb_ineq (dS S) n hdSpos
      (fun r => (univ.filter (fun i : Fin n => x i % dS S = r)).card) hsumc
    rw [hNsq, hNsqz]
    exact mul_nonneg (le_of_lt hcS) (by linarith [hcomb.1])
  have hSdiff : (∑ S ∈ P.powerset, cS P S *
          ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
      - (∑ S ∈ P.powerset, cS P S *
          ∑ i : Fin n, ∑ j : Fin n, (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))
      = ∑ S ∈ P.powerset, cS P S *
        ((∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          - (∑ i : Fin n, ∑ j : Fin n, (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  have hnonneg : 0 ≤ ∑ S ∈ P.powerset, cS P S *
        ((∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          - (∑ i : Fin n, ∑ j : Fin n, (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) :=
    Finset.sum_nonneg hterm
  have hle0 : (∑ S ∈ P.powerset, cS P S *
        ∑ i : Fin n, ∑ j : Fin n, (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))
      ≤ (∑ S ∈ P.powerset, cS P S *
        ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0)) := by
    linarith [hSdiff, hnonneg]
  have hiffS : ∀ S ∈ P.powerset,
      ((∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
        = (∑ i : Fin n, ∑ j : Fin n,
            (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0)))
      ↔ ∀ r < dS S, ∀ s < dS S,
          (univ.filter (fun i : Fin n => x i % dS S = r)).card
            ≤ (univ.filter (fun i : Fin n => x i % dS S = s)).card + 1 := by
    intro S hS
    have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hdSpos : 0 < dS S := Finset.prod_pos (fun p hp => (hP p (hSsub hp)).1.pos)
    have hNsq : (∑ i : Fin n, ∑ j : Fin n,
          (if x i % dS S = x j % dS S then (1:ℚ) else 0))
        = ∑ r ∈ range (dS S), ((univ.filter (fun i : Fin n => x i % dS S = r)).card : ℚ)^2 :=
      N_eq_sqcount n x (dS S) hdSpos
    have hNsqz : (∑ i : Fin n, ∑ j : Fin n,
          (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))
        = ∑ r ∈ range (dS S), ((n / dS S + (if r < n % dS S then 1 else 0) : ℕ) : ℚ)^2 := by
      rw [N_eq_sqcount n (fun i : Fin n => (i:ℕ)) (dS S) hdSpos]
      apply Finset.sum_congr rfl
      intro r hr
      rw [z_counts n (dS S) r hdSpos (Finset.mem_range.mp hr)]
    have hsumc : ∑ r ∈ range (dS S),
        (univ.filter (fun i : Fin n => x i % dS S = r)).card = n :=
      sum_counts n x (dS S) hdSpos
    have hcomb := comb_ineq (dS S) n hdSpos
      (fun r => (univ.filter (fun i : Fin n => x i % dS S = r)).card) hsumc
    rw [hNsq, hNsqz]
    constructor
    · intro hEq r hr s hs
      exact (hcomb.2.mp hEq) r (Finset.mem_range.mpr hr) s (Finset.mem_range.mpr hs)
    · intro hbal
      apply hcomb.2.mpr
      intro r hr s hs
      exact hbal r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs)
  constructor
  · have hWle := mul_le_mul_of_nonneg_left hle0 (le_of_lt hWpos)
    linarith [hWle]
  · constructor
    · intro hEq
      have hXZ : ((∏ p ∈ P, p : ℕ) : ℚ) *
            (∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          = ((∏ p ∈ P, p : ℕ) : ℚ) *
            (∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n,
                (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0)) := by
        linarith [hEq]
      have hWD : ((∏ p ∈ P, p : ℕ) : ℚ) *
          ((∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
            - (∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n,
                (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) = 0 := by
        rw [mul_sub, hXZ, sub_self]
      have hD : ((∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
            - (∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n,
                (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) = 0 := by
        rcases mul_eq_zero.mp hWD with h | h
        · exact absurd h (ne_of_gt hWpos)
        · exact h
      rw [hSdiff] at hD
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hD
      intro S hS
      have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
      have hcS : 0 < cS P S := by
        unfold cS
        apply mul_pos
        · apply Finset.prod_pos
          intro p hp
          exact CC_pos p (hP p (hSsub hp)).2
        · apply Finset.prod_pos
          intro p hp
          exact BB_pos p (hP p ((Finset.mem_sdiff.mp hp).1)).2
      have h0 := hall S hS
      have hz : ((∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          - (∑ i : Fin n, ∑ j : Fin n,
              (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (ne_of_gt hcS)
        · exact h
      have hNxNz : (∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          = (∑ i : Fin n, ∑ j : Fin n,
              (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0)) := by
        linarith
      exact (hiffS S hS).mp hNxNz
    · intro hcond
      have hbalanced : ∀ S ∈ P.powerset, ∀ r < dS S, ∀ s < dS S,
          (univ.filter (fun i : Fin n => x i % dS S = r)).card
            ≤ (univ.filter (fun i : Fin n => x i % dS S = s)).card + 1 := by
        intro S hS r hr s hs
        exact hcond S hS r hr s hs
      have hD : ((∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
            - (∑ S ∈ P.powerset, cS P S *
              ∑ i : Fin n, ∑ j : Fin n,
                (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0))) = 0 := by
        rw [hSdiff]
        apply Finset.sum_eq_zero
        intro S hS
        have h1 := (hiffS S hS).mpr (hbalanced S hS)
        rw [h1, sub_self, mul_zero]
      have hXZ : (∑ S ∈ P.powerset, cS P S *
            ∑ i : Fin n, ∑ j : Fin n, (if x i % dS S = x j % dS S then (1:ℚ) else 0))
          = (∑ S ∈ P.powerset, cS P S *
            ∑ i : Fin n, ∑ j : Fin n,
              (if (i:ℕ) % dS S = (j:ℕ) % dS S then (1:ℚ) else 0)) := by
        linarith [hSdiff, hD]
      rw [hXZ]