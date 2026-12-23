import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

def hitXSet (n W r : ℕ) : Finset ℕ :=
  (Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
    x % W = r ∧ ∃ p₁ p₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧
      n < p₁ ^ 3 ∧ p₁ ^ 5 ≤ n ^ 2 ∧ x = p₁ * p₂

def highXSet (n W r : ℕ) : Finset ℕ :=
  (Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
    x % W = r ∧ ∃ p₁ p₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧
      n ^ 2 < p₁ ^ 5 ∧ x = p₁ * p₂

def primeRange (n : ℕ) (α β : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun p =>
    Nat.Prime p ∧ (n : ℝ) ^ α < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) ^ β

def hitPrimeSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun p => Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2

def highPrimeSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun p => Nat.Prime p ∧ n ^ 2 < p ^ 5 ∧ 2 * p ^ 2 < n

def primeFiber (n W r p₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁))).filter fun p₂ =>
    Nat.Prime p₂ ∧ p₁ < p₂ ∧ (p₁ * p₂) % W = r

def primeAPCount (a b W s : ℕ) : ℕ :=
  ((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p % W = s).card

def thetaAPCount (y W s : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % W = s), Real.log (p : ℝ)

def weightedPrimeSum (n : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, 1 / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))

def mertensIntegral (α β : ℝ) : ℝ :=
  Real.log ((β * (1 - α)) / (α * (1 - β)))

def PrimeAPBound (M W : ℕ) (δAP : ℝ) : Prop :=
  ∀ a b s : ℕ, M ≤ a → 2 * a ≤ b → b ≤ 2 * a + 1 → s < W → Nat.Coprime s W →
    |(primeAPCount a b W s : ℝ) -
        ((b : ℝ) - (a : ℝ)) / ((W.totient : ℝ) * Real.log (b : ℝ))| ≤
      δAP * (((b : ℝ) - (a : ℝ)) / ((W.totient : ℝ) * Real.log (b : ℝ)))

def WeightedMertensBound (n : ℕ) (α β δM : ℝ) : Prop :=
  |weightedPrimeSum n (primeRange n α β) - mertensIntegral α β / Real.log (n : ℝ)| ≤
    δM / Real.log (n : ℝ)

/-! ### Exact semiprime factorization and fiber decomposition -/

lemma unique_semiprime_factorization {p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hp : p₁ < p₂) (hq : q₁ < q₂) (heq : p₁ * p₂ = q₁ * q₂) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  have hdvd : p₁ ∣ q₁ * q₂ := ⟨p₂, heq.symm⟩
  rcases hp₁.dvd_mul.mp hdvd with h1 | h2
  · have h1' : p₁ = q₁ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₁).mp h1
    subst h1'
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp₁.pos heq⟩
  · have h2' : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp h2
    subst h2'
    have hmul : p₁ * p₂ = p₁ * q₁ := by
      rw [heq, mul_comm]
    have h3 : p₂ = q₁ := Nat.eq_of_mul_eq_mul_left hp₁.pos hmul
    omega

lemma mem_Ico_mul_iff_mem_Ioc {n p₁ p₂ : ℕ}
    (hn_even : Even n) (hn : 2 ≤ n) (hp₁ : 1 ≤ p₁) :
    p₁ * p₂ ∈ Finset.Ico ((n + 3) / 4) (n / 2) ↔
      p₂ ∈ Finset.Ioc ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁)) := by
  rcases hn_even with ⟨m, rfl⟩
  simp only [Finset.mem_Ico, Finset.mem_Ioc]
  have h4 : 0 < 4 * p₁ := by omega
  have h2 : 0 < 2 * p₁ := by omega
  rw [Nat.div_lt_iff_lt_mul h4, Nat.le_div_iff_mul_le h2]
  have hlo : (m + m + 3) / 4 ≤ p₁ * p₂ ↔ m + m - 1 < p₂ * (4 * p₁) := by
    have hmul : p₂ * (4 * p₁) = 4 * (p₁ * p₂) := by ring
    rw [hmul]
    omega
  have hhi : p₁ * p₂ < (m + m) / 2 ↔ p₂ * (2 * p₁) ≤ m + m - 1 := by
    have hmul : p₂ * (2 * p₁) = 2 * (p₁ * p₂) := by ring
    rw [hmul]
    omega
  exact and_congr hlo hhi

private def semiprimeSet (n W r : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
    x % W = r ∧ ∃ p₁ ∈ P, ∃ p₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ x = p₁ * p₂

private lemma semiprimeSet_eq_biUnion {n W r : ℕ} {P : Finset ℕ}
    (hn_even : Even n) (hn : 2 ≤ n) (hP : ∀ p ∈ P, Nat.Prime p) :
    semiprimeSet n W r P =
      P.biUnion fun p₁ => (primeFiber n W r p₁).image fun p₂ => p₁ * p₂ := by
  ext x
  simp only [semiprimeSet, primeFiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨hxI, hxW, p₁, hp₁P, p₂, hp₁, hp₂, hlt, rfl⟩
    refine ⟨p₁, hp₁P, p₂, ⟨?_, hp₂, hlt, hxW⟩, rfl⟩
    exact (mem_Ico_mul_iff_mem_Ioc hn_even hn hp₁.one_le).mp hxI
  · rintro ⟨p₁, hp₁P, p₂, ⟨hp₂I, hp₂, hlt, hxW⟩, rfl⟩
    have hp₁ := hP p₁ hp₁P
    refine ⟨(mem_Ico_mul_iff_mem_Ioc hn_even hn hp₁.one_le).mpr hp₂I, hxW,
      p₁, hp₁P, p₂, hp₁, hp₂, hlt, rfl⟩

private lemma semiprimeSet_card_eq_sum {n W r : ℕ} {P : Finset ℕ}
    (hn_even : Even n) (hn : 2 ≤ n) (hP : ∀ p ∈ P, Nat.Prime p) :
    (semiprimeSet n W r P).card = ∑ p₁ ∈ P, (primeFiber n W r p₁).card := by
  rw [semiprimeSet_eq_biUnion hn_even hn hP, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p₁ hp₁P => ?_
    refine Finset.card_image_of_injective _ ?_
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (hP p₁ hp₁P).pos hab
  · intro p₁ hp₁P q₁ hq₁P hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p₂, hp₂F, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨q₂, hq₂F, heq⟩
    have hp₂ := (Finset.mem_filter.mp hp₂F).2
    have hq₂ := (Finset.mem_filter.mp hq₂F).2
    have hun := unique_semiprime_factorization
      (hP p₁ hp₁P) (hP q₁ hq₁P) hq₂.1 hp₂.2.1 hq₂.2.1 heq.symm
    exact hne hun.1

private lemma lt_n_and_two_sq_lt_of_semiprime {n p₁ p₂ : ℕ}
    (hn_even : Even n) (hp₁ : 0 < p₁) (hlt : p₁ < p₂) (hbound : p₁ * p₂ < n / 2) :
    p₁ < n ∧ 2 * p₁ ^ 2 < n := by
  rcases hn_even with ⟨m, rfl⟩
  have h1 : p₁ * p₁ < p₁ * p₂ := Nat.mul_lt_mul_of_pos_left hlt hp₁
  have h2 : p₁ ^ 2 < m := by
    have : (m + m) / 2 = m := by omega
    rw [sq]
    omega
  have h3 : 2 * p₁ ^ 2 < m + m := by omega
  have h4 : p₁ ≤ p₁ ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self p₁
  exact ⟨by omega, h3⟩

private lemma hitXSet_eq_semiprimeSet {n W r : ℕ} (hn_even : Even n) :
    hitXSet n W r = semiprimeSet n W r (hitPrimeSet n) := by
  ext x
  simp only [hitXSet, semiprimeSet, hitPrimeSet, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hxW, p₁, p₂, hp₁, hp₂, hlt, h3, h5, rfl⟩
    have hlt_n := (lt_n_and_two_sq_lt_of_semiprime hn_even hp₁.pos hlt hhi).1
    exact ⟨⟨hlo, hhi⟩, hxW, p₁, ⟨hlt_n, hp₁, h3, h5⟩, p₂, hp₁, hp₂, hlt, rfl⟩
  · rintro ⟨⟨hlo, hhi⟩, hxW, p₁, ⟨_, _, h3, h5⟩, p₂, hp₁, hp₂, hlt, rfl⟩
    exact ⟨⟨hlo, hhi⟩, hxW, p₁, p₂, hp₁, hp₂, hlt, h3, h5, rfl⟩

private lemma highXSet_eq_semiprimeSet {n W r : ℕ} (hn_even : Even n) :
    highXSet n W r = semiprimeSet n W r (highPrimeSet n) := by
  ext x
  simp only [highXSet, semiprimeSet, highPrimeSet, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hxW, p₁, p₂, hp₁, hp₂, hlt, h5, rfl⟩
    have hbounds := lt_n_and_two_sq_lt_of_semiprime hn_even hp₁.pos hlt hhi
    exact ⟨⟨hlo, hhi⟩, hxW, p₁, ⟨hbounds.1, hp₁, h5, hbounds.2⟩, p₂, hp₁, hp₂, hlt, rfl⟩
  · rintro ⟨⟨hlo, hhi⟩, hxW, p₁, ⟨_, _, h5, _⟩, p₂, hp₁, hp₂, hlt, rfl⟩
    exact ⟨⟨hlo, hhi⟩, hxW, p₁, p₂, hp₁, hp₂, hlt, h5, rfl⟩

lemma hitXSet_card_eq_sum {n W r : ℕ} (hn_even : Even n) (hn : 2 ≤ n) :
    (hitXSet n W r).card = ∑ p₁ ∈ hitPrimeSet n, (primeFiber n W r p₁).card := by
  rw [hitXSet_eq_semiprimeSet hn_even]
  exact semiprimeSet_card_eq_sum hn_even hn fun p hp => (Finset.mem_filter.mp hp).2.1

lemma highXSet_card_eq_sum {n W r : ℕ} (hn_even : Even n) (hn : 2 ≤ n) :
    (highXSet n W r).card = ∑ p₁ ∈ highPrimeSet n, (primeFiber n W r p₁).card := by
  rw [highXSet_eq_semiprimeSet hn_even]
  exact semiprimeSet_card_eq_sum hn_even hn fun p hp => (Finset.mem_filter.mp hp).2.1

/-! ### Prime range equivalences -/

private lemma rpow_one_third_lt_iff {n p : ℕ} :
    (n : ℝ) ^ ((1 : ℝ) / 3) < (p : ℝ) ↔ n < p ^ 3 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hn0 _
  rw [← pow_lt_pow_iff_left₀ hr0 hp0 (by norm_num : (3 : ℕ) ≠ 0)]
  have hpow : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  rw [hpow]
  exact_mod_cast Iff.rfl

private lemma le_rpow_two_fifths_iff {n p : ℕ} :
    (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ↔ p ^ 5 ≤ n ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg hn0 _
  rw [← pow_le_pow_iff_left₀ hp0 hr0 (by norm_num : (5 : ℕ) ≠ 0)]
  have hpow : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  rw [hpow]
  exact_mod_cast Iff.rfl

private lemma rpow_two_fifths_lt_iff {n p : ℕ} :
    (n : ℝ) ^ ((2 : ℝ) / 5) < (p : ℝ) ↔ n ^ 2 < p ^ 5 := by
  rw [← not_le, ← not_le, le_rpow_two_fifths_iff]

lemma hitPrimeSet_eq_primeRange (n : ℕ) :
    hitPrimeSet n = primeRange n (1 / 3) (2 / 5) := by
  ext p
  simp only [hitPrimeSet, primeRange, Finset.mem_filter, rpow_one_third_lt_iff,
    le_rpow_two_fifths_iff]

lemma primeRange_eq_Ioc_filter_prime {n : ℕ} {α β : ℝ}
    (hn : 2 ≤ n) (hβ : β < 1) :
    primeRange n α β =
      (Finset.Ioc ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ β⌋₊).filter Nat.Prime := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα0 : (0 : ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn0 α
  have hβ0 : (0 : ℝ) ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn0 β
  ext p
  simp only [primeRange, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  rw [Nat.floor_lt hα0, Nat.le_floor_iff hβ0]
  constructor
  · rintro ⟨_, hp, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hpnR : (p : ℝ) < (n : ℝ) := by
      calc (p : ℝ) ≤ (n : ℝ) ^ β := h2
        _ < (n : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn1 hβ
        _ = (n : ℝ) := Real.rpow_one (n : ℝ)
    exact ⟨by exact_mod_cast hpnR, hp, h1, h2⟩

/-! ### Residue inversion and fiber-to-AP reduction -/

lemma exists_coprime_mul_mod_eq {W r p₁ : ℕ}
    (hW : 1 ≤ W) (hr : r < W) (hcr : Nat.Coprime r W) (hcp : Nat.Coprime p₁ W) :
    ∃ s < W, Nat.Coprime s W ∧ ∀ p₂ : ℕ, (p₁ * p₂) % W = r ↔ p₂ % W = s := by
  have : NeZero W := ⟨by omega⟩
  let u : (ZMod W)ˣ := ZMod.unitOfCoprime p₁ hcp
  let v : (ZMod W)ˣ := ZMod.unitOfCoprime r hcr
  let s : ℕ := ((u⁻¹ * v : (ZMod W)ˣ) : ZMod W).val
  have hsW : s < W := ZMod.val_lt _
  have hs_cast : (s : ZMod W) = ((u⁻¹ * v : (ZMod W)ˣ) : ZMod W) := ZMod.natCast_zmod_val _
  have hcs : Nat.Coprime s W := by
    rw [← ZMod.isUnit_iff_coprime, hs_cast]
    exact Units.isUnit _
  refine ⟨s, hsW, hcs, fun p₂ => ?_⟩
  have hmod_r : (p₁ * p₂) % W = r ↔ ((p₁ * p₂ : ℕ) : ZMod W) = (r : ZMod W) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  have hmod_s : p₂ % W = s ↔ (p₂ : ZMod W) = (s : ZMod W) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hsW]
  rw [hmod_r, hmod_s, hs_cast, Nat.cast_mul]
  have hu : (p₁ : ZMod W) = (u : ZMod W) := (ZMod.coe_unitOfCoprime p₁ hcp).symm
  have hv : (r : ZMod W) = (v : ZMod W) := (ZMod.coe_unitOfCoprime r hcr).symm
  rw [hu, hv, Units.val_mul]
  constructor
  · intro h
    calc (p₂ : ZMod W) = ((u⁻¹ : (ZMod W)ˣ) : ZMod W) * ((u : ZMod W) * (p₂ : ZMod W)) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((u⁻¹ : (ZMod W)ˣ) : ZMod W) * (v : ZMod W) := by rw [h]
  · intro h
    calc (u : ZMod W) * (p₂ : ZMod W)
        = (u : ZMod W) * (((u⁻¹ : (ZMod W)ˣ) : ZMod W) * (v : ZMod W)) := by rw [h]
      _ = (v : ZMod W) := by
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

lemma primeFiber_card_eq_primeAPCount {n W r p₁ : ℕ}
    (hW : 1 ≤ W) (hr : r < W) (hcr : Nat.Coprime r W) (hcp : Nat.Coprime p₁ W)
    (hp₁ : 1 ≤ p₁) (hsq : 4 * p₁ ^ 2 < n) :
    ∃ s < W, Nat.Coprime s W ∧
      (primeFiber n W r p₁).card =
        primeAPCount ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁)) W s := by
  obtain ⟨s, hsW, hcs, hiff⟩ := exists_coprime_mul_mod_eq hW hr hcr hcp
  refine ⟨s, hsW, hcs, ?_⟩
  unfold primeFiber primeAPCount
  congr 1
  ext p₂
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have hle : p₁ ≤ (n - 1) / (4 * p₁) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * p₁)]
    have hmul : p₁ * (4 * p₁) = 4 * p₁ ^ 2 := by ring
    omega
  constructor
  · rintro ⟨hI, hp₂, _, hmod⟩
    exact ⟨hI, hp₂, (hiff p₂).mp hmod⟩
  · rintro ⟨hI, hp₂, hmod⟩
    exact ⟨hI, hp₂, lt_of_le_of_lt hle hI.1, (hiff p₂).mpr hmod⟩

lemma primeFiber_card_le_primeAPCount {n W r p₁ : ℕ}
    (hW : 1 ≤ W) (hr : r < W) (hcr : Nat.Coprime r W) (hcp : Nat.Coprime p₁ W) :
    ∃ s < W, Nat.Coprime s W ∧
      (primeFiber n W r p₁).card ≤
        primeAPCount ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁)) W s := by
  obtain ⟨s, hsW, hcs, hiff⟩ := exists_coprime_mul_mod_eq hW hr hcr hcp
  refine ⟨s, hsW, hcs, ?_⟩
  unfold primeFiber primeAPCount
  refine Finset.card_le_card ?_
  intro p₂ hp₂
  simp only [Finset.mem_filter] at hp₂ ⊢
  exact ⟨hp₂.1, hp₂.2.1, (hiff p₂).mp hp₂.2.2.2⟩

/-! ### Deriving dyadic prime AP bounds from thetaAP bounds -/

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith only [h]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have hexp : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp]
    nlinarith only [h2]
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)]
  exact h4

private lemma log_three_lt_two : Real.log 3 < 2 := by
  have h : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith only [h, log_four_lt_two]

private lemma thetaAPCount_sub_eq {a b W s : ℕ} (hab : a ≤ b) :
    thetaAPCount b W s - thetaAPCount a W s =
      ∑ p ∈ (Finset.Ioc a b).filter (fun p => Nat.Prime p ∧ p % W = s), Real.log (p : ℝ) := by
  unfold thetaAPCount
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  rw [hunion, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  ring

lemma primeAP_of_thetaAP {M W : ℕ} {δθ : ℝ}
    (hM : 2 ≤ M) (hW : 1 ≤ W) (hδθ : 0 ≤ δθ)
    (htheta : ∀ y s : ℕ, M ≤ y → s < W → Nat.Coprime s W →
      |thetaAPCount y W s - (y : ℝ) / (W.totient : ℝ)| ≤
        δθ * ((y : ℝ) / (W.totient : ℝ))) :
    PrimeAPBound M W (4 * δθ + (1 + 4 * δθ) * (2 / Real.log (M : ℝ))) := by
  intro a b s ha h2a hb hs hcs
  have ha2 : 2 ≤ a := le_trans hM ha
  have hab : a ≤ b := by omega
  have hbM : M ≤ b := le_trans ha hab
  have hφ : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have haR : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
  have hMR : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos haR
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hMR
  have hdiff_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : a < b := by omega
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast this
    linarith only [hlt]
  set Δ : ℝ := ((b : ℝ) - (a : ℝ)) / (W.totient : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hdiff_pos hφ
  set T : ℝ := thetaAPCount b W s - thetaAPCount a W s
  have hT_err : |T - Δ| ≤ 4 * δθ * Δ := by
    have h1 := htheta b s hbM hs hcs
    have h2 := htheta a s ha hs hcs
    have hsub : T - Δ =
        (thetaAPCount b W s - (b : ℝ) / (W.totient : ℝ)) -
          (thetaAPCount a W s - (a : ℝ) / (W.totient : ℝ)) := by
      dsimp only [T, Δ]; ring
    have hba : (b : ℝ) + (a : ℝ) ≤ 4 * ((b : ℝ) - (a : ℝ)) := by
      have hnat : b + a ≤ 4 * (b - a) := by omega
      have hcast : ((b + a : ℕ) : ℝ) ≤ ((4 * (b - a) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab] at hcast
      push_cast at hcast
      linarith only [hcast]
    calc |T - Δ|
        ≤ |thetaAPCount b W s - (b : ℝ) / (W.totient : ℝ)| +
            |thetaAPCount a W s - (a : ℝ) / (W.totient : ℝ)| := by
          rw [hsub]; exact abs_sub _ _
      _ ≤ δθ * ((b : ℝ) / (W.totient : ℝ)) + δθ * ((a : ℝ) / (W.totient : ℝ)) := by
          exact add_le_add h1 h2
      _ = δθ * (((b : ℝ) + (a : ℝ)) / (W.totient : ℝ)) := by ring
      _ ≤ δθ * ((4 * ((b : ℝ) - (a : ℝ))) / (W.totient : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hba hφ.le) hδθ
      _ = 4 * δθ * Δ := by dsimp only [Δ]; ring
  set S : Finset ℕ := (Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p % W = s
  have hT_sum : T = ∑ p ∈ S, Real.log (p : ℝ) := thetaAPCount_sub_eq hab
  have hT_lo : (S.card : ℝ) * Real.log (a : ℝ) ≤ T := by
    rw [hT_sum]
    calc (S.card : ℝ) * Real.log (a : ℝ)
        = ∑ _p ∈ S, Real.log (a : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hpI)
  have hT_hi : T ≤ (S.card : ℝ) * Real.log (b : ℝ) := by
    rw [hT_sum]
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, Real.log (b : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          have hppos : (0 : ℝ) < (p : ℝ) := by
            have := (Finset.mem_filter.mp hp).2.1.pos
            exact_mod_cast this
          exact Real.log_le_log hppos (by exact_mod_cast hpI)
      _ = (S.card : ℝ) * Real.log (b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmain_eq : ((b : ℝ) - (a : ℝ)) / ((W.totient : ℝ) * Real.log (b : ℝ)) =
      Δ / Real.log (b : ℝ) := by
    dsimp only [Δ]; rw [div_div]
  rw [hmain_eq]
  have hmain_pos : 0 < Δ / Real.log (b : ℝ) := div_pos hΔ_pos hlogb
  have hlog_ratio : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 1 + 2 / Real.log (M : ℝ) := by
    have hb3a : (b : ℝ) ≤ 3 * (a : ℝ) := by
      have hnat : b ≤ 3 * a := by omega
      exact_mod_cast hnat
    have hlb : Real.log (b : ℝ) ≤ Real.log 3 + Real.log (a : ℝ) := by
      calc Real.log (b : ℝ) ≤ Real.log (3 * (a : ℝ)) :=
            Real.log_le_log (by positivity) hb3a
        _ = Real.log 3 + Real.log (a : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
    have hlogMa : Real.log (M : ℝ) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast ha)
    have hdiv : 2 / Real.log (a : ℝ) ≤ 2 / Real.log (M : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hlogM hlogMa
    have hstep : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 1 + Real.log 3 / Real.log (a : ℝ) := by
      rw [div_le_iff₀ hloga]
      have : (1 + Real.log 3 / Real.log (a : ℝ)) * Real.log (a : ℝ) =
          Real.log (a : ℝ) + Real.log 3 := by field_simp [hloga.ne']
      linarith only [hlb, this]
    have h32 : Real.log 3 / Real.log (a : ℝ) ≤ 2 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_right log_three_lt_two.le hloga.le
    linarith only [hstep, h32, hdiv]
  have hT_bounds := abs_sub_le_iff.mp hT_err
  set err : ℝ := 4 * δθ + (1 + 4 * δθ) * (2 / Real.log (M : ℝ))
  have herr_ge : 4 * δθ ≤ err := by
    dsimp only [err]
    have hpos : 0 ≤ (1 + 4 * δθ) * (2 / Real.log (M : ℝ)) := by positivity
    linarith only [hpos]
  rw [abs_sub_le_iff]
  constructor
  · have hScard : (primeAPCount a b W s : ℝ) ≤ T / Real.log (a : ℝ) := by
      rw [le_div_iff₀ hloga]
      exact hT_lo
    have hT_up : T ≤ (1 + 4 * δθ) * Δ := by linarith only [hT_bounds.1]
    have hup : (primeAPCount a b W s : ℝ) ≤ (1 + err) * (Δ / Real.log (b : ℝ)) := by
      calc (primeAPCount a b W s : ℝ) ≤ T / Real.log (a : ℝ) := hScard
        _ ≤ ((1 + 4 * δθ) * Δ) / Real.log (a : ℝ) :=
            div_le_div_of_nonneg_right hT_up hloga.le
        _ = (1 + 4 * δθ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) * (Δ / Real.log (b : ℝ)) := by
            field_simp [hloga.ne', hlogb.ne']
        _ ≤ (1 + 4 * δθ) * (1 + 2 / Real.log (M : ℝ)) * (Δ / Real.log (b : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hmain_pos.le
            exact mul_le_mul_of_nonneg_left hlog_ratio (by linarith only [hδθ])
        _ = (1 + err) * (Δ / Real.log (b : ℝ)) := by dsimp only [err]; ring
    linarith only [hup]
  · have hScard : T / Real.log (b : ℝ) ≤ (primeAPCount a b W s : ℝ) := by
      rw [div_le_iff₀ hlogb]
      exact hT_hi
    have hT_dn : (1 - 4 * δθ) * Δ ≤ T := by linarith only [hT_bounds.2]
    have hdn : (1 - err) * (Δ / Real.log (b : ℝ)) ≤ (primeAPCount a b W s : ℝ) := by
      calc (1 - err) * (Δ / Real.log (b : ℝ))
          ≤ (1 - 4 * δθ) * (Δ / Real.log (b : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hmain_pos.le
            linarith only [herr_ge]
        _ = ((1 - 4 * δθ) * Δ) / Real.log (b : ℝ) := by ring
        _ ≤ T / Real.log (b : ℝ) := div_le_div_of_nonneg_right hT_dn hlogb.le
        _ ≤ (primeAPCount a b W s : ℝ) := hScard
    linarith only [hdn]

/-! ### Mertens integral identities and bounds -/

lemma mertensIntegral_nonneg {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    0 ≤ mertensIntegral α β := by
  unfold mertensIntegral
  refine Real.log_nonneg ?_
  have hden : 0 < α * (1 - β) := mul_pos hα (by linarith only [hβ])
  rw [one_le_div hden]
  nlinarith only [hαβ]

lemma mertensIntegral_add {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    mertensIntegral α β + mertensIntegral β γ = mertensIntegral α γ := by
  unfold mertensIntegral
  have h1 : (β * (1 - α)) / (α * (1 - β)) ≠ 0 := by
    have hnum : 0 < β * (1 - α) := mul_pos hβ0 (by linarith only [hα1])
    have hden : 0 < α * (1 - β) := mul_pos hα0 (by linarith only [hβ1])
    exact (div_pos hnum hden).ne'
  have h2 : (γ * (1 - β)) / (β * (1 - γ)) ≠ 0 := by
    have hnum : 0 < γ * (1 - β) := mul_pos hγ0 (by linarith only [hβ1])
    have hden : 0 < β * (1 - γ) := mul_pos hβ0 (by linarith only [hγ1])
    exact (div_pos hnum hden).ne'
  rw [← Real.log_mul h1 h2]
  congr 1
  have hβne : β ≠ 0 := hβ0.ne'
  have h1βne : 1 - β ≠ 0 := by linarith only [hβ1]
  have hαne : α ≠ 0 := hα0.ne'
  have h1γne : 1 - γ ≠ 0 := by linarith only [hγ1]
  field_simp [hβne, h1βne, hαne, h1γne]

lemma mertensIntegral_one_third_two_fifths :
    mertensIntegral (1 / 3) (2 / 5) = Real.log (4 / 3) := by
  unfold mertensIntegral
  norm_num

lemma mertensIntegral_two_fifths_half :
    mertensIntegral (2 / 5) (1 / 2) = Real.log (3 / 2) := by
  unfold mertensIntegral
  norm_num

lemma mertensIntegral_half_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    mertensIntegral β (1 / 2) = Real.log ((1 - β) / β) := by
  unfold mertensIntegral
  congr 1
  have hβne : β ≠ 0 := hβ0.ne'
  have h1βne : 1 - β ≠ 0 := by linarith only [hβ1]
  field_simp [hβne, h1βne]
  ring

lemma mertensIntegral_half_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    mertensIntegral β (1 / 2) ≤ (1 - 2 * β) / β := by
  rw [mertensIntegral_half_eq hβ0 hβ1]
  have hpos : 0 < (1 - β) / β := div_pos (by linarith only [hβ1]) hβ0
  calc Real.log ((1 - β) / β) ≤ (1 - β) / β - 1 := Real.log_le_sub_one_of_pos hpos
    _ = (1 - 2 * β) / β := by field_simp [hβ0.ne']; ring

/-! ### Per-fiber comparison between dyadic AP main term and weighted Mertens term -/

private lemma div_four_two_bounds (m p₁ : ℕ) :
    2 * (m / (4 * p₁)) ≤ m / (2 * p₁) ∧ m / (2 * p₁) ≤ 2 * (m / (4 * p₁)) + 1 := by
  have hdiv : m / (4 * p₁) = (m / (2 * p₁)) / 2 := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ring
  rw [hdiv]
  omega

private lemma lower_endpoint_ge_M {n M p₁ : ℕ}
    (hn : 1 ≤ n) (hp₁ : 1 ≤ p₁) (hM : 8 * M ^ 2 ≤ n) (h2p : 2 * p₁ ^ 2 < n) :
    M ≤ (n - 1) / (4 * p₁) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * p₁)]
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  · have hsq : (M * (4 * p₁)) ^ 2 < n ^ 2 := by
      calc (M * (4 * p₁)) ^ 2 = 8 * (2 * p₁ ^ 2) * M ^ 2 := by ring
        _ < 8 * n * M ^ 2 := by
            have h1 : 8 * (2 * p₁ ^ 2) < 8 * n := Nat.mul_lt_mul_of_pos_left h2p (by omega)
            exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (8 * M ^ 2) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hM
        _ = n ^ 2 := by ring
    have hlt : M * (4 * p₁) < n := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_left hge 2
      omega
    omega

private lemma prime_gt_W_of_cube {n W p₁ : ℕ}
    (hW3 : W ^ 3 ≤ n) (h3 : n < p₁ ^ 3) : W < p₁ := by
  by_contra hle
  push Not at hle
  have := Nat.pow_le_pow_left hle 3
  omega

private lemma prime_gt_W_of_fifth {n W p₁ : ℕ}
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (h5 : n ^ 2 < p₁ ^ 5) : W < p₁ := by
  by_contra hle
  push Not at hle
  have h1 : p₁ ^ 5 ≤ W ^ 5 := Nat.pow_le_pow_left hle 5
  have h2 : W ^ 5 ≤ W ^ 6 := by
    have : W ^ 5 * 1 ≤ W ^ 5 * W := Nat.mul_le_mul_left (W ^ 5) hW
    simpa [pow_succ] using this
  have h3 : W ^ 6 ≤ n ^ 2 := by
    have : (W ^ 3) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hW3 2
    simpa [← pow_mul] using this
  omega

private lemma hit_four_sq_lt {n p₁ : ℕ}
    (hn : 1024 ≤ n) (hp₁ : Nat.Prime p₁) (h5 : p₁ ^ 5 ≤ n ^ 2) :
    4 * p₁ ^ 2 < n := by
  have hle : (4 * p₁ ^ 2) ^ 5 ≤ n ^ 5 := by
    calc (4 * p₁ ^ 2) ^ 5 = 1024 * (p₁ ^ 5) ^ 2 := by ring
      _ ≤ 1024 * (n ^ 2) ^ 2 := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left h5 2)
      _ = 1024 * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) hn
      _ = n ^ 5 := by ring
  have h4le : 4 * p₁ ^ 2 ≤ n := by
    by_contra hgt
    push Not at hgt
    have := Nat.pow_lt_pow_left hgt (by norm_num : 5 ≠ 0)
    omega
  rcases lt_or_eq_of_le h4le with hlt | heq
  · exact hlt
  · exfalso
    have hpow : (4 * p₁ ^ 2) ^ 5 = n ^ 5 := by rw [heq]
    have hn1024 : n = 1024 := by
      have h1 : 1024 * (p₁ ^ 5) ^ 2 ≤ 1024 * n ^ 4 := by
        calc 1024 * (p₁ ^ 5) ^ 2 ≤ 1024 * (n ^ 2) ^ 2 :=
              Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left h5 2)
          _ = 1024 * n ^ 4 := by ring
      have h2 : 1024 * (p₁ ^ 5) ^ 2 = n * n ^ 4 := by
        calc 1024 * (p₁ ^ 5) ^ 2 = (4 * p₁ ^ 2) ^ 5 := by ring
          _ = n ^ 5 := hpow
          _ = n * n ^ 4 := by ring
      have hn4pos : 0 < n ^ 4 := by positivity
      have h3 : n * n ^ 4 ≤ 1024 * n ^ 4 := by omega
      have h4 : n ≤ 1024 := Nat.le_of_mul_le_mul_right h3 hn4pos
      omega
    have hsq16 : p₁ ^ 2 = 256 := by omega
    have hp16 : p₁ = 16 := by nlinarith only [hsq16]
    subst hp16
    exact absurd hp₁ (by decide)

private lemma mainAB_comparison {n W M p₁ : ℕ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hM2 : 2 ≤ M) (hp₁ : 2 ≤ p₁)
    (h2p : 2 * p₁ ^ 2 < n) (hlogn : 8 ≤ Real.log (n : ℝ))
    (haM : M ≤ (n - 1) / (4 * p₁)) :
    let a := (n - 1) / (4 * p₁)
    let b := (n - 1) / (2 * p₁)
    let mainAB := ((b : ℝ) - (a : ℝ)) / ((W.totient : ℝ) * Real.log (b : ℝ))
    let mainNP := (n : ℝ) / (4 * (p₁ : ℝ) * (W.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))
    let η₁ := 1 / (2 * (M : ℝ))
    let η₂ := 8 / Real.log (n : ℝ)
    (1 - η₁) * mainNP ≤ mainAB ∧ mainAB ≤ (1 + η₁) * (1 + η₂) * mainNP := by
  intro a b mainAB mainNP η₁ η₂
  have hφ : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hpR : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 0 < p₁ by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hab := div_four_two_bounds (n - 1) p₁
  have ha2 : 2 ≤ a := le_trans hM2 haM
  have hb4 : 4 ≤ b := by omega
  set y : ℝ := (n : ℝ) / (4 * (p₁ : ℝ))
  have hay : (a : ℝ) ≤ y := by
    have h1 : a * (4 * p₁) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (4 * p₁)
    have h2 : (a : ℝ) * (4 * (p₁ : ℝ)) ≤ (n : ℝ) := by
      have : a * (4 * p₁) ≤ n := by omega
      exact_mod_cast this
    exact (le_div_iff₀ (by positivity)).mpr h2
  have hMy : (M : ℝ) ≤ y := le_trans (by exact_mod_cast haM) hay
  have hy_pos : 0 < y := lt_of_lt_of_le hMR hMy
  have hba_lo : y - 1 / 2 ≤ (b : ℝ) - (a : ℝ) := by
    have hrem : n - 1 < 2 * p₁ * (b + 1) := by
      have h := Nat.lt_mul_div_succ (n - 1) (by omega : 0 < 2 * p₁)
      exact h
    have hn_le : n ≤ 2 * p₁ * (b + 1) := by omega
    have hn_leR : (n : ℝ) ≤ 2 * (p₁ : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hn_le
    have hy_le : y ≤ ((b : ℝ) + 1) / 2 := by
      dsimp only [y]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn_leR]
    have h2abR : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.1
    linarith only [hy_le, h2abR]
  have hba_hi : (b : ℝ) - (a : ℝ) ≤ y + 1 / 2 := by
    have hbmul : b * (2 * p₁) ≤ n := by
      have hle : b * (2 * p₁) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (2 * p₁)
      omega
    have hb_leR : (b : ℝ) * (2 * (p₁ : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hbmul
    have hb_le : (b : ℝ) / 2 ≤ y := by
      dsimp only [y]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hb_leR]
    have hb2aR : (b : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hab.2
    linarith only [hb_le, hb2aR]
  have hdiff_lo : (1 - η₁) * y ≤ (b : ℝ) - (a : ℝ) := by
    have h1 : 1 / 2 ≤ η₁ * y := by
      dsimp only [η₁]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hMy]
    linarith only [hba_lo, h1]
  have hdiff_hi : (b : ℝ) - (a : ℝ) ≤ (1 + η₁) * y := by
    have h1 : 1 / 2 ≤ η₁ * y := by
      dsimp only [η₁]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hMy]
    linarith only [hba_hi, h1]
  set Lp : ℝ := Real.log ((n : ℝ) / (p₁ : ℝ))
  have hLp_lo : Real.log (n : ℝ) / 2 < Lp := by
    have hsq : (n : ℝ) < ((n : ℝ) / (p₁ : ℝ)) ^ 2 := by
      have hp2 : (p₁ : ℝ) ^ 2 < (n : ℝ) := by
        have : p₁ ^ 2 < n := by omega
        exact_mod_cast this
      rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < (p₁ : ℝ) ^ 2)]
      nlinarith only [hnR, hp2]
    have hlog := Real.log_lt_log hnR hsq
    rw [Real.log_pow] at hlog
    push_cast at hlog
    dsimp only [Lp]
    linarith only [hlog]
  have hLp_gt4 : 4 < Lp := by linarith only [hLp_lo, hlogn]
  have hLp_pos : 0 < Lp := by linarith only [hLp_gt4]
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hlogb_le : Real.log (b : ℝ) ≤ Lp := by
    have hb_le_np : (b : ℝ) ≤ (n : ℝ) / (p₁ : ℝ) := by
      have hbmul : b * p₁ ≤ n := by
        have hle : b * (2 * p₁) ≤ n :=
          le_trans (Nat.div_mul_le_self (n - 1) (2 * p₁)) (Nat.sub_le n 1)
        have hle2 : b * p₁ ≤ b * (2 * p₁) := Nat.mul_le_mul_left b (by omega)
        exact le_trans hle2 hle
      exact (le_div_iff₀ hpR).mpr (by exact_mod_cast hbmul)
    exact Real.log_le_log (by positivity) hb_le_np
  have hlogb_ge : Lp - 2 < Real.log (b : ℝ) := by
    have hy_le_b : y ≤ (b : ℝ) := by
      have hrem : n - 1 < 2 * p₁ * (b + 1) := Nat.lt_mul_div_succ (n - 1) (by omega : 0 < 2 * p₁)
      have hn_le : n ≤ 2 * p₁ * (b + 1) := by omega
      have hn_leR : (n : ℝ) ≤ 2 * (p₁ : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hn_le
      have h2y : 2 * y ≤ (b : ℝ) + 1 := by
        dsimp only [y]
        have : 2 * ((n : ℝ) / (4 * (p₁ : ℝ))) = (n : ℝ) / (2 * (p₁ : ℝ)) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        linarith only [hn_leR]
      have hy1 : 1 ≤ y := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        linarith only [hM1, hMy]
      linarith only [h2y, hy1]
    have hlogy : Real.log y = Lp - Real.log 4 := by
      dsimp only [y, Lp]
      have hrewrite : (n : ℝ) / (4 * (p₁ : ℝ)) = ((n : ℝ) / (p₁ : ℝ)) / 4 := by ring
      rw [hrewrite, Real.log_div (div_pos hnR hpR).ne' (by norm_num)]
    have hlog_yb : Real.log y ≤ Real.log (b : ℝ) := Real.log_le_log hy_pos hy_le_b
    linarith only [hlog_yb, hlogy, log_four_lt_two]
  have hinv_lo : 1 / Lp ≤ 1 / Real.log (b : ℝ) :=
    one_div_le_one_div_of_le hlogb_pos hlogb_le
  have hinv_hi : 1 / Real.log (b : ℝ) ≤ (1 + η₂) * (1 / Lp) := by
    have hlb_half : Lp / 2 < Real.log (b : ℝ) := by linarith only [hlogb_ge, hLp_gt4]
    have hsub : 1 / Real.log (b : ℝ) - 1 / Lp ≤ η₂ * (1 / Lp) := by
      have heq : 1 / Real.log (b : ℝ) - 1 / Lp =
          (Lp - Real.log (b : ℝ)) / (Real.log (b : ℝ) * Lp) := by
        field_simp [hlogb_pos.ne', hLp_pos.ne']
      rw [heq]
      have hnum : Lp - Real.log (b : ℝ) ≤ 2 := by linarith only [hlogb_ge]
      have hden_le : (Lp / 2) * Lp ≤ Real.log (b : ℝ) * Lp :=
        mul_le_mul_of_nonneg_right hlb_half.le hLp_pos.le
      have hden_pos : 0 < (Lp / 2) * Lp := by positivity
      calc (Lp - Real.log (b : ℝ)) / (Real.log (b : ℝ) * Lp)
          ≤ 2 / (Real.log (b : ℝ) * Lp) :=
            div_le_div_of_nonneg_right hnum (mul_pos hlogb_pos hLp_pos).le
        _ ≤ 2 / ((Lp / 2) * Lp) := div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
        _ = (4 / Lp) * (1 / Lp) := by field_simp [hLp_pos.ne']; ring
        _ ≤ (8 / Real.log (n : ℝ)) * (1 / Lp) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ hLp_pos (by linarith only [hlogn])]
            linarith only [hLp_lo]
    linarith only [hsub]
  have hmainNP_eq : mainNP = (y / (W.totient : ℝ)) * (1 / Lp) := by
    dsimp only [mainNP, y, Lp]; ring
  have hmainAB_eq : mainAB = (((b : ℝ) - (a : ℝ)) / (W.totient : ℝ)) * (1 / Real.log (b : ℝ)) := by
    dsimp only [mainAB]; ring
  have h1η₁_nonneg : 0 ≤ 1 - η₁ := by
    dsimp only [η₁]
    have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have : 1 / (2 * (M : ℝ)) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith only [hM2R]
    linarith only [this]
  constructor
  · rw [hmainNP_eq, hmainAB_eq]
    calc (1 - η₁) * ((y / (W.totient : ℝ)) * (1 / Lp))
        = (((1 - η₁) * y) / (W.totient : ℝ)) * (1 / Lp) := by ring
      _ ≤ (((b : ℝ) - (a : ℝ)) / (W.totient : ℝ)) * (1 / Lp) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right hdiff_lo hφ.le
      _ ≤ (((b : ℝ) - (a : ℝ)) / (W.totient : ℝ)) * (1 / Real.log (b : ℝ)) := by
          refine mul_le_mul_of_nonneg_left hinv_lo ?_
          have : 0 ≤ (b : ℝ) - (a : ℝ) := le_trans (mul_nonneg h1η₁_nonneg hy_pos.le) hdiff_lo
          exact div_nonneg this hφ.le
  · rw [hmainNP_eq, hmainAB_eq]
    calc (((b : ℝ) - (a : ℝ)) / (W.totient : ℝ)) * (1 / Real.log (b : ℝ))
        ≤ (((1 + η₁) * y) / (W.totient : ℝ)) * (1 / Real.log (b : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right hdiff_hi hφ.le
      _ ≤ (((1 + η₁) * y) / (W.totient : ℝ)) * ((1 + η₂) * (1 / Lp)) := by
          refine mul_le_mul_of_nonneg_left hinv_hi ?_
          have : 0 ≤ 1 + η₁ := by positivity
          exact div_nonneg (mul_nonneg this hy_pos.le) hφ.le
      _ = (1 + η₁) * (1 + η₂) * ((y / (W.totient : ℝ)) * (1 / Lp)) := by ring

private lemma primeAPCount_approx_mainNP {n W M p₁ s : ℕ} {δAP : ℝ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hM2 : 2 ≤ M) (hp₁ : 2 ≤ p₁)
    (h2p : 2 * p₁ ^ 2 < n) (hlogn : 8 ≤ Real.log (n : ℝ))
    (haM : M ≤ (n - 1) / (4 * p₁))
    (hs : s < W) (hcs : Nat.Coprime s W) (hδAP : 0 ≤ δAP)
    (hPrimeAP : PrimeAPBound M W δAP) :
    let a := (n - 1) / (4 * p₁)
    let b := (n - 1) / (2 * p₁)
    let mainNP := (n : ℝ) / (4 * (p₁ : ℝ) * (W.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))
    let δTot := (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) - 1
    |(primeAPCount a b W s : ℝ) - mainNP| ≤ δTot * mainNP := by
  intro a b mainNP δTot
  set η₁ : ℝ := 1 / (2 * (M : ℝ))
  set η₂ : ℝ := 8 / Real.log (n : ℝ)
  set mainAB : ℝ := ((b : ℝ) - (a : ℝ)) / ((W.totient : ℝ) * Real.log (b : ℝ))
  have hab := div_four_two_bounds (n - 1) p₁
  have hAP := hPrimeAP a b s haM hab.1 hab.2 hs hcs
  have hAP_b := abs_sub_le_iff.mp hAP
  have hcmp := mainAB_comparison hn hW hM2 hp₁ h2p hlogn haM
  have hη₁ : 0 ≤ η₁ := by positivity
  have hη₂ : 0 ≤ η₂ := by positivity
  have hmainNP_pos : 0 < mainNP := by
    have hφ : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hpR : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 0 < p₁ by omega)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnp : (1 : ℝ) < (n : ℝ) / (p₁ : ℝ) := by
      rw [one_lt_div hpR]
      have : p₁ < n := by nlinarith only [h2p, hp₁]
      exact_mod_cast this
    have hlogp : 0 < Real.log ((n : ℝ) / (p₁ : ℝ)) := Real.log_pos hnp
    dsimp only [mainNP]
    positivity
  have hδTot_ge : δAP + η₁ ≤ δTot := by
    dsimp only [δTot]
    have hprod : 0 ≤ δAP * η₁ + δAP * η₂ + η₁ * η₂ + δAP * η₁ * η₂ + η₂ := by positivity
    have hexp : (1 + δAP) * (1 + η₁) * (1 + η₂) - 1 =
        (δAP + η₁) + (δAP * η₁ + δAP * η₂ + η₁ * η₂ + δAP * η₁ * η₂ + η₂) := by ring
    linarith only [hprod, hexp]
  rw [abs_sub_le_iff]
  constructor
  · have hup : (primeAPCount a b W s : ℝ) ≤ (1 + δAP) * mainAB := by linarith only [hAP_b.1]
    have hup2 : (1 + δAP) * mainAB ≤ (1 + δAP) * ((1 + η₁) * (1 + η₂) * mainNP) :=
      mul_le_mul_of_nonneg_left hcmp.2 (by linarith only [hδAP])
    have heq : (1 + δAP) * ((1 + η₁) * (1 + η₂) * mainNP) = mainNP + δTot * mainNP := by
      dsimp only [δTot, η₁, η₂]; ring
    linarith only [hup, hup2, heq]
  · by_cases hδ1 : δAP ≤ 1
    · have hdn : (1 - δAP) * mainAB ≤ (primeAPCount a b W s : ℝ) := by linarith only [hAP_b.2]
      have hdn2 : (1 - δAP) * ((1 - η₁) * mainNP) ≤ (1 - δAP) * mainAB :=
        mul_le_mul_of_nonneg_left hcmp.1 (by linarith only [hδ1])
      have hcoef : 1 - δTot ≤ (1 - δAP) * (1 - η₁) := by
        have hmul : 0 ≤ δAP * η₁ := mul_nonneg hδAP hη₁
        have hexp : (1 - δAP) * (1 - η₁) = 1 - (δAP + η₁) + δAP * η₁ := by ring
        linarith only [hδTot_ge, hmul, hexp]
      have hdn3 : (1 - δTot) * mainNP ≤ (1 - δAP) * ((1 - η₁) * mainNP) := by
        have : (1 - δTot) * mainNP ≤ ((1 - δAP) * (1 - η₁)) * mainNP :=
          mul_le_mul_of_nonneg_right hcoef hmainNP_pos.le
        linarith only [this]
      linarith only [hdn, hdn2, hdn3]
    · push Not at hδ1
      have h1lt : 1 < δTot := by linarith only [hδ1, hδTot_ge, hη₁]
      have hneg : (1 - δTot) * mainNP ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1lt]) hmainNP_pos.le
      have hnonneg : (0 : ℝ) ≤ (primeAPCount a b W s : ℝ) := Nat.cast_nonneg _
      linarith only [hneg, hnonneg]

private lemma prod_three_sub_one_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ (1 + a) * (1 + b) * (1 + c) - 1 := by
  have h1 : 1 ≤ (1 + a) * (1 + b) := by nlinarith only [ha, hb]
  nlinarith only [h1, hc]

private lemma sum_mainNP_eq (n W : ℕ) (P : Finset ℕ) (hlog : Real.log (n : ℝ) ≠ 0) :
    ∑ p₁ ∈ P, (n : ℝ) / (4 * (p₁ : ℝ) * (W.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ))) =
      ((n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))) *
        (Real.log (n : ℝ) * weightedPrimeSum n P) := by
  unfold weightedPrimeSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  field_simp [hlog]

private lemma sum_fiber_approx_of_primeRange {n W r M : ℕ} {α β δAP δM : ℝ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM2 : 2 ≤ M) (hM8 : 8 * M ^ 2 ≤ n) (hlogn : 8 ≤ Real.log (n : ℝ))
    (hδAP : 0 ≤ δAP)
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM : WeightedMertensBound n α β δM)
    (hP_W : ∀ p₁ ∈ primeRange n α β, W < p₁)
    (hP_sq : ∀ p₁ ∈ primeRange n α β, 4 * p₁ ^ 2 < n) :
    let N := (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))
    let δTot := (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) - 1
    |(∑ p₁ ∈ primeRange n α β, ((primeFiber n W r p₁).card : ℝ)) -
        mertensIntegral α β * N| ≤
      (δTot * (mertensIntegral α β + δM) + δM) * N := by
  intro N δTot
  set P := primeRange n α β
  set mainNP : ℕ → ℝ := fun p₁ =>
    (n : ℝ) / (4 * (p₁ : ℝ) * (W.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hφ_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hN_pos : 0 < N := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [N]; positivity
  have hterm : ∀ p₁ ∈ P, |((primeFiber n W r p₁).card : ℝ) - mainNP p₁| ≤ δTot * mainNP p₁ := by
    intro p₁ hp₁P
    have hp₁_prime : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁P).2.1
    have hWlt : W < p₁ := hP_W p₁ hp₁P
    have hcp : Nat.Coprime p₁ W :=
      hp₁_prime.coprime_iff_not_dvd.mpr fun hdvd =>
        not_le_of_gt hWlt (Nat.le_of_dvd (by omega) hdvd)
    have h4sq : 4 * p₁ ^ 2 < n := hP_sq p₁ hp₁P
    have h2sq : 2 * p₁ ^ 2 < n := by omega
    have haM : M ≤ (n - 1) / (4 * p₁) := lower_endpoint_ge_M hn hp₁_prime.one_le hM8 h2sq
    obtain ⟨s, hsW, hcs, hcard⟩ :=
      primeFiber_card_eq_primeAPCount hW hr hcr hcp hp₁_prime.one_le h4sq
    rw [hcard]
    exact primeAPCount_approx_mainNP hn hW hM2 hp₁_prime.two_le h2sq hlogn haM hsW hcs hδAP hPrimeAP
  have hsum_eq : ∑ p₁ ∈ P, mainNP p₁ = N * (Real.log (n : ℝ) * weightedPrimeSum n P) :=
    sum_mainNP_eq n W P hlogn_pos.ne'
  have hWM_scaled : |Real.log (n : ℝ) * weightedPrimeSum n P - mertensIntegral α β| ≤ δM := by
    have h := hWM
    have hrewrite : Real.log (n : ℝ) * weightedPrimeSum n P - mertensIntegral α β =
        Real.log (n : ℝ) * (weightedPrimeSum n P - mertensIntegral α β / Real.log (n : ℝ)) := by
      field_simp [hlogn_pos.ne']
    rw [hrewrite, abs_mul, abs_of_pos hlogn_pos]
    calc Real.log (n : ℝ) * |weightedPrimeSum n P - mertensIntegral α β / Real.log (n : ℝ)|
        ≤ Real.log (n : ℝ) * (δM / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h hlogn_pos.le
      _ = δM := by field_simp [hlogn_pos.ne']
  have hS_le : Real.log (n : ℝ) * weightedPrimeSum n P ≤ mertensIntegral α β + δM := by
    linarith only [(abs_sub_le_iff.mp hWM_scaled).1]
  have hδTot_nonneg : 0 ≤ δTot :=
    prod_three_sub_one_nonneg hδAP (by positivity) (by positivity)
  have hsum_err : |(∑ p₁ ∈ P, ((primeFiber n W r p₁).card : ℝ)) - ∑ p₁ ∈ P, mainNP p₁| ≤
      δTot * (mertensIntegral α β + δM) * N := by
    calc |(∑ p₁ ∈ P, ((primeFiber n W r p₁).card : ℝ)) - ∑ p₁ ∈ P, mainNP p₁|
        = |∑ p₁ ∈ P, (((primeFiber n W r p₁).card : ℝ) - mainNP p₁)| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ p₁ ∈ P, |((primeFiber n W r p₁).card : ℝ) - mainNP p₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p₁ ∈ P, δTot * mainNP p₁ := Finset.sum_le_sum hterm
      _ = δTot * ∑ p₁ ∈ P, mainNP p₁ := (Finset.mul_sum _ _ _).symm
      _ = δTot * (N * (Real.log (n : ℝ) * weightedPrimeSum n P)) := by rw [hsum_eq]
      _ ≤ δTot * (N * (mertensIntegral α β + δM)) := by
          refine mul_le_mul_of_nonneg_left ?_ hδTot_nonneg
          exact mul_le_mul_of_nonneg_left hS_le hN_pos.le
      _ = δTot * (mertensIntegral α β + δM) * N := by ring
  have hWM_err : |(∑ p₁ ∈ P, mainNP p₁) - mertensIntegral α β * N| ≤ δM * N := by
    rw [hsum_eq]
    have hrew : N * (Real.log (n : ℝ) * weightedPrimeSum n P) - mertensIntegral α β * N =
        N * (Real.log (n : ℝ) * weightedPrimeSum n P - mertensIntegral α β) := by ring
    rw [hrew, abs_mul, abs_of_pos hN_pos]
    calc N * |Real.log (n : ℝ) * weightedPrimeSum n P - mertensIntegral α β|
        ≤ N * δM := mul_le_mul_of_nonneg_left hWM_scaled hN_pos.le
      _ = δM * N := by ring
  have htri : |(∑ p₁ ∈ P, ((primeFiber n W r p₁).card : ℝ)) - mertensIntegral α β * N| ≤
      |(∑ p₁ ∈ P, ((primeFiber n W r p₁).card : ℝ)) - ∑ p₁ ∈ P, mainNP p₁| +
        |(∑ p₁ ∈ P, mainNP p₁) - mertensIntegral α β * N| := by
    have heq : (∑ p₁ ∈ P, ((primeFiber n W r p₁).card : ℝ)) - mertensIntegral α β * N =
        ((∑ p₁ ∈ P, ((primeFiber n W r p₁).card : ℝ)) - ∑ p₁ ∈ P, mainNP p₁) +
          ((∑ p₁ ∈ P, mainNP p₁) - mertensIntegral α β * N) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith only [htri, hsum_err, hWM_err]

/-! ### Main theorems: hitXSet and highXSet asymptotics -/

theorem hitXSet_asymptotic_general {n W r M : ℕ} {δAP δM : ℝ}
    (hn_even : Even n) (hn : 1024 ≤ n)
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM2 : 2 ≤ M) (hM8 : 8 * M ^ 2 ≤ n) (hlogn : 8 ≤ Real.log (n : ℝ))
    (hδAP : 0 ≤ δAP)
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM : WeightedMertensBound n (1 / 3) (2 / 5) δM) :
    let δTot := (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) - 1
    |((hitXSet n W r).card : ℝ) -
        Real.log (4 / 3) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))| ≤
      (δTot * (Real.log (4 / 3) + δM) + δM) *
        (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
  intro δTot
  have hcard : ((hitXSet n W r).card : ℝ) =
      ∑ p₁ ∈ primeRange n (1 / 3) (2 / 5), ((primeFiber n W r p₁).card : ℝ) := by
    rw [hitXSet_card_eq_sum hn_even (by omega), hitPrimeSet_eq_primeRange, Nat.cast_sum]
  rw [hcard]
  have hres := sum_fiber_approx_of_primeRange (by omega) hW hr hcr hM2 hM8 hlogn
    hδAP hPrimeAP hWM
    (fun p₁ hp₁ => by
      have hp₁' : p₁ ∈ hitPrimeSet n := by rwa [hitPrimeSet_eq_primeRange]
      exact prime_gt_W_of_cube hW3 (Finset.mem_filter.mp hp₁').2.2.1)
    (fun p₁ hp₁ => by
      have hp₁' : p₁ ∈ hitPrimeSet n := by rwa [hitPrimeSet_eq_primeRange]
      have hf := (Finset.mem_filter.mp hp₁').2
      exact hit_four_sq_lt hn hf.1 hf.2.2)
  rw [mertensIntegral_one_third_two_fifths] at hres
  simpa only [mul_div_assoc] using hres

theorem hitXSet_asymptotic {n W r M : ℕ} {ε δAP δM : ℝ}
    (hn_even : Even n) (hn : 1024 ≤ n)
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM2 : 2 ≤ M) (hM8 : 8 * M ^ 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδAP0 : 0 ≤ δAP) (hδAP : δAP ≤ ε / 4)
    (hδM0 : 0 ≤ δM) (hδM : δM ≤ ε / 4)
    (hMε : 4 ≤ ε * (M : ℝ)) (hlogε : 32 ≤ ε * Real.log (n : ℝ))
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM : WeightedMertensBound n (1 / 3) (2 / 5) δM) :
    |((hitXSet n W r).card : ℝ) -
        Real.log (4 / 3) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))| ≤
      ε * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
  have hlogn : 8 ≤ Real.log (n : ℝ) := by nlinarith only [hlogε, hε0, hε1]
  have hgen := hitXSet_asymptotic_general hn_even hn hW hW3 hr hcr hM2 hM8 hlogn
    hδAP0 hPrimeAP hWM
  have hη₁ : 1 / (2 * (M : ℝ)) ≤ ε / 8 := by
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hMε]
  have hη₂ : 8 / Real.log (n : ℝ) ≤ ε / 4 := by
    have hlogp : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
    rw [div_le_div_iff₀ hlogp (by norm_num)]
    linarith only [hlogε]
  set δTot : ℝ := (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) - 1
  have hδTot_le : δTot ≤ ε := by
    have h1 : 1 + δAP ≤ 1 + ε / 4 := by linarith only [hδAP]
    have h2 : 1 + 1 / (2 * (M : ℝ)) ≤ 1 + ε / 8 := by linarith only [hη₁]
    have h3 : 1 + 8 / Real.log (n : ℝ) ≤ 1 + ε / 4 := by linarith only [hη₂]
    have h12 : (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) ≤ (1 + ε / 4) * (1 + ε / 8) :=
      mul_le_mul h1 h2 (by positivity) (by linarith only [hε0])
    have h123 : (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) ≤
        (1 + ε / 4) * (1 + ε / 8) * (1 + ε / 4) :=
      mul_le_mul h12 h3 (by positivity) (by nlinarith only [hε0])
    have hpoly : (1 + ε / 4) * (1 + ε / 8) * (1 + ε / 4) - 1 ≤ ε := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
      have hcu : ε ^ 3 ≤ ε := by nlinarith only [hε0, hε1, hsq]
      nlinarith only [hε0, hsq, hcu]
    dsimp only [δTot]
    linarith only [h123, hpoly]
  have hlog43 : Real.log (4 / 3) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith only [h]
  have hδTot_nonneg : 0 ≤ δTot :=
    prod_three_sub_one_nonneg hδAP0 (by positivity) (by positivity)
  have hcoef : δTot * (Real.log (4 / 3) + δM) + δM ≤ ε := by
    have hlog43_0 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
    have hsum_le : Real.log (4 / 3) + δM ≤ 7 / 12 := by linarith only [hlog43, hδM, hε1]
    have hmul : δTot * (Real.log (4 / 3) + δM) ≤ ε * (7 / 12) :=
      mul_le_mul hδTot_le hsum_le (by linarith only [hlog43_0, hδM0]) hε0.le
    linarith only [hmul, hδM, hε0]
  have hN_nonneg : 0 ≤ (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
    have hφ : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hlogp : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
    positivity
  calc |((hitXSet n W r).card : ℝ) -
          Real.log (4 / 3) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))|
      ≤ (δTot * (Real.log (4 / 3) + δM) + δM) *
          ((n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))) := by
        simpa only [mul_div_assoc] using hgen
    _ ≤ ε * ((n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoef hN_nonneg
    _ = ε * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by ring

private lemma four_rpow_two_beta_lt {n : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hβn : 2 ≤ (1 - 2 * β) * Real.log (n : ℝ)) :
    4 * (n : ℝ) ^ (2 * β) < (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (4 * (n : ℝ) ^ (2 * β)) < Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hnR _).ne', Real.log_rpow hnR]
    linarith only [hβn, log_four_lt_two]
  have hpos : 0 < 4 * (n : ℝ) ^ (2 * β) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hnR _)
  exact (Real.log_lt_log_iff hpos hnR).mp hlog

private lemma highPrimeSet_split {n : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hβn : 2 ≤ (1 - 2 * β) * Real.log (n : ℝ)) :
    let Pmain := (highPrimeSet n).filter fun p : ℕ => (p : ℝ) ≤ (n : ℝ) ^ β
    let Ptail := (highPrimeSet n).filter fun p : ℕ => (n : ℝ) ^ β < (p : ℝ)
    Pmain = primeRange n (2 / 5) β ∧
      Ptail ⊆ primeRange n β (1 / 2) ∧
      Disjoint Pmain Ptail ∧
      Pmain ∪ Ptail = highPrimeSet n := by
  intro Pmain Ptail
  have h4r : 4 * (n : ℝ) ^ (2 * β) < (n : ℝ) := four_rpow_two_beta_lt hn hβn
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hPmain : Pmain = primeRange n (2 / 5) β := by
    ext p
    simp only [Pmain, highPrimeSet, primeRange, Finset.mem_filter, rpow_two_fifths_lt_iff]
    constructor
    · rintro ⟨⟨hr, hp, h5, _⟩, hβp⟩
      exact ⟨hr, hp, h5, hβp⟩
    · rintro ⟨hr, hp, h5, hβp⟩
      have h4sqR : 4 * (p : ℝ) ^ 2 < (n : ℝ) := by
        calc 4 * (p : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ β) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact pow_le_pow_left₀ (Nat.cast_nonneg p) hβp 2
          _ = 4 * (n : ℝ) ^ (2 * β) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
              congr 2; ring
          _ < (n : ℝ) := h4r
      have h4sq : 4 * p ^ 2 < n := by exact_mod_cast h4sqR
      exact ⟨⟨hr, hp, h5, by omega⟩, hβp⟩
  have hPtail : Ptail ⊆ primeRange n β (1 / 2) := by
    intro p hp
    simp only [Ptail, highPrimeSet, primeRange, Finset.mem_filter] at hp ⊢
    refine ⟨hp.1.1, hp.1.2.1, hp.2, ?_⟩
    have hpsq : (p : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : p ^ 2 ≤ n := by omega
      exact_mod_cast this
    have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hnR0 _
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg p) hr0 (by norm_num : (2 : ℕ) ≠ 0)]
    have hpow : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
      norm_num
    rw [hpow]
    exact hpsq
  have hdisj : Disjoint Pmain Ptail := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    linarith only [h1', h2']
  have hunion : Pmain ∪ Ptail = highPrimeSet n := by
    ext p
    simp only [Pmain, Ptail, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (p : ℝ) ((n : ℝ) ^ β) with hle | hgt
      · left; exact ⟨h, hle⟩
      · right; exact ⟨h, hgt⟩
  exact ⟨hPmain, hPtail, hdisj, hunion⟩

theorem highXSet_asymptotic_general {n W r M : ℕ} {β δAP δM1 δM2 : ℝ}
    (hn_even : Even n) (hn : 1024 ≤ n)
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM2 : 2 ≤ M) (hM8 : 8 * M ^ 2 ≤ n) (hlogn : 8 ≤ Real.log (n : ℝ))
    (hβlo : (2 : ℝ) / 5 < β) (hβhi : β < (1 : ℝ) / 2)
    (hβn : 2 ≤ (1 - 2 * β) * Real.log (n : ℝ))
    (hδAP : 0 ≤ δAP)
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM1 : WeightedMertensBound n (2 / 5) β δM1)
    (hWM2_hi : weightedPrimeSum n (primeRange n β (1 / 2)) ≤
      (mertensIntegral β (1 / 2) + δM2) / Real.log (n : ℝ)) :
    let δTot := (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) - 1
    let E1 := δTot * (mertensIntegral (2 / 5) β + δM1) + δM1
    let I2 := mertensIntegral β (1 / 2)
    |((highXSet n W r).card : ℝ) -
        Real.log (3 / 2) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))| ≤
      max (I2 + E1) (E1 + δTot * I2 + (1 + δTot) * δM2) *
        (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
  intro δTot E1 I2
  set N : ℝ := (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hφ_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hN_pos : 0 < N := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp only [N]; positivity
  set Pmain : Finset ℕ := (highPrimeSet n).filter fun p : ℕ => (p : ℝ) ≤ (n : ℝ) ^ β
  set Ptail : Finset ℕ := (highPrimeSet n).filter fun p : ℕ => (n : ℝ) ^ β < (p : ℝ)
  obtain ⟨hPmain, hPtail, hdisj, hunion⟩ := highPrimeSet_split (by omega) hβn
  have hPmain_eq : Pmain = primeRange n (2 / 5) β := hPmain
  have hPtail_sub : Ptail ⊆ primeRange n β (1 / 2) := hPtail
  have hcard : ((highXSet n W r).card : ℝ) =
      (∑ p₁ ∈ Pmain, ((primeFiber n W r p₁).card : ℝ)) +
        (∑ p₁ ∈ Ptail, ((primeFiber n W r p₁).card : ℝ)) := by
    rw [highXSet_card_eq_sum hn_even (by omega), ← hunion, Finset.sum_union hdisj,
      Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have h4r : 4 * (n : ℝ) ^ (2 * β) < (n : ℝ) := four_rpow_two_beta_lt (by omega) hβn
  have hmain_err : |(∑ p₁ ∈ Pmain, ((primeFiber n W r p₁).card : ℝ)) -
      mertensIntegral (2 / 5) β * N| ≤ E1 * N := by
    rw [hPmain_eq]
    exact sum_fiber_approx_of_primeRange (by omega) hW hr hcr hM2 hM8 hlogn
      hδAP hPrimeAP hWM1
      (fun p₁ hp₁ => by
        have h5 : n ^ 2 < p₁ ^ 5 := rpow_two_fifths_lt_iff.mp (Finset.mem_filter.mp hp₁).2.2.1
        exact prime_gt_W_of_fifth hW hW3 h5)
      (fun p₁ hp₁ => by
        have hβp : (p₁ : ℝ) ≤ (n : ℝ) ^ β := (Finset.mem_filter.mp hp₁).2.2.2
        have h4sqR : 4 * (p₁ : ℝ) ^ 2 < (n : ℝ) := by
          calc 4 * (p₁ : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ β) ^ 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact pow_le_pow_left₀ (Nat.cast_nonneg p₁) hβp 2
            _ = 4 * (n : ℝ) ^ (2 * β) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
                congr 2; ring
            _ < (n : ℝ) := h4r
        exact_mod_cast h4sqR)
  have hmain_b := abs_sub_le_iff.mp hmain_err
  have htail_nonneg : 0 ≤ ∑ p₁ ∈ Ptail, ((primeFiber n W r p₁).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set mainNP : ℕ → ℝ := fun p₁ =>
    (n : ℝ) / (4 * (p₁ : ℝ) * (W.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))
  have hδTot_nonneg : 0 ≤ δTot :=
    prod_three_sub_one_nonneg hδAP (by positivity) (by positivity)
  have htail_upper : ∑ p₁ ∈ Ptail, ((primeFiber n W r p₁).card : ℝ) ≤
      (1 + δTot) * (I2 + δM2) * N := by
    have hterm : ∀ p₁ ∈ Ptail,
        ((primeFiber n W r p₁).card : ℝ) ≤ (1 + δTot) * mainNP p₁ := by
      intro p₁ hp₁T
      have hp₁H : p₁ ∈ highPrimeSet n := (Finset.mem_filter.mp hp₁T).1
      have hf := (Finset.mem_filter.mp hp₁H).2
      have hp₁_prime : Nat.Prime p₁ := hf.1
      have h5 : n ^ 2 < p₁ ^ 5 := hf.2.1
      have h2sq : 2 * p₁ ^ 2 < n := hf.2.2
      have hWlt : W < p₁ := prime_gt_W_of_fifth hW hW3 h5
      have hcp : Nat.Coprime p₁ W :=
        hp₁_prime.coprime_iff_not_dvd.mpr fun hdvd =>
          not_le_of_gt hWlt (Nat.le_of_dvd (by omega) hdvd)
      have haM : M ≤ (n - 1) / (4 * p₁) := lower_endpoint_ge_M (by omega) hp₁_prime.one_le hM8 h2sq
      obtain ⟨s, hsW, hcs, hle⟩ := primeFiber_card_le_primeAPCount hW hr hcr hcp
      have hAP := primeAPCount_approx_mainNP (by omega) hW hM2 hp₁_prime.two_le h2sq hlogn
        haM hsW hcs hδAP hPrimeAP
      have hAP_up := (abs_sub_le_iff.mp hAP).1
      have hleR : ((primeFiber n W r p₁).card : ℝ) ≤
          (primeAPCount ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁)) W s : ℝ) := by
        exact_mod_cast hle
      linarith only [hleR, hAP_up]
    have hmainNP_nonneg : ∀ p₁ ∈ primeRange n β (1 / 2), 0 ≤ mainNP p₁ := by
      intro p₁ hp₁
      have hp₁_prime : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁).2.1
      have hp₁_lt : p₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hp₁).1
      have hpR : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁_prime.pos
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1lt : (1 : ℝ) < (n : ℝ) / (p₁ : ℝ) := (one_lt_div hpR).mpr (by exact_mod_cast hp₁_lt)
      have hlogp : 0 < Real.log ((n : ℝ) / (p₁ : ℝ)) := Real.log_pos h1lt
      dsimp only [mainNP]; positivity
    have hWM2_scaled : Real.log (n : ℝ) * weightedPrimeSum n (primeRange n β (1 / 2)) ≤ I2 + δM2 := by
      calc Real.log (n : ℝ) * weightedPrimeSum n (primeRange n β (1 / 2))
          ≤ Real.log (n : ℝ) * ((I2 + δM2) / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hWM2_hi hlogn_pos.le
        _ = I2 + δM2 := by field_simp [hlogn_pos.ne']
    calc ∑ p₁ ∈ Ptail, ((primeFiber n W r p₁).card : ℝ)
        ≤ ∑ p₁ ∈ Ptail, (1 + δTot) * mainNP p₁ := Finset.sum_le_sum hterm
      _ = (1 + δTot) * ∑ p₁ ∈ Ptail, mainNP p₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + δTot) * ∑ p₁ ∈ primeRange n β (1 / 2), mainNP p₁ := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hδTot_nonneg])
          exact Finset.sum_le_sum_of_subset_of_nonneg hPtail_sub fun p₁ hp₁ _ => hmainNP_nonneg p₁ hp₁
      _ = (1 + δTot) * (N * (Real.log (n : ℝ) * weightedPrimeSum n (primeRange n β (1 / 2)))) := by
          rw [sum_mainNP_eq n W (primeRange n β (1 / 2)) hlogn_pos.ne']
      _ ≤ (1 + δTot) * (N * (I2 + δM2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hδTot_nonneg])
          exact mul_le_mul_of_nonneg_left hWM2_scaled hN_pos.le
      _ = (1 + δTot) * (I2 + δM2) * N := by ring
  have hI_sum : mertensIntegral (2 / 5) β + I2 = Real.log (3 / 2) := by
    rw [← mertensIntegral_two_fifths_half]
    exact mertensIntegral_add (by norm_num) (by norm_num) (by linarith only [hβlo])
      (by linarith only [hβhi]) (by norm_num) (by norm_num)
  have hmain_eq : Real.log (3 / 2) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) =
      Real.log (3 / 2) * N := by
    dsimp only [N]; ring
  have hrhs_eq : max (I2 + E1) (E1 + δTot * I2 + (1 + δTot) * δM2) *
      (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) =
      max (I2 + E1) (E1 + δTot * I2 + (1 + δTot) * δM2) * N := by
    dsimp only [N]; ring
  rw [hcard, hmain_eq, hrhs_eq, abs_sub_le_iff]
  constructor
  · have hup : (∑ p₁ ∈ Pmain, ((primeFiber n W r p₁).card : ℝ)) +
        (∑ p₁ ∈ Ptail, ((primeFiber n W r p₁).card : ℝ)) - Real.log (3 / 2) * N ≤
        (E1 + δTot * I2 + (1 + δTot) * δM2) * N := by
      have h1 : (∑ p₁ ∈ Pmain, ((primeFiber n W r p₁).card : ℝ)) ≤
          (mertensIntegral (2 / 5) β + E1) * N := by linarith only [hmain_b.1]
      have hsum : (mertensIntegral (2 / 5) β + E1) * N + (1 + δTot) * (I2 + δM2) * N -
          Real.log (3 / 2) * N = (E1 + δTot * I2 + (1 + δTot) * δM2) * N := by
        rw [← hI_sum]; ring
      linarith only [h1, htail_upper, hsum]
    have hmax : (E1 + δTot * I2 + (1 + δTot) * δM2) * N ≤
        max (I2 + E1) (E1 + δTot * I2 + (1 + δTot) * δM2) * N :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hN_pos.le
    linarith only [hup, hmax]
  · have hdn : Real.log (3 / 2) * N -
        ((∑ p₁ ∈ Pmain, ((primeFiber n W r p₁).card : ℝ)) +
          (∑ p₁ ∈ Ptail, ((primeFiber n W r p₁).card : ℝ))) ≤
        (I2 + E1) * N := by
      have h1 : (mertensIntegral (2 / 5) β - E1) * N ≤
          ∑ p₁ ∈ Pmain, ((primeFiber n W r p₁).card : ℝ) := by linarith only [hmain_b.2]
      have hsum : Real.log (3 / 2) * N - (mertensIntegral (2 / 5) β - E1) * N = (I2 + E1) * N := by
        rw [← hI_sum]; ring
      linarith only [h1, htail_nonneg, hsum]
    have hmax : (I2 + E1) * N ≤
        max (I2 + E1) (E1 + δTot * I2 + (1 + δTot) * δM2) * N :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hN_pos.le
    linarith only [hdn, hmax]

theorem highXSet_asymptotic {n W r M : ℕ} {β ε δAP δM1 δM2 : ℝ}
    (hn_even : Even n) (hn : 1024 ≤ n)
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM2 : 2 ≤ M) (hM8 : 8 * M ^ 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβlo : (2 : ℝ) / 5 < β) (hβhi : β < (1 : ℝ) / 2)
    (hβgap : (1 - 2 * β) / β ≤ ε / 2)
    (hβn : 2 ≤ (1 - 2 * β) * Real.log (n : ℝ))
    (hδAP0 : 0 ≤ δAP) (hδAP : δAP ≤ ε / 8)
    (hδM10 : 0 ≤ δM1) (hδM1 : δM1 ≤ ε / 8)
    (hδM20 : 0 ≤ δM2) (hδM2 : δM2 ≤ ε / 8)
    (hMε : 8 ≤ ε * (M : ℝ)) (hlogε : 64 ≤ ε * Real.log (n : ℝ))
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM1 : WeightedMertensBound n (2 / 5) β δM1)
    (hWM2 : WeightedMertensBound n β (1 / 2) δM2) :
    |((highXSet n W r).card : ℝ) -
        Real.log (3 / 2) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))| ≤
      ε * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
  have hlogn : 8 ≤ Real.log (n : ℝ) := by nlinarith only [hlogε, hε0, hε1]
  have hWM2_hi : weightedPrimeSum n (primeRange n β (1 / 2)) ≤
      (mertensIntegral β (1 / 2) + δM2) / Real.log (n : ℝ) := by
    have h := (abs_sub_le_iff.mp hWM2).1
    have hadd : (mertensIntegral β (1 / 2) + δM2) / Real.log (n : ℝ) =
        mertensIntegral β (1 / 2) / Real.log (n : ℝ) + δM2 / Real.log (n : ℝ) := by ring
    linarith only [h, hadd]
  have hgen := highXSet_asymptotic_general hn_even hn hW hW3 hr hcr hM2 hM8 hlogn
    hβlo hβhi hβn hδAP0 hPrimeAP hWM1 hWM2_hi
  have hη₁ : 1 / (2 * (M : ℝ)) ≤ ε / 16 := by
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hMε]
  have hη₂ : 8 / Real.log (n : ℝ) ≤ ε / 8 := by
    have hlogp : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
    rw [div_le_div_iff₀ hlogp (by norm_num)]
    linarith only [hlogε]
  set δTot : ℝ := (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) - 1
  have hδTot_nonneg : 0 ≤ δTot :=
    prod_three_sub_one_nonneg hδAP0 (by positivity) (by positivity)
  have hδTot_le : δTot ≤ ε / 2 := by
    have h1 : 1 + δAP ≤ 1 + ε / 8 := by linarith only [hδAP]
    have h2 : 1 + 1 / (2 * (M : ℝ)) ≤ 1 + ε / 16 := by linarith only [hη₁]
    have h3 : 1 + 8 / Real.log (n : ℝ) ≤ 1 + ε / 8 := by linarith only [hη₂]
    have h12 : (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) ≤ (1 + ε / 8) * (1 + ε / 16) :=
      mul_le_mul h1 h2 (by positivity) (by linarith only [hε0])
    have h123 : (1 + δAP) * (1 + 1 / (2 * (M : ℝ))) * (1 + 8 / Real.log (n : ℝ)) ≤
        (1 + ε / 8) * (1 + ε / 16) * (1 + ε / 8) :=
      mul_le_mul h12 h3 (by positivity) (by nlinarith only [hε0])
    have hpoly : (1 + ε / 8) * (1 + ε / 16) * (1 + ε / 8) - 1 ≤ ε / 2 := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
      have hcu : ε ^ 3 ≤ ε := by nlinarith only [hε0, hε1, hsq]
      nlinarith only [hε0, hsq, hcu]
    dsimp only [δTot]
    linarith only [h123, hpoly]
  have hI2_nonneg : 0 ≤ mertensIntegral β (1 / 2) :=
    mertensIntegral_nonneg (by linarith only [hβlo]) hβhi.le (by norm_num)
  have hI2_le : mertensIntegral β (1 / 2) ≤ ε / 2 :=
    le_trans (mertensIntegral_half_le (by linarith only [hβlo]) (by linarith only [hβhi])) hβgap
  have hI1_nonneg : 0 ≤ mertensIntegral (2 / 5) β :=
    mertensIntegral_nonneg (by norm_num) hβlo.le (by linarith only [hβhi])
  have hI1_le : mertensIntegral (2 / 5) β ≤ 1 / 2 := by
    have hsum : mertensIntegral (2 / 5) β + mertensIntegral β (1 / 2) = Real.log (3 / 2) := by
      rw [← mertensIntegral_two_fifths_half]
      exact mertensIntegral_add (by norm_num) (by norm_num) (by linarith only [hβlo])
        (by linarith only [hβhi]) (by norm_num) (by norm_num)
    have hlog32 : Real.log (3 / 2) ≤ 1 / 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      linarith only [h]
    linarith only [hsum, hI2_nonneg, hlog32]
  set E1 : ℝ := δTot * (mertensIntegral (2 / 5) β + δM1) + δM1
  have hE1_le : E1 ≤ 7 / 16 * ε := by
    have hsum_le : mertensIntegral (2 / 5) β + δM1 ≤ 5 / 8 := by linarith only [hI1_le, hδM1, hε1]
    have hmul : δTot * (mertensIntegral (2 / 5) β + δM1) ≤ (ε / 2) * (5 / 8) :=
      mul_le_mul hδTot_le hsum_le (by linarith only [hI1_nonneg, hδM10]) (by linarith only [hε0])
    dsimp only [E1]
    linarith only [hmul, hδM1]
  have hmax_le : max (mertensIntegral β (1 / 2) + E1)
      (E1 + δTot * mertensIntegral β (1 / 2) + (1 + δTot) * δM2) ≤ ε := by
    refine max_le ?_ ?_
    · linarith only [hI2_le, hE1_le, hε0]
    · have h1 : δTot * mertensIntegral β (1 / 2) ≤ (1 / 2) * (ε / 2) :=
        mul_le_mul (by linarith only [hδTot_le, hε1]) hI2_le hI2_nonneg (by norm_num)
      have h2 : (1 + δTot) * δM2 ≤ (3 / 2) * (ε / 8) :=
        mul_le_mul (by linarith only [hδTot_le, hε1]) hδM2 hδM20 (by norm_num)
      linarith only [hE1_le, h1, h2, hε0]
  have hN_nonneg : 0 ≤ (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
    have hφ : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hlogp : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
    positivity
  calc |((highXSet n W r).card : ℝ) -
          Real.log (3 / 2) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))|
      ≤ max (mertensIntegral β (1 / 2) + E1)
          (E1 + δTot * mertensIntegral β (1 / 2) + (1 + δTot) * δM2) *
          ((n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))) := by
        simpa only [mul_div_assoc] using hgen
    _ ≤ ε * ((n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hmax_le hN_nonneg
    _ = ε * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by ring

theorem hitXSet_asymptotic_001 {n W r M : ℕ} {δAP δM : ℝ}
    (hn_even : Even n) (hn : 1024 ≤ n)
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM : 400 ≤ M) (hM8 : 8 * M ^ 2 ≤ n) (hlogn : 3200 ≤ Real.log (n : ℝ))
    (hδAP0 : 0 ≤ δAP) (hδAP : δAP ≤ 1 / 400)
    (hδM0 : 0 ≤ δM) (hδM : δM ≤ 1 / 400)
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM : WeightedMertensBound n (1 / 3) (2 / 5) δM) :
    |((hitXSet n W r).card : ℝ) -
        Real.log (4 / 3) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))| ≤
      (1 / 100 : ℝ) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
  have hM400 : (400 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  exact hitXSet_asymptotic hn_even hn hW hW3 hr hcr (by omega) hM8
    (by norm_num) (by norm_num) hδAP0 (by linarith only [hδAP])
    hδM0 (by linarith only [hδM]) (by linarith only [hM400]) (by linarith only [hlogn])
    hPrimeAP hWM

theorem highXSet_asymptotic_001 {n W r M : ℕ} {δAP δM1 δM2 : ℝ}
    (hn_even : Even n) (hn : 1024 ≤ n)
    (hW : 1 ≤ W) (hW3 : W ^ 3 ≤ n) (hr : r < W) (hcr : Nat.Coprime r W)
    (hM : 800 ≤ M) (hM8 : 8 * M ^ 2 ≤ n) (hlogn : 6400 ≤ Real.log (n : ℝ))
    (hδAP0 : 0 ≤ δAP) (hδAP : δAP ≤ 1 / 800)
    (hδM10 : 0 ≤ δM1) (hδM1 : δM1 ≤ 1 / 800)
    (hδM20 : 0 ≤ δM2) (hδM2 : δM2 ≤ 1 / 800)
    (hPrimeAP : PrimeAPBound M W δAP)
    (hWM1 : WeightedMertensBound n (2 / 5) (499 / 1000) δM1)
    (hWM2 : WeightedMertensBound n (499 / 1000) (1 / 2) δM2) :
    |((highXSet n W r).card : ℝ) -
        Real.log (3 / 2) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ))| ≤
      (1 / 100 : ℝ) * (n : ℝ) / (4 * (W.totient : ℝ) * Real.log (n : ℝ)) := by
  have hM800 : (800 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  exact highXSet_asymptotic (β := 499 / 1000) (ε := 1 / 100)
    hn_even hn hW hW3 hr hcr (by omega) hM8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hlogn])
    hδAP0 (by linarith only [hδAP])
    hδM10 (by linarith only [hδM1])
    hδM20 (by linarith only [hδM2])
    (by linarith only [hM800]) (by linarith only [hlogn])
    hPrimeAP hWM1 hWM2

end Fb09
