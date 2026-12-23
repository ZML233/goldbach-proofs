import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

def validResidues (m n : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun a => Nat.Coprime a m ∧ Nat.Coprime ((n + m - a % m) % m) m

def psiW (m n : ℕ) : ℕ :=
  (validResidues m n).card

def singSeries (m n : ℕ) : ℝ :=
  ((m : ℝ) * (psiW m n : ℝ)) / ((m.totient : ℝ) ^ 2)

private lemma coprime_mod_iff (x m : ℕ) : Nat.Coprime (x % m) m ↔ Nat.Coprime x m := by
  simp only [Nat.Coprime]
  rw [← Nat.gcd_rec m x, Nat.gcd_comm m x]

private lemma sub_mod_eq_nat_sub_mod {m n q : ℕ} (hm : 0 < m) (hqn : q ≤ n) :
    (n + m - q % m) % m = (n - q) % m := by
  have hqm : q % m < m := Nat.mod_lt q hm
  have hdiv : m * (q / m) + q % m = q := Nat.div_add_mod q m
  have hq_ge : q % m ≤ q := Nat.mod_le q m
  have h1 : m * (q / m + 1) = m * (q / m) + m := by ring
  have hsum : n + m - q % m = (n - q) + m * (q / m + 1) := by omega
  rw [hsum, Nat.add_mul_mod_self_left]

lemma sub_mod_eq_of_le {m n a : ℕ} (hmn : m ≤ n) (ha : a < m) :
    (n + m - a % m) % m = (n - a) % m :=
  sub_mod_eq_nat_sub_mod (by omega) (by omega)

lemma coprime_sub_mod_iff {m n a : ℕ} (hmn : m ≤ n) (ha : a < m) :
    Nat.Coprime ((n + m - a % m) % m) m ↔ Nat.Coprime (n - a) m := by
  rw [sub_mod_eq_of_le hmn ha, coprime_mod_iff]

lemma mem_validResidues_of_le {m n a : ℕ} (hmn : m ≤ n) :
    a ∈ validResidues m n ↔ a < m ∧ Nat.Coprime a m ∧ Nat.Coprime (n - a) m := by
  simp only [validResidues, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ha => and_congr_right fun _ => ?_
  exact coprime_sub_mod_iff hmn ha

lemma mod_mem_validResidues_iff {m n q : ℕ} (hm : 0 < m) (hqn : q ≤ n) :
    q % m ∈ validResidues m n ↔ Nat.Coprime q m ∧ Nat.Coprime (n - q) m := by
  simp only [validResidues, Finset.mem_filter, Finset.mem_range, Nat.mod_lt q hm, true_and,
    Nat.mod_mod]
  rw [sub_mod_eq_nat_sub_mod hm hqn, coprime_mod_iff, coprime_mod_iff]

lemma sub_mod_involutive {m n a : ℕ} (ha : a < m) :
    (n + m - ((n + m - a % m) % m) % m) % m = a := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_mod]
  have hdiv : m * ((n + m - a) / m) + (n + m - a) % m = n + m - a :=
    Nat.div_add_mod (n + m - a) m
  have hsum : n + m - (n + m - a) % m = a + m * ((n + m - a) / m) := by omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma sub_mod_mem_validResidues {m n a : ℕ} (ha : a ∈ validResidues m n) :
    (n + m - a % m) % m ∈ validResidues m n := by
  simp only [validResidues, Finset.mem_filter, Finset.mem_range] at ha ⊢
  have hm : 0 < m := by omega
  refine ⟨Nat.mod_lt _ hm, ha.2.2, ?_⟩
  rw [sub_mod_involutive ha.1]
  exact ha.2.1

lemma validResidues_bijOn_sub_mod (m n : ℕ) :
    Set.BijOn (fun a => (n + m - a % m) % m)
      (validResidues m n : Set ℕ) (validResidues m n : Set ℕ) := by
  refine ⟨fun a ha => sub_mod_mem_validResidues ha, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hEq
    dsimp only at hEq
    have hlt₁ : a₁ < m := (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)
    have hlt₂ : a₂ < m := (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)
    have h1 := sub_mod_involutive (n := n) hlt₁
    have h2 := sub_mod_involutive (n := n) hlt₂
    rw [← h1, ← h2, hEq]
  · intro b hb
    have hlt : b < m := (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
    exact ⟨(n + m - b % m) % m, sub_mod_mem_validResidues hb, sub_mod_involutive hlt⟩

lemma nat_sub_mod_mem_validResidues {m n a : ℕ} (hmn : m ≤ n) (ha : a ∈ validResidues m n) :
    (n - a) % m ∈ validResidues m n := by
  have hlt : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  rw [← sub_mod_eq_of_le hmn hlt]
  exact sub_mod_mem_validResidues ha

lemma nat_sub_mod_involutive {m n a : ℕ} (hmn : m ≤ n) (ha : a < m) :
    (n - (n - a) % m) % m = a := by
  have hm : 0 < m := by omega
  have hlt : (n - a) % m < m := Nat.mod_lt _ hm
  rw [← sub_mod_eq_of_le hmn hlt, ← sub_mod_eq_of_le hmn ha]
  exact sub_mod_involutive ha

lemma validResidues_bijOn_sub {m n : ℕ} (hmn : m ≤ n) :
    Set.BijOn (fun a => (n - a) % m)
      (validResidues m n : Set ℕ) (validResidues m n : Set ℕ) := by
  refine (validResidues_bijOn_sub_mod m n).congr fun a ha => ?_
  have hlt : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  exact sub_mod_eq_of_le hmn hlt

lemma sum_validResidues_sub {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    ∑ a ∈ validResidues m n, f ((n - a) % m) = ∑ a ∈ validResidues m n, f a := by
  refine Finset.sum_bij (fun a _ => (n - a) % m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    exact nat_sub_mod_mem_validResidues hmn ha
  · intro a₁ ha₁ a₂ ha₂ hEq
    have hlt₁ : a₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have hlt₂ : a₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    have h1 := nat_sub_mod_involutive hmn hlt₁
    have h2 := nat_sub_mod_involutive hmn hlt₂
    rw [← h1, ← h2, hEq]
  · intro b hb
    have hlt : b < m := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    exact ⟨(n - b) % m, nat_sub_mod_mem_validResidues hmn hb, nat_sub_mod_involutive hmn hlt⟩

lemma psiW_one (n : ℕ) : psiW 1 n = 1 := by
  simp [psiW, validResidues]

lemma psiW_le_totient (m n : ℕ) : psiW m n ≤ m.totient := by
  rw [psiW, Nat.totient_eq_card_coprime]
  refine Finset.card_le_card fun a ha => ?_
  simp only [validResidues, Finset.mem_filter, Finset.mem_range] at ha ⊢
  exact ⟨ha.1, ha.2.1.symm⟩

lemma singSeries_nonneg (m n : ℕ) : 0 ≤ singSeries m n := by
  unfold singSeries
  positivity

lemma singSeries_one (n : ℕ) : singSeries 1 n = 1 := by
  simp [singSeries, psiW_one]

theorem singSeries_le {m n : ℕ} (hm : 0 < m) :
    singSeries m n ≤ (m : ℝ) / (m.totient : ℝ) := by
  have hphi_pos : (0 : ℝ) < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have hpsi : (psiW m n : ℝ) ≤ (m.totient : ℝ) := by
    exact_mod_cast psiW_le_totient m n
  have hle : ((m : ℝ) * (psiW m n : ℝ)) / ((m.totient : ℝ) ^ 2) ≤
      ((m : ℝ) * (m.totient : ℝ)) / ((m.totient : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hpsi (Nat.cast_nonneg m)
  have heq : ((m : ℝ) * (m.totient : ℝ)) / ((m.totient : ℝ) ^ 2) =
      (m : ℝ) / (m.totient : ℝ) := by
    field_simp
  unfold singSeries
  linarith only [hle, heq]

private lemma sub_mod_dvd {d m n a : ℕ} (hdm : d ∣ m) (hm : 0 < m) (ha : a < m) :
    ((n + m - a) % m) % d = (n + d - a % d) % d := by
  rw [Nat.mod_mod_of_dvd _ hdm]
  rcases hdm with ⟨q, rfl⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_right hm
  have had_lt : a / d < q := by
    rw [Nat.div_lt_iff_lt_mul hd]
    simpa [mul_comm] using ha
  have hdiv : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hmod : a % d < d := Nat.mod_lt a hd
  have hq_eq : q = a / d + 1 + (q - a / d - 1) := by omega
  have hm_eq : d * q = d * (a / d) + d + d * (q - a / d - 1) := by
    calc
      d * q = d * (a / d + 1 + (q - a / d - 1)) := by rw [← hq_eq]
      _ = d * (a / d) + d + d * (q - a / d - 1) := by ring
  have hsub : n + d * q - a = (n + d - a % d) + d * (q - a / d - 1) := by omega
  rw [hsub, Nat.add_mul_mod_self_left]

private lemma mem_validResidues_mul_iff {m₁ m₂ n a : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ha : a < m₁ * m₂) :
    a ∈ validResidues (m₁ * m₂) n ↔
      a % m₁ ∈ validResidues m₁ n ∧ a % m₂ ∈ validResidues m₂ n := by
  have hm : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  simp only [validResidues, Finset.mem_filter, Finset.mem_range, ha, true_and,
    Nat.mod_eq_of_lt ha, Nat.mod_lt a hm₁, Nat.mod_lt a hm₂, Nat.mod_mod]
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  rw [← coprime_mod_iff a m₁, ← coprime_mod_iff a m₂]
  rw [← coprime_mod_iff ((n + m₁ * m₂ - a) % (m₁ * m₂)) m₁,
    ← coprime_mod_iff ((n + m₁ * m₂ - a) % (m₁ * m₂)) m₂]
  rw [sub_mod_dvd ⟨m₂, rfl⟩ hm ha, sub_mod_dvd ⟨m₁, mul_comm m₁ m₂⟩ hm ha]
  tauto

theorem psiW_mul {m₁ m₂ n : ℕ} (h : Nat.Coprime m₁ m₂) :
    psiW (m₁ * m₂) n = psiW m₁ n * psiW m₂ n := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · simp [psiW, validResidues]
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · simp [psiW, validResidues]
  have hm : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  unfold psiW
  rw [← Finset.card_product]
  refine Finset.card_bij (fun a _ => (a % m₁, a % m₂)) ?_ ?_ ?_
  · intro a ha
    have halt : a < m₁ * m₂ := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    exact Finset.mem_product.mpr ((mem_validResidues_mul_iff hm₁ hm₂ halt).mp ha)
  · intro a₁ ha₁ a₂ ha₂ hEq
    have halt₁ : a₁ < m₁ * m₂ := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have halt₂ : a₂ < m₁ * m₂ := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    have h1 : a₁ ≡ a₂ [MOD m₁] := congrArg Prod.fst hEq
    have h2 : a₁ ≡ a₂ [MOD m₂] := congrArg Prod.snd hEq
    have h12 : a₁ ≡ a₂ [MOD m₁ * m₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt halt₁, Nat.mod_eq_of_lt halt₂] using h12
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    have hlt₁ : p.1 < m₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp₁).1
    have hlt₂ : p.2 < m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hp₂).1
    let x := (Nat.chineseRemainder h p.1 p.2).val
    have hx₁ : x ≡ p.1 [MOD m₁] := (Nat.chineseRemainder h p.1 p.2).property.1
    have hx₂ : x ≡ p.2 [MOD m₂] := (Nat.chineseRemainder h p.1 p.2).property.2
    let a := x % (m₁ * m₂)
    have halt : a < m₁ * m₂ := Nat.mod_lt x hm
    have ha₁ : a % m₁ = p.1 := by
      dsimp only [a]
      rw [Nat.mod_mod_of_dvd x ⟨m₂, rfl⟩, hx₁, Nat.mod_eq_of_lt hlt₁]
    have ha₂ : a % m₂ = p.2 := by
      dsimp only [a]
      rw [Nat.mod_mod_of_dvd x ⟨m₁, mul_comm m₁ m₂⟩, hx₂, Nat.mod_eq_of_lt hlt₂]
    refine ⟨a, ?_, Prod.ext ha₁ ha₂⟩
    exact (mem_validResidues_mul_iff hm₁ hm₂ halt).mpr ⟨ha₁.symm ▸ hp₁, ha₂.symm ▸ hp₂⟩

theorem singSeries_mul {m₁ m₂ n : ℕ} (h : Nat.Coprime m₁ m₂) :
    singSeries (m₁ * m₂) n = singSeries m₁ n * singSeries m₂ n := by
  simp only [singSeries, psiW_mul h, Nat.totient_mul h, Nat.cast_mul]
  rw [div_mul_div_comm, mul_pow]
  congr 1
  ring

private lemma prime_sub_mod_eq_zero_iff {p n r : ℕ} (hp : 0 < p) (hr : r < p) :
    (n + p - r) % p = 0 ↔ r = n % p := by
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hnmod : n % p < p := Nat.mod_lt n hp
  have hsum : n + p - r = (n % p + p - r) + p * (n / p) := by omega
  rw [hsum, Nat.add_mul_mod_self_left]
  constructor
  · intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨k, hk⟩
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · have hmul : p * (k + 1 + 1) = p * k + 2 * p := by ring
        omega
    subst hk1
    omega
  · rintro rfl
    have hsub : n % p + p - n % p = p := by omega
    rw [hsub, Nat.mod_self]

private lemma mem_validResidues_prime_pow_iff {p e n a : ℕ}
    (hp : Nat.Prime p) (he : 1 ≤ e) :
    a ∈ validResidues (p ^ e) n ↔ a < p ^ e ∧ a % p ≠ 0 ∧ a % p ≠ n % p := by
  simp only [validResidues, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ha => ?_
  rw [Nat.mod_eq_of_lt ha]
  have hcop_iff : ∀ x : ℕ, Nat.Coprime x (p ^ e) ↔ x % p ≠ 0 := fun x => by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < e) x p,
      Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [hcop_iff a, hcop_iff ((n + p ^ e - a) % p ^ e)]
  rw [sub_mod_dvd (dvd_pow_self p (by omega)) (pow_pos hp.pos e) ha]
  simp only [ne_eq, prime_sub_mod_eq_zero_iff hp.pos (Nat.mod_lt a hp.pos)]

private lemma psiW_prime_pow_eq {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    psiW (p ^ e) n =
      p ^ (e - 1) * ((Finset.range p).filter fun r => r ≠ 0 ∧ r ≠ n % p).card := by
  have hpe : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  unfold psiW
  rw [← Finset.card_range (p ^ (e - 1)), ← Finset.card_product]
  refine Finset.card_bij (fun a _ => (a / p, a % p)) ?_ ?_ ?_
  · intro a ha
    rcases (mem_validResidues_prime_pow_iff hp he).mp ha with ⟨halt, h0, hn⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp.pos]
      simpa [hpe] using halt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hp.pos), h0, hn⟩
  · intro a₁ _ a₂ _ hEq
    have hdiv : a₁ / p = a₂ / p := congrArg Prod.fst hEq
    have hmod : a₁ % p = a₂ % p := congrArg Prod.snd hEq
    calc
      a₁ = p * (a₁ / p) + a₁ % p := (Nat.div_add_mod a₁ p).symm
      _ = p * (a₂ / p) + a₂ % p := by rw [hdiv, hmod]
      _ = a₂ := Nat.div_add_mod a₂ p
  · intro qr hqr
    rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
    have hq_lt : qr.1 < p ^ (e - 1) := Finset.mem_range.mp hq
    rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr0, hrn⟩
    have hr_lt : qr.2 < p := Finset.mem_range.mp hr_mem
    let a := p * qr.1 + qr.2
    have ha_div : a / p = qr.1 := by
      dsimp only [a]
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
    have ha_mod : a % p = qr.2 := by
      dsimp only [a]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have ha_lt : a < p ^ e := by
      rw [hpe]
      have h1 : qr.1 + 1 ≤ p ^ (e - 1) := hq_lt
      have h2 : p * (qr.1 + 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p h1
      have h3 : p * (qr.1 + 1) = p * qr.1 + p := by ring
      have h4 : p * p ^ (e - 1) = p ^ (e - 1) * p := by ring
      dsimp only [a]
      omega
    refine ⟨a, ?_, Prod.ext ha_div ha_mod⟩
    exact (mem_validResidues_prime_pow_iff hp he).mpr
      ⟨ha_lt, ha_mod.symm ▸ hr0, ha_mod.symm ▸ hrn⟩

theorem psiW_prime_pow_dvd {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (hdvd : p ∣ n) :
    psiW (p ^ e) n = (p ^ e).totient := by
  rw [psiW_prime_pow_eq hp he, Nat.totient_prime_pow hp (by omega : 0 < e)]
  have hn0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hset : ((Finset.range p).filter fun r => r ≠ 0 ∧ r ≠ n % p) =
      (Finset.range p).erase 0 := by
    ext r
    simp [hn0, Finset.mem_erase, and_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]

theorem psiW_prime_pow_not_dvd {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (hndvd : ¬ p ∣ n) :
    psiW (p ^ e) n = p ^ (e - 1) * (p - 2) := by
  rw [psiW_prime_pow_eq hp he]
  have hn0 : n % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hndvd
  have hset : ((Finset.range p).filter fun r => r ≠ 0 ∧ r ≠ n % p) =
      ((Finset.range p).erase 0).erase (n % p) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    tauto
  have hmem : n % p ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨hn0, Finset.mem_range.mpr (Nat.mod_lt n hp.pos)⟩
  rw [hset, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]
  rfl

theorem psiW_two_pow_even {e n : ℕ} (he : 1 ≤ e) (hn : Even n) :
    psiW (2 ^ e) n = 2 ^ (e - 1) := by
  rw [psiW_prime_pow_dvd Nat.prime_two he (even_iff_two_dvd.mp hn),
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < e)]
  simp

theorem singSeries_prime_pow_dvd {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (hdvd : p ∣ n) :
    singSeries (p ^ e) n = (p : ℝ) / ((p : ℝ) - 1) := by
  unfold singSeries
  rw [psiW_prime_pow_dvd hp he hdvd, Nat.totient_prime_pow hp (by omega : 0 < e)]
  have hpe : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [hpe]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
  have hpow_ne : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by linarith only [hp2])
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

theorem singSeries_prime_pow_not_dvd {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hndvd : ¬ p ∣ n) :
    singSeries (p ^ e) n = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  unfold singSeries
  rw [psiW_prime_pow_not_dvd hp he hndvd, Nat.totient_prime_pow hp (by omega : 0 < e)]
  have hpe : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [hpe]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
  have hpow_ne : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by linarith only [hp2])
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hp.one_le, Nat.cast_sub hp.two_le, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

theorem singSeries_prime_pow_not_dvd_eq_mul {p e n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hndvd : ¬ p ∣ n) :
    singSeries (p ^ e) n = ((p : ℝ) * ((p : ℝ) - 2)) / (((p : ℝ) - 1) ^ 2) := by
  rw [singSeries_prime_pow_not_dvd hp he hndvd]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
  field_simp
  ring

theorem singSeries_two_pow_even {e n : ℕ} (he : 1 ≤ e) (hn : Even n) :
    singSeries (2 ^ e) n = 2 := by
  rw [singSeries_prime_pow_dvd Nat.prime_two he (even_iff_two_dvd.mp hn)]
  norm_num

private lemma singSeries_prod_prime_pow (S : Finset ℕ) (e : ℕ → ℕ) (n : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    singSeries (∏ p ∈ S, p ^ e p) n = ∏ p ∈ S, singSeries (p ^ e p) n := by
  induction S using Finset.induction_on with
  | empty =>
    simp [singSeries_one]
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, singSeries_mul hcop, ih hs]

theorem singSeries_eq_prod_primeFactors {m n : ℕ} (hm : 0 < m) :
    singSeries m n = ∏ p ∈ m.primeFactors, singSeries (p ^ m.factorization p) n := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  conv_lhs => rw [← hprod]
  exact singSeries_prod_prime_pow m.primeFactors m.factorization n
    (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma one_sub_sum_le_prod_one_sub (s : Finset ℕ) (a : ℕ → ℝ)
    (ha0 : ∀ x ∈ s, 0 ≤ a x) (ha1 : ∀ x ∈ s, a x ≤ 1) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 - a x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ y ∈ s, 0 ≤ a y := fun y hy => ha0 y (Finset.mem_insert_of_mem hy)
    have hs1 : ∀ y ∈ s, a y ≤ 1 := fun y hy => ha1 y (Finset.mem_insert_of_mem hy)
    have hih : 1 - ∑ y ∈ s, a y ≤ ∏ y ∈ s, (1 - a y) := ih hs0 hs1
    have hsum_nonneg : 0 ≤ ∑ y ∈ s, a y := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have h1 : (1 - a x) * (1 - ∑ y ∈ s, a y) ≤ (1 - a x) * ∏ y ∈ s, (1 - a y) :=
      mul_le_mul_of_nonneg_left hih (by linarith only [hx1])
    have hexp : (1 - a x) * (1 - ∑ y ∈ s, a y) =
        1 - (a x + ∑ y ∈ s, a y) + a x * ∑ y ∈ s, a y := by ring
    have hmul : 0 ≤ a x * ∑ y ∈ s, a y := mul_nonneg hx0 hsum_nonneg
    linarith only [h1, hexp, hmul]

private lemma sum_Ico_telescope (N : ℕ) :
    ∑ k ∈ Finset.Ico 3 (N + 3), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      (1 : ℝ) / 2 - 1 / ((N : ℝ) + 2) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hmem : N + 3 ∉ Finset.Ico 3 (N + 3) := by simp
    have hIco : Finset.Ico 3 (N + 1 + 3) = insert (N + 3) (Finset.Ico 3 (N + 3)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert hmem, ih]
    have h1 : ((N + 3 : ℕ) : ℝ) - 1 = (N : ℝ) + 2 := by push_cast; ring
    have h2 : ((N + 3 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [h1, h2]
    ring

private lemma inv_sq_two_mul_le {k : ℕ} (hk : 3 ≤ k) :
    1 / (2 * (k : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hkR]
  have hdiff :
      (1 / 4 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) - 1 / (2 * (k : ℝ)) ^ 2 =
        1 / (4 * ((k : ℝ) - 1) * (k : ℝ) ^ 2) := by
    field_simp
    ring
  have hnonneg : (0 : ℝ) ≤ 1 / (4 * ((k : ℝ) - 1) * (k : ℝ) ^ 2) := by positivity
  linarith only [hdiff, hnonneg]

private lemma sum_inv_sq_primes_ge_seven_le {T : Finset ℕ} {m : ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p ∧ 7 ≤ p ∧ p ≤ m) :
    ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ (1 : ℝ) / 8 := by
  have hodd : ∀ p ∈ T, 2 * ((p - 1) / 2) + 1 = p := by
    intro p hp
    rcases hT p hp with ⟨hprime, h7, _⟩
    rcases hprime.odd_of_ne_two (by omega) with ⟨k, hk⟩
    omega
  have hcast : ∀ p ∈ T, (p : ℝ) - 1 = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
    intro p hp
    have ho := hodd p hp
    have hoR : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast ho
    linarith only [hoR]
  have hstep1 :
      ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 =
        ∑ p ∈ T, (1 : ℝ) / (2 * (((p - 1) / 2 : ℕ) : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hcast p hp]
  let g : ℕ → ℕ := fun p => (p - 1) / 2
  have hinj : Set.InjOn g (T : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only [g] at hEq
    have h1 := hodd p₁ hp₁
    have h2 := hodd p₂ hp₂
    omega
  have hstep2 :
      ∑ p ∈ T, (1 : ℝ) / (2 * (((p - 1) / 2 : ℕ) : ℝ)) ^ 2 =
        ∑ k ∈ T.image g, (1 : ℝ) / (2 * (k : ℝ)) ^ 2 :=
    (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ)) ^ 2) hinj).symm
  have hsub : T.image g ⊆ Finset.Ico 3 ((m + 1) + 3) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    rcases hT p hp with ⟨_, h7, hle⟩
    exact Finset.mem_Ico.mpr ⟨by dsimp only [g]; omega, by dsimp only [g]; omega⟩
  have hstep3 :
      ∑ k ∈ T.image g, (1 : ℝ) / (2 * (k : ℝ)) ^ 2 ≤
        ∑ k ∈ Finset.Ico 3 ((m + 1) + 3), (1 : ℝ) / (2 * (k : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hstep4 :
      ∑ k ∈ Finset.Ico 3 ((m + 1) + 3), (1 : ℝ) / (2 * (k : ℝ)) ^ 2 ≤
        ∑ k ∈ Finset.Ico 3 ((m + 1) + 3),
          (1 / 4 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => inv_sq_two_mul_le (Finset.mem_Ico.mp hk).1
  have hstep5 :
      ∑ k ∈ Finset.Ico 3 ((m + 1) + 3),
          (1 / 4 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        (1 / 4 : ℝ) * ((1 : ℝ) / 2 - 1 / (((m + 1 : ℕ) : ℝ) + 2)) := by
    rw [← Finset.mul_sum, sum_Ico_telescope]
  have hpos : (0 : ℝ) ≤ 1 / (((m + 1 : ℕ) : ℝ) + 2) := by positivity
  linarith only [hstep1, hstep2, hstep3, hstep4, hstep5, hpos]

private lemma odd_prime_factor_ge {m n p : ℕ} (hm : 0 < m)
    (hp_mem : p ∈ m.primeFactors) (hp3 : 3 ≤ p) :
    1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ singSeries (p ^ m.factorization p) n := by
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have he : 1 ≤ m.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hm.ne' hdvd_m
  by_cases hdvd : p ∣ n
  · rw [singSeries_prime_pow_dvd hp he hdvd]
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hpR]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_le_div hp1_pos]
      linarith only [hpR]
    have hsq : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith only [hge1, hsq]
  · rw [singSeries_prime_pow_not_dvd hp he hdvd]

private lemma prod_eq_ite_mul_erase (s : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) :
    ∏ p ∈ s, f p = (if q ∈ s then f q else 1) * ∏ p ∈ s.erase q, f p := by
  split_ifs with hq
  · rw [Finset.mul_prod_erase s f hq]
  · rw [one_mul, Finset.erase_eq_of_notMem hq]

private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    have hfx : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hfgx : f x ≤ g x := hfg x (Finset.mem_insert_self x s)
    have hfs : 0 ≤ ∏ y ∈ s, f y :=
      Finset.prod_nonneg fun y hy => hf y (Finset.mem_insert_of_mem hy)
    have ih' := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
      (fun y hy => hfg y (Finset.mem_insert_of_mem hy))
    exact mul_le_mul hfgx ih' hfs (hfx.trans hfgx)

theorem singSeries_ge {m n : ℕ} (hm : 0 < m) (h2m : 2 ∣ m) (hn : Even n) :
    (6 : ℝ) / 5 ≤ singSeries m n := by
  rw [singSeries_eq_prod_primeFactors hm]
  let f : ℕ → ℝ := fun p => singSeries (p ^ m.factorization p) n
  change (6 : ℝ) / 5 ≤ ∏ p ∈ m.primeFactors, f p
  have h2mem : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm.ne'⟩
  have h2e : 1 ≤ m.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm.ne' h2m
  have hf2 : f 2 = 2 := singSeries_two_pow_even h2e hn
  let S := m.primeFactors.erase 2
  let S3 := S.erase 3
  let T := S3.erase 5
  have hsplit : ∏ p ∈ m.primeFactors, f p =
      2 * ((if 3 ∈ S then f 3 else 1) *
        ((if 5 ∈ S3 then f 5 else 1) * ∏ p ∈ T, f p)) := by
    rw [← Finset.mul_prod_erase m.primeFactors f h2mem, hf2]
    congr 1
    rw [prod_eq_ite_mul_erase S f 3, prod_eq_ite_mul_erase S3 f 5]
  rw [hsplit]
  have h3 : (3 : ℝ) / 4 ≤ if 3 ∈ S then f 3 else 1 := by
    split_ifs with h3S
    · have h3m : 3 ∈ m.primeFactors := Finset.mem_of_mem_erase h3S
      have h : 1 - 1 / ((3 : ℝ) - 1) ^ 2 ≤ f 3 := by
        simpa [f] using odd_prime_factor_ge (n := n) (p := 3) hm h3m (by omega)
      have hnum : (3 : ℝ) / 4 = 1 - 1 / ((3 : ℝ) - 1) ^ 2 := by norm_num
      linarith only [h, hnum]
    · norm_num
  have h5 : (15 : ℝ) / 16 ≤ if 5 ∈ S3 then f 5 else 1 := by
    split_ifs with h5S
    · have h5m : 5 ∈ m.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5S)
      have h : 1 - 1 / ((5 : ℝ) - 1) ^ 2 ≤ f 5 := by
        simpa [f] using odd_prime_factor_ge (n := n) (p := 5) hm h5m (by omega)
      have hnum : (15 : ℝ) / 16 = 1 - 1 / ((5 : ℝ) - 1) ^ 2 := by norm_num
      linarith only [h, hnum]
    · norm_num
  have hT_props : ∀ p ∈ T, Nat.Prime p ∧ 7 ≤ p ∧ p ≤ m := by
    intro p hpT
    have hne5 : p ≠ 5 := (Finset.mem_erase.mp hpT).1
    have hpS3 : p ∈ S3 := (Finset.mem_erase.mp hpT).2
    have hne3 : p ≠ 3 := (Finset.mem_erase.mp hpS3).1
    have hpS : p ∈ S := (Finset.mem_erase.mp hpS3).2
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    have hpm : p ∈ m.primeFactors := (Finset.mem_erase.mp hpS).2
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpm
    have hle : p ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hpm)
    have h2le : 2 ≤ p := hprime.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hprime
    have hne6 : p ≠ 6 := fun h => by subst h; norm_num at hprime
    exact ⟨hprime, by omega, hle⟩
  have hT : (7 : ℝ) / 8 ≤ ∏ p ∈ T, f p := by
    have hterm_le : ∀ p ∈ T, 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ f p := by
      intro p hpT
      have hpm : p ∈ m.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpT))
      exact odd_prime_factor_ge hm hpm (by have := (hT_props p hpT).2.1; omega)
    have ha0 : ∀ p ∈ T, (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := fun _ _ => by positivity
    have ha1 : ∀ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      intro p hpT
      have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT_props p hpT).2.1
      have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpR]
      exact div_le_one_of_le₀ hsq (by positivity)
    have hprod_le : ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ ∏ p ∈ T, f p := by
      refine prod_le_prod_of_nonneg (fun p hpT => ?_) hterm_le
      have := ha1 p hpT
      linarith only [this]
    have hweier := one_sub_sum_le_prod_one_sub T (fun p => 1 / ((p : ℝ) - 1) ^ 2) ha0 ha1
    have hsum := sum_inv_sq_primes_ge_seven_le hT_props
    linarith only [hprod_le, hweier, hsum]
  have hmul1 : (15 : ℝ) / 16 * (7 / 8) ≤
      (if 5 ∈ S3 then f 5 else 1) * ∏ p ∈ T, f p :=
    mul_le_mul h5 hT (by norm_num) (by linarith only [h5])
  have hmul2 : (3 : ℝ) / 4 * ((15 / 16) * (7 / 8)) ≤
      (if 3 ∈ S then f 3 else 1) * ((if 5 ∈ S3 then f 5 else 1) * ∏ p ∈ T, f p) :=
    mul_le_mul h3 hmul1 (by norm_num) (by linarith only [h3])
  linarith only [hmul2]

theorem singSeries_pos {m n : ℕ} (hm : 0 < m) (h2m : 2 ∣ m) (hn : Even n) :
    0 < singSeries m n := by
  have h := singSeries_ge hm h2m hn
  linarith only [h]

theorem psiW_pos {m n : ℕ} (hm : 0 < m) (h2m : 2 ∣ m) (hn : Even n) :
    0 < psiW m n := by
  by_contra h0
  have hpsi : psiW m n = 0 := by omega
  have hpos := singSeries_pos hm h2m hn
  simp [singSeries, hpsi] at hpos

end Fb09
