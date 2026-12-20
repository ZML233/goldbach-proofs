import Conjectures.Goldbach.FnsIrreducibility.Proof002

/- SignsLocal -/
section
namespace Mazur8

variable {p q : ℕ} {a b c : ℤ} {j z : ℚ}

def matchesSign (p m q : ℕ) : Prop :=
  (q % m = 1 ∧ q % p = 1) ∨ (q % m = m - 1 ∧ q % p = p - 1)

def localJ (p q : ℕ) [Fact q.Prime] (b c : ℤ) : ZMod q :=
  1728 * (b : ZMod q)^3 / (c : ZMod q)^p

theorem reduced_dvd_product {u v : ℤ} (he : z.num * v = u * (z.den : ℤ)) :
    z.num * (z.den : ℤ) ∣ u * v := by
  have h := z.isCoprime_num_den
  exact mul_dvd_mul (h.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _))
    (h.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _))

theorem good_test_prime (h6 : (6 : ℤ) ∣ c) (h : c^2 ∣ z.num - (z.den : ℤ))
    (hq : q.Prime) (hd : (q : ℤ) ∣ z.num * (z.den : ℤ)) :
    3 < q ∧ ¬ (q : ℤ) ∣ c := by
  have hu : ¬ (q : ℤ) ∣ c :=
    fun hc => (Nat.prime_iff_prime_int.mp hq).not_isUnit ((reduced_support h).isUnit_of_dvd' hc hd)
  have h2 : q ≠ 2 := fun e => hu (e.symm ▸ (by decide : (2 : ℤ) ∣ 6).trans h6)
  have h3 : q ≠ 3 := fun e => hu (e.symm ▸ (by decide : (3 : ℤ) ∣ 6).trans h6)
  exact ⟨by have := hq.two_le; omega, hu⟩

section LocalPrime
variable [hq : Fact q.Prime]

private theorem local_J_eq {u : ℤ} (h : ¬ (q : ℤ) ∣ c)
    (hd : (q : ℤ) ∣ 1728 * b^3 - u * c^p) :
    localJ p q b c = u := by
  have hc : (c : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  push_cast at hz
  exact (div_eq_iff (pow_ne_zero p hc)).mpr (sub_eq_zero.mp hz)

private theorem local_pair {u v : ℤ} (h6 : (6 : ℤ) ∣ c)
    (h : c^2 ∣ z.num - (z.den : ℤ))
    (he : z.num * (1728 * b^3 - u * c^p) = (1728 * b^3 - v * c^p) * (z.den : ℤ))
    (hd : (q : ℤ) ∣ z.num * (z.den : ℤ)) :
    3 < q ∧ ¬ (q : ℤ) ∣ c ∧ (localJ p q b c = u ∨ localJ p q b c = v) := by
  obtain ⟨hl, hc⟩ := good_test_prime h6 h hq.out hd
  refine ⟨hl, hc, ?_⟩
  rcases (Nat.prime_iff_prime_int.mp hq.out).dvd_mul.mp
      (hd.trans (reduced_dvd_product he)) with hv | hu
  · exact Or.inr (local_J_eq hc hv)
  · exact Or.inl (local_J_eq hc hu)

theorem three_local (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p)
    (hd : (q : ℤ) ∣ (cmThree j).num * ((cmThree j).den : ℤ)) :
    3 < q ∧ ¬ (q : ℤ) ∣ c ∧ (localJ p q b c = 0 ∨ localJ p q b c = 54000) := by
  have hu := (primitive_coprime hp cop he).2
  have hb : b ≠ 0 := by
    intro hb
    have h := hu.isUnit_of_dvd (hb ▸ dvd_zero _)
    exact (by decide : ¬ IsUnit (6 : ℤ)) (isUnit_of_dvd_unit h6 h)
  have h := three_identity hb hc hj
  have hs := three_congruence hp h6 hc cop he hj
  have e : (cmThree j).num * (1728 * b^3 - 0 * c^p) =
      (1728 * b^3 - 54000 * c^p) * ((cmThree j).den : ℤ) := by
    linear_combination 432*h
  simpa only [Int.cast_zero, Int.cast_ofNat] using local_pair h6 hs e hd

theorem four_local (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p)
    (hd : (q : ℤ) ∣ (cmFour j).num * ((cmFour j).den : ℤ)) :
    3 < q ∧ ¬ (q : ℤ) ∣ c ∧ (localJ p q b c = 1728 ∨ localJ p q b c = 287496) := by
  have hu := (primitive_coprime hp cop he).1
  have ha : a ≠ 0 := by
    intro ha
    have h := hu.isUnit_of_dvd (ha ▸ dvd_zero _)
    exact (by decide : ¬ IsUnit (6 : ℤ)) (isUnit_of_dvd_unit h6 h)
  have h := four_identity ha hc he hj
  have hs := four_congruence hp h6 hc cop he hj
  have e : (cmFour j).num * (1728 * b^3 - 1728 * c^p) =
      (1728 * b^3 - 287496 * c^p) * ((cmFour j).den : ℤ) := by
    rw [show b^3 = c^p - a^2 by rw [← he]; ring]
    linear_combination -216*h
  simpa only [Int.cast_ofNat] using local_pair h6 hs e hd

end LocalPrime

variable [Fact p.Prime]

theorem signs_three_local (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hs : ∀ (q : ℕ) [Fact q.Prime], 3 < q → ¬ (q : ℤ) ∣ c →
      (localJ p q b c = 0 ∨ localJ p q b c = 54000) → matchesSign p 3 q) :
    (p : ℤ) ∣ c := by
  have hj : 1728 * (b : ℚ)^3 / (c : ℚ)^p = _ := rfl
  refine signs_three_rat hp h6 hc cop he hj ?_
  intro q hq hd
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hl, hu, hv⟩ := three_local hp h6 hc cop he hj hd
  exact hs q hl hu hv

theorem signs_four_local (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hs : ∀ (q : ℕ) [Fact q.Prime], 3 < q → ¬ (q : ℤ) ∣ c →
      (localJ p q b c = 1728 ∨ localJ p q b c = 287496) → matchesSign p 4 q) :
    (p : ℤ) ∣ c := by
  have hj : 1728 * (b : ℚ)^3 / (c : ℚ)^p = _ := rfl
  refine signs_four_rat hp h6 hc cop he hj ?_
  intro q hq hd
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hl, hu, hv⟩ := four_local hp h6 hc cop he hj hd
  exact hs q hl hu hv

end Mazur8
end

/- CMMatrix -/
section
namespace Mazur8
def splits (d q : ℕ) : Prop :=
  if d = 8 then q % 8 = 1 ∨ q % 8 = 3
  else if d = 7 then q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4
  else q % d = 1

def inert (d q : ℕ) : Prop :=
  if d = 8 then q % 8 = 5 ∨ q % 8 = 7
  else if d = 7 then q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6
  else q % d = d - 1

def PrimeSign (p d q : ℕ) : Prop :=
  (splits d q ∧ (q : ZMod p) = 1) ∨ (inert d q ∧ (q : ZMod p) = -1)

variable {p d q : ℕ} [hp : Fact p.Prime] {E : WeierstrassCurve ℚ}

theorem match_small (hd : d = 3 ∨ d = 4) (h : PrimeSign p d q) : matchesSign p d q := by
  have hu : Fact (1 < p) := ⟨hp.out.one_lt⟩
  unfold PrimeSign splits inert at h
  simp only [ite_eq_right (show d ≠ 8 by omega),ite_eq_right (show d ≠ 7 by omega)] at h
  rcases h with ⟨hr,he⟩|⟨hr,he⟩
  · refine Or.inl ⟨hr,?_⟩
    rw [← ZMod.val_natCast,he,ZMod.val_one]
  · refine Or.inr ⟨hr,?_⟩
    rw [← ZMod.val_natCast,he]
    cases p with
    | zero => exact absurd hp.out (by decide)
    | succ p => exact ZMod.val_neg_one p

end Mazur8
end
