import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Bounds

/- A coefficient is tested on each line obtained by removing the
   largest prime factor. Nonzero endpoints suffice, since intermediate
   primes then obey the same interval restrictions. -/
noncomputable section
namespace L4Edge
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def Last (d p : ℕ) : Prop := p.Prime ∧ ∀ q ∈ d.primeFactors, q ≤ p

def Regular (a : ℕ → ℝ) : Prop :=
  ∀ d p q : ℕ, 0 < d → Last d p → Last d q → p ≤ q →
    a (p*d) ≠ 0 → a (q*d) ≠ 0 →
    ∃ (c : ℝ) (g : ℕ → ℝ), |c| ≤ 1 ∧ Antitone g ∧ (∀ r, 0 ≤ g r ∧ g r ≤ 2) ∧
      ∀ r : ℕ, r.Prime → p ≤ r → r ≤ q → a (r*d) = c * (g r - 1)

def ConstantOnPrimes (a : ℕ → ℝ) : Prop :=
  ∀ d p q : ℕ, 0 < d → Last d p → Last d q → p ≤ q →
    a (p*d) ≠ 0 → a (q*d) ≠ 0 →
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ r : ℕ, r.Prime → p ≤ r → r ≤ q → a (r*d) = c

theorem ConstantOnPrimes.regular {a : ℕ → ℝ} (h : ConstantOnPrimes a) : Regular a := by
  intro d p q hd hp hq he h₁ h₂
  obtain ⟨c,hc,ht⟩ := h d p q hd hp hq he h₁ h₂
  refine ⟨c,fun _ => 2,hc,antitone_const,fun _ => by norm_num,?_⟩
  intro r hr hr₁ hr₂
  rw [ht r hr hr₁ hr₂]
  ring

variable {N H n d p q r z : ℕ} {m : ℝ}

theorem Last.middle (hp : Last d p) (hr : r.Prime) (hle : p ≤ r) : Last d r :=
  ⟨hr,fun a ha => (hp.2 a ha).trans hle⟩

theorem Last.minimum (hp : Last d p) (hd : 1 < d) : (p*d).minFac = d.minFac := by
  have hd₀ := zero_lt_one.trans hd
  have h := Nat.minFac_prime hd.ne'
  have hm := Nat.minFac_dvd d
  refine le_antisymm (Nat.minFac_le_of_dvd h.two_le (hm.trans (dvd_mul_left _ _))) ?_
  apply min_after _ (Nat.mul_pos hp.1.pos hd₀) (by nlinarith [hp.1.one_lt])
  rw [After,Nat.primeFactors_mul hp.1.ne_zero hd₀.ne',primeFac hp.1,singleton_union,
      forall_mem_insert]
  exact ⟨hp.2 _ (h.mem_primeFactors hm hd₀.ne'),fun _ ha =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors ha).two_le
      (Nat.dvd_of_mem_primeFactors ha)⟩

theorem Last.label_eq (hp : Last d p) (hd : 0 < d) :
    label H (p*d) = if d = 1 then H else d.minFac := by
  by_cases he : d = 1
  · simp [he,label,hp.1]
  have hn : ¬ (p*d).Prime := by
    intro ht
    exact he ((ht.eq_one_or_self_of_dvd d (dvd_mul_left _ _)).resolve_right
      (by nlinarith [hp.1.one_lt]))
  rw [label,ite_eq_right hn,ite_eq_right he,hp.minimum (by omega)]

def damp (N : ℕ) (m : ℝ) (p : ℕ) : ℝ := max 0 (2 - rate m (expo N p))

theorem damp_anti (h : Level N m) : Antitone (damp N m) := by
  intro p q hpq
  have he : expo N p ≤ expo N q := by
    rcases Nat.eq_zero_or_pos p with rfl|hp
    · rw [expo_zero]
      exact div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
    exact expo_mono N hp hpq
  unfold damp rate
  exact max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl
    (div_le_div_of_nonneg_right (by linarith) (span_pos h).le)) _)

theorem damp_range (N : ℕ) (m : ℝ) (p : ℕ) : 0 ≤ damp N m p ∧ damp N m p ≤ 2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (by linarith [rate_nn m (expo N p)])⟩

theorem shade_damp (h : Level N m) (hp : expo N p < m) :
    shade N m p = damp N m p - 1 := by
  have hs : floorExp m ≤ pivot m := by
    unfold floorExp pivot span
    linarith [span_pos h,show 0 < 3*m - 1 + delta from span_pos h]
  rw [damp,max_eq_right (by linarith [rate_le h hp.le] : 0 ≤ 2-rate m (expo N p)),shade]
  split
  next he => rw [rate_below h (he.le.trans hs)]; norm_num
  rw [unit,ite_eq_left hp]
  ring

theorem factor_mul_last (hp : p.Prime) (hd : 0 < d) (he : ¬ p ∣ d) :
    factor N m (p*d) = -factor N m d * shade N m p := by
  have hv : p ∉ d.primeFactors := fun h => he (Nat.dvd_of_mem_primeFactors h)
  rw [factor,Nat.primeFactors_mul hp.ne_zero hd.ne',primeFac hp,singleton_union,
    prod_insert hv,isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr he),
    moebius_apply_prime hp,factor]
  push_cast
  ring

def leftRow (N : ℕ) (m : ℝ) (z j : ℕ) (w : Finset ℕ) : Ar := ar fun d =>
  ridge N m z d * Signs.atom false j w d.minFac

def rightRow (H N : ℕ) (m : ℝ) (z j : ℕ) (w : Finset ℕ) : Ar := ar fun f =>
  if m ≤ expo N f ∧ Clean z f then Signs.atom true j w (label H f) else 0

variable {w : Finset ℕ} {j : ℕ}

theorem left_active (hn : leftRow N m z j w n ≠ 0) : ridge N m z n ≠ 0 := by
  rw [leftRow,ar_eq] at hn
  split at hn
  · contradiction
  exact left_ne_zero_of_mul hn

theorem right_active (hn : rightRow H N m z j w n ≠ 0) : m ≤ expo N n ∧ Clean z n := by
  rw [rightRow,ar_eq] at hn
  split at hn
  · contradiction
  by_contra ht
  exact hn (ite_eq_right ht)

theorem right_constant (H N : ℕ) (m : ℝ) (z j : ℕ) (w : Finset ℕ) :
    ConstantOnPrimes (rightRow H N m z j w) := by
  intro d p q hd hp _ _ h₁ _
  obtain ⟨ha,hb⟩ := right_active h₁
  obtain ⟨h₁,h₂⟩ := (clean_mul hp.1.pos hd).mp hb
  have hz : z < p := h₁ _ hp.1.mem_primeFactors_self
  refine ⟨Signs.atom true j w (if d = 1 then H else d.minFac),Signs.abs_atom ..,?_⟩
  intro r hr hr₁ _
  have ht := hp.middle hr hr₁
  have h₃ := ha.trans (expo_mono N (Nat.mul_pos hp.1.pos hd) (Nat.mul_le_mul_right d hr₁))
  have h₄ : Clean z r := by simpa [Clean,primeFac hr] using hz.trans_le hr₁
  rw [rightRow,ar_apply (Nat.mul_pos hr.pos hd),
      ite_eq_left ⟨h₃,(clean_mul hr.pos hd).mpr ⟨h₄,h₂⟩⟩,ht.label_eq hd]

theorem far_constant (N : ℕ) (m : ℝ) : ConstantOnPrimes (far N m) := by
  intro d p q hd hp _ _ h₁ _
  obtain ⟨ha,hb⟩ := far_support h₁
  have he : d = 1 := (ha.eq_one_or_self_of_dvd d (dvd_mul_left _ _)).resolve_right
    (by nlinarith [hp.1.one_lt])
  subst d
  simp only [mul_one] at hb ⊢
  refine ⟨1,by norm_num,?_⟩
  intro r hr hr₁ _
  rw [far,ar_apply hr.pos,ite_eq_left ⟨hr,hb.trans (expo_mono N hp.1.pos hr₁)⟩]

theorem partner_constant (h : Level N m) {a : ℕ → ℝ}
    (hcut : ∀ n : ℕ, 0 < n → expo N n ≤ 0.55 → a n = partner N m n)
    (hsize : ∀ n, a n ≠ 0 → expo N n ≤ 0.55) : ConstantOnPrimes a := by
  intro d p q hd hp hq he h₁ h₂
  have hu := hsize _ h₂
  have ht (r : ℕ) (hr : r.Prime) (hrq : r ≤ q) : a (r*d) = far N m (r*d)/2 := by
    have h₀ := Nat.mul_pos hr.pos hd
    have hwide := (expo_mono N h₀ (Nat.mul_le_mul_right _ hrq)).trans hu
    rw [hcut _ h₀ hwide,partner_short h h₀ hwide]
  rw [ht _ hp.1 he] at h₁
  rw [ht _ hq.1 le_rfl] at h₂
  obtain ⟨c,hc,hc'⟩ := far_constant N m d p q hd hp hq he
    (fun h => h₁ (by rw [h,zero_div])) (fun h => h₂ (by rw [h,zero_div]))
  refine ⟨c/2, by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith,?_⟩
  intro r hr h₁ h₂
  rw [ht r hr h₂,hc' r hr h₁ h₂]

end L4Edge
end
