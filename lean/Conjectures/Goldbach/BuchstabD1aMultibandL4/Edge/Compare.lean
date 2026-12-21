import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Panels

/- Keep the pointwise majorant small before averaging over the
   separating signs. This avoids a logarithm in the sparse estimate. -/
noncomputable section
namespace L4Edge
open Finset
open scoped Classical

def crossTerm (H N : ℕ) (m : ℝ) (z d f : ℕ) : ℝ :=
  if (m ≤ expo N f ∧ Clean z f) ∧ d.minFac ≤ label H f then ridge N m z d else 0

def crossSum (k N P : ℕ) (m : ℝ) (z n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, gate k N P m d (n/d) * crossTerm (2^k) N m z d (n/d)

def proxy (k N P : ℕ) (m : ℝ) (z : ℕ) (F : Ar) (n : ℕ) : ℝ :=
  F n + crossSum k N P m z n - spread k N P m (far N m) (partner N m) n

variable {H N n d f P k z : ℕ} {m : ℝ} {a b F : Ar}

theorem div_le (hd : d ∈ n.divisors) : d ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)

theorem label_le (hf : 0 < f) (ht : f ≤ H) : label H f ≤ H := by
  rw [label]
  split
  · exact le_rfl
  exact (Nat.minFac_le hf).trans ht

theorem cross_separate (hd : 0 < d) (hf : 0 < f) (hd' : d ≤ 2^k) (hf' : f ≤ 2^k)
    (N : ℕ) (m : ℝ) (z : ℕ) :
    crossTerm (2^k) N m z d f =
      ∑ j ∈ range (k+2), ∑ w ∈ Signs.words (2^k), Signs.fee (2^k) *
        (leftRow N m z j w d * rightRow (2^k) N m z j w f) := by
  simp only [leftRow,rightRow,ar_apply hd,ar_apply hf,crossTerm]
  by_cases hc : m ≤ expo N f ∧ Clean z f
  · simp only [hc,ite_true,true_and]
    have ht := Signs.compare ((Nat.minFac_le hd).trans hd') (label_le hf hf')
    conv_lhs =>
      rw [show (if d.minFac ≤ label (2^k) f then ridge N m z d else 0) =
        ridge N m z d * (if d.minFac ≤ label (2^k) f then 1 else 0) by split <;> simp,
        ← ht]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp [hc]

theorem cross_sum_eq (hne : n ≤ 2^k) (N P : ℕ) (m : ℝ) (z : ℕ) :
    crossSum k N P m z n =
      ∑ j ∈ range (k+2), ∑ w ∈ Signs.words (2^k), Signs.fee (2^k) *
        spread k N P m (leftRow N m z j w) (rightRow (2^k) N m z j w) n := by
  simp only [spread_eq,mul_sum]
  conv_rhs =>
    arg 2;ext j
    rw [sum_comm]
  rw [sum_comm (s:=range (k+2))]
  apply sum_congr rfl
  intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  have ht := div_le hd
  rw [cross_separate hp (Nat.div_pos ht hp) (ht.trans hne)
      ((Nat.div_le_self _ _).trans hne)]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cross_sum_full (h : Window (2^k) N m) (hn₀ : 0 < n) (hne : n ≤ 2^k)
    (hbase : 1-delta ≤ expo (2^k) n)
    (hn : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < (n:ℝ))
    (hn' : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < ((N-n:ℕ):ℝ)) :
    crossSum k N P m z n = middle N m z n := by
  rw [crossSum,middle,ar_apply hn₀]
  apply sum_congr rfl
  intro d hd
  by_cases ht : ridge N m z d = 0
  · simp [crossTerm,ht]
  have hd' := Nat.pos_of_mem_divisors hd
  have hf := Nat.div_pos (div_le hd) hd'
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  obtain ⟨he₁,he₂⟩ := cross_both h.level ht hf (by rw [he];exact h.dense hbase)
  have hf' := expo_pos (by linarith [h.level.low] : 0 < m) he₂
  have hc := (ridge_support ht).2.2.2
  have hl := after_label hd' hc h.level hf' he₂ ((div_le hd).trans hne)
  rw [gate_full h he₁ he₂ (by rwa [he]) (P:=P) (by rwa [he]) (by rwa [he]),
    one_mul,crossTerm]
  by_cases hv : After d.minFac (n/d)
  · rw [ite_eq_left ⟨⟨he₂,after_clean h.level ht hv⟩,hl.mp hv⟩,ite_eq_left hv,mul_one]
  simp [hv,mt hl.mpr hv]

theorem gate_abs (k N P : ℕ) (m : ℝ) (d f : ℕ) : |gate k N P m d f| ≤ 1 := by
  rw [gate]
  split <;> norm_num

theorem cross_sum_bound (h : Level N m) (k P z n : ℕ) :
    |crossSum k N P m z n| ≤ (n.divisors.card:ℝ) := by
  rw [crossSum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have ht (d : ℕ) (_hd : d ∈ n.divisors) :
      |gate k N P m d (n/d) * crossTerm (2^k) N m z d (n/d)| ≤ 1 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (gate_abs ..)).trans ?_
    rw [crossTerm]
    split
    · exact ridge_abs h _ _
    norm_num
  exact (sum_le_sum ht).trans_eq (by simp)

theorem far_bound (h : Level N m) (n : ℕ) (u : ℕ → ℝ) (hu : ∀ d, |u d| ≤ 1) :
    |∑ d ∈ n.divisors, u d * (far N m d * partner N m (n/d))| ≤
      (n.divisors.card:ℝ)^2 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have ht (d : ℕ) (hd : d ∈ n.divisors) :
      |u d * (far N m d * partner N m (n/d))| ≤ (n.divisors.card:ℝ) := by
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (by positivity) (hu d)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (far_abs ..)).trans ?_)
    obtain ⟨hv,hn⟩ := Nat.mem_divisors.mp hd
    refine (partner_abs h (Nat.div_pos (div_le hd)
      (Nat.pos_of_mem_divisors hd))).trans ?_
    exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn (Nat.div_dvd_of_dvd hv)))
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,nsmul_eq_mul,sq])

theorem tau_two (hn : 1 < n) : (2:ℝ) ≤ n.divisors.card := by
  have h₀ := (zero_lt_one.trans hn).ne'
  exact_mod_cast (show 2 ≤ n.divisors.card from
    one_lt_card.mpr ⟨1,Nat.one_mem_divisors.mpr h₀,n,Nat.mem_divisors_self _ h₀,hn.ne⟩)

theorem tau_four {x : ℝ} (hx : 2 ≤ x) : x^2+x+x^2 ≤ x^4 := by
  have ha : x ≤ x^2 := by nlinarith
  have hb : 3*x^2 ≤ x^2*x^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

theorem W_bound (h : Level N m) (hn : 0 < n) : |W N m n| ≤ (n.divisors.card:ℝ)^4 := by
  rw [W]
  split
  next ht =>
    have hn' := expo_pos (by norm_num [delta] : 0 < 1-delta) ht
    rw [major_eq h hn,ar_sub,← core_eq hn,conv_apply]
    have hv := far_bound h n (fun _ => 1) (by simp)
    simp only [one_mul] at hv
    refine (abs_sub _ _).trans ((add_le_add (core_abs h hn) hv).trans ?_)
    exact (add_le_add_left (le_add_of_nonneg_left (sq_nonneg _)) _).trans (tau_four (tau_two hn'))
  rw [abs_zero]
  positivity

theorem proxy_bound (h : Level N m) (hF : |F n| ≤ (n.divisors.card:ℝ)^2) (hn : 0 < n) :
    |proxy k N P m z F n| ≤ (n.divisors.card:ℝ)^4 := by
  rcases Nat.eq_or_lt_of_le hn with rfl|ht
  · have hh : ∀ d f : ℕ, d = 1 → gate k N P m d f = 0 := by
      rintro _ f rfl
      refine ite_eq_right ?_
      rintro ⟨i,_,hi,_⟩
      have hv : 0 < width i := by unfold width; positivity
      exact (mem_Ioc.mp hi.1).1.not_ge hv
    simpa [proxy,crossSum,spread_eq,hh] using hF
  rw [proxy,spread_eq]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add hF (cross_sum_bound h k P z n)))
    (far_bound h n _ (fun _ => gate_abs ..))).trans (tau_four (tau_two ht)))

theorem proxy_eq (h : Window (2^k) N m) (hz : SmallCut N m z) (hn₀ : 0 < n)
    (hne : n ≤ 2^k) (hbase : 1-delta ≤ expo (2^k) n)
    (hn : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < (n:ℝ))
    (hn' : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < ((N-n:ℕ):ℝ))
    (hF : F n = (front N m z * back z) n) : proxy k N P m z F n = W N m n := by
  rw [proxy,hF,cross_sum_full h hn₀ hne hbase hn hn',spread_full h (far_row h.level hz)
    (partner_row h.level hz) hne hn hn',W,ite_eq_left (h.dense hbase),decompose h.level hn₀ hz]
  rfl

end L4Edge
end
