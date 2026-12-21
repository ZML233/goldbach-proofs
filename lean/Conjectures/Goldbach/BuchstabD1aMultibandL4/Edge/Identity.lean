import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Crossing

/- The initial cutoff z is free. In applications z is the cutoff
   for the rough short coefficients in the bilinear estimate. -/
noncomputable section
namespace L4Edge
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {N n p d q z : ℕ} {m : ℝ}

theorem small_prime (h : Level N m) (hn : 0 < n) (hr : Rough N m n)
    (hd : d ∣ n) (he : d ≠ 1) (hl : expo N d < m) : d.Prime := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd hn
  have hs := hr _ ((Nat.minFac_prime he).mem_primeFactors ((Nat.minFac_dvd d).trans hd) hn.ne')
  by_contra ht
  have ht' := Nat.minFac_sq_le_self hd₀ ht
  rw [sq] at ht'
  have h₀ := Nat.minFac_pos d
  have hp := expo_mono N (Nat.mul_pos h₀ h₀) ht'
  rw [expo_mul N h₀ h₀] at hp
  linarith [floor_gt h,h.high]

theorem chosen_rough (h : Level N m) (hn : 0 < n) (hr : Rough N m n) :
    chosen N m n = insert 1 (n.primeFactors.filter fun d => expo N d < m) := by
  ext d
  rw [mem_insert,mem_filter,mem_chosen]
  constructor
  · rintro ⟨hd,_,_,hl⟩
    by_cases he : d = 1
    · exact Or.inl he
    right
    rcases hl with hx|⟨hc,_⟩
    · exact ⟨(small_prime h hn hr hd he hx).mem_primeFactors hd hn.ne',hx⟩
    exact (hc.2.1.not_ge (hr _ ((Nat.minFac_prime he).mem_primeFactors
      ((Nat.minFac_dvd d).trans hd) hn.ne'))).elim
  rintro (rfl | ⟨hd,hx⟩)
  · exact ⟨one_dvd n,hn.ne',⟨squarefree_one,by simp⟩,Or.inl (by rw [expo_one];linarith [h.low])⟩
  have hp := Nat.prime_of_mem_primeFactors hd
  exact ⟨Nat.dvd_of_mem_primeFactors hd,hn.ne',⟨hp.squarefree,by simpa [primeFac hp] using hx⟩,
    Or.inl hx⟩

theorem core_chosen (h : Level N m) (hn : 0 < n) :
    core N m n = ∑ d ∈ chosen N m n, factor N m d := by
  by_cases hr : Rough N m n
  · have h₁ : 1 ∉ n.primeFactors.filter fun d => expo N d < m := by simp [Nat.not_prime_one]
    have h₂ : factor N m 1 = 1 := by simp [factor]
    have hv (d) (hd : d ∈ n.primeFactors) :
        (if expo N d < m then factor N m d else 0) = -unit N m d := by
      have hp := Nat.prime_of_mem_primeFactors hd
      by_cases hx : expo N d < m
      · rw [ite_eq_left hx,factor,moebius_apply_prime hp,primeFac hp,prod_singleton,
          shade,ite_eq_right (not_lt.mpr (hr d hd))]
        simp
      rw [ite_eq_right hx,unit_high (le_of_not_gt hx),neg_zero]
    rw [core,ite_eq_left hr,chosen_rough h hn hr,sum_insert h₁,h₂,sum_filter,
      sum_congr rfl hv,sum_neg_distrib,sub_eq_add_neg]
  have ha : ¬ Rough N m n := hr
  unfold Rough at hr
  push Not at hr
  obtain ⟨q,hq,ht⟩ := hr
  have hp := Nat.minFac_prime ((Nat.prime_of_mem_primeFactors hq).one_lt.trans_le
    (Nat.le_of_mem_primeFactors hq)).ne'
  have hs : After n.minFac n := fun p hh => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactors hh).two_le (Nat.dvd_of_mem_primeFactors hh)
  rw [core,ite_eq_right ha,cancel h hn hp hs (Nat.minFac_dvd n)
    ((expo_mono N hp.pos (hs _ hq)).trans_lt ht)]

def Clean (z n : ℕ) : Prop := ∀ p ∈ n.primeFactors, z < p

def front (N : ℕ) (m : ℝ) (z : ℕ) : Ar := ar fun d =>
  if Pass N m d ∧ Clean z d ∧ expo N d < m then factor N m d else 0

def back (z : ℕ) : Ar := ar fun f => if Clean z f then 1 else 0

def ridge (N : ℕ) (m : ℝ) (z : ℕ) : Ar := ar fun d =>
  if Pass N m d ∧ Clean z d ∧ Cross N m d then factor N m d else 0

def middle (N : ℕ) (m : ℝ) (z : ℕ) : Ar := ar fun n =>
  ∑ d ∈ n.divisors, ridge N m z d * (if After d.minFac (n/d) then 1 else 0)

theorem clean_mul (hp : 0 < p) (hq : 0 < q) :
    Clean z (p*q) ↔ Clean z p ∧ Clean z q := by
  simp only [Clean,Nat.primeFactors_mul hp.ne' hq.ne',Finset.forall_mem_union]

theorem clean_of_after (hp : z < p) (ha : After p n) : Clean z n :=
  fun _ h => hp.trans_le (ha _ h)

theorem split_terms (h : Level N m) (hn : 0 < n) (hd : d ∈ n.divisors) :
    front N m z d * back z (n/d) + ridge N m z d * (if After d.minFac (n/d) then 1 else 0) =
    (if Clean z n then 1 else 0) *
      (if Pass N m d ∧ (expo N d < m ∨ Cross N m d ∧ After d.minFac (n/d))
        then factor N m d else 0) := by
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd₀ := Nat.pos_of_dvd_of_pos hd' hn
  have hf₀ := Nat.div_pos (Nat.le_of_dvd hn hd') hd₀
  have he : Clean z n ↔ Clean z d ∧ Clean z (n/d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd']
    exact clean_mul hd₀ hf₀
  rw [front,ar_apply hd₀,back,ar_apply hf₀,ridge,ar_apply hd₀,he]
  by_cases ha : Pass N m d
  · by_cases hb : Clean z d
    · by_cases hc : expo N d < m
      · have hh : ¬ Cross N m d := fun hx => hc.not_ge hx.1
        by_cases ht : Clean z (n/d) <;> simp [ha,hb,hc,hh,ht]
      by_cases ht : Cross N m d ∧ After d.minFac (n/d)
      · have h₁ : d ≠ 1 := by
          rintro rfl
          rw [expo_one] at hc
          linarith [h.low]
        have h₂ := hb _ ((Nat.minFac_prime h₁).mem_primeFactors (Nat.minFac_dvd d) hd₀.ne')
        have h₃ := clean_of_after h₂ ht.2
        simp [ha,hb,hc,h₃,ht.1,ht.2]
      by_cases hd : Cross N m d
      · have hf : ¬ After d.minFac (n/d) := fun hx => ht ⟨hd,hx⟩
        simp [ha,hb,hc,hd,hf]
      simp [ha,hb,hc,hd]
    simp [hb]
  simp [ha]

theorem core_split (h : Level N m) (hn : 0 < n)
    (hz : ∀ p : ℕ, p.Prime → p ≤ z → expo N p < floorExp m) :
    core N m n = (front N m z * back z + middle N m z) n := by
  have he : core N m n = (if Clean z n then 1 else 0) * core N m n := by
    by_cases hr : Rough N m n
    · have ht : Clean z n := fun p hp => lt_of_not_ge fun hw =>
        (hz p (Nat.prime_of_mem_primeFactors hp) hw).not_ge (hr _ hp)
      rw [ite_eq_left ht,one_mul]
    rw [core,ite_eq_right hr,mul_zero]
  conv_lhs => rw [he,core_chosen h hn,chosen,sum_filter,mul_sum]
  change _ = (front N m z * back z) n + middle N m z n
  rw [conv_apply,middle,ar_apply hn,← sum_add_distrib]
  exact (sum_congr rfl (fun _ hd => split_terms h hn hd)).symm

theorem decompose (h : Level N m) (hn : 0 < n)
    (hz : ∀ p : ℕ, p.Prime → p ≤ z → expo N p < floorExp m) :
    major N m n = (front N m z * back z + middle N m z - far N m * partner N m) n := by
  rw [major_eq h hn,ar_sub,← core_eq hn,core_split h hn hz,ar_sub]

end L4Edge
end
