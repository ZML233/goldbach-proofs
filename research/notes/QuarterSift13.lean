import QuarterSelberg13

namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 KcTwoLin
open scoped Classical
noncomputable section

theorem nonneg13 (N X n : ℕ) : 0 ≤ canonical12 N X n :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem central13 {N X n : ℕ} (hc : canonical12 N X n ≠ 0) :
    N ≤ 4*n ∧ 4*n ≤ 3*N := by
  unfold canonical12 coeff12 at hc
  obtain ⟨⟨s,v⟩,hm,ha⟩ := exists_ne_zero_of_sum_ne_zero hc
  have he : s*v = n := (mem_filter.mp hm).2
  have h : multiplicity12 N X (base12 N) s v ≠ 0 := by exact_mod_cast ha
  obtain ⟨_,_,P,_,hl,hu,_⟩ := active12 h
  rw [← he]
  exact ⟨hl,hu⟩

def primeMass13 (N X : ℕ) :=
  ∑ n ∈ Icc 1 N with (N-n).Prime, canonical12 N X n

def roughMass13 (N X z : ℕ) :=
  ∑ n ∈ Icc 1 N with (∀ p : ℕ, p.Prime → p ∣ N-n → z ≤ p), canonical12 N X n

theorem primeRough13 (N X z : ℕ) (hs : 4*z ≤ N) :
    primeMass13 N X ≤ roughMass13 N X z := by
  unfold primeMass13 roughMass13
  rw [sum_filter, sum_filter]
  apply sum_le_sum
  intro n _
  by_cases hc : canonical12 N X n = 0
  · simp [hc]
  by_cases hp : (N-n).Prime
  · have hu := (central13 hc).2
    have hr : ∀ p : ℕ, p.Prime → p ∣ N-n → z ≤ p := by
      intro p h d
      have := ((Nat.dvd_prime hp).mp d).resolve_left h.ne_one
      omega
    simp only [hp, ↓reduceIte]
    split
    · exact le_rfl
    · contradiction
  · simp only [hp, ↓reduceIte]
    split
    · exact nonneg13 _ _ _
    · exact le_rfl

theorem roughSquare13 (N X z : ℕ) (hz : 2 ≤ z) :
    roughMass13 N X z ≤ sieveSquare13 N X z := by
  unfold roughMass13 sieveSquare13
  rw [sum_filter]
  apply sum_le_sum
  intro n _
  split
  next hr =>
    have ho : 1 ∈ (support13 N z).filter (fun d => d ∣ N-n) :=
      mem_filter.mpr ⟨mem_support13.mpr ⟨hz,by simp, squarefree_one, Nat.coprime_one_left _⟩,one_dvd _⟩
    rw [sum_eq_single_of_mem 1 ho, lambda13_one N hz, one_pow, mul_one]
    intro d hd hne
    obtain ⟨hm,hdn⟩ := mem_filter.mp hd
    obtain ⟨hl,_,sf,_⟩ := mem_support13.mp hm
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    exact False.elim ((not_lt.mpr (hr p hp (hpd.trans hdn)))
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) hpd).trans_lt hl))
  next => exact mul_nonneg (nonneg13 _ _ _) (sq_nonneg _)

def radius13 (N : ℕ) := ⌊(N:ℝ)^(2499/10000:ℝ)⌋₊

theorem radiusSpec13 (Z : ℕ) :
    ∀ᶠ N : ℕ in atTop, Z ≤ radius13 N ∧ 4*radius13 N ≤ N ∧
      radius13 N ^ 2 ≤ level12 N ∧ (2498/10000:ℝ)*Real.log N ≤ Real.log (radius13 N) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10000)).comp ht
  filter_upwards [ht'.eventually (eventually_ge_atTop ((Z:ℝ)+4)), parameters12] with N h hn
  change (Z:ℝ)+4 ≤ (N:ℝ)^(1/10000:ℝ) at h
  have hp : (0:ℝ) < N := by exact_mod_cast hn.1
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have ha := Real.rpow_le_rpow_of_exponent_le ho (by norm_num : (1/10000:ℝ) ≤ 2498/10000)
  have hb : (N:ℝ)^(2498/10000:ℝ) ≤ radius13 N := by
    have hh := Nat.lt_floor_add_one ((N:ℝ)^(2499/10000:ℝ))
    change (N:ℝ)^(2499/10000:ℝ) < (radius13 N:ℝ)+1 at hh
    rw [show (2499/10000:ℝ) = 2498/10000 + 1/10000 by norm_num, Real.rpow_add hp] at hh
    have hu : (2:ℝ) ≤ (N:ℝ)^(1/10000:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) Z)]
    nlinarith
  have hz : Z+4 ≤ radius13 N := by exact_mod_cast h.trans (ha.trans hb)
  have hq : radius13 N ^ 2 ≤ level12 N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    have hf : (radius13 N:ℝ) ≤ (N:ℝ)^(2499/10000:ℝ) := Nat.floor_le (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hf 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := hn
  refine ⟨by omega, ?_, hq, ?_⟩
  · exact (Nat.mul_le_mul_right (radius13 N) (show 4 ≤ radius13 N by omega)).trans
      (by rw [← sq]; exact hq.trans hl)
  · rw [← Real.log_rpow hp]
    exact Real.log_le_log (by positivity) hb

def scale13 (N X : ℕ) := singular13 N * total N (canonical12 N X) / Real.log N

theorem grhSift13 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      primeMass13 N X ≤ roughMass13 N X (radius13 N) ∧
      roughMass13 N X (radius13 N) ≤ 4.005 * scale13 N X + C*N / Real.log N^8 := by
  obtain ⟨C,hc,h⟩ := grhSquare13 hg
  obtain ⟨Z,hZ,hglo⟩ := normalizerLower13 (η := 1/10000) (by norm_num) (by norm_num)
  refine ⟨C,hc,?_⟩
  filter_upwards [h, radiusSpec13 Z, parameters12] with N he hr hn
  intro X
  obtain ⟨hz,hs,hq,hl⟩ := hr
  have hp := hZ.trans hz
  have hL : 0 < Real.log N := by linarith [hn.2.1]
  have hG := normalizer13_pos N hp
  have hb : Real.log N ≤ 4.005 * (singular13 N * normalizer13 N (radius13 N)) := by
    linarith only [hL,hl,hglo N _ hn.1.ne' hz]
  have hw : 0 ≤ total N (canonical12 N X) := sum_nonneg fun n _ => nonneg13 N X n
  have hm : total N (canonical12 N X) / normalizer13 N (radius13 N) ≤ 4.005 * scale13 N X := by
    unfold scale13
    rw [← mul_div_assoc, div_le_div_iff₀ hG hL]
    linarith only [mul_le_mul_of_nonneg_left hb hw]
  refine ⟨primeRough13 N X _ hs, (roughSquare13 N X _ hp).trans ?_⟩
  linarith only [hm, (abs_le.mp (he X _ hp hq)).2]

theorem budget13 (hg : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (available other : ℝ),
      4.005 * scale13 N X + ε*N / Real.log N^2 ≤ available - other →
      0 < available - other - primeMass13 N X := by
  obtain ⟨C,hc,h⟩ := grhSift13 hg
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h, parameters12, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop (C/ε))] with N hn hp hl
  intro X available other hb
  have hL := hp.2.1
  have hN : (0:ℝ) < N := by exact_mod_cast hp.1
  have hlog : 0 < Real.log N := by linarith
  have he : C < Real.log N^6 * ε := by
    apply (div_lt_iff₀ hε).mp
    exact lt_of_lt_of_le (show C/ε < Real.log N from hl)
      (by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ (6:ℕ)))
  have herr : C*N / Real.log N^8 < ε*N / Real.log N^2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      _ < Real.log N^6 * ε * N * Real.log N^2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he hN) (by positivity)
      _ = _ := by ring
  linarith only [hb,herr,(hn X).1,(hn X).2]

end
end QuarterFifth.Dyadic11
