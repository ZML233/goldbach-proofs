import QuarterSift13

namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 KcTwoLin
open scoped Classical
noncomputable section

def cutoff14 (N : ℕ) := ⌊(N:ℝ)^(410000001/1000000000:ℝ)⌋₊
def pool14 (N v : ℕ) := v.primeFactors.filter fun a => N^12 ≤ a^100

variable {N X B s v : ℕ}

theorem threshold14 (hn : 0 < N) : N^41 ≤ (cutoff14 N+1)^100 := by
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h : (N:ℝ)^(41/100:ℝ) ≤ (cutoff14 N:ℝ)+1 :=
    (Real.rpow_le_rpow_of_exponent_le ho
      (by norm_num : (41/100:ℝ) ≤ 410000001/1000000000)).trans
        (Nat.lt_floor_add_one _).le
  have he := pow_le_pow_left₀ (by positivity) h 100
  rw [← Real.rpow_mul_natCast (by positivity), show (41/100:ℝ)*↑(100:ℕ) = ↑(41:ℕ) by norm_num,
    Real.rpow_natCast] at he
  exact_mod_cast he

private theorem vertex14 {a b : ℕ} (hn : 0 < N) (hs : s^100 < N^9)
    (hb : b^5 ≤ N) (hc : N^41 ≤ (s*(a*b))^100) : N^12 ≤ a^100 := by
  by_contra! ha
  have h : b^100 ≤ N^20 := by
    rw [show 100 = 5*20 by decide, pow_mul]
    exact Nat.pow_le_pow_left hb _
  rw [mul_pow, mul_pow] at hc
  exact (not_lt.mpr hc) (calc
    _ ≤ s^100 * (N^12 * N^20) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha.le h)
    _ < N^9 * (N^12 * N^20) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = N^41 := by ring)

theorem eligible14 {P : Finset ℕ} (hn : 0 < N) (hs : s^100 < N^9)
    (hx : N^41 ≤ (X+1)^100) (hp : P ∈ parents N B v) (ha : allowed N X v P s) :
    P ∈ powersetCard 2 (pool14 N v) := by
  obtain ⟨hm,hu⟩ := mem_filter.mp hp
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hm
  have hc := hx.trans (Nat.pow_le_pow_left ha.2.2.1 100)
  refine mem_powersetCard.mpr ⟨?_,hcard⟩
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  simp only [prodPair,prod_insert (show a ∉ ({b} : Finset ℕ) by simp [hab]), prod_singleton] at hc
  intro p h
  refine mem_filter.mpr ⟨(mem_filter.mp (hsub h)).1,?_⟩
  rcases mem_insert.mp h with rfl | he
  · exact vertex14 hn hs (hu b (by simp)).1 hc
  · have eq := mem_singleton.mp he
    rw [eq]
    rw [mul_comm a b] at hc
    exact vertex14 hn hs (hu a (by simp)).1 hc

theorem poolBound14 (hn : 0 < N) (hv : 0 < v) (hx : N^41 ≤ (X+1)^100)
    (h : multiplicity12 N X B s v ≠ 0) : (pool14 N v).card ≤ 6 := by
  obtain ⟨_,_,P,hp,ha⟩ := active12 h
  have hs : s^100 < N^9 := by
    unfold multiplicity12 at h
    split at h
    next hg => exact (of_decide_eq_true hg).2.2.2
    next => exact False.elim (h rfl)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (eligible14 hn hs hx hp ha)
  have hsv : s*v < N := by have := ha.2.1; omega
  have hc := hx.trans (Nat.pow_le_pow_left ha.2.2.1 100)
  by_contra! hk
  let T := pool14 N v \ P
  have ht : 5 ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset hsub,hcard]
    omega
  have hu : (N^12)^5 ≤ (∏ a ∈ T, a)^100 := by
    rw [← prod_pow]
    exact (Nat.pow_le_pow_right (by positivity : 0 < N^12) ht).trans
      (pow_card_le_prod T (fun a => a^100) _ (fun a hm =>
        (by have hh : a ∈ pool14 N v := (Finset.mem_sdiff.mp hm).1; exact (Finset.mem_filter.mp hh).2)))
  have hd : (∏ a ∈ T, a)*prodPair P ≤ v := by
    unfold T prodPair
    rw [prod_sdiff hsub]
    exact Nat.le_of_dvd hv ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd v))
  exact (not_lt.mpr (Nat.pow_le_pow_right hn (by decide : 100 ≤ 101))) (calc
    N^101 = (N^12)^5 * N^41 := by ring
    _ ≤ (∏ a ∈ T, a)^100 * (s*prodPair P)^100 := Nat.mul_le_mul hu hc
    _ = (s*((∏ a ∈ T, a)*prodPair P))^100 := by rw [← mul_pow,mul_left_comm]
    _ < N^100 := Nat.pow_lt_pow_left ((Nat.mul_le_mul_left s hd).trans_lt hsv) (by decide))

theorem cap14 (hn : 0 < N) (hv : 0 < v) (hx : N^41 ≤ (X+1)^100) :
    multiplicity12 N X B s v ≤ 15 := by
  by_cases h : multiplicity12 N X B s v = 0
  · omega
  have hk := poolBound14 hn hv hx h
  unfold multiplicity12
  split
  next hg =>
    refine (card_le_card (t := powersetCard 2 (pool14 N v)) ?_).trans ?_
    · intro P hp
      exact eligible14 hn (of_decide_eq_true hg).2.2.2 hx (mem_filter.mp hp).1 (mem_filter.mp hp).2
    · rw [card_powersetCard]
      exact (Nat.choose_le_choose 2 hk).trans (by decide)
  next => decide

theorem coeff14 (hn : 0 < N) (hx : N^41 ≤ (X+1)^100) (n : ℕ) :
    canonical12 N X n ≤ 15 := by
  by_cases h : canonical12 N X n = 0
  · rw [h]; norm_num
  unfold canonical12 coeff12 at *
  obtain ⟨⟨s,v⟩,hm,hc⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hz,he⟩ := mem_filter.mp hm
  have hv : 0 < v := (mem_Icc.mp (mem_product.mp hz).2).1
  have hs : multiplicity12 N X (base12 N) s v ≠ 0 := by exact_mod_cast hc
  rw [sum_eq_single_of_mem _ hm]
  · exact_mod_cast cap14 (s := s) (B := base12 N) hn hv hx
  · rintro ⟨t,u⟩ hg hne
    obtain ⟨ht,hu⟩ := mem_filter.mp hg
    by_cases htu : multiplicity12 N X (base12 N) t u = 0
    · simp [htu]
    have hp : 0 < u := (mem_Icc.mp (mem_product.mp ht).2).1
    obtain ⟨rfl,rfl⟩ := unique12 hv hp hs htu (he.trans hu.symm)
    exact False.elim (hne rfl)

def candidates14 (N : ℕ) := (Icc 1 N).filter fun n =>
  N ≤ 4*n ∧ 4*n ≤ 3*N ∧ N^3 < n.minFac^50 ∧ n.minFac^100 < N^9 ∧
  2 ≤ (pool14 N n).card

theorem support14 {n : ℕ} (hn : 0 < N) (hx : N^41 ≤ (X+1)^100)
    (h : canonical12 N X n ≠ 0) (hi : n ∈ Icc 1 N) : n ∈ candidates14 N := by
  obtain ⟨hl,hu⟩ := central13 h
  unfold canonical12 coeff12 at h
  obtain ⟨⟨s,v⟩,hm,hc⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hz,he⟩ := mem_filter.mp hm
  change s*v = n at he
  have hv : 0 < v := (mem_Icc.mp (mem_product.mp hz).2).1
  have hs : multiplicity12 N X (base12 N) s v ≠ 0 := by exact_mod_cast hc
  obtain ⟨pr,lo,P,hp,ha⟩ := active12 hs
  have up : s^100 < N^9 := by
    unfold multiplicity12 at hs
    split at hs
    next hg => exact (of_decide_eq_true hg).2.2.2
    next => exact False.elim (hs rfl)
  have hd : s ∣ n := he ▸ dvd_mul_right s v
  have ne : n ≠ 1 := fun e => pr.ne_one (Nat.eq_one_of_dvd_one (e ▸ hd))
  have eq : n.minFac = s := le_antisymm (Nat.minFac_le_of_dvd pr.two_le hd)
    (least12 hv hs _ (Nat.minFac_prime ne) (he.symm ▸ Nat.minFac_dvd n))
  obtain ⟨sub,card⟩ := mem_powersetCard.mp (eligible14 hn up hx hp ha)
  refine mem_filter.mpr ⟨hi,hl,hu,eq.symm ▸ lo,eq.symm ▸ up,?_⟩
  rw [← card]
  apply card_le_card
  intro p hP
  obtain ⟨hf,hb⟩ := mem_filter.mp (sub hP)
  obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp hf
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,d.trans (he ▸ dvd_mul_left v s),
    (show 0 < n from (mem_Icc.mp hi).1).ne'⟩,hb⟩

theorem mass14 (hn : 0 < N) (hx : N^41 ≤ (X+1)^100) :
    total N (canonical12 N X) ≤ 15 * ((candidates14 N).card : ℝ) := by
  unfold total
  calc
    _ = ∑ n ∈ candidates14 N, canonical12 N X n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hi ho
      exact Classical.byContradiction fun h => ho (support14 hn hx h hi)
    _ ≤ ∑ _n ∈ candidates14 N, (15:ℝ) := sum_le_sum fun n _ => coeff14 hn hx n
    _ = _ := by simp [mul_comm]

theorem budget14 (hg : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (available other : ℝ),
      60.075 * (singular13 N * (candidates14 N).card / Real.log N) +
        ε*N / Real.log N^2 ≤ available - other →
      0 < available - other - primeMass13 N (cutoff14 N) := by
  obtain ⟨Z,hZ,hglo⟩ := normalizerLower13 (η := 1/2) (by norm_num) (by norm_num)
  filter_upwards [budget13 hg hε, parameters12, radiusSpec13 Z] with N hb hn hr
  intro A H h
  have hL : 0 < Real.log N := by linarith [hn.2.1]
  have hG := normalizer13_pos N (hZ.trans hr.1)
  have hs : 0 ≤ singular13 N := by
    apply nonneg_of_mul_nonneg_left _ hG
    exact le_trans (mul_nonneg (sq_nonneg _) (le_trans (by positivity) hr.2.2.2))
      (hglo N _ hn.1.ne' hr.1)
  apply hb _ A H
  refine le_trans (add_le_add ?_ le_rfl) h
  unfold scale13
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass14 hn.1 (threshold14 hn.1)) hs) hL.le
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4.005)).trans_eq (by ring)

end
end QuarterFifth.Dyadic11
