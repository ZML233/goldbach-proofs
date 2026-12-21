import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Weighted
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Marks
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Support

section
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace DswLeastPrime.Weighted
noncomputable section
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open UniqueFactorizationMonoid (normalizedFactors)

lemma charge {ι : Type} (R : Finset ι) (F w : ι → ℝ) (B C : ℝ)
    (hw : ∀ i, |w i| ≤ 1)
    (h : ∀ S ⊆ R, (∑ i ∈ S, |F i|) ≤ B * S.card + C) :
    |∑ i ∈ R, w i * F i| ≤ B * (∑ i ∈ R, |w i|) + C := by
  classical
  let S := R.filter fun i => B < |F i|
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sub_le_iff_le_add',mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ R, if B < |F i| then |F i| - B else 0 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,mul_comm B,← mul_sub]
      split
      · exact mul_le_of_le_one_left (by linarith) (hw i)
      · exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by linarith)
    _ ≤ C := by
      rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
      have hh := h S (filter_subset _ _)
      change (∑ i ∈ S, |F i|) - (S.card:ℝ) * B ≤ C
      linarith

lemma shrink (κ : ℝ) (hk : 0 < κ) (hs : κ ≤ 1/40) :
    (2:ℝ)^20 * κ^20 * (16 * (1+2/κ)^7) ≤ 2^5 * κ^5 := by
  have hh : 1+2/κ ≤ 3/κ := by
    field_simp
    linarith
  calc
    _ ≤ (2:ℝ)^20 * κ^20 * (16 * (3/κ)^7) := by gcongr
    _ = (2:ℝ)^20 * 16 * 3^7 * κ^8 * κ^5 := by field_simp <;> ring
    _ ≤ (2:ℝ)^20 * 16 * 3^7 * (1/40)^8 * κ^5 := by gcongr
    _ ≤ _ := by norm_num; nlinarith [pow_nonneg hk.le 5]

set_option maxHeartbeats 2000000 in
theorem weighted_total_bound (d u U ε : ℝ)
    (hu : 0 < u) (hUu : U ≤ 184/1000) (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    (∀ (j : ℕ) m, (j:ℝ) < 238/1000 * n → f (j ::ₘ m) = 0) →
    ∀ w : Poly → ℝ, (∀ D, |w D| ≤ 1) →
    (∀ D, |w D| ≤ (8:ℝ)^(normalizedFactors D).card / scale κ) →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ degRange u U n,
        relaxedCell w d y n a h f v u'| ≤
      ε / scale κ * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd_lt : d < 3 / 8 := by linarith
  let δ : ℝ := 1 + u - 4 * d
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨k_row, hk_row, hrow_main⟩ := dsw_realRow_all_odd δ hδ 20
  let k : ℝ := min (min k_row (1 / 40)) (min 1 (ε / 1000))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_row : κ < k_row := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_40 : κ < 1 / 40 := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_1 : κ ≤ 1 := hκk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_ε : κ < ε / 1000 := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_row, hN_row⟩ := hrow_main κ hκ0 hκ_row
  have sk := scale_pos κ
  have hC_exp : 0 < (ε / scale κ / 4) * κ ^ 2 * (euler 1) ^ 2 := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨N_exp, hN_exp⟩ := Filter.eventually_atTop.mp (rpow_tenth_eventually _ hC_exp)
  let N_near : ℕ := 1
  let N_y : ℕ := max (⌈4 / κ ^ 2⌉₊ + 1) (max (⌈2 / κ⌉₊ + 1) 1000)
  refine ⟨max (max N_row N_exp) (max N_near N_y), fun n hn => ?_⟩
  have hn_row : N_row ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_exp : N_exp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_near : N_near ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 1000 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf hsmall w hw hw8
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
    have h1 : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    exact h1.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
      have h1 : 2 / κ ≤ (n : ℝ) := by
        have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
        exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
      rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_sq_ge : n ≤ y ^ 2 := by
    have h4 : 4 / κ ^ 2 ≤ (n : ℝ) := by
      have hc : 4 / κ ^ 2 ≤ (⌈4 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ⌈4 / κ ^ 2⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
      exact hc.trans (by exact_mod_cast (show ⌈4 / κ ^ 2⌉₊ ≤ n by omega))
    have h1 : (4 : ℝ) ≤ κ ^ 2 * (n : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at h4
    have h2 : (n : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h3 : (n : ℝ) ≤ (y : ℝ) ^ 2 := h2.trans (pow_le_pow_left₀ (by positivity) hy_half 2)
    exact_mod_cast h3
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  let R := Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))
  let B := (2:ℝ)^5 * κ^5 * (𝓺:ℝ)^n * OddGoldbach.avoid y h / (y:ℝ)^2 / scale κ
  have ha0 := (avoid_positive y h).le
  have hR0 : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hc : ∀ v ∈ primeDegRange d y n, ∀ u' ∈ degRange u U n,
      |relaxedCell w d y n a h f v u'| ≤ B + (𝓺:ℝ)^n * R := by
    intro v hv u' hu'deg
    by_cases hv0 : (v:ℝ) < 238/1000 * n
    · have h0 : ∀ X, shareW d n f v X = 0 := fun X => by
        simp [shareW,hsmall v _ hv0]
      simp [relaxedCell,h0]
      positivity
    have hU' := (mem_filter.mp hu'deg).2.2
    have h100 : (1000:ℝ) ≤ n := by exact_mod_cast hn100
    have hgap : (n:ℝ) ≤ 20*((v:ℝ)-u') := by nlinarith
    have huv : u' ≤ v := by exact_mod_cast (show (u':ℝ) ≤ v by linarith)
    have hfar : n ≤ (v-u')^2 := by
      have he : n ≤ 20 * (v-u') := by
        exact_mod_cast (show (n:ℝ) ≤ 20*((v-u':ℕ):ℝ) by rwa [Nat.cast_sub huv])
      nlinarith [show 20 ≤ v-u' by omega]
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'lo : u * (n : ℝ) ≤ (u' : ℝ) := (mem_filter.mp hu'deg).2.1
    have h2v : 2 * v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h1.le
    have huv_le : u' + v ≤ n := by omega
    have h4v : 4 * (v : ℝ) + δ * (n : ℝ) ≤ (n : ℝ) + (u' : ℝ) := by
      unfold δ
      nlinarith
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [relaxedCell_eq_activeA w ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    have hR_hyp : ∀ r ∈ activeA y n v u' a h,
        r.1 ∈ monics v ∧ r.2 ∈ monics u' ∧ Squarefree r.1 ∧ Squarefree r.2 ∧
        OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
        IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2 := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      have hEp := mem_primes.mp (mem_filter.mp hE).1
      have hDm := Pattern.Degree.mem_modelSet.mp (mem_filter.mp hD).1
      refine ⟨mem_monics.mpr ⟨hEp.1, hEp.2.2⟩, mem_monics.mpr ⟨hDm.1, hDm.2.1⟩,
        hEp.2.1.squarefree,
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hDm.2.2.2,
        Pick.prime_rough (mem_filter.mp hE).1 hvy, hDm.2.2.1,
        (mem_filter.mp hE).2, (mem_filter.mp hD).2,
        coprime_of_originA hE (mem_filter.mp (hAC r hr)).2⟩
    have hAC_hyp : ∀ r ∈ activeA y n v u' a h,
        A₀ r ∈ monics (n - v) ∧ C₀ r ∈ monics (n - u') ∧
        r.2 * C₀ r = C a * r.1 * A₀ r + h := by
      intro r hr
      obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
      obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact ⟨h1, h2, he⟩
    let row := fun r : Poly × Poly =>
      ∑ x ∈ vectors (n - u' - v),
        let A := A₀ r + r.2*x
        let J := C₀ r + C a * r.1*x
        if OddGoldbach.rough y A ∧ OddGoldbach.rough y J
        then shareW d n f v A * OddGoldbach.μ J else 0
    let cost := (2:ℝ)^20 * κ^20 * (𝓺:ℝ)^(n-u'-v) * OddGoldbach.avoid y h
    have hh' (S) (hs : S ⊆ activeA y n v u' a h) :
        ∑ r ∈ S, |row r| ≤ cost * S.card + (𝓺:ℝ)^n * R := by
      have hrow := hN_row n hn_row a ha h hh0 hh_top u' v huv h2v hfar h4v
        S (fun r hr => hR_hyp r (hs hr)) A₀ C₀ (fun r hr => hAC_hyp r (hs hr))
        (shareW d n f v) (shareW_abs_le hf v)
      exact hrow.trans_eq (by unfold cost R; ring)
    have fact := charge _ row (fun r => w r.2) cost _ (fun r => hw r.2) hh'
    refine le_trans (le_of_eq ?_) (fact.trans (add_le_add ?_ le_rfl))
    · congr 1
      apply sum_congr rfl
      intro r _
      unfold row
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold muw
      simp only [mul_ite,mul_zero]
      split <;> ring
    have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
      have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      have h2 := duo_primes (by omega : 0 < v)
      have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
      exact h1.trans (h2.trans h3)
    have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
    have hu'pos : 0 < u' := by
      have hh := lt_of_lt_of_le (mul_pos hu hn_pos) hu'lo
      exact_mod_cast hh
    have hr : (u':ℝ)/y ≤ 2/κ :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (show u' ≤ n by omega)) hy_pos.le).trans hny
    have hsum : ∑ r ∈ activeA y n v u' a h, |w r.2| ≤
        (𝓺:ℝ)^v / y * (16 * (1+2/κ)^7 * (𝓺:ℝ)^u' / y / scale κ) := by
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
      rw [sum_product]
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul hE_c _ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      refine (sum_le_sum fun D _ => hw8 D).trans ?_
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ sk.le
      exact (mark8 h hy1 hu'pos).trans (by gcongr)
    have hpow : (𝓺:ℝ)^v * (𝓺:ℝ)^u' * (𝓺:ℝ)^(n-u'-v) = (𝓺:ℝ)^n := by
      rw [← pow_add,← pow_add,show v + u' + (n-u'-v) = n by omega]
    refine (mul_le_mul_of_nonneg_left hsum (by unfold cost; positivity)).trans ?_
    calc
      _ = ((2:ℝ)^20 * κ^20 * (16 * (1+2/κ)^7)) *
          ((𝓺:ℝ)^v * (𝓺:ℝ)^u' * (𝓺:ℝ)^(n-u'-v)) * OddGoldbach.avoid y h /
          (y:ℝ)^2 / scale κ := by unfold cost; ring
      _ ≤ B := by rw [hpow]; unfold B; gcongr ?_ * _ * _ / _ / _; exact shrink κ hκ0 hκ_40.le
  have hvcard : ((primeDegRange d y n).card:ℝ) ≤ n := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hucard : ((degRange u U n).card:ℝ) ≤ n+1 := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range (n+1))
  have htot :
      |∑ v ∈ primeDegRange d y n, ∑ j ∈ degRange u U n, relaxedCell w d y n a h f v j|
      ≤ (n:ℝ) * (n+1) * (B+(𝓺:ℝ)^n * R) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun v hv => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hc v hv))).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    rw [← mul_assoc]
    gcongr
  refine htot.trans ?_
  rw [mul_add]
  have hmain : (n:ℝ)*(n+1)*B ≤ ε / scale κ / 2 * (𝓺:ℝ)^n *
      (((y:ℝ)+1)^2 / (n:ℝ)^2) * OddGoldbach.avoid y h := by
    have hratio : (n:ℝ)*(n+1)/(y:ℝ)^2 ≤ 8/κ^2 := by
      have hnn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
      have hle : (n:ℝ)*(n+1)/(y:ℝ)^2 ≤ (2*(n:ℝ)^2)/(y:ℝ)^2 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      rw [mul_div_assoc (2:ℝ)] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left hn2y2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    have hcoef : (2:ℝ)^5 * κ^5 * (n*(n+1)/(y:ℝ)^2) ≤ ε/2 * (((y:ℝ)+1)^2 / (n:ℝ)^2) := by
      calc
        _ ≤ (2:ℝ)^5 * κ^5 * (8/κ^2) := by gcongr
        _ = (256*κ)*κ^2 := by field_simp <;> ring
        _ ≤ _ := mul_le_mul (by linarith) hκ_div (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (Nat.cast_nonneg (α:=ℝ) 𝓺) n)) ha0) sk.le).trans_eq ?_)
    · unfold B
      ring
    · ring
  have hexp_part :
      (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))))) ≤
      (ε / scale κ / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hav := avoid_lower_n hy1 hyn h
    have hexp := hN_exp n hn_exp
    have hcoef : ((n : ℝ) + (n : ℝ) ^ 2) *
        Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
        (ε / scale κ / 4) * κ ^ 2 * OddGoldbach.avoid y h := by
      have h1 : ((n : ℝ) + (n : ℝ) ^ 2) *
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
          (ε / scale κ / 4) * κ ^ 2 * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]
        linarith [hexp]
      exact h1.trans (mul_le_mul_of_nonneg_left hav (by positivity))
    calc
      (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))))
          = (𝓺 : ℝ) ^ n * (((n : ℝ) + (n : ℝ) ^ 2) *
              Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / scale κ / 4) * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / scale κ / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / scale κ / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have he : (n:ℝ)*(n+1)*((𝓺:ℝ)^n*R) ≤ ε / scale κ / 4 * (𝓺:ℝ)^n *
      (((y:ℝ)+1)^2 / (n:ℝ)^2) * OddGoldbach.avoid y h := by
    rw [mul_assoc]
    exact hexp_part
  have nn : 0 ≤ ε / scale κ * (𝓺:ℝ)^n * (((y:ℝ)+1)^2 / (n:ℝ)^2) * OddGoldbach.avoid y h := by positivity
  linarith
end
end DswLeastPrime.Weighted
end

section
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace DswLeastPrime.Weighted
noncomputable section
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open UniqueFactorizationMonoid (normalizedFactors)

set_option maxHeartbeats 1500000 in
theorem main_weighted (d u U ε : ℝ)
    (hu : 0 < u) (hUu : U ≤ 184/1000) (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    (∀ (j : ℕ) m, (j:ℝ) < 238/1000 * n → f (j ::ₘ m) = 0) →
    ∀ w : Poly → ℝ, (∀ D, |w D| ≤ 1) →
    (∀ D, |w D| ≤ (8:ℝ)^(normalizedFactors D).card / scale κ) →
    |targetRealSum w d u U y n a h f| ≤
      ε / scale κ * (𝓺 : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * OddGoldbach.avoid y h / (n : ℝ) ^ 2 := by
  have hd1 : d < 1 := by linarith
  obtain ⟨k_s, hk_s, hsingle⟩ := weighted_total_bound d u U (ε / 2) hu hUu hd0 hu0 huU hU h4d (by positivity)
  let k_d := (1:ℝ)
  let k : ℝ := min (min k_s k_d) (1 / 2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_s : κ < k_s := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_d : κ < k_d := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_half : κ < 1 / 2 := hκk.trans_le (min_le_right _ _)
  obtain ⟨N_s, hN_s⟩ := hsingle κ hκ0 hκ_s
  let N_d : ℕ := 1
  have sk := scale_pos κ
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / scale κ / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / scale κ / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max (max N_s N_d) (max N_y 2), fun n hn => ?_⟩
  have hn_s : N_s ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_d : N_d ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf hsmall w hw hw8
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_ge_Y : Y_err ≤ y := by
    have hc : ((Y_err : ℝ) + 1) / κ ≤ (⌈((Y_err : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by unfold M_Q; push_cast; nlinarith
    exact_mod_cast h4
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hdiff := targetRealSum_sub_relaxed_le w hw (u := u) (U := U) (by omega : 0 < n) hd0 hd1 hU
    ha hh0 hh_top hQ_div f hf
  have hs := hN_s n hn_s a ha h hh0 hh_top f hf hsmall w hw hw8
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hdiff_le :
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y ≤
      (ε / scale κ / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
    have hav := avoid_lower_n hy1 hyn h
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
    have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * ((ε / scale κ / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      push_cast
      nlinarith
    have hcoef : (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
        (ε / scale κ / 2) * κ ^ 2 * OddGoldbach.avoid y h := by
      rw [Pattern.Degree.tail, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 4 := by ring
        _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / scale κ / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
        _ = (ε / scale κ / 2) * κ ^ 2 * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
        _ ≤ (ε / scale κ / 2) * κ ^ 2 * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
    calc
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y
          = (𝓺 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / scale κ / 2) * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / scale κ / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / scale κ / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri := abs_sub_le (targetRealSum w d u U y n a h f)
    (∑ v ∈ primeDegRange d y n, ∑ j ∈ degRange u U n, relaxedCell w d y n a h f v j) 0
  rw [sub_zero,sub_zero] at htri
  exact htri.trans ((add_le_add (hdiff.trans hdiff_le) hs).trans_eq (by ring))
end
end DswLeastPrime.Weighted
end

