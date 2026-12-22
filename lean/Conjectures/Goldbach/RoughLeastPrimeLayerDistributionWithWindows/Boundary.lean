import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Cuts

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay


variable {N n p q : ℕ} {η t C K : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
private def core (N p : ℕ) (t : ℝ) :=
  (A N p).filter (fun n : ℕ => (n:ℝ) ≤ t*N)

private def edges (N p : ℕ) :=
  let T := range (⌊M N p / L N^2⌋₊+1)
  T.image (fun k => p*k) ∪ T.image (fun k => p*(N/p-k))

private theorem edge_bound (h : large N) (hp : p ∈ P N η) :
    ((edges N p).card:ℝ) ≤ 4 * M N p / L N^2 := by
  have hl := h.lp
  have h1 : 1 ≤ M N p / L N^2 :=
    (one_le_div (by positivity)).2 ((pow_le_pow_right₀ h.2.1 (by decide : 2 ≤ (4:ℕ))).trans
      (root_bound h hp).1)
  let k := ⌊M N p / L N^2⌋₊
  have hcard : (edges N p).card ≤ (k+1)+(k+1) :=
    (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (card_range (k+1)).le) (card_image_le.trans (card_range (k+1)).le))
  have hr : ((edges N p).card:ℝ) ≤ ((k:ℝ)+1)+((k:ℝ)+1) := by exact_mod_cast hcard
  have hk : (k:ℝ) ≤ M N p / L N^2 := Nat.floor_le (zero_le_one.trans h1)
  rw [mul_div_assoc]
  linarith

private theorem core_sub (N p : ℕ) (t : ℝ) : core N p t ⊆ raw N p t := by
  intro n hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hn
  obtain ⟨h3,h4,_,h5,_,_,h6⟩ := mem_filter.mp h1
  exact mem_filter.mpr ⟨Ico_subset_Icc_self h3,h4,h5,h2,h6⟩

private theorem raw_edges (h : large N) (he : 0 < η) (hp : p ∈ P N η) :
    raw N p t \ core N p t ⊆ edges N p ∪ excess N p η := by
  intro n hn
  obtain ⟨hm,hno⟩ := mem_sdiff.mp hn
  by_cases hc : n.Coprime N
  · have hl := h.lp
    have pp := (prime_p hp).pos
    have hpr : (0:ℝ) < p := Nat.cast_pos.mpr pp
    obtain ⟨hi,hf,hs,ht,hnc⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    have eq : p*(n/p) = n := Nat.mul_div_cancel' (hf ▸ Nat.minFac_dvd n)
    let T := range (⌊M N p / L N^2⌋₊+1)
    have sm {k : ℕ} (hk : ((p*k:ℕ):ℝ)*L N^3 < N) : k ∈ T := by
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      rw [M,le_div_iff₀ (by positivity),le_div_iff₀ hpr]
      rw [Nat.cast_mul] at hk
      have := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h.2.1 (by decide : 2 ≤ (3:ℕ))) (by positivity : (0:ℝ) ≤ p*(k:ℝ))
      linarith
    apply mem_union_left
    by_cases ha : (N:ℝ) ≤ n*L N^3
    · have hb : ((N-n:ℕ):ℝ)*L N^3 < N := by
        by_contra! hneg
        have hn' : n < N := lt_of_le_of_ne h2 (by
          intro heq
          rw [heq,tsub_self,Nat.cast_zero,zero_mul] at hneg
          exact (not_le.mpr h.nr) hneg)
        exact hno (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_Ico.mpr ⟨h1,hn'⟩,hf,hc,hs,ha,hneg,hnc⟩,ht⟩)
      have hcut : p*(N/p - n/p) ≤ N-n := by
        rw [Nat.mul_sub,eq]
        exact Nat.sub_le_sub_right (Nat.mul_div_le N p) _
      have hv : N/p - n/p ∈ T :=
        sm ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcut) (by positivity)).trans_lt hb)
      exact mem_union_right _ (mem_image.mpr ⟨_,hv,by rw [Nat.sub_sub_self
        (Nat.div_le_div_right h2),eq]⟩)
    · have hv : n/p ∈ T := sm (by rw [eq]; exact lt_of_not_ge ha)
      exact mem_union_left _ (mem_image.mpr ⟨_,hv,eq⟩)
  · exact mem_union_right _ (bad_sub h he hp hm hc)

private theorem raw_cost (h : large N) (he : 0 < η) (he' : η ≤ 1/2)
    (hp : p ∈ P N η) (hc : 1 ≤ C) (hpi : PNT N C) :
    ((raw N p t \ core N p t).card:ℝ) ≤ 6*C * M N p / (η^2 * L N^2) := by
  have hsub := (card_le_card (raw_edges (t:=t) h he hp)).trans (card_union_le _ _)
  have hl := h.lp
  have hm := mass_pos h (prime_p hp).pos
  calc
    _ ≤ ((edges N p).card:ℝ) + (excess N p η).card := by exact_mod_cast hsub
    _ ≤ 4 * M N p / L N^2 + 2*C * M N p / (η^2 * L N^2) :=
      (add_le_add) (edge_bound h hp) (excess_bound h he he' hp hc hpi)
    _ ≤ _ := by
      have he2 : η^2 ≤ C := by nlinarith
      field_simp
      linarith

private theorem rawV (h : large N) (he : 0 < η) (hp : p ∈ P N η) (hw : Good K W a b R)
    (_hn : n ∈ raw N p t) : |V N W a b R (X N p) n p| ≤ 1 := by
  have hx := hw _ (pI h he hp)
  unfold V
  dsimp only
  split
  · exact hx.1
  · split
    · rename_i hl
      exact hx.2.2.2.1 _ ⟨hx.2.1.1.trans hl.1,hl.2.trans hx.2.2.1.2⟩
    · simp

theorem raw_error (h : large N) (he : 0 < η) (he' : η ≤ 1/2)
    (hp : p ∈ P N η) (hc : 1 ≤ C) (hpi : PNT N C) (hw : Good K W a b R) (ht : t ∈ I) :
    |(p:ℝ) * B N W a b R p t - L N / M N p * approx N p W a b R t| ≤
      6*C / (η^2 * L N) := by
  have hl := h.lp
  have hm := mass_pos h (prime_p hp).pos
  have heq : (p:ℝ) * B N W a b R p t =
      L N / M N p * ∑ n ∈ core N p t, V N W a b R (X N p) n p := by
    rw [B,core,M,← mul_assoc,div_div_eq_mul_div]
    ring
  rw [heq,← raw_sum h (prime_p hp) ht,← sum_sdiff (core_sub N p t),← mul_sub,
    sub_add_cancel_right,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ L N / M N p)]
  calc
    _ ≤ L N / M N p * (∑ _n ∈ raw N p t \ core N p t, (1:ℝ)) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hn =>
        rawV h he hp hw (mem_sdiff.mp hn).1)) (by positivity)
    _ ≤ L N / M N p * (6*C * M N p / (η^2 * L N^2)) := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (raw_cost h he he' hp hc hpi) (by positivity)
    _ = _ := by field_simp

end Lay
