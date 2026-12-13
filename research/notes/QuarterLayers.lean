import QuarterSwitch

namespace QuarterFifth.Switch
open Finset ArithmeticFunction Filter ExplicitRoughFifth
open scoped Classical

noncomputable def layerCount (N k : ℕ) :=
  (rest N).filter fun x => cardFactors (x.1*x.2) = k

lemma product_range {N q r : ℕ} (h : (q,r) ∈ products N) :
    2 ≤ cardFactors (q*r) ∧ cardFactors (q*r) ≤ 4 := by
  simp only [products, mem_filter, mem_product, mem_Icc] at h
  obtain ⟨⟨⟨hq,_⟩,⟨hr,_⟩⟩,hp,h5,hl,_,_,hu,_⟩ := h
  have hm : 1 < q*r := by nlinarith
  constructor
  · rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp]
    have := cardFactors_pos_iff_one_lt.mpr (show 1 < r by omega)
    omega
  · apply Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four _ N hm (by omega)
    rwa [first_factor hp hl]

theorem split_rest (N : ℕ) :
    (rest N).card = (layerCount N 2).card + (layerCount N 3).card +
      (layerCount N 4).card := by
  unfold layerCount
  simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨q,r⟩ hx
  obtain ⟨hl,hu⟩ := product_range (mem_sdiff.mp hx).1
  change (1:ℕ) = (if cardFactors (q*r) = 2 then 1 else 0) +
    (if cardFactors (q*r) = 3 then 1 else 0) + (if cardFactors (q*r) = 4 then 1 else 0)
  interval_cases h : cardFactors (q*r) <;> simp

theorem semi_iff (N q r : ℕ) :
    (q,r) ∈ layerCount N 2 ↔ (q,r) ∈ rest N ∧ r.Prime := by
  rw [layerCount, mem_filter]
  by_cases h : (q,r) ∈ rest N
  · have hp := (mem_sdiff.mp h).1
    simp only [products, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨_,⟨hr,_⟩⟩,hq,_⟩ := hp
    simp only [h, true_and, cardFactors_mul hq.ne_zero (by omega : r ≠ 0),
      cardFactors_apply_prime hq, ← cardFactors_eq_one_iff_prime]
    omega
  · simp [h]

/-- A short strip about the diagonal costs at most sqrt(N) times its width.
    No prime distribution input is needed. -/
noncomputable def near (N w : ℕ) :=
  (layerCount N 2).filter fun x => x.2 - x.1 ≤ w

theorem near_bound (N w : ℕ) : (near N w).card ≤ Nat.sqrt N * w := by
  let box := Icc 1 (Nat.sqrt N) ×ˢ Icc 1 w
  have facts : ∀ x ∈ near N w, 1 ≤ x.1 ∧ x.1 ≤ Nat.sqrt N ∧
      x.1 < x.2 ∧ x.2-x.1 ≤ w := by
    rintro ⟨q,r⟩ hx
    obtain ⟨hm,hw⟩ := mem_filter.mp hx
    obtain ⟨hs,hr⟩ := (semi_iff N q r).mp hm
    have hp := (mem_sdiff.mp hs).1
    simp only [products, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨hq,_⟩,_⟩,_,_,hl,_,_,hu,_⟩ := hp
    rw [hr.minFac_eq] at hl
    exact ⟨by change 1 ≤ q; omega, Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left q hl.le).trans (by omega : q*r ≤ N)),hl,hw⟩
  have hh : (near N w).card ≤ box.card := by
    apply card_le_card_of_injOn (fun x => (x.1,x.2-x.1))
    · intro x hx
      obtain ⟨h1,h2,h3,h4⟩ := facts x hx
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,mem_Icc.mpr ⟨by change 1 ≤ x.2-x.1; omega,h4⟩⟩
    · intro x hx y hy he
      have hx' := (facts x hx).2.2.1
      have hy' := (facts y hy).2.2.1
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (by omega)
  simpa [box, Nat.card_Icc] using hh

noncomputable def width (N : ℕ) (a : ℝ) := ⌊(N:ℝ)^a⌋₊

theorem near_small {a : ℝ} (ha : a < 1/2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((near N (width N a)).card : ℝ) ≤ δ * theta N := by
  have hc := twinConstant_pos
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (sub_pos.mpr ha)).bound
      (show 0 < δ * twinConstant by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N h hn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hpos : (0:ℝ) < N := by linarith
  have hlog := Real.log_pos hn'
  change ‖Real.log (N:ℝ) ^ (2 : ℝ)‖ ≤ δ * twinConstant * ‖(N:ℝ)^(1/2-a)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  norm_num at h
  have hD := one_le_divisorCorrection N
  have hs : (N.sqrt:ℝ) ≤ (N:ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
    rw [sq]; exact_mod_cast (Nat.le_sqrt.mp (le_refl N.sqrt))
  have hw : (width N a : ℝ) ≤ (N:ℝ)^a := Nat.floor_le (by positivity)
  calc
    _ ≤ (N.sqrt:ℝ) * width N a := by exact_mod_cast near_bound N (width N a)
    _ ≤ (N:ℝ)^(1/2 : ℝ) * (N:ℝ)^a := by gcongr
    _ ≤ δ * theta N := by
      rw [← Real.rpow_add hpos]
      have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hpos.le (1/2+a))
      rw [← mul_assoc, mul_right_comm _ (δ * twinConstant), ← Real.rpow_add hpos,
        show (1/2+a)+(1/2-a) = 1 by ring, Real.rpow_one] at hm
      have hd := mul_le_mul_of_nonneg_left hD (show 0 ≤ (N:ℝ)*δ*twinConstant by positivity)
      unfold theta model
      field_simp
      rw [show (1/2+a) = (1+2*a)/2 by ring] at hm
      linarith only [hm,hd]

noncomputable def far (N : ℕ) (a : ℝ) := layerCount N 2 \ near N (width N a)

theorem layer_balance (N : ℕ) (a : ℝ) :
    (hits N).card = (pairs N).card + (bad N).card + (marked N).card +
      (near N (width N a)).card + (far N a).card +
      (layerCount N 3).card + (layerCount N 4).card := by
  have h := partition N
  have hs : (clean N).card + (bad N).card = (hits N).card :=
    card_filter_add_card_filter_not _
  have hr : (rest N).card + (marked N).card = (products N).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hf : (far N a).card + (near N (width N a)).card = (layerCount N 2).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := split_rest N
  omega

theorem trimmed_lower {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ N : ℕ in atTop, Even N →
    1.62186 * theta N ≤ ((pairs N).card:ℝ) + (marked N).card + (far N a).card +
      (layerCount N 3).card + (layerCount N 4).card := by
  let d : ℝ := (4 * Real.log (3/2) - 1.62186)/4
  have hd : 0 < d := by unfold d; linarith [log_bound]
  filter_upwards [count_lower d hd, negligible d hd, near_small ha d hd] with N h hb hn he
  specialize h he
  rw [layer_balance N a] at h
  push_cast at h
  unfold theta at *
  unfold d at *
  linarith only [h,hb,hn]

end QuarterFifth.Switch
#print axioms QuarterFifth.Switch.split_rest
#print axioms QuarterFifth.Switch.near_bound
#print axioms QuarterFifth.Switch.trimmed_lower

namespace QuarterFifth.Switch
open Filter ExplicitRoughFifth
/-- This step alone needs the narrow-window tenth estimate. -/
theorem residual_trimmed {a : ℝ} (ha : a < 1/2) (hj : JointInput) :
    ∀ᶠ N : ℕ in atTop, Even N →
      1.459674 * theta N ≤ ((pairs N).card:ℝ) + (far N a).card +
        (layerCount N 3).card + (layerCount N 4).card := by
  let d : ℝ := (4 * Real.log (3/2) - 1.62186)/5
  have hd : 0 < d := by unfold d; linarith [log_bound]
  obtain ⟨n,_,ht⟩ := hj
  filter_upwards [count_lower d hd, negligible d hd, near_small ha d hd,
    eventually_ge_atTop n] with N h hb hn hN he
  have hm : 10 * ((marked N).card : ℝ) ≤ (hits N).card := by
    exact_mod_cast (Nat.mul_le_mul_left 10 (marked_le N)).trans
      ((ht N hN he).trans (inner_le N))
  have eq := congrArg (fun k : ℕ => (k:ℝ)) (layer_balance N a)
  push_cast at eq
  specialize h he
  have hn0 : 0 ≤ theta N := by
    have := twinConstant_pos
    have hD : 0 < divisorCorrection N := lt_of_lt_of_le zero_lt_one (one_le_divisorCorrection N)
    unfold theta model
    positivity
  have hd0 := mul_nonneg hd.le hn0
  unfold theta at *
  unfold d at *
  linarith only [h,hb,hn,hm,eq,hd0]
end QuarterFifth.Switch
#print axioms QuarterFifth.Switch.layer_balance
#print axioms QuarterFifth.Switch.residual_trimmed
