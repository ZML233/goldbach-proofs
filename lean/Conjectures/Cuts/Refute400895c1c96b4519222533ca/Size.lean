import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalSupportCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard

/- Adapted from the counting and collision method in OpenAI,
   The additive indecomposability of the primes, §2 (September 24, 2026).
   We use the public OAI.Ostmann additive sieve, collision, and tail estimates.
   A forbidden residue may contain one exceptional element. -/

namespace E432
open Filter OAI.Ostmann

theorem tails_of {A B : Set ℕ} (hs : Sizes A B) : ∃ a : ℝ, 0 < a ∧ Tails A B a := by
  obtain ⟨a, C, ha, hC, n₀, hb⟩ := hs
  refine ⟨a / 2, by positivity, ?_⟩
  unfold Tails
  filter_upwards [eventual_tail_counting_budget a C ha hC.le,
    eventual_tailCollisionCutoff (n₀ + 2)] with L hbudget hcut
  intro n hn
  let lo := summandTailCutoff L
  have hl : n₀ + 2 ≤ lo := le_trans (Nat.le_add_right _ _) hcut.2.2
  have hlexp : (lo : ℝ) ≤ Real.exp (9 * L / 10) := Nat.floor_le (Real.exp_pos _).le
  have hln : lo ≤ n := by
    have hlt : (lo : ℝ) ≤ n := by
      rw [hn]
      exact hlexp.trans (Real.exp_le_exp.mpr (by linarith [hcut.1]))
    exact_mod_cast hlt
  have hln₀ := hb lo (by omega) (by omega)
  have hnn₀ := hb n (by omega) (by omega)
  have hg : a * Real.exp (L / 2) / L ^ 3 = a * Real.sqrt n / Real.log n ^ 3 := by
    rw [hn, Real.exp_half, Real.log_exp]
  rw [pos_count, neg_count]
  exact ⟨hbudget A lo n hln (by omega) hlexp (hg.le.trans hnn₀.1) hln₀.2.1,
    hbudget B lo n hln (by omega) hlexp (hg.le.trans hnn₀.2.2.1) hln₀.2.2.2⟩

private theorem sz_count_product (A B : Set ℕ) (n : ℕ) :
    ((sums A B ∩ Set.Icc 1 n).ncard : ℝ) ≤
      (summandPrefix A n).card * ((summandPrefix B n).card : ℝ) := by
  classical
  have hsub : sums A B ∩ Set.Icc 1 n ⊆
      (↑(((summandPrefix A n) ×ˢ (summandPrefix B n)).image
        (fun z : ℕ × ℕ => z.1 + z.2)) : Set ℕ) := by
    rintro _ ⟨⟨a, ha, b, hb, rfl⟩, _, hle⟩
    refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hb⟩
  have hc := Set.ncard_le_ncard hsub
  simp only [Set.ncard_coe_finset] at hc
  have ht := hc.trans Finset.card_image_le
  rw [Finset.card_product] at ht
  exact_mod_cast ht

private theorem sz_dense {A B : Set ℕ} (h : Candidate A B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) / Real.log n ≤
      (summandPrefix A n).card * ((summandPrefix B n).card : ℝ) := by
  obtain ⟨c, hc, he⟩ := h.dense
  exact ⟨c, hc, he.mono fun n hn => hn.trans (sz_count_product A B n)⟩
private theorem sz_log_small : ∀ᶠ x : ℝ in atTop, Real.log x ≤ Real.sqrt x / 20 := by
  filter_upwards [(isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def
    (c := 1 / 20) (by norm_num), eventually_ge_atTop 1] with x h hx
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hx), abs_of_nonneg (Real.sqrt_nonneg _)] at h
  linarith

private theorem sz_theta :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) / 4 ≤ Chebyshev.theta q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually sz_log_small,
    eventually_ge_atTop 4] with q h hq
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hqp : 0 < (q : ℝ) := by linarith
  have hs : Real.sqrt (q : ℝ) ≤ q := by
    rw [Real.sqrt_le_iff]
    exact ⟨hqp.le, by nlinarith⟩
  have he : Real.log ((q : ℝ) + 1) ≤ Real.log 2 + Real.log q := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hmul : 2 * Real.sqrt q * Real.log q ≤ (q : ℝ) / 10 := by
    have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg q)
    nlinarith [Real.sq_sqrt hqp.le]
  refine le_trans ?_ (Chebyshev.theta_ge q)
  linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hqp.le]

private theorem sz_theta_upper (q : ℕ) : Chebyshev.theta q ≤ 2 * (q : ℝ) := by
  refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg q)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private def sz_neg (p b : ℕ) : ℕ := (-(b : ZMod p)).val

private def sz_block (T : Finset ℕ) (p : ℕ) : Finset ℕ := T.image (sz_neg p)

private theorem sz_block_beta (T : Finset ℕ) (hT : T.Nonempty) (p : ℕ) (hp : p.Prime) :
    1 / ((sz_block T p).card : ℝ) ≤ uniformResidueCollision T p := by
  let : Fact p.Prime := ⟨hp⟩
  let w : ℕ → ℝ := fun _ => 1 / (T.card : ℝ)
  have hmap : ∀ b ∈ T, sz_neg p b ∈ sz_block T p :=
    fun _ hb => Finset.mem_image_of_mem _ hb
  have hcongr : ∀ b ∈ T, ∀ c ∈ T, sz_neg p b = sz_neg p c ↔ b ≡ c [MOD p] := by
    intro b _ c _
    rw [sz_neg, sz_neg, (ZMod.val_injective p).eq_iff,
      neg_inj, ZMod.natCast_eq_natCast_iff]
  have hmass : ∑ r ∈ sz_block T p, fiberMass T w (sz_neg p) r = 1 := by
    unfold fiberMass
    rw [Finset.sum_fiberwise_of_maps_to hmap, sum_uniform_mass T hT]
  rw [uniformResidueCollision, ← fiberMass_sq_eq_residueMass_sq T
    (sz_block T p) w (sz_neg p) hp.pos hmap hcongr]
  exact inverse_card_le_collision _ _ (hT.image _) hmass

private theorem sz_dvd_of_neg {a b p : ℕ} (hp : p.Prime)
    (h : a % p = sz_neg p b) : p ∣ a + b := by
  let : Fact p.Prime := ⟨hp⟩
  have h' : (a : ZMod p) = - (b : ZMod p) := by
    apply ZMod.val_injective p
    rwa [ZMod.val_natCast]
  rw [← Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
  simp [h']

private theorem sz_forbidden_mass {A B : Set ℕ} (h : Candidate A B)
    (n y p r : ℕ) (hp : p.Prime) (hr : r ∈ sz_block (summandPrefix B y) p) :
    residueMass (summandPrefix A n) (fun _ => 1 / ((summandPrefix A n).card : ℝ)) p r ≤
      1 / ((summandPrefix A n).card : ℝ) := by
  classical
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
  have hb' := (Finset.mem_filter.mp hb).2
  have hcard : ((summandPrefix A n).filter fun a => a % p = sz_neg p b).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha u hu
    obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hu, hpu⟩ := Finset.mem_filter.mp hu
    exact Nat.add_right_cancel (h.unique hp (Finset.mem_filter.mp ha).2 hb'
      (Finset.mem_filter.mp hu).2 hb' (sz_dvd_of_neg hp hpa) (sz_dvd_of_neg hp hpu))
  unfold residueMass fiberMass
  rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (by positivity)) ?_
  simp

private theorem sz_mass_gap (a m p : ℝ) (hp : 0 < p) (hm : 2 * p ≤ m)
    (ha : a ≤ 1 / m) : 1 ≤ 4 * p * (p * (a - 1 / p) ^ 2) := by
  have hm' : 0 < m := by linarith
  have hab : 2 * p * a ≤ 1 := by
    calc
      _ ≤ 2 * p * (1 / m) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ m * (1 / m) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 1 := by field_simp
  have hgap : 1 ≤ 2 * p * (1 / p - a) := by
    rw [mul_sub, show 2 * p * (1 / p) = 2 by field_simp]
    linarith
  nlinarith only [pow_le_pow_left₀ zero_le_one hgap 2]

private theorem sz_block_gap {A B : Set ℕ} (h : Candidate A B)
    (n y p : ℕ) (hp : p.Prime) (hm : 2 * p ≤ (summandPrefix A n).card) :
    ((sz_block (summandPrefix B y) p).card : ℝ) ≤
      4 * (p : ℝ) * ((p : ℝ) * ∑ r ∈ Finset.range p,
      (residueMass (summandPrefix A n) (fun _ => 1 / ((summandPrefix A n).card : ℝ)) p r -
        1 / (p : ℝ)) ^ 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : sz_block (summandPrefix B y) p ⊆ Finset.range p := by
    intro r hr
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  rw [Finset.mul_sum, Finset.mul_sum]
  have hh : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hk : 2 * (p : ℝ) ≤ ((summandPrefix A n).card : ℝ) := by exact_mod_cast hm
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity))
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (s := sz_block (summandPrefix B y) p)
    (fun r hr => sz_mass_gap _ _ _ hh hk (sz_forbidden_mass h n y p r hp hr)))

private theorem sz_cross_cs (q : ℕ) (v E D : ℕ → ℝ)
    (hv : ∀ p ∈ Nat.primesLE q, 0 < v p)
    (he : ∀ p ∈ Nat.primesLE q, 0 ≤ E p)
    (h₁ : ∀ p ∈ Nat.primesLE q, v p ≤ 4 * (p : ℝ) * E p)
    (h₂ : ∀ p ∈ Nat.primesLE q, 1 / v p ≤ D p) :
    Chebyshev.theta q ^ 2 ≤
      (4 * q * Real.log q * ∑ p ∈ Nat.primesLE q, E p) *
      ∑ p ∈ Nat.primesLE q, Real.log p * D p := by
  have hl : ∀ p ∈ Nat.primesLE q, 0 ≤ Real.log p := by
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Nat.primesLE q)
    (r := fun p => Real.log p) (f := fun p => v p * Real.log p)
    (g := fun p => Real.log p / v p)
    (fun p hp => mul_nonneg (hv p hp).le (hl p hp))
    (fun p hp => div_nonneg (hl p hp) (hv p hp).le)
    (fun p hp => by have hpos := hv p hp; exact le_of_eq (by field_simp))
  apply hcs.trans
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun p hp =>
    div_nonneg (hl p hp) (hv p hp).le) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpq : (p : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
    have hpp : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    calc
      _ ≤ 4 * (q : ℝ) * E p * Real.log q := by
        refine mul_le_mul ?_ (Real.log_le_log hpp hpq) (hl p hp) (by
          exact mul_nonneg (by positivity) (he p hp))
        exact (h₁ p hp).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpq (by norm_num)) (he p hp))
      _ = _ := by ring
  · refine Finset.sum_le_sum fun p hp => ?_
    rw [show Real.log p / v p = Real.log p * (1 / v p) by ring]
    exact mul_le_mul_of_nonneg_left (h₂ p hp) (hl p hp)
  · rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun p hp => ?_
    have hq : 0 ≤ Real.log q := Real.log_nonneg (by
      exact_mod_cast le_trans (Nat.mem_primesLE.mp hp).2.pos (Nat.mem_primesLE.mp hp).1)
    exact mul_nonneg (by positivity) (he p hp)

private theorem sz_kernel_eq (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    unitRamanujanKernel p ((a : ZMod p) - (b : ZMod p)) =
      (if a ≡ b [MOD p] then (p : ℂ) else 0) - 1 := by
  rw [unitRamanujanKernel_prime, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod p)),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card, sub_eq_zero, ZMod.natCast_eq_natCast_iff]

private theorem sz_attach_sum {M : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, n < M)
    (f : ℕ → ℂ) : (∑ x ∈ s.attachFin hs, f x.val) = ∑ x ∈ s, f x := by
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro b hb
    exact ⟨⟨b, hs b hb⟩, by simpa using hb, rfl⟩

private theorem sz_attach_double {M : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, n < M)
    (f : ℕ → ℕ → ℂ) :
    (∑ x ∈ s.attachFin hs, ∑ y ∈ s.attachFin hs, f x.val y.val) =
      ∑ x ∈ s, ∑ y ∈ s, f x y := by
  simp_rw [sz_attach_sum s hs (f _)]
  exact sz_attach_sum s hs (fun x => ∑ y ∈ s, f x y)

private theorem sz_collision_eq (s : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    (uniformResidueCollision s p : ℂ) = (s.card : ℂ)⁻¹ * (s.card : ℂ)⁻¹ *
      ∑ a ∈ s, ∑ b ∈ s, if a ≡ b [MOD p] then (1 : ℂ) else 0 := by
  rw [uniformResidueCollision, residueMass_sq _ _ hp]
  push_cast
  simp only [Finset.mul_sum, mul_ite, one_div, mul_zero, mul_one]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a ≡ b [MOD p] <;> simp [h]

private theorem sz_kernel_sum (s : Finset ℕ) (p : ℕ) [Fact p.Prime] :
    (∑ a ∈ s, ∑ b ∈ s,
      unitRamanujanKernel p ((a : ZMod p) - (b : ZMod p))) =
      (p : ℂ) * (∑ a ∈ s, ∑ b ∈ s, if a ≡ b [MOD p] then (1 : ℂ) else 0) -
        (s.card : ℂ) * s.card := by
  simp_rw [sz_kernel_eq]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
    mul_ite, mul_zero, mul_one]

private theorem sz_unit_collision {M : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, n < M)
    (hne : s.Nonempty) (p : ℕ) (hp : p.Prime) :
    intervalSetReducedEnergy (s.attachFin hs) 0 p =
      (p : ℝ) * uniformResidueCollision s p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [intervalSetReducedEnergy_eq_unitFrequencyEnergy]
  apply Complex.ofReal_injective
  rw [unitFrequencyEnergy_kernel, Finset.card_attachFin]
  simp only [zero_add, Int.cast_natCast, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_one, sz_collision_eq s p hp.pos]
  rw [sz_attach_double s hs (fun a b =>
    unitRamanujanKernel p ((a : ZMod p) - (b : ZMod p))), sz_kernel_sum]
  have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hne
  field_simp

private theorem sz_fourier_gap {M : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, n < M)
    (hne : s.Nonempty) (p : ℕ) (hp : p.Prime) :
    intervalSetReducedEnergy (s.attachFin hs) 0 p =
      (p : ℝ) * ∑ r ∈ Finset.range p,
        (residueMass s (fun _ => 1 / (s.card : ℝ)) p r - 1 / (p : ℝ)) ^ 2 := by
  have hmass : ∑ r ∈ Finset.range p, residueMass s (fun _ => 1 / (s.card : ℝ)) p r = 1 := by
    rw [residueMass_total _ _ hp.pos, sum_uniform_mass _ hne]
  have hc := collision_sub_uniform (Finset.range p) _ (Finset.nonempty_range_iff.mpr hp.ne_zero)
    hmass
  rw [Finset.card_range] at hc
  rw [hc, sz_unit_collision _ _ hne _ hp, uniformResidueCollision, mul_sub]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [show (p : ℝ) * (1 / p) = 1 by field_simp]

private theorem sz_prefix_le {S : Set ℕ} {n a : ℕ} (ha : a ∈ summandPrefix S n) :
    a ≤ n := by
  classical
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)

private theorem sz_finite_sieve (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ}
    (h : Candidate A B) (n y q : ℕ) (hy : 1 ≤ y) (hq : 1 ≤ q)
    (hm : 2 * q ≤ (summandPrefix A n).card) (ht : (summandPrefix B y).Nonempty) :
    Chebyshev.theta q ^ 2 ≤
      (4 * q * Real.log q *
        (((n + 1 : ℕ) : ℝ) + (q : ℝ) ^ 2) / (summandPrefix A n).card) *
      (Real.log y + 1 / ((summandPrefix B y).card : ℝ) * Chebyshev.theta q) := by
  let s := summandPrefix A n
  let t := summandPrefix B y
  have hs : ∀ a ∈ s, a < n + 1 := fun _ ha => Nat.lt_succ_of_le (sz_prefix_le ha)
  have hne : s.Nonempty := Finset.card_pos.mp (by unfold s; omega)
  let E := intervalSetReducedEnergy (s.attachFin hs) 0
  let v := fun p => ((sz_block t p).card : ℝ)
  have hv : ∀ p ∈ Nat.primesLE q, 0 < v p := by
    intro p _
    unfold v
    exact_mod_cast (show 0 < (sz_block t p).card from Finset.card_pos.mpr (ht.image _))
  have he : ∀ p ∈ Nat.primesLE q, 0 ≤ E p :=
    fun p _ => intervalSetReducedEnergy_nonneg _ _ p
  have h₁ : ∀ p ∈ Nat.primesLE q, v p ≤ 4 * (p : ℝ) * E p := by
    intro p hp
    obtain ⟨hpq, hp⟩ := Nat.mem_primesLE.mp hp
    unfold E
    rw [sz_fourier_gap s hs hne p hp]
    exact sz_block_gap h n y p hp (by omega)
  have h₂ : ∀ p ∈ Nat.primesLE q, 1 / v p ≤ uniformResidueCollision t p :=
    fun p hp => sz_block_beta t ht p (Nat.mem_primesLE.mp hp).2
  have hpq : ∀ p ∈ Nat.primesLE q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have heu : (∑ p ∈ Nat.primesLE q, E p) ≤
      (((n + 1 : ℕ) : ℝ) + (q : ℝ) ^ 2) / s.card := by
    have hsne : (s.attachFin hs).Nonempty := by
      rw [← Finset.card_pos, Finset.card_attachFin]
      exact Finset.card_pos.mpr hne
    have hr := additiveSieve_probability_bound ls (Nat.succ_pos n) hq (s.attachFin hs) hsne 0
    rw [Finset.card_attachFin] at hr
    apply le_trans _ hr
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun p _ _ => intervalSetReducedEnergy_nonneg _ _ p)
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hpq p hp).pos, (Nat.mem_primesLE.mp hp).1⟩
  have hd : ∀ a ∈ t, ∀ b ∈ t, Nat.dist a b ≤ y := by
    intro a ha b hb
    have ha' := sz_prefix_le ha
    have hb' := sz_prefix_le hb
    unfold Nat.dist
    omega
  have hdu := uniformResidueCollision_upper (Nat.primesLE q) t ht y hy hpq hd
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hdu
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  apply (sz_cross_cs q v E (uniformResidueCollision t) hv he h₁ h₂).trans
  rw [mul_div_assoc]
  have hd0 : 0 ≤ ∑ p ∈ Nat.primesLE q, Real.log p * uniformResidueCollision t p := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg ?_ ?_
    · exact Real.log_nonneg (by exact_mod_cast (hpq p hp).pos)
    · unfold uniformResidueCollision
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left heu (by positivity)) hdu hd0 (by positivity)

private theorem sz_geom {n q : ℕ} (hn : 1 ≤ (n : ℝ)) (hq : q = ⌈Real.sqrt n⌉₊) :
    1 ≤ q ∧ Real.sqrt n ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.sqrt n ∧
    (q : ℝ) ≤ n ∧ ((n + 1 : ℕ) : ℝ) + (q : ℝ) ^ 2 ≤ 4 * q * Real.sqrt n := by
  subst q
  let s := Real.sqrt (n : ℝ)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hn
  have hns : s ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h₁ : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil _
  have h₂ : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s by linarith)]
  have h₃ : 1 ≤ ⌈s⌉₊ := by exact_mod_cast hs.trans h₁
  have h₄ : (⌈s⌉₊ : ℝ) ≤ n := Nat.cast_le.mpr (Nat.ceil_le.mpr hns)
  refine ⟨h₃, h₁, h₂, h₄, ?_⟩
  have ha : (n : ℝ) ≤ (⌈s⌉₊ : ℝ) * s := by
    refine le_trans (Real.mul_self_sqrt (Nat.cast_nonneg n)).ge ?_
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hb := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) ⌈s⌉₊)
  push_cast
  change (n : ℝ) + 1 + (⌈s⌉₊ : ℝ) ^ 2 ≤ 4 * (⌈s⌉₊ : ℝ) * s
  linarith

private theorem sz_cancel {n q L U m D θ : ℝ}
    (hq : 0 < q) (hm : 0 < m)
    (hl : 0 ≤ L) (hu : 0 ≤ U) (hθ : q / 4 ≤ θ) (hle : D ≤ 4 * q * n)
    (h : θ ^ 2 ≤ 4 * q * L * D / m * U) :
    m ≤ 256 * n * L * U := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at h
  apply (mul_le_mul_iff_right₀ (show 0 < (q / 4) ^ 2 by positivity)).mp
  calc
    _ ≤ θ ^ 2 * m := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hθ 2) hm.le
    _ ≤ 4 * q * L * D * U := h
    _ ≤ 4 * q * L * (4 * q * n) * U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hu
    _ = _ := by ring

private theorem sz_logn : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

private theorem sz_upper (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ}
    (h : Candidate A B) : ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → 1 ≤ Real.log y →
      0 < ((summandPrefix B y).card : ℝ) →
      ((summandPrefix A n).card : ℝ) ≤ 256 * Real.sqrt n * Real.log n *
        (Real.log y + 4 * Real.sqrt n / ((summandPrefix B y).card : ℝ)) := by
  have hqtop : Tendsto (fun n : ℕ => ⌈Real.sqrt n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hqtop.eventually sz_theta, sz_logn, eventually_ge_atTop 1] with n hθ hlog hn
  intro y hy hyl ht
  let q := ⌈Real.sqrt n⌉₊
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hq, _, hqu, hqn, hg⟩ := sz_geom hn1 (show q = _ from rfl)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hlq := Real.log_nonneg hq1
  have hly := Real.log_nonneg (show (1 : ℝ) ≤ y by exact_mod_cast hy)
  by_cases hm : 2 * q ≤ (summandPrefix A n).card
  · have hmp : 0 < ((summandPrefix A n).card : ℝ) := by
      exact_mod_cast (by omega : 0 < (summandPrefix A n).card)
    have hne := Finset.card_pos.mp (show 0 < (summandPrefix B y).card by exact_mod_cast ht)
    have hraw := sz_finite_sieve ls h n y q hy hq hm hne
    have hu : 0 ≤ Real.log y + 1 / ((summandPrefix B y).card : ℝ) *
        Chebyshev.theta q := by
      have hh : 0 ≤ Chebyshev.theta q := le_trans (by positivity : 0 ≤ (q : ℝ) / 4) hθ
      positivity
    apply le_trans (sz_cancel hqp hmp hlq hu hθ hg hraw)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.log_le_log hqp hqn) (by positivity))
      ?_ hu (mul_nonneg (by positivity) (Real.log_nonneg hn1))
    refine add_le_add le_rfl ?_
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((sz_theta_upper q).trans (by linarith)) ht.le
  · have hm' : ((summandPrefix A n).card : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast (le_of_not_ge hm)
    have hs : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    calc
      _ ≤ 256 * Real.sqrt n * 1 * 1 := by linarith
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity))
        (le_add_of_le_of_nonneg hyl (by positivity)) zero_le_one
        (mul_nonneg (by positivity) (Real.log_nonneg hn1))

private theorem sz_first_lower {c C n L b : ℝ} (hC : 0 < C) (hn : 0 < n) (hl : 0 < L)
    (h : c * n / L ≤ C * n / L ^ 2 * b) : c / C * L ≤ b := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hl (by positivity)] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  apply (mul_le_mul_iff_right₀ (show 0 < n * L by positivity)).mp
  linarith only [h]

private theorem sz_loglower {A B : Set ℕ} (h : Candidate A B) (ha : Thin A) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      d * Real.log (n : ℝ) ≤ ((summandPrefix B n).card : ℝ) := by
  obtain ⟨C, hC, hsmall⟩ := ha
  obtain ⟨c, hc, hdense⟩ := sz_dense h
  refine ⟨c / C, by positivity, ?_⟩
  filter_upwards [hsmall, hdense, sz_logn, eventually_ge_atTop 1] with n hs hd hl hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact sz_first_lower hC hn' (by linarith) (hd.trans
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)))

private theorem sz_y_bounds (t : ℝ) (ht : 1 ≤ t) :
    1 ≤ ⌈Real.exp t⌉₊ ∧
    t ≤ Real.log (⌈Real.exp t⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * t := by
  have h := Real.one_le_exp (show 0 ≤ t by linarith)
  have he := Nat.le_ceil (Real.exp t)
  have h1 := h.trans he
  refine ⟨by exact_mod_cast h1, ?_, ?_⟩
  · have hh := Real.log_le_log (Real.exp_pos t) he
    rwa [Real.log_exp] at hh
  · have hupper : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos t).le]
    apply (Real.log_le_log (zero_lt_one.trans_le h1) hupper).trans
    rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]

private theorem sz_coarse_term {t s d b u : ℝ} (hd : 0 < d) (hb : 0 < b)
    (ht : 1 ≤ t) (hsl : t ^ 2 = s) (hbu : d * t ≤ b) (hu : u ≤ 2 * t) :
    u + 4 * s / b ≤ (2 + 4 / d) * t := by
  have ht0 : 0 < t := by linarith
  rw [add_mul]
  refine add_le_add hu ((div_le_iff₀ hb).mpr ?_)
  calc
    4 * s = 4 / d * t * (d * t) := by rw [← hsl]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbu (by positivity)

private theorem sz_coarse (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ}
    (h : Candidate A B) (ha : Thin A) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ((summandPrefix A n).card : ℝ) ≤
      D * Real.sqrt n * Real.log n * Real.sqrt (Real.sqrt n) := by
  obtain ⟨d, hd, hb⟩ := sz_loglower h ha
  refine ⟨256 * (2 + 4 / d), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hy : Tendsto (fun n : ℕ => ⌈Real.exp (Real.sqrt (Real.sqrt n))⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp ht)
  filter_upwards [sz_upper ls h, sz_logn, ht.eventually (eventually_ge_atTop 1),
    hy.eventually hb] with n hbound hl ht' hb'
  let t := Real.sqrt (Real.sqrt n)
  let y := ⌈Real.exp t⌉₊
  obtain ⟨hy₁, hy₂, hy₃⟩ := sz_y_bounds t ht'
  have hb₁ : d * t ≤ ((summandPrefix B y).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hy₂ hd.le).trans hb'
  have ht0 : 0 < t := zero_lt_one.trans_le ht'
  have hb₀ := (mul_pos hd ht0).trans_le hb₁
  refine (hbound y hy₁ (ht'.trans hy₂) hb₀).trans ?_
  calc
    _ ≤ 256 * Real.sqrt n * Real.log n * ((2 + 4 / d) * t) :=
      mul_le_mul_of_nonneg_left
        (sz_coarse_term hd hb₀ ht' (Real.sq_sqrt (Real.sqrt_nonneg _)) hb₁ hy₃)
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by dsimp [t]; ring

private theorem sz_log_sq {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, 16 * D * Real.log n ^ 2 ≤ c * Real.sqrt n := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp ht
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < c / (64 * D) by positivity)),
    eventually_ge_atTop 1] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.log (Real.sqrt n) ^ 2 / (1 * Real.sqrt n + 0) < c / (64 * D) at h
  rw [one_mul, add_zero, Real.log_sqrt hn'.le, div_lt_div_iff₀ (by positivity)
    (by positivity)] at h
  linarith only [h]

private theorem sz_fourth_algebra {n L s c D b : ℝ} (hn : 0 < n)
    (hl : 0 < L) (hs : 0 ≤ s) (hsq : s ^ 2 = n) (hD : 0 < D)
    (hlog : 16 * D * L ^ 2 ≤ c * s)
    (h : c * n ^ 4 / (4 * L) ≤ D * n ^ 2 * (4 * L) * n * b) :
    s ≤ b := by
  rw [div_le_iff₀ (by positivity)] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 16 * D * L ^ 2 * n ^ 3 by positivity)).mp
  calc
    _ = 16 * D * L ^ 2 * (n ^ 3 * s) := by ring
    _ ≤ c * s * (n ^ 3 * s) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = c * n ^ 3 * s ^ 2 := by ring
    _ = c * n ^ 4 := by rw [hsq]; ring
    _ ≤ _ := by linarith only [h]

private theorem sz_fourth_list (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ}
    (h : Candidate A B) (ha : Thin A) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n ≤ ((summandPrefix B (n ^ 4)).card : ℝ) := by
  obtain ⟨D, hD, he⟩ := sz_coarse ls h ha
  obtain ⟨c, hc, hd⟩ := sz_dense h
  have ht : Tendsto (fun n : ℕ => n ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually he, ht.eventually hd, sz_log_sq hc hD, sz_logn,
    eventually_ge_atTop 1] with n hu hp hl hlog hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsr : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hh := hp.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  change c * ((n ^ 4 : ℕ) : ℝ) / Real.log ((n ^ 4 : ℕ) : ℝ) ≤
    D * Real.sqrt ((n ^ 4 : ℕ) : ℝ) * Real.log ((n ^ 4 : ℕ) : ℝ) *
      Real.sqrt (Real.sqrt ((n ^ 4 : ℕ) : ℝ)) * ((summandPrefix B (n ^ 4)).card : ℝ) at hh
  rw [Nat.cast_pow, hsr, Real.sqrt_sq hn'.le, Real.log_pow] at hh
  push_cast at hh
  exact sz_fourth_algebra hn' (by linarith) (Real.sqrt_nonneg _) (Real.sq_sqrt hn'.le) hD hl hh

private theorem sz_sharp (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ}
    (h : Candidate A B) (ha : Thin A) : ∀ᶠ n : ℕ in atTop,
      ((summandPrefix A n).card : ℝ) ≤ 2048 * Real.sqrt n * Real.log n ^ 2 := by
  filter_upwards [sz_fourth_list ls h ha, sz_upper ls h, sz_logn,
    eventually_ge_atTop 1] with n hmq he hlog hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog4 : Real.log ((n ^ 4 : ℕ) : ℝ) = 4 * Real.log n := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hm := (Real.sqrt_pos.mpr hn').trans_le hmq
  have hdiv : 4 * Real.sqrt n / ((summandPrefix B (n ^ 4)).card : ℝ) ≤ 4 := by
    exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left hmq (by norm_num))
  apply (he (n ^ 4) (one_le_pow₀ hn) (by linarith only [hlog, hlog4]) hm).trans
  calc
    _ ≤ 256 * Real.sqrt n * Real.log n * (8 * Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hdiv, hlog4, hlog])
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by ring

private theorem sz_sharp_lower {c s L b n : ℝ} (hs : 0 < s) (hsq : s ^ 2 = n)
    (hl : 0 < L) (h : c * n / L ≤ 2048 * s * L ^ 2 * b) :
    c / 2048 * s / L ^ 3 ≤ b := by
  rw [div_le_iff₀ hl, ← hsq] at h
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [h]

theorem sizes_of (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ}
    (h : Candidate A B) (ha : Thin A) (hb : Thin B) : Sizes A B := by
  obtain ⟨c, hc, hd⟩ := sz_dense h
  refine ⟨c / 2048, 2048, by positivity, by norm_num, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [sz_sharp ls h ha, sz_sharp ls h.symm hb, hd] with n hua hub hp
  intro hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans hn')
  have hsq := Real.sq_sqrt (zero_le_one.trans hn'.le)
  have hl := Real.log_pos hn'
  refine ⟨sz_sharp_lower hs hsq hl ?_, hua, sz_sharp_lower hs hsq hl ?_, hub⟩
  · rw [mul_comm ((summandPrefix A n).card : ℝ)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg _))
  · exact hp.trans (mul_le_mul_of_nonneg_right hua (Nat.cast_nonneg _))

end E432
