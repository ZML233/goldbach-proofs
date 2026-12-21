import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Collision
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Shift

/- Logarithmic cells and the spectator pool in Sections 6–9 of OpenAI,
   The additive indecomposability of the primes (September 2026).
   We use the public OAI.Ostmann cell, harmonic mass and character estimates. -/
namespace E432

open OAI.Ostmann Filter

private lemma pool_good_index (target budget : ℝ) (ht : 0 ≤ target)
    (bad : Finset ℕ) (hbad : ∀ I, ((badPrimeLogCells I bad).card : ℝ) ≤ budget) :
    ∃ j : ℕ, target ≤ j ∧ (j : ℝ) ≤ target + budget + 1 ∧
      ∃ I : Finset ℕ, j ∈ I ∧ j ∉ badPrimeLogCells I bad := by
  let I := Finset.Icc ⌈target⌉₊ (⌈target⌉₊ + ⌊budget⌋₊)
  have hb := hbad I
  have hb0 := le_trans (Nat.cast_nonneg _) hb
  have hc : I.card = ⌊budget⌋₊ + 1 := by
    unfold I
    rw [Nat.card_Icc]
    omega
  have hlt : (badPrimeLogCells I bad).card < I.card := by
    rw [hc]
    exact_mod_cast lt_of_le_of_lt hb (Nat.lt_floor_add_one budget)
  obtain ⟨j,hj,hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  refine ⟨j, le_trans (Nat.le_ceil target) (Nat.cast_le.mpr hl), ?_, I, hj, hg⟩
  have huc : (j : ℝ) ≤ (⌈target⌉₊ : ℝ) + (⌊budget⌋₊ : ℝ) := by exact_mod_cast hu
  linarith only [huc, Nat.ceil_lt_add_one ht, Nat.floor_le hb0]

private lemma pool_subset {j Q : ℕ} (h : (j : ℝ) + 1 ≤ Real.log Q) :
    primeLogCellSet 1 0 j ((j : ℝ) + 1) ⊆ Nat.primesLE Q := by
  intro p hp
  obtain ⟨hpr, _, _, hu⟩ := mem_primeLogCellSet_iff.mp hp
  have hQ : 0 < (Q : ℝ) := by
    by_contra! hQ
    rw [le_antisymm hQ (Nat.cast_nonneg _), Real.log_zero] at h
    linarith only [h, Nat.cast_nonneg (α := ℝ) j]
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  exact Nat.mem_primesLE.mpr
    ⟨by exact_mod_cast (Real.log_le_log_iff hpp hQ).mp (hu.trans h), hpr⟩

theorem shift_cells (P0 : PublishedProgressionInput) {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} {a : ℝ} (h : Candidate A B) (ha : 0 < a) (ht : Tails A B a) :
    ShiftCells A B a C := by
  obtain ⟨H,hH⟩ := P0.good_prime_log_cell_mass
  refine ⟨max H 0, ?_⟩
  unfold Tails at ht
  simp only [pos_count, neg_count] at ht
  filter_upwards [ht, collision_tail_budget ha hM.lower] with L hL hbase
  intro hi hhi target ht0 hupper
  let lo := summandTailCutoff L
  let Q := tailCollisionCutoff L
  let P := Q.primesLE
  let S := tailSupport A 0
  let T := fun p => Finset.range p \ S p
  let E := summandTail A lo hi
  let D := summandTail B lo hi
  let μ := fun p => residueMass E (fun _ => 1 / (E.card : ℝ)) p
  let ν := fun p => fiberMass D (fun _ => 1 / (D.card : ℝ)) (negativeResidue p)
  let bad := tailCellExceptionalPrimes A B 0 lo hi Q
  have hp : ∀ p ∈ P, p.Prime := fun _ h' => (Nat.mem_primesLE.mp h').2
  have hs : ∀ p ∈ P, (S p).Nonempty :=
    fun p h' => tailSupport_nonempty h.left 0 p (hp p h').pos
  have ht' : ∀ p ∈ P, (T p).Nonempty :=
    fun p h' => collision_complement h.cop h.right (hp p h')
  have hcard : ∀ p ∈ P, (S p).card + (T p).card = p :=
    fun p _ => tailSupport_card_add_complement A 0 p
  obtain ⟨he,hd⟩ := hL hi hhi
  have hbudget := hbase A B h.left h.right h.cop hi hhi he hd P (Finset.Subset.refl _)
  have hbad (I : Finset ℕ) : ((badPrimeLogCells I bad).card : ℝ) ≤
      64 * tailDefectBudget a C L :=
    collision_bad_cell_count P I S T μ ν _ hp hs ht' (fun p h' => (hcard p h').le) hbudget
  obtain ⟨j,hjt,hju,I,hj,hg⟩ := pool_good_index target _
    ((le_max_right H 0).trans ht0) bad hbad
  have hjH := ((le_max_left H 0).trans ht0).trans hjt
  refine ⟨j, hjt, hju, hH j hjH I bad hj hg, ?_⟩
  intro p hmem
  obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hmem
  have hQ : (j : ℝ) + 1 ≤ Real.log Q := by
    dsimp only [Q]
    linarith only [hju, hupper]
  exact collision_retained_prime_balanced P S T μ ν hs ht' hcard p
    (Finset.mem_sdiff.mpr ⟨pool_subset hQ hc, hn⟩)

private noncomputable def poolBand (L : ℝ) : Finset ℕ :=
  primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
    (Real.exp ((6 / 10000 : ℝ) * L))

private lemma pool_normalized (Q : Finset ℕ) (good : ℕ → Prop) [DecidablePred good]
    (hq : 0 < ∑ p ∈ Q, (p : ℝ)⁻¹)
    (h : (1/2 : ℝ) ≤ ∑ p : Q, if good p then primeSubsetPrior Q Q p else 0) :
    (∑ p ∈ Q, (p : ℝ)⁻¹) / 2 ≤ ∑ p ∈ Q.filter good, (p : ℝ)⁻¹ := by
  have he : (∑ p : Q, if good p then primeSubsetPrior Q Q p else 0) =
      (∑ p ∈ Q.filter good, (p : ℝ)⁻¹) / (∑ p ∈ Q, (p : ℝ)⁻¹) := by
    rw [Finset.sum_div, Finset.sum_filter, ← Finset.sum_coe_sort Q
      (fun p => if good p then (p : ℝ)⁻¹ / (∑ p ∈ Q, (p : ℝ)⁻¹) else 0)]
    exact Finset.sum_congr rfl fun p _ => by rw [primeSubsetPrior, ite_eq_left p.property]
  rw [he, le_div_iff₀ hq] at h
  linarith only [h]

private lemma pool_scale (u : ℝ) (hu : 2 ≤ u) :
    ∃ Y : ℝ, Real.exp ((4/100 : ℝ) * u) ≤ Y ∧ Y ≤ Real.exp u ∧
      ∃ hi : ℕ, (hi : ℝ) = Real.exp Y := by
  have he : 1 ≤ Real.exp u := Real.one_le_exp (by linarith only [hu])
  obtain ⟨hpos,hl,hr⟩ := floor_exp_log_bounds (Real.exp u) he
  let hi := ⌊Real.exp (Real.exp u)⌋₊
  have hhi : 0 < (hi : ℝ) := by exact_mod_cast (show 0 < hi from hpos)
  refine ⟨Real.log hi, le_trans ?_ hl, hr, hi, (Real.exp_log hhi).symm⟩
  have h1 : 1 ≤ Real.exp ((4/100 : ℝ) * u) := Real.one_le_exp (by linarith only [hu])
  have h2 : Real.exp ((4/100 : ℝ) * u + 1) ≤ Real.exp u :=
    Real.exp_le_exp.mpr (by linarith only [hu])
  rw [Real.exp_add] at h2
  have h3 : 2 * Real.exp ((4/100 : ℝ) * u) ≤ Real.exp u := by
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [Real.exp_one_gt_d9] :
      2 ≤ Real.exp 1) (Real.exp_pos _).le) h2
  linarith only [h1, h3, Real.log_two_lt_d9]

private lemma pool_balanced {C : ℝ} (hM : MertensEstimate C) {A : Set ℕ}
    (hB : ShiftBroad A) :
    ∀ᶠ L : ℝ in atTop, ∃ R ⊆ poolBand L, L / 160000 ≤ ∑ p ∈ R, (p : ℝ)⁻¹ ∧
      ∀ p ∈ R, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 p) ∧
        residueDensity (tailDensityMask A 0 p) ≤ 2 / 3 := by
  unfold ShiftBroad at hB
  have ht : Tendsto (fun L : ℝ => L / 10) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hB, ht.eventually (whole_shell_linear_mass hM),
    eventually_ge_atTop (20 : ℝ)] with L hbr hw hL
  obtain ⟨Y,hyl,hyu,hi,hhi⟩ := pool_scale (L/10) (by linarith only [hL])
  have hs := hbr Y hyl hyu hi hhi ∅ (by
    rw [Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le)
  have he : primeLogCellSet 1 0 (Real.exp ((4/1000 : ℝ) * (L/10)))
      (Real.exp ((6/1000 : ℝ) * (L/10))) = poolBand L := by
    unfold poolBand
    rw [show (4/1000 : ℝ) * (L/10) = 4/10000 * L by ring,
      show (6/1000 : ℝ) * (L/10) = 6/10000 * L by ring]
  dsimp only at hs
  rw [Finset.sdiff_empty, he] at hs
  rw [he] at hw
  let good (p : ℕ) := (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 p) ∧
    residueDensity (tailDensityMask A 0 p) ≤ 2 / 3
  have hp : 0 < ∑ p ∈ poolBand L, (p : ℝ)⁻¹ := by linarith only [hw,hL]
  have hq := pool_normalized (poolBand L) good hp (hs _ (Finset.Subset.refl _))
  exact ⟨(poolBand L).filter good, Finset.filter_subset _ _, by linarith only [hw,hq],
    fun _ h' => (Finset.mem_filter.mp h').2⟩

private lemma pool_band_subset (L : ℝ) :
    poolBand L ⊆ closedLogLogPrimeBand (4/10000) (6/10000) L := by
  intro p hp
  obtain ⟨hpr, _, hl, hu⟩ := mem_primeLogCellSet_iff.mp hp
  have hlog := (Real.exp_pos _).trans hl
  exact (mem_closedLogLogPrimeBand_iff _ _ _ _).mpr
    ⟨hpr, (Real.le_log_iff_exp_le hlog).mpr hl.le, (Real.log_le_iff_le_exp hlog).mpr hu⟩

private lemma pool_large_prime {L : ℝ} (hL : 12500000 ≤ L) {p : ℕ} (hp : p ∈ poolBand L) :
    Real.exp L ≤ (p : ℝ) := by
  obtain ⟨hpr, _, hl, _⟩ := mem_primeLogCellSet_iff.mp hp
  have hL' : 0 ≤ L := by linarith only [hL]
  have z := Real.quadratic_le_exp_of_nonneg
    (by positivity : (0 : ℝ) ≤ (4 / 10000 : ℝ) * L)
  have hmain : L ≤ Real.exp ((4 / 10000 : ℝ) * L) := by
    linarith only [z, hL', mul_le_mul_of_nonneg_right hL hL']
  have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
  exact (Real.le_log_iff_exp_le hpos).mp (hmain.trans hl.le)

private lemma pool_lost {L : ℝ} (hL : 12500000 ≤ L) (R D : Finset ℕ)
    (hR : R ⊆ poolBand L) (hD : (D.card : ℝ) ≤ Real.exp L) :
    (∑ p ∈ R ∩ D, (p : ℝ)⁻¹) ≤ 1 := by
  have hc : ((R ∩ D).card : ℝ) ≤ Real.exp L :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hD
  calc
    _ ≤ (R ∩ D).card • (Real.exp L)⁻¹ := by
      refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
      exact inv_anti₀ (Real.exp_pos _) (pool_large_prime hL (hR (Finset.mem_inter.mp hp).1))
    _ ≤ 1 := by
      rw [nsmul_eq_mul, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hc

theorem shift_pool {C : ℝ} (hM : MertensEstimate C) {A : Set ℕ} (hB : ShiftBroad A)
    (cutoff : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : (fun L => tailCharacterBandMass A 0 (4/10000) (6/10000) L)
      =o[atTop] (fun L : ℝ => L)) :
    ShiftPool A cutoff ε := by
  have hbad := eventual_bad_tail_character_mass A 0 (4/10000) (6/10000)
    (ε/2) (1/640000) (by positivity) (by norm_num) hsmall
  unfold ShiftPool
  filter_upwards [pool_balanced hM hB, hbad, eventually_ge_atTop (12500000 : ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (cutoff : ℝ))]
    with L hq hch hL hcut
  intro D hD
  obtain ⟨R,hR,hm,hgood⟩ := hq
  let T := R \ D
  have hT : T ⊆ poolBand L := Finset.Subset.trans Finset.sdiff_subset hR
  let bad (p : ℕ) := ε/2 < tailCharacterBias A 0 p
  refine ⟨T.filter fun p => ¬ bad p, ?_, ?_, ?_⟩
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).1
    exact Finset.mem_sdiff.mpr ⟨hT hh, (Finset.mem_sdiff.mp hh).2⟩
  · have h1 := Finset.sum_inter_add_sum_sdiff R D (fun p => (p : ℝ)⁻¹)
    have h2 := pool_lost hL R D hR hD
    have h3 := hch T (Finset.Subset.trans hT (pool_band_subset L))
    have h4 := Finset.sum_filter_add_sum_filter_not T bad (fun p => (p : ℝ)⁻¹)
    change (∑ p ∈ R ∩ D, (p : ℝ)⁻¹) + (∑ p ∈ T, (p : ℝ)⁻¹) = _ at h1
    change (∑ p ∈ T.filter bad, (p : ℝ)⁻¹) ≤ _ at h3
    linarith only [h1, h2, h3, h4, hL, hm]
  · intro p hp
    obtain ⟨hp', hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := hgood p (Finset.mem_sdiff.mp hp').1
    have hpc := hcut.trans (pool_large_prime hL (hT hp'))
    exact ⟨by exact_mod_cast hpc, hl, hu, le_of_not_gt hb⟩

end E432
