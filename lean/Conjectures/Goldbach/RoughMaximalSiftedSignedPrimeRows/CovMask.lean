import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovDefs

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Mask (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
open Finset
open scoped Classical
noncomputable section
namespace QCov

-- Transfer zcxiaobao's Masked sieve to the divisor sums of TS.
variable {N : ℕ} {η : ℝ}

private lemma maskPrime (p : ℕ) (hp : p ∈ Masked.P N η) : p.Prime :=
  (mem_filter.mp hp).2.1

private lemma maskFactors (N : ℕ) (η : ℝ) : (m N η).primeFactors = Masked.P N η :=
  Nat.primeFactors_prod maskPrime

private lemma maskSq (N : ℕ) (η : ℝ) : Squarefree (m N η) := by
  have h := Nat.squarefree_prod_primeFactors (m N η)
  rw [maskFactors] at h
  exact h

private def liftMask (w : Finset ℕ → ℝ) (d : ℕ) := w d.primeFactors

private lemma maskEval (N : ℕ) (η : ℝ) (w : Finset ℕ → ℝ) (x : ℕ → ℝ) :
    Masked.evaluate (Masked.P N η) w x =
      ∑ d ∈ (m N η).divisors, liftMask w d * ∏ p ∈ d.primeFactors, x p := by
  symm
  refine sum_bij' (fun d _ => d.primeFactors) (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    rw [mem_powerset, ← maskFactors]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (maskSq N η).ne_zero
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs),
      (maskSq N η).ne_zero⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree ((maskSq N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s hs
    exact Nat.primeFactors_prod fun p hp => maskPrime p (mem_powerset.mp hs hp)

private lemma maskAvg (N : ℕ) (η : ℝ) (w : Finset ℕ → ℝ) :
    Masked.evaluate (Masked.P N η) w (fun p => 1 / ((p:ℝ)-1)) =
      TS.avg (m N η) (liftMask w) := by
  rw [maskEval, TS.avg]
  refine sum_congr rfl fun d hd => ?_
  have hs := (maskSq N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_mem_divisors hd), one_mul, Nat.cast_prod, div_eq_mul_inv]
  simp only [one_div, ← prod_inv_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp), Nat.cast_one]

private lemma maskMean (N : ℕ) (η : ℝ) (w : Finset ℕ → ℝ) :
    Masked.evaluate (Masked.P N η) w (fun p => 1 / (p:ℝ)) =
      mean (m N η) (liftMask w) := by
  rw [maskEval, mean]
  refine sum_congr rfl fun d hd => ?_
  have hs := (maskSq N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have he := congrArg (fun q : ℕ => (q:ℝ)) (Nat.prod_primeFactors_of_squarefree hs)
  simp only [Nat.cast_prod] at he
  simp only [div_eq_mul_inv, one_mul, prod_inv_distrib, he]

private def maskHit (r p : ℕ) : ℝ := if p ∣ r then 1 else 0

private lemma maskRow (w : Finset ℕ → ℝ) {r : ℕ} (hr : r ∈ (m N η).divisors) :
    Masked.evaluate (Masked.P N η) w (maskHit r) =
      TS.row (m N η).divisors (liftMask w) r := by
  rw [maskEval, TS.row]
  refine sum_congr rfl fun d hd => ?_
  have hs := (maskSq N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hi : (∀ p ∈ d.primeFactors, p ∣ r) ↔ d ∣ r := by
    refine ⟨fun h => ?_, fun h p hp => (Nat.dvd_of_mem_primeFactors hp).trans h⟩
    have hsub : d.primeFactors ⊆ r.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp,
        (Nat.pos_of_mem_divisors hr).ne'⟩
    have hdiv := (Nat.prod_primeFactors_dvd_iff (Nat.pos_of_mem_divisors hr).ne').mpr hsub
    rwa [Nat.prod_primeFactors_of_squarefree hs] at hdiv
  simp only [maskHit, prod_boole, hi, mul_ite, mul_one, mul_zero]

private lemma maskAvoid (N r : ℕ) (η : ℝ) :
    ∏ p ∈ Masked.P N η, (1 - maskHit r p) = TS.H (m N η) r := by
  have hi : (∀ p ∈ Masked.P N η, ¬ p ∣ r) ↔ r.Coprime (m N η) := by
    rw [m, Nat.coprime_prod_right_iff]
    exact forall_congr' fun p => forall_congr' fun hp =>
      (maskPrime p hp).coprime_iff_not_dvd.symm.trans Nat.coprime_comm
  have he (p : ℕ) : 1 - maskHit r p = if ¬ p ∣ r then 1 else 0 := by
    by_cases h : p ∣ r <;> simp [maskHit, h]
  simp only [he, prod_boole, hi, TS.H]

private lemma maskSize (w : Finset ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ s ∈ (Masked.P N η).powerset, |w s| ≤ c ∧
      (w s ≠ 0 → (∏ p ∈ s, (p:ℝ)) ≤ X N η)) :
    TS.size (m N η) (liftMask w) ≤ c * X N η := by
  let t := (m N η).divisors.filter fun d => liftMask w d ≠ 0
  have hh (d : ℕ) (hd : d ∈ t) : |liftMask w d| ≤ c ∧ (d:ℝ) ≤ X N η := by
    obtain ⟨hd', hn⟩ := mem_filter.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hd'
    have hsub := Nat.primeFactors_mono hdiv (maskSq N η).ne_zero
    rw [maskFactors] at hsub
    obtain ⟨habs, hprod⟩ := hw _ (mem_powerset.mpr hsub)
    refine ⟨habs, ?_⟩
    have he := congrArg (fun q : ℕ => (q:ℝ))
      (Nat.prod_primeFactors_of_squarefree ((maskSq N η).squarefree_of_dvd hdiv))
    simp only [Nat.cast_prod] at he
    exact he.symm.le.trans (hprod hn)
  have hsub : t ⊆ Icc 1 ⌊X N η⌋₊ := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,
      Nat.le_floor (hh d hd).2⟩
  have hcard : t.card ≤ ⌊X N η⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card hsub
  calc
    TS.size (m N η) (liftMask w) = ∑ d ∈ t, |liftMask w d| := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd hn
      have hz : liftMask w d = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hd, h⟩)
      rw [hz, abs_zero]
    _ ≤ ∑ _d ∈ t, c := sum_le_sum fun d hd => (hh d hd).1
    _ = c * t.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ c * X N η := mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hcard).trans (Nat.floor_le (by unfold X; positivity))) hc

private lemma maskBlocks (h : B N η) : ((Masked.J N η).card:ℝ) ≤ 2 * A N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h.1
  have hn0 : (0:ℝ) < N := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hsub : Masked.J N η ⊆ range (⌊2 * Real.log N⌋₊ + 1) := by
    intro j hj
    obtain ⟨p,hp⟩ := (mem_filter.mp hj).2
    obtain ⟨hp',_,hpU⟩ := mem_filter.mp hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp').2.2.1.le
    have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (hp2.trans_lt hpU)
    rw [Real.log_rpow hn0, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hh
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hj2 : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast j.lt_two_pow_self.le
    have hη : η ≤ 1 := by linarith [h.2.2.2]
    have hb := mul_le_mul hl2 hj2 (Nat.cast_nonneg _) (by linarith)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by
      linarith [mul_le_mul_of_nonneg_right hη hl])))
  have hc := card_le_card hsub
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add, Nat.cast_one]
  unfold A L
  linarith [Nat.floor_le (show 0 ≤ 2 * Real.log N by positivity)]

private def maskVal (N : ℕ) (η : ℝ) (x : ℕ → ℝ) :=
  ∏ p ∈ Masked.P N η, (1 - x p)

private lemma maskBounds (c C : ℝ) (hC : c ≤ C)
    (w u : Finset ℕ → ℝ)
    (hrow : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1) →
      0 ≤ Masked.evaluate (Masked.P N η) w x - maskVal N η x ∧
      Masked.evaluate (Masked.P N η) w x - maskVal N η x ≤ Masked.evaluate (Masked.P N η) u x)
    (herr : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1 / ((p:ℝ)-1)) →
      Masked.evaluate (Masked.P N η) u x ≤ c * δ η * maskVal N η x)
    (x : ℕ → ℝ) (hx : ∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1 / ((p:ℝ)-1)) :
    maskVal N η x ≤ Masked.evaluate (Masked.P N η) w x ∧
    Masked.evaluate (Masked.P N η) w x ≤ (1 + C * δ η) * maskVal N η x ∧
    Masked.evaluate (Masked.P N η) u x ≤ C * δ η * maskVal N η x := by
  have h1 (p : ℕ) (hp : p ∈ Masked.P N η) : 0 ≤ x p ∧ x p ≤ 1 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (maskPrime p hp).two_le
    exact ⟨(hx p hp).1, (hx p hp).2.trans (div_le_one_of_le₀ (by linarith) (by linarith))⟩
  have hv : 0 ≤ maskVal N η x := prod_nonneg fun p hp => sub_nonneg.mpr (h1 p hp).2
  have he := (herr x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hv)
  obtain ⟨ha,hb⟩ := hrow x h1
  exact ⟨sub_nonneg.mp ha, by linarith, he⟩

private lemma maskBridge (h : B N η) (c C : ℝ) (hC : c ≤ C) (h2 : 2 ≤ C)
    (w u : Finset ℕ → ℝ)
    (hs : ∀ s ∈ (Masked.P N η).powerset, |w s| ≤ 1 ∧ |u s| ≤ ((Masked.J N η).card:ℝ) ∧
      ((w s ≠ 0 ∨ u s ≠ 0) → (∏ p ∈ s, (p:ℝ)) ≤ X N η))
    (hrow : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1) →
      0 ≤ Masked.evaluate (Masked.P N η) w x - maskVal N η x ∧
      Masked.evaluate (Masked.P N η) w x - maskVal N η x ≤ Masked.evaluate (Masked.P N η) u x)
    (herr : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1 / ((p:ℝ)-1)) →
      Masked.evaluate (Masked.P N η) u x ≤ c * δ η * maskVal N η x) :
    ∃ b e : ℕ → ℝ, masks N η C b e := by
  have bounds := maskBounds c C hC w u hrow herr
  have ha := bounds (fun p => 1 / ((p:ℝ)-1)) (by
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (maskPrime p hp).two_le
    exact ⟨div_nonneg zero_le_one (by linarith),le_rfl⟩)
  have hm := bounds (fun p => 1 / (p:ℝ)) (by
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (maskPrime p hp).two_le
    exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)⟩)
  have he : maskVal N η (fun p => 1 / ((p:ℝ)-1)) = TS.W (m N η) := by
    rw [TS.W, maskFactors]
    rfl
  rw [maskAvg, maskAvg, he] at ha
  rw [maskMean, maskMean] at hm
  refine ⟨liftMask w, liftMask u, ?_, ha.1, ha.2.1, ha.2.2, hm.1, hm.2.1, hm.2.2, ?_, ?_⟩
  · intro r hr
    have ht := hrow (maskHit r) (by
      intro p _
      unfold maskHit
      split <;> norm_num)
    rw [maskRow w hr, maskRow u hr, maskVal, maskAvoid] at ht
    exact ht
  · have hb := maskSize (N := N) (η := η) w 1 zero_le_one fun s hS =>
      ⟨(hs s hS).1, fun hn => (hs s hS).2.2 (Or.inl hn)⟩
    rwa [one_mul] at hb
  · have hu := maskSize (N := N) (η := η) u (Masked.J N η).card (Nat.cast_nonneg _) fun s hS =>
      ⟨(hs s hS).2.1, fun hn => (hs s hS).2.2 (Or.inr hn)⟩
    have hn : (2:ℝ) ≤ N := by exact_mod_cast h.1
    have hA : 0 ≤ A N := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    exact hu.trans (mul_le_mul_of_nonneg_right
      ((maskBlocks h).trans (mul_le_mul_of_nonneg_right h2 hA)) (by unfold X; positivity))

theorem maskExists : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (η : ℝ), B N η →
    ∃ b e : ℕ → ℝ, masks N η C b e := by
  obtain ⟨c, _, hc⟩ := Conjectures.Goldbach.RoughMaskedRelativeBrunSieve
  refine ⟨max c 2, le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _), ?_⟩
  intro N η h
  obtain ⟨_, hs, hr, he⟩ := hc N η h.1 h.2.2.1 h.2.2.2
  exact maskBridge h c _ (le_max_left _ _) (le_max_right _ _) _ _ hs hr he

end QCov
