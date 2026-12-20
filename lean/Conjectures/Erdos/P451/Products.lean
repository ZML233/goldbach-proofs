import Conjectures.Erdos.P451.Defs

/-!
Passing from one coordinate to all primes. The product of the weighted
one-variable sums bounds the contribution of large Fourier indices.
-/
noncomputable section
namespace Erdos451
open Filter Finset Real

lemma one_le_weight {p : ℕ} (h : ZMod p) : 1 ≤ weight h :=
  le_add_of_nonneg_right (norm_nonneg _)

lemma one_le_heightW {P : Finset ℕ} (h : Freq P) : 1 ≤ heightW h :=
  Finset.one_le_prod₀ (fun _ _ => one_le_weight _)

lemma bound_total {P : Finset ℕ} [∀ p : ↥P, NeZero p.val]
    (c : (p : ↥P) → ZMod p.val → ℂ)
    {C : ℝ} (hw : ∀ p, (∑ j : ZMod p.val, weight j * ‖c p j‖) ≤ C) :
    ∑ h : Freq P, heightW h * ‖prodCoeff c h‖ ≤ C ^ P.card := by
  have he : (∑ h : Freq P, heightW h * ‖prodCoeff c h‖) =
      ∏ p : ↥P, ∑ j : ZMod p.val, weight j * ‖c p j‖ := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun h _ => by rw [prodCoeff, heightW, norm_prod, prod_mul_distrib]
  rw [he]
  calc
    _ ≤ ∏ _p : ↥P, C := by
      apply prod_le_prod₀ _ (fun p _ => hw p)
      exact fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (zero_le_one.trans (one_le_weight _)) (norm_nonneg _)
    _ = C ^ P.card := by simp

lemma total_scale {k : ℕ} (hk : 2 ≤ k) {P : Finset ℕ}
    (hP : (P.card : ℝ) * log (2 * (k : ℝ)) ≤ 16 * k)
    {C : ℝ} (hC : 1 ≤ C) :
    C ^ P.card ≤ exp ((16 * log C + 1) * scale k) := by
  have hp : (0 : ℝ) < C := zero_lt_one.trans_le hC
  have hl : 0 < log (2 * (k : ℝ)) :=
    log_pos (by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith)
  have hs : (P.card : ℝ) ≤ 16 * scale k := by
    rw [scale, ← mul_div_assoc]
    exact (le_div_iff₀ hl).mpr hP
  have hz : 0 ≤ scale k := div_nonneg (Nat.cast_nonneg _) hl.le
  calc
    C ^ P.card = exp (P.card * log C) := by rw [exp_nat_mul, exp_log hp]
    _ ≤ _ := exp_le_exp.mpr (by nlinarith only [hz, mul_le_mul_of_nonneg_right hs (log_nonneg hC)])

lemma coeff_decay {P : Finset ℕ}
    (c : (p : ↥P) → ZMod p.val → ℂ)
    {ρ : ℝ} (hc : ∀ p, c p 0 = 1)
    (hρ : ∀ p, ∀ j : ZMod p.val, j ≠ 0 → ‖c p j‖ ≤ ρ) (h : Freq P) :
    ‖prodCoeff c h‖ ≤ ρ ^ supportSize h := by
  let s := univ.filter fun p : ↥P => h p ≠ 0
  have he : ∏ p ∈ s, ‖c p (h p)‖ = ∏ p : ↥P, ‖c p (h p)‖ := by
    apply prod_filter_of_ne
    intro p _ hne e
    exact hne (by rw [e, hc p, norm_one])
  rw [prodCoeff, norm_prod, ← he]
  calc
    _ ≤ ∏ _p ∈ s, ρ := prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun p hp => hρ p _ (mem_filter.mp hp).2)
    _ = ρ ^ supportSize h := by simp [s, supportSize]

lemma waveSum_zero (M N : ℕ) : waveSum M N 0 = (N : ℂ) := by
  simp [waveSum, wave]

lemma theta_zero (P : Finset ℕ) (R : ℕ) : theta R (0 : Freq P) = 0 := by
  simp [theta]

lemma prodCoeff_zero {P : Finset ℕ} (c : (p : ↥P) → ZMod p.val → ℂ)
    (hc : ∀ p, c p 0 = 1) : prodCoeff c (0 : Freq P) = 1 := by
  simp [prodCoeff, hc]

lemma sum_ne_of_tail {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι]
    (f : ι → ℂ) (ht : ‖∑ i ∈ univ.erase (0 : ι), f i‖ < ‖f 0‖) :
    ∑ i, f i ≠ 0 := by
  intro h
  rw [← add_sum_erase _ _ (mem_univ (0 : ι))] at h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg] at ht
  exact (lt_irrefl _ ht)

lemma term_ne_of_sum_ne {P : Finset ℕ} [∀ p : ↥P, NeZero p.val]
    (c : (p : ↥P) → ZMod p.val → ℂ) {R M N : ℕ}
    (hs : (∑ t ∈ Ico M (M+N), ∏ p : ↥P, localSum (c p) (R*t)) ≠ 0) :
    ∃ t ∈ Ico M (M+N), ∀ p : ↥P, localSum (c p) (R*t) ≠ 0 := by
  obtain ⟨t, ht, hprod⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact ⟨t, ht, fun p => prod_ne_zero_iff.mp hprod p (mem_univ p)⟩

end Erdos451
