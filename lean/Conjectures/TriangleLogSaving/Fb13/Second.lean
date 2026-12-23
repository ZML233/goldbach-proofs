import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset Filter
open scoped Classical ComplexConjugate

private lemma shift_norm (u : ℝ) (X : ℕ) :
    ‖∑ n ∈ range X, PF.phase u n‖ = ‖∑ n ∈ Ioc 0 X, PF.phase u n‖ := by
  have hi : Ioc 0 X = Ico 1 (1+X) := by ext; simp only [mem_Ico,mem_Ioc]; omega
  have he : (∑ n ∈ Ioc 0 X, PF.phase u n) =
      PF.phase u 1 * ∑ n ∈ range X, PF.phase u n := by
    rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold PF.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, norm_mul, show ‖PF.phase u 1‖ = 1 by simp [PF.phase, Complex.norm_exp], one_mul]

private lemma phase_cross (p r : Frac) (n : ℕ) :
    PF.phase (-freq p) n * conj (PF.phase (-freq r) n) =
      PF.phase (freq r - freq p) n := by
  have he : conj (PF.phase (-freq r) n) = PF.phase (freq r) n := by
    unfold PF.phase
    rw [← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  rw [he, sub_eq_neg_add, PF.phase_add]

private lemma term_norm (z : ℕ → ℂ) (p r : Frac) (X : ℕ) :
    ‖∑ n ∈ range X, (z p.1 * PF.phase (-freq p) n) *
      conj (z r.1 * PF.phase (-freq r) n)‖ =
      ‖z p.1‖ * ‖z r.1‖ * ‖∑ n ∈ range X, PF.phase (freq r - freq p) n‖ := by
  rw [← Complex.norm_conj (z r.1), ← norm_mul, ← norm_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, ← phase_cross]
  ring

private lemma term_bound (hs : GapBound) (hg : Geometric) {H : ℕ}
    (z : ℕ → ℂ) {p r : Frac} (hp : p ∈ packet H) (hr : r ∈ packet H)
    (hzp : ‖z p.1‖ ≤ 1) (hzr : ‖z r.1‖ ≤ 1) (X : ℕ) :
    ‖∑ n ∈ range X, (z p.1 * PF.phase (-freq p) n) *
      conj (z r.1 * PF.phase (-freq r) n)‖ ≤
      (if p = r then (X:ℝ) * ‖z p.1‖^2 else 0) + (H:ℝ)^2 := by
  rw [term_norm]
  by_cases h : p = r
  · subst r
    rw [ite_eq_left rfl, sub_self]
    have hn : ‖∑ n ∈ range X, PF.phase 0 n‖ = (X:ℝ) := by simp [PF.phase]
    rw [hn, ← sq, mul_comm]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hH : 1 ≤ H := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_sigma.mp hp).1
    exact h₁.trans h₂
  rw [ite_eq_right h, zero_add, shift_norm]
  have hmul := mul_le_mul hzp hzr (norm_nonneg _) zero_le_one
  rw [one_mul] at hmul
  exact (mul_le_of_le_one_left (norm_nonneg _) hmul).trans
    (hg _ _ (by positivity) (hs H r hr p hp (Ne.symm h)) 0 X)

private lemma moment_expand (s : Finset Frac) (w : Frac → ℕ → ℂ) (X : ℕ) :
    (∑ n ∈ range X, ‖∑ p ∈ s, w p n‖^2) =
      ‖∑ p ∈ s, ∑ r ∈ s, ∑ n ∈ range X, w p n * conj (w r n)‖ := by
  have h : ((∑ n ∈ range X, ‖∑ p ∈ s, w p n‖^2 : ℝ):ℂ) =
      ∑ p ∈ s, ∑ r ∈ s, ∑ n ∈ range X, w p n * conj (w r n) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
      map_sum]
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
  rw [← h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma moment_bound (hs : GapBound) (hg : Geometric) {H : ℕ} (s : Finset Frac)
    (hsub : s ⊆ packet H) (hc : s.card ≤ H^2) (z : ℕ → ℂ) (hz : ∀ p ∈ s, ‖z p.1‖ ≤ 1)
    (X : ℕ) :
    (∑ n ∈ range X, ‖∑ p ∈ s, z p.1 * PF.phase (-freq p) n‖^2) ≤
      (X:ℝ) * (∑ p ∈ s, ‖z p.1‖^2) + (H:ℝ)^6 := by
  rw [moment_expand s (fun p n => z p.1 * PF.phase (-freq p) n)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ s, ((X:ℝ) * ‖z p.1‖^2 + s.card * (H:ℝ)^2) := by
      refine sum_le_sum fun p hp => ?_
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun r hr => term_bound hs hg z (hsub hp) (hsub hr)
        (hz p hp) (hz r hr) X)).trans ?_
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hp, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      apply add_le_add_right
      have hh : (s.card:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hc
      exact (mul_le_mul hh (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
        (by positivity) (by positivity)).trans_eq (by ring)

private lemma card_units (q : ℕ) : (units q).card = q.totient := by
  unfold units
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter, Nat.coprime_comm (m := a)]

private lemma sub_card {H : ℕ} (s : Finset ℕ) (hsub : s ⊆ Icc 1 H) :
    (s.sigma units).card ≤ H^2 := by
  rw [card_sigma]
  have hcard : s.card ≤ H := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  calc
    _ ≤ ∑ _ ∈ s, H := by
      refine sum_le_sum fun q hq => ?_
      rw [card_units]
      exact (Nat.totient_le q).trans (mem_Icc.mp (hsub hq)).2
    _ ≤ H^2 := by
      rw [sum_const, smul_eq_mul, sq]
      exact Nat.mul_le_mul_right _ hcard

theorem second (hs : GapBound) (hg : Geometric)
    (H X : ℕ) (s : Finset ℕ) (hsub : s ⊆ Icc 1 H)
    (z : ℕ → ℂ) (hz : ∀ q ∈ s, ‖z q‖ ≤ 1) :
    (∑ n ∈ range X, ‖∑ q ∈ s, z q * clockSum q n‖^2) ≤
      (X:ℝ) * (∑ q ∈ s, (q.totient:ℝ) * ‖z q‖^2) + (H:ℝ)^6 := by
  have hpacket : (s.sigma units) ⊆ packet H := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hsub h₁,h₂⟩
  have hm := moment_bound hs hg _ hpacket (sub_card s hsub) z
    (fun p hp => hz _ (mem_sigma.mp hp).1) X
  simpa only [sum_sigma, freq, sum_const, nsmul_eq_mul, card_units, clockSum, mul_sum] using hm

end FB
end
