import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Basic
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Cuts
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Outer

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay

variable {N p : ℕ} {η K C D t : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}

private lemma countA (h : large N) (hpi : PNT N C) :
    ((P N η).card : ℝ) * (2 / Real.sqrt N) ≤ 2*C/L N := by
  have hl := h.lp
  have hn := h.nr
  have hy := Real.sqrt_pos.mpr hn
  have h1 : 1 ≤ Real.sqrt N :=
    Real.one_le_sqrt.mpr (by exact_mod_cast h.np)
  have h2 : L N / 4 ≤ Real.log (Real.sqrt N) := by
    rw [Real.log_sqrt hn.le]
    unfold L at *
    linarith
  have h3 : P N η ⊆ Nat.primesLE ⌊Real.sqrt N⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((Real.le_sqrt (by positivity) hn.le).mpr
      (by exact_mod_cast p2 hp)), prime_p hp⟩
  have h4 : ((P N η).card : ℝ) ≤ cnt (Real.sqrt N) := Nat.cast_le.mpr (card_le_card h3)
  refine (mul_le_mul_of_nonneg_right (h4.trans (hpi _ h2 h1).1) (by positivity :
    0 ≤ 2 / Real.sqrt N)).trans ?_
  field_simp
  exact le_rfl

private lemma cutA (h : large N) (he : 0 < η) (hw : Good K W a b R) (ht : t ∈ I)
    (hp : p ∈ P N η)
    (hl : |(p:ℝ) * B N W a b R p t - W (X N p) * max (t - (p:ℝ)^2/N) 0 / (1-X N p)
        - t * J a b R (X N p)| ≤ D * (1+K) / (η^2*L N)) :
    |B N W a b R p t - t * ((W (X N p) / (1-X N p) + J a b R (X N p)) / p)| ≤
      (1:ℝ)/p * (D * (1+K) / (η^2*L N)) + 2 / Real.sqrt N := by
  have hn := h.nr
  have hy := Real.sqrt_pos.mpr hn
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (prime_p hp).pos
  have hpy : (p:ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt hp0.le hn.le).mpr (by exact_mod_cast p2 hp)
  have hw' : |W (X N p) / (1-X N p)| ≤ 2 := by
    have hu := (pX h hp).2
    rw [abs_div, abs_of_pos (by linarith : 0 < 1-X N p), div_le_iff₀ (by linarith)]
    linarith [(hw _ (pI h he hp)).1]
  have ht' : |max (t - (p:ℝ)^2/N) 0 - t| ≤ (p:ℝ)^2/N := by
    have h0 : 0 ≤ (p:ℝ)^2/N := by positivity
    exact abs_le.mpr ⟨by linarith [le_max_left (t-(p:ℝ)^2/N) 0],
      by linarith [max_le (sub_le_self t h0) ht.1]⟩
  rw [← mul_le_mul_iff_right₀ hp0, ← abs_of_pos hp0, ← abs_mul, abs_of_pos hp0]
  have heu : (p:ℝ)^2/N ≤ p / Real.sqrt N := by
    rw [div_le_div_iff₀ hn hy]
    calc
      _ ≤ p * Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (by rw [sq]; gcongr) hy.le
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hn.le]
  have hdiff := mul_le_mul hw' (ht'.trans heu) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hdiff
  rw [show (p:ℝ) * (B N W a b R p t -
      t * ((W (X N p) / (1-X N p) + J a b R (X N p)) / p)) =
      (p * B N W a b R p t - W (X N p) * max (t - (p:ℝ)^2/N) 0 / (1-X N p)
        - t * J a b R (X N p)) + W (X N p) / (1-X N p) * (max (t - (p:ℝ)^2/N) 0 - t)
      by rw [mul_sub, mul_left_comm (p:ℝ) t, mul_div_cancel₀ _ hp0.ne']; ring]
  refine (abs_add_le _ _).trans ((add_le_add hl hdiff).trans ?_)
  rw [mul_add (p:ℝ), ← mul_assoc (p:ℝ) (1/p), mul_one_div, div_self hp0.ne']
  exact le_of_eq (by ring)

private lemma missingA (h : large N) (he : 0 < η) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc η (1/2), |g x| ≤ 10/η) :
    |(∑ p ∈ P N η, g (X N p) / p) -
      (∑ p ∈ box N η (1/2), g (X N p) / p)| ≤ 10/(η^3*L N) := by
  have hsub : P N η ⊆ box N η (1/2) := fun p hp =>
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(p_lt hp).le, prime_p hp⟩, pX h hp⟩
  let s := box N η (1/2) \ P N η
  have hb {p : ℕ} (hp : p ∈ s) := (mem_filter.mp (mem_sdiff.mp hp).1)
  have hs : s ⊆ N.primeFactors := by
    intro p hp
    have pp := Nat.prime_of_mem_primesLE (hb hp).1
    have ps := (log_sq h pp.pos).mp (hb hp).2.2
    refine Nat.mem_primeFactors.mpr ⟨pp, ?_, h.np.ne'⟩
    by_contra hn
    have plt : p < N := lt_of_lt_of_le (by nlinarith [pp.two_le] : p < p^2) ps
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_Ico.mpr ⟨pp.two_le, plt⟩,
      pp, hn, (log_lower h pp.pos).mpr (hb hp).2.1, ps⟩)
  have hc := log_mass h hs he (fun p hp => (hb hp).2.1)
  have hl := h.lp
  rw [abs_sub_comm, ← sum_sdiff hsub, add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ s, (10/η)/(η*L N) := by
      refine sum_le_sum fun p hp => ?_
      rw [abs_div, Nat.abs_cast]
      exact div_le_div₀ (by positivity) (hg _ (hb hp).2) (by positivity)
        (prime_lower h (hb hp).2.1)
    _ ≤ (1/η) * ((10/η)/(η*L N)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private lemma budgetA (h : large N) (he : 0 < η) (he' : η ≤ 1/2)
    (hc : 1 ≤ C) (hk : 0 ≤ K) :
    ((1+C)/η * (D*(1+K)/(η^2*L N)) + 2*C/L N) +
    (10/(η^3*L N) + C*(10/η^2 + 500*(1+K)/η^3)/L N) ≤
    (D*(1+C)+1000*C) * (1+K) / (η^3*L N) := by
  have hl := h.lp
  have hc0 : 0 < C := by linarith
  have he1 : η ≤ 1 := by linarith
  have he3 : η^3 ≤ 1 := pow_le_one₀ he.le he1
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he3 hc0.le, mul_le_mul_of_nonneg_left he1 hc0.le,
    mul_nonneg hc0.le hk, hc]

theorem aggregate {N : ℕ} {η K C D t : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (h : large N) (hc : 1 ≤ C) (hd : 1 ≤ D) (hpi : PNT N C) (hq : QD N C)
    (he : 0 < η) (he' : η ≤ 1/2) (hk : 0 ≤ K) (hw : Good K W a b R)
    (hW : lip K W) (ha : lip K a) (hb : lip K b) (hR : ∀ y ∈ I, lip K (fun x => R x y))
    (ht : t ∈ I) (hs : (∑ p ∈ P N η, (1:ℝ)/p) ≤ (1+C)/η)
    (hl : ∀ p ∈ P N η,
      |(p:ℝ) * B N W a b R p t - W (X N p) * max (t - (p:ℝ)^2/N) 0 / (1-X N p)
        - t * J a b R (X N p)| ≤ D * (1+K) / (η^2*L N)) :
    |(∑ p ∈ P N η, B N W a b R p t) -
      t * (∫ x in Set.Icc η (1/2), (W x / (1-x) + J a b R x) / x)| ≤
      (D*(1+C)+1000*C) * (1+K) / (η^3*L N) := by
  let g := fun x : ℝ => W x / (1-x) + J a b R x
  let f := fun x : ℝ => g x / x
  let s := fun p : ℕ => g (X N p) / p
  have hlp := h.lp
  have hd0 : 0 < D := by linarith
  have e1 : |(∑ p ∈ P N η, B N W a b R p t) - t * (∑ p ∈ P N η, s p)| ≤
      (1+C)/η * (D*(1+K)/(η^2*L N)) + 2*C/L N := by
    rw [mul_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ p ∈ P N η, ((1:ℝ)/p * (D*(1+K)/(η^2*L N)) + 2/Real.sqrt N) :=
        sum_le_sum fun p hp => cutA h he hw ht hp (hl p hp)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hs (by positivity)) (countA h hpi)
  have e2 : |(∑ p ∈ P N η, s p) - (∑ p ∈ box N η (1/2), s p)| ≤ 10/(η^3*L N) :=
    missingA h he (outer_mass he he' hk hw hW ha hb hR)
  obtain ⟨hpeak, hls⟩ := outer_lip he he' hk hw hW ha hb hR
  have e3 := hq η (1/2) (10/η^2) (500*(1+K)/η^3) f he.le (by norm_num)
    (by positivity) (by positivity) hpeak hls
  have heq : (∑ p ∈ box N η (1/2), X N p / p * f (X N p)) =
      ∑ p ∈ box N η (1/2), s p := by
    refine sum_congr rfl fun p hp => ?_
    have hx := he.trans_le (mem_filter.mp hp).2.1
    change X N p / p * (g (X N p) / X N p) = g (X N p) / p
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hx.ne']
  rw [heq] at e3
  have e4 := (abs_sub_le (∑ p ∈ P N η, s p) (∑ p ∈ box N η (1/2), s p)
    (∫ x in Set.Icc η (1/2), f x)).trans (add_le_add e2 e3)
  refine (abs_sub_le _ (t * (∑ p ∈ P N η, s p)) _).trans
    ((add_le_add e1 ?_).trans (budgetA h he he' hc hk))
  rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans e4

end Lay
