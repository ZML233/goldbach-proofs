import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private lemma sum_by_distance {D : Finset ℕ} {d₀ N : ℕ}
    (hd₀ : d₀ ∈ D) (hD : ∀ d ∈ D, d ≤ N) (F : ℕ → ℝ)
    (hF : ∀ d ∈ D.erase d₀, F d ≤ 2 * (((d : ℤ) - d₀).natAbs : ℝ)⁻¹) :
    ∑ d ∈ D.erase d₀, F d ≤ 4 * (1 + Real.log N) := by
  let index := fun d : ℕ => (decide (d < d₀), ((d : ℤ) - d₀).natAbs)
  have hinj : Set.InjOn index ↑(D.erase d₀) := by
    intro i _ j _ hij
    simp only [index, Prod.mk.injEq, decide_eq_decide] at hij
    omega
  have hsub : (D.erase d₀).image index ⊆ (univ : Finset Bool) ×ˢ Icc 1 N := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
    obtain ⟨hne, hd⟩ := mem_erase.mp hd
    have := hD d hd
    have := hD d₀ hd₀
    refine mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ?_⟩
    dsimp [index]
    omega
  have hsum : ∑ i ∈ Icc 1 N, (i : ℝ)⁻¹ ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  calc
    _ ≤ ∑ p ∈ (univ : Finset Bool) ×ˢ Icc 1 N, 2 * (p.2 : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn index hinj hsub hF ?_
      intro p _ _
      positivity
    _ = 4 * ∑ i ∈ Icc 1 N, (i : ℝ)⁻¹ := by
      rw [sum_product]
      simp only [Fintype.sum_bool, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

private lemma rr_term_bound {A B b c e f h d₀ d : ℕ} (he : A < e) (hh : B < h)
    (hne : d ≠ d₀) (hr : rr b c e f h d ≠ 0)
    (hmin : (rr b c e f h d₀).natAbs ≤ (rr b c e f h d).natAbs) :
    1 / ((rr b c e f h d).natAbs : ℝ) * ((A : ℝ) * B) ≤
      2 * (((d : ℤ) - d₀).natAbs : ℝ)⁻¹ := by
  have hdiff : rr b c e f h d₀ - rr b c e f h d = (e : ℤ) * h * ((d : ℤ) - d₀) := by
    unfold rr
    ring
  have hbound : A * B * ((d : ℤ) - d₀).natAbs ≤ 2 * (rr b c e f h d).natAbs := by
    calc
      _ ≤ e * h * ((d : ℤ) - d₀).natAbs :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul he.le hh.le)
      _ = (rr b c e f h d₀ - rr b c e f h d).natAbs := by
        rw [hdiff, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      _ ≤ _ := by omega
  have hpos : 0 < ((rr b c e f h d).natAbs : ℝ) :=
    by exact_mod_cast Int.natAbs_pos.mpr hr
  have hdist : 0 < (((d : ℤ) - d₀).natAbs : ℝ) := by
    exact_mod_cast (show 0 < ((d : ℤ) - d₀).natAbs by omega)
  rw [div_mul_eq_mul_div, one_mul, ← div_eq_mul_inv, div_le_div_iff₀ hpos hdist]
  exact_mod_cast hbound

private lemma log_sum_bound {Y A B P Q : ℕ} (s : Scale Y A B P Q) :
    4 * (1 + Real.log (↑(4 * B) : ℝ)) ≤ (Y : ℝ)^2 := by
  have hY : 6400 ≤ Y := le_trans (by decide : 6400 ≤ 10^10) s.big
  have hY' : (6400 : ℝ) ≤ Y := by exact_mod_cast hY
  have hpos : 0 < Y := by omega
  have hB : 0 < B := lt_of_lt_of_le (pow_pos hpos _) s.bl
  have hN : 4 * B ≤ Y^1600 := by
    rw [pow_succ' Y 1599]
    exact Nat.mul_le_mul (by omega) s.bh
  have hlog : Real.log (↑(4 * B) : ℝ) ≤ 1600 * ((Y : ℝ) - 1) := by
    calc
      _ ≤ Real.log ((Y : ℝ)^1600) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hN)
      _ = 1600 * Real.log (Y : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
        (by norm_num)
  nlinarith only [hlog, mul_le_mul_of_nonneg_right hY' (Nat.cast_nonneg (α := ℝ) Y)]

theorem harmonic {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A) (hf : f ∈ pr B) (hh : h ∈ pr B)  :
 ∃ d₀ : ℕ, (∑ d ∈ (validD B b c e f h).erase d₀, 1 / ((rr b c e f h d).natAbs : ℝ)) * ((A:ℝ)*B) ≤ (Y:ℝ)^2 := by
  clear hb hc hf
  by_cases hD : (validD B b c e f h).Nonempty
  · obtain ⟨d₀, hd₀, hmin⟩ := exists_min_image (validD B b c e f h)
      (fun d => (rr b c e f h d).natAbs) hD
    refine ⟨d₀, ?_⟩
    rw [Finset.sum_mul]
    refine le_trans (sum_by_distance hd₀ ?_ _ ?_) (log_sum_bound s)
    · intro d hd
      exact (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
    · intro d hd
      obtain ⟨hne, hd⟩ := mem_erase.mp hd
      exact rr_term_bound (mem_Ioc.mp he).1 (mem_Ioc.mp (mem_filter.mp hh).1).1
        hne (mem_filter.mp hd).2.2 (hmin d hd)
  · refine ⟨0, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hD, erase_empty, sum_empty, zero_mul]
    exact sq_nonneg _

end Mx
