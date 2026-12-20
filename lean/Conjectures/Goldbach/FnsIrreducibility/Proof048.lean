import Conjectures.Goldbach.FnsIrreducibility.Proof046

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   RichRough13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary13
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee sum_fee)

open Real
open FNSBridge.Joint (repeated)

private lemma budgetCap {r : ℕ} (hr : r ≤ 16) :
    max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4) ≤ 2.621 := by
  have b : log ((Shape.hex.n:ℝ)*r/2) ≤ log 24 := by
    by_cases hz : r = 0
    · simpa [hz] using (log_nonneg (show (1:ℝ) ≤ 24 by norm_num))
    norm_num only [Shape.n, Nat.cast_ofNat]
    have h : (r:ℝ) ≤ 16 := by exact_mod_cast hr
    apply log_le_log (by positivity)
    linarith only [h]
  have l : log 24 = log 3 + 3 * log 2 := by
    rw [show (24:ℝ) = 3*2^3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have d : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  refine max_le (by norm_num) ?_
  unfold budget
  rw [l] at b
  rw [show (4:ℝ)-1 = 3 by norm_num,d]
  linarith only [b,log_two_lt_d9,log_three_gt_d9]

private lemma rough_close {H E : ℝ} {r : ℕ} (hr : r ≤ 16)
    (h : H/10 - log 2 - (11/8)*log 3 - E ≤
      cost H + Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4)) :
    H ≤ 497 * log 2 + 60 * E := by
  have d : Shape.hex.delta = log 3 / 2 := by
    norm_num [Shape.delta,Shape.e,Real.log_sqrt]
  have sum := h.trans (add_le_add_right (budgetCap hr) _)
  rw [d,cost] at sum
  linarith only [sum, log_two_gt_d9, log_three_lt_d9]

variable {x y z : ℤ}

private lemma in_envelope (h : Frame23 x y z) (r : Cover y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i, r.aa i / r.bb i ∈ R := by
  obtain ⟨R,card,stable,avoid,mem⟩ := r.envelope23 h w
  refine ⟨R,card,stable,avoid,fun i => ?_⟩
  apply mem i.1
  unfold Cover.aa Cover.bb
  split <;> simp [neg_div]

theorem richRough (hg : Global Shape.Local) (h : Frame23 x y z)
    {B : ℕ} {U : ℝ} (s : Credit13 z.natAbs B U)
    (h3z : 3 ∣ z.natAbs) {T : ℝ}
    (ht : T = 0 ∨ (26 ≤ (z.natAbs.factorization 3 : ℝ) ∧ T = 1/3))
    (big : 150 ≤ log ((y.natAbs:ℝ)^3))
    (hz : 16384*z.natAbs ≤ y.natAbs^3) :
    1.0057*log ((y.natAbs:ℝ)^3) + 2.16*log (repeated y.natAbs) ≤
      497 * log 2 + 60*((5/24)*log B - (U+5/24)*log 2 - T*log 3) := by
  obtain ⟨r⟩ := cover_exists23 h
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,card,stable,avoid,inside⟩ := in_envelope h r w
  have cap : 9 + primeSum fee ≤ cost (log ((y.natAbs:ℝ)^3)) := by
    rw [sum_fee.eq, cost]
    linarith only [big]
  have hi := hg Shape.hex w R r.aa r.bb 4 (cost (log ((y.natAbs:ℝ)^3)))
    (Rich13.value y B U T) fee hw stable avoid inside (by norm_num) (Rich13.sum_value y B U T).fin sum_fee.fin
    (map_arch23 h hz r) (by
      intro p σ
      obtain ⟨d,hd,hs⟩ := r.atValue h s h3z ht p σ
      exact ⟨d,fun i => ⟨(hd i).1,(hd i).2.1⟩,hs⟩) cap
  rw [(Rich13.sum_value y B U T).eq] at hi
  have near := rough_close (H := log ((y.natAbs:ℝ)^3))
      (E := (5/24)*log B - (U+5/24)*log 2 - T*log 3 -
        (0.000285*log y.natAbs + 0.036*log (repeated y.natAbs))) card (by
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi])
  rw [log_pow,Nat.cast_ofNat] at near ⊢
  linarith only [near]

end CubeprimeHeight.Binary13
end
end

/- RichWideScale13 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee e f factor_pos not_common)
open Binary13

def richWideGain (y : ℤ) (B : ℕ) (U T : ℝ) (p : Nat.Primes) : ℝ :=
  Rich13.value y B U T p - f p/216

theorem sumRichWide (y : ℤ) (B : ℕ) (U T : ℝ) : HasPrimeSum (richWideGain y B U T)
    (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3 - (5/24)*Real.log B +
      (U+5/24)*Real.log 2 + T*Real.log 3 +
      (0.000285*Real.log y.natAbs + 0.036*Real.log (FNSBridge.Joint.repeated y.natAbs)) -
      Real.log 3/216) :=
  (Rich13.sum_value y B U T).sub (HasPrimeSum.three.div_const 216)

namespace Cover
variable {x y z : ℤ} (r : Cover y z)

private theorem scale_min {p : ℕ} [Fact p.Prime] {a b u : PadicAlgCl p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u^108 = b/a) :
    u ≠ 0 ∧ Shape.hex.padMin (u*a) (u*b) = Shape.hex.padMin a b - padVal (a/b) / 162 := by
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hu
    exact div_ne_zero hb ha hu.symm
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vu := vExact_padVal hn
  have he := (vu.pow 108).padVal
  rw [hu, (vb.div va).padVal, Nat.cast_ofNat] at he
  refine ⟨hn,?_⟩
  rw [Shape.padMin, Shape.padMin, (vu.mul va).padVal, (vu.mul vb).padVal,
    (va.div vb).padVal, min_add_add_left]
  norm_num only [Shape.n, Nat.cast_ofNat]
  linarith only [he]

theorem atRichWide (h : Frame23 x y z) {B : ℕ}
    {U : ℝ} (save : Credit13 z.natAbs B U)
    (h3z : 3 ∣ z.natAbs) {T : ℝ}
    (ht : T = 0 ∨ (26 ≤ (z.natAbs.factorization 3 : ℝ) ∧ T = 1/3))
    (u : Fin 4 × Bool → Qbar)
    (hu : ∀ i, u i ^ 108 = r.bb i / r.aa i) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (u i * r.aa i) / σ (u i * r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) ≤ tightFee z p) ∧
        Fintype.card (Fin 4 × Bool) * (richWideGain y B U T p) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atValue h save h3z ht p σ
  have shifted (i : Fin 4 × Bool) : σ (u i) ≠ 0 ∧
      Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) =
        Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) - padVal (σ (r.aa i) / σ (r.bb i)) / 162 := by
    rw [map_mul, map_mul]
    apply scale_min
    · apply (map_ne_zero_iff σ σ.injective).mpr
      have hn : r.a i.1 ≠ 0 := by
        intro h0
        have hsc := r.scale i.1
        rw [h0,zero_pow (by decide),zero_mul] at hsc
        exact (base_nonzero23 h).2 hsc.symm
      unfold aa
      split <;> simp [hn]
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i.1)
    · rw [← map_pow,hu,map_div₀]
  refine ⟨d,?_,?_⟩
  · intro i
    obtain ⟨hl,hf,hv⟩ := hd i
    obtain ⟨hne,he⟩ := shifted i
    rw [he,map_mul,map_mul,mul_div_mul_left _ _ hne]
    refine ⟨hl,?_⟩
    unfold tightFee
    linarith only [hf,hv,Nat.cast_nonneg (α := ℝ) (z.natAbs.factorization p.val)]
  · simp_rw [fun i => (shifted i).2, ← add_sub_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, r.totalVal]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hs ⊢
    push_cast at hs ⊢
    unfold richWideGain
    linarith only [hs]

end Cover
end CubeprimeHeight
end
end
