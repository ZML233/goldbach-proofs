import Conjectures.Goldbach.FnsIrreducibility.Proof046

/- RichFarScale13 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee e f factor_pos not_common)
open Binary13

def richFarGain (y : ℤ) (B : ℕ) (U T : ℝ) (p : Nat.Primes) : ℝ :=
  Rich13.value y B U T p - f p/192

theorem sumRichFar (y : ℤ) (B : ℕ) (U T : ℝ) : HasPrimeSum (richFarGain y B U T)
    (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3 - (5/24)*Real.log B +
      (U+5/24)*Real.log 2 + T*Real.log 3 +
      (0.000285*Real.log y.natAbs + 0.036*Real.log (FNSBridge.Joint.repeated y.natAbs)) -
      Real.log 3/192) :=
  (Rich13.sum_value y B U T).sub (HasPrimeSum.three.div_const 192)

namespace Cover
variable {x y z : ℤ} (r : Cover y z)

private theorem scale_min {p : ℕ} [Fact p.Prime] {a b u : PadicAlgCl p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u^96 = b/a) :
    u ≠ 0 ∧ Shape.hex.padMin (u*a) (u*b) = Shape.hex.padMin a b - padVal (a/b) / 144 := by
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hu
    exact div_ne_zero hb ha hu.symm
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vu := vExact_padVal hn
  have he := (vu.pow 96).padVal
  rw [hu, (vb.div va).padVal, Nat.cast_ofNat] at he
  refine ⟨hn,?_⟩
  rw [Shape.padMin, Shape.padMin, (vu.mul va).padVal, (vu.mul vb).padVal,
    (va.div vb).padVal, min_add_add_left]
  norm_num only [Shape.n, Nat.cast_ofNat]
  linarith only [he]

theorem atRichFar (h : Frame23 x y z) {B : ℕ}
    {U : ℝ} (save : Credit13 z.natAbs B U)
    (h3z : 3 ∣ z.natAbs) {T : ℝ}
    (ht : T = 0 ∨ (26 ≤ (z.natAbs.factorization 3 : ℝ) ∧ T = 1/3))
    (u : Fin 4 × Bool → Qbar)
    (hu : ∀ i, u i ^ 96 = r.bb i / r.aa i) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (u i * r.aa i) / σ (u i * r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) ≤ tightFee z p) ∧
        Fintype.card (Fin 4 × Bool) * (richFarGain y B U T p) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atValue h save h3z ht p σ
  have shifted (i : Fin 4 × Bool) : σ (u i) ≠ 0 ∧
      Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) =
        Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) - padVal (σ (r.aa i) / σ (r.bb i)) / 144 := by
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
    unfold richFarGain
    linarith only [hs]

end Cover
end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   RichFar13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary13
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee sum_fee)

open Real
open FNSBridge.Joint (repeated)

private lemma budgetCap {r : ℕ} (hr : r ≤ 16) :
    max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4) ≤ 2.62021 := by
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

private lemma tight_close {H E : ℝ} {r : ℕ} (hr : r ≤ 16)
    (h : H/10 - log 2 - (11/8)*log 3 - log 3/192 - E ≤
      H/12 + Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4)) :
    H ≤ 465.62 * log 2 + 60*E := by
  have d : Shape.hex.delta = log 3 / 2 := by
    norm_num [Shape.delta,Shape.e,Real.log_sqrt]
  have sum := h.trans (add_le_add_right (budgetCap hr) _)
  rw [d] at sum
  linarith only [sum, log_two_gt_d9, log_three_lt_d9]

variable {x y z : ℤ}

private theorem tight_cap (h : Frame23 x y z) (hz : 2^152*z.natAbs ≤ y.natAbs^3)
    (big : 150 ≤ log ((y.natAbs:ℝ)^3)) :
    9 + (log 2 / 2 + log z.natAbs / 72) ≤ (log ((y.natAbs:ℝ)^3))/12 := by
  have hm : (z.natAbs:ℝ) ≤ (y.natAbs:ℝ)^3 := by
    exact_mod_cast (show z.natAbs ≤ y.natAbs^3 by
      exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^152)).trans hz)
  have hp : (0:ℝ) < z.natAbs := by exact_mod_cast h.hz
  linarith only [log_le_log hp hm, big, log_two_lt_d9]

private lemma in_envelope (h : Frame23 x y z) (r : Cover y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i, r.aa i / r.bb i ∈ R := by
  obtain ⟨R,card,stable,avoid,mem⟩ := r.envelope23 h w
  refine ⟨R,card,stable,avoid,fun i => ?_⟩
  apply mem i.1
  unfold Cover.aa Cover.bb
  split <;> simp [neg_div]

private lemma scale_ne (r : Cover y z) (i : Fin 4 × Bool) (hne : r.aa i / r.bb i ≠ 0)
    (u : Qbar) (hu : u^96 = r.bb i / r.aa i) : u ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide),← inv_div] at hu
  exact (inv_ne_zero hne) hu.symm

private theorem tight_arch (h : Frame23 x y z)
    (hz : 2^152*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^240*z.natAbs)
    (r : Cover y z) (u : Fin 4 × Bool → Qbar)
    (he : ∀ i, u i ^ 96 = r.bb i / r.aa i)
    (i : Fin 4 × Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (u i * r.aa i)‖ ^ ((2:ℝ)/Shape.hex.n) +
      ‖σ (u i * r.bb i)‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      (log ((y.natAbs:ℝ)^3))/12 := by
  have hi : (r.aa i)^2 = (r.a i.1)^2 := by
    unfold Cover.aa
    split <;> simp
  have h6 : (r.aa i)^6 = (r.a i.1)^6 := by
    rw [show 6 = 2*3 by decide, pow_mul, pow_mul, hi]
  have C : (σ (r.aa i))^6 * (σ (r.bb i))^2 = (z:ℂ) := by
    rw [← map_pow, ← map_pow, ← map_mul, h6, Cover.bb, r.scale, map_intCast]
  have A : ((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3 = -64*(y:ℂ)^3 := by
    have e := congrArg σ (r.scaled23 h i.1)
    rw [← map_pow, hi]
    simpa only [Cover.bb, map_mul, map_pow, map_sub, map_intCast, map_ofNat, map_neg] using e

  have hc : 2^152*‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ ≤ (y.natAbs:ℝ)^3 := by
    rw [C, toReal]
    exact_mod_cast hz
  have ha : ‖((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3‖ ≤ 64*(y.natAbs:ℝ)^3 := by
    rw [A, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, toReal]
  have hd : (y.natAbs:ℝ)^3 ≤ 2^240*‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ := by
    rw [C, toReal]
    exact_mod_cast hu
  have hne : (σ (r.aa i))^6 * (σ (r.bb i))^2 ≠ 0 := by
    rw [C]
    exact_mod_cast Int.natAbs_pos.mp h.hz
  obtain ⟨ane,bne⟩ := mul_ne_zero_iff.mp hne
  rw [map_mul,map_mul]
  refine archFar (fun ht => ane (by simp [ht]))
    (fun ht => bne (by simp [ht])) ?_ hc hd ha
  rw [←map_pow,he,map_div₀]

theorem richFar (hg : Global Shape.Local) (h : Frame23 x y z)
    {B : ℕ} {U : ℝ} (s : Credit13 z.natAbs B U)
    (h3z : 3 ∣ z.natAbs) {T : ℝ}
    (ht : T = 0 ∨ (26 ≤ (z.natAbs.factorization 3 : ℝ) ∧ T = 1/3))
    (big : 150 ≤ log ((y.natAbs:ℝ)^3))
    (hz : 2^152*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^240*z.natAbs) :
    1.0057*log ((y.natAbs:ℝ)^3) + 2.16*log (repeated y.natAbs) ≤
      465.62 * log 2 + 60*((5/24)*log B - (U+5/24)*log 2 - T*log 3) := by
  obtain ⟨r⟩ := cover_exists23 h
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,card,stable,avoid,inside⟩ := in_envelope h r w
  choose u he using (fun i => IsAlgClosed.exists_pow_nat_eq (r.bb i / r.aa i)
    (by decide : 0 < 96))
  have member (i : Fin 4 × Bool) : (u i * r.aa i) / (u i * r.bb i) ∈ R := by
    have hne := scale_ne r i (avoid _ (inside i)).1 _ (he i)
    rw [mul_div_mul_left _ _ hne]
    exact inside i
  have cap : 9 + primeSum (tightFee z) ≤ (log ((y.natAbs:ℝ)^3))/12 := by
    rw [(sum_tightFee z).eq]
    exact tight_cap h hz big
  have hi := hg Shape.hex w R (fun i => u i * r.aa i) (fun i => u i * r.bb i)
    4 ((log ((y.natAbs:ℝ)^3))/12) (richFarGain y B U T) (tightFee z) hw stable avoid member
    (by norm_num) (sumRichFar y B U T).fin (sum_tightFee z).fin
    (tight_arch h hz hu r u he) (r.atRichFar h s h3z ht u he) cap
  rw [(sumRichFar y B U T).eq] at hi
  have near := tight_close (H := log ((y.natAbs:ℝ)^3))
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
