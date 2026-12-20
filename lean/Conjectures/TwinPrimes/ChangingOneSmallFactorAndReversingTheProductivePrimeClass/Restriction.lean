import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SabsPrim
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.L93
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Scale

/-
Adapted from the verified Goldbach formalization KcShiftProp71WeightedCount by shuaijunchen2-bit
and its supporting modules. Public source revision 1f52a4418.
The new estimates use the full product scale and the actual slot exponent.
-/

section

noncomputable section
open scoped BigOperators
open Finset

namespace KcShiftTII

namespace C2Red
open Classical
open private sum6_sub norm_sum6_le noncop_Qmaj_pair_le Hmin_eq_zero_of_noncop_ms_rn coprime_PQ_iff
  from Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise

private lemma param_ineqsT70 {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    0 < A0par C E ζ ζβ ι ϱ k ∧
    2 ≤ B0parT70 δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 ≤ B0parT70 δ C E ζ ζβ ι ϱ k ∧
    3 * A0par C E ζ ζβ ι ϱ k + 2 ≤ B0parT70 δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 + 3 * A0par C E ζ ζβ ι ϱ k ≤ B0parT70 δ C E ζ ζβ ι ϱ k := by
  obtain ⟨_, _, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0parT70 δ C E ζ ζβ ι ϱ k := by
    unfold B0parT70
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  exact ⟨hA0, by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in

theorem excise_shiftT70 : ExciseShiftStmtT70 := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨hA₀, hB2, hBE, hBA, hBEA⟩ := param_ineqsT70 hP
  set A₀ := A0par C E ζ ζβ ι ϱ k
  set B₀ := B0parT70 δ C E ζ ζβ ι ϱ k
  have hB0pos : 0 < B₀ := by linarith
  obtain ⟨C32, hC32, x32, hx32_3, hlem32⟩ :=
    HA.lem32 θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB2 hBE hk N hN
  obtain ⟨C35, hC35, x35, hx35_3, hlem35⟩ :=
    HA.lem35 θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB2 hk N hN
  obtain ⟨C36, hC36, x36, hx36_3, hlem36⟩ :=
    HA.lem36 θ₂ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hA₀ hBA hk η ψ hη hψ N hN
  obtain ⟨xL, hxL_3, hxL⟩ := HA.x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  have hζpos : 0 < ζ := lt_trans hθ hθζ
  set L_extra : ℝ := max (((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂)))
    (((N.natAbs : ℝ) + 1) ^ (1 / ζ))
  set xN : ℝ := ((N.natAbs : ℝ) + 2) ^ 2
  set x₀ : ℝ := max (max x32 x35) (max (max x36 xL) (max xN (Real.exp L_extra)))
  have hx₀3 : 3 ≤ x₀ :=
    le_trans hx32_3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx => ?_⟩
  have hx32 : x32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx35 : x35 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx36 : x36 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxL' : xL ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxN' : xN ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxE' : Real.exp L_extra ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hxL x hxL'
  set L := Real.log x with hLdef
  have hL_extra : L_extra ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxE'
  intro lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hne
  obtain ⟨hL1, _, _, _, _, hmark, _, _, hXle, hM1_1, hM2_1⟩ :=
    HA.data_setup hB2 hδ hxpos hL20 hLN hLk hD
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hF := hD.1
  have hR := hD.2.1
  have hCo := hD.2.2
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have hlogL : 20 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]; exact hL20
    have h40 : 40 ≤ lam 1 :=
      calc (40 : ℝ) = 2 * 20 := by norm_num
        _ ≤ B₀ * Real.log L := mul_le_mul hB2 hlogL (by norm_num) hB0pos.le
        _ ≤ lam 1 := hF.1
    have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hLθ : 0 ≤ L ^ θ₂ := by positivity
      have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
        mul_le_mul_of_nonneg_right (by linarith) hLθ
      have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
      calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
        _ = x := Real.exp_log hxpos
        _ ≤ 5 * x := by linarith
    have hV := HA.Vmass_lower (N := N) hF hB0pos hL1 h40 hk5
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc (1 : ℝ) = (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 := h2.symm
      _ ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ x := by linarith [le_trans hx₀3 hx]
    have h1 : (N.natAbs : ℝ) + 2 ≤ x ^ (1 / 2 : ℝ) := by
      have hsq : ((N.natAbs : ℝ) + 2) ^ (2 : ℝ) ≤ x := by
        simpa [xN, Real.rpow_two] using hxN'
      have := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at this
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hN_le_x : (N.natAbs : ℝ) ≤ x := by
    have hN0 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (N.natAbs : ℝ) + 2 := by linarith
    have hN2 : (N.natAbs : ℝ) ≤ ((N.natAbs : ℝ) + 2) ^ 2 :=
      calc (N.natAbs : ℝ) ≤ ((N.natAbs : ℝ) + 2) * 1 := by linarith
        _ ≤ ((N.natAbs : ℝ) + 2) * ((N.natAbs : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((N.natAbs : ℝ) + 2) ^ 2 := by ring
    exact le_trans hN2 hxN'
  have hNexp : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h1 : ((N.natAbs : ℝ) + 1) ^ (1 / ζ) ≤ L := le_trans (le_max_right _ _) hL_extra
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ ζ := by
      have := Real.rpow_le_rpow (by positivity) h1 hζpos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hζpos.ne', Real.rpow_one] at this
    linarith [Real.add_one_le_exp (L ^ ζ)]
  have h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (L ^ ζ) := by
    obtain ⟨a₀, ha₀⟩ := hne
    have hYa₀ : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (HA.AY_facts hF hB0pos hL1 ha₀).1.1
    have ha₀_exp : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      HA.AY_le_exp hF hB0pos hL1 ha₀
    have h5e4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hgap : (2 * (k : ℝ) + 5) * L ^ θ₂ ≤ L ^ ζ :=
      HA.rpow_gap hθζ (by positivity) hL1.le (le_trans (le_max_left _ _) hL_extra)
    have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ.le
    have hexp_le : 2 * (k : ℝ) * L ^ θ₂ + 4 ≤ L ^ ζ := by
      have : 2 * (k : ℝ) * L ^ θ₂ + 5 * L ^ θ₂ = (2 * (k : ℝ) + 5) * L ^ θ₂ := by ring
      linarith
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith
      _ ≤ Real.exp 4 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul_of_nonneg_right h5e4 (Real.exp_nonneg _)
      _ = Real.exp (2 * (k : ℝ) * L ^ θ₂ + 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr hexp_le
  set A := AY x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  let W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a' b' m r n s =>
    ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
      α m * star (α r) * β n * star (β s)
  let PQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    ∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
      ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)
  let Pprim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  have hSmin_eq : SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0 := by
    unfold SminPrim
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    set I₁r := I₁.filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))
    have hrm_zero : ∀ m ∈ I₁, m ∉ I₁r → α m = 0 := by
      intro m hm hmr
      apply hCo.2.2.1 m
      intro hcond
      apply hmr
      exact Finset.mem_filter.mpr ⟨hm, hcond.2.2⟩
    have hr_sum : ∀ m,
        (∑ r ∈ I₁r, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0) =
        ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0 := by
      intro m
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrr => ?_
      have hαr : α r = 0 := hrm_zero r hr hrr
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp [W, hαr]
    calc _ = ∑ m ∈ I₁r, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              if Pprim a' b' m r n s then
                W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
              else 0 := Finset.sum_congr rfl fun m _ => hr_sum m
      _ = _ := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmr => ?_
          have hαm : α m = 0 := hrm_zero m hm hmr
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
            Finset.sum_eq_zero fun s _ => ?_
          simp [W, hαm]
  have hdiff : ((QY x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h I₁ I₂ α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0)) := by
    rw [QY_expand_shift hY, hSmin_eq]
    unfold QmajY
    rw [sum6_sub A I₁ I₂, sum6_sub A I₁ I₂]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [W, PQ]
    split_ifs <;> rfl
  let T1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' ∧
        0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
        (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
        (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0
  let T2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' then
      ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  let T3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
      η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  have hT1_nonneg : ∀ a' b' m r n s, 0 ≤ T1 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T1]; split_ifs <;> positivity
  have hT2_nonneg : ∀ a' b' m r n s, 0 ≤ T2 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T2]; split_ifs <;> positivity
  have hT3_nonneg : ∀ a' b' m r n s, 0 ≤ T3 a' b' m r n s := fun a' b' _ _ _ _ => by
    dsimp [T3]
    split_ifs
    · have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
      have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
      positivity
    · exact le_rfl
  have hW_norm_η : ∀ a' b' m r n s,
      ‖W a' b' m r n s‖ ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
    have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
    have hha := hh a'
    have hhb := hh b'
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg (mul_nonneg hηa hηb), abs_mul, abs_of_nonneg hηa, abs_of_nonneg hηb]
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := mul_le_one₀ hha (norm_nonneg _) hhb
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by positivity
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ∀ a' b' m r n s, ‖W a' b' m r n s‖ ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 :=
      mul_le_one₀ hηa.2 hηb.1 hηb.2
    have h1 := hW_norm_η a' b' m r n s
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by positivity
    calc ‖W a' b' m r n s‖
        ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by linarith
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  obtain ⟨h36_alg, h36_sum⟩ := hlem36 x hx36 lam M₁ M₂ a b c₂ d₂ α β hD Y hY
  have hpt : ∀ a' ∈ A, ∀ b' ∈ A, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
        W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
        (if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0)‖ ≤
      T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
    intro a' ha' b' hb' m hm r hr n hn s hs
    have hnonneg : 0 ≤ T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
      linarith [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s, hT3_nonneg a' b' m r n s]
    by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0
    swap
    · have hW0 : W a' b' m r n s = 0 := by
        simp only [not_and_or, not_not] at hnz
        rcases hnz with h1 | h1 | h1 | h1 <;> simp [W, h1]
      simp [hW0]; exact hnonneg
    obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
    obtain ⟨⟨ha'Y, ha'4⟩, _, ha'card, _⟩ := HA.AY_facts hF hB0pos hL1 ha'
    obtain ⟨⟨hb'Y, hb'4⟩, _, hb'card, _⟩ := HA.AY_facts hF hB0pos hL1 hb'
    have ha'1 : 1 ≤ a' := le_trans hY ha'Y
    have hb'1 : 1 ≤ b' := le_trans hY hb'Y
    by_cases hcop : Nat.Coprime a' b'
    ·
      have hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N := by
        have hm1 : M₁ < m := lt_of_le_of_lt hR.2.2.2.2.1 (Finset.mem_Ioc.mp hm).1
        have hn1 : M₂ < n := lt_of_le_of_lt hR.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hn).1
        have hmnR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((m * n : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hm1.le) (by exact_mod_cast hn1.le)
            (by positivity) (by positivity)
        have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact le_abs_self _
        have : (N : ℝ) < ((m * n : ℕ) : ℝ) := lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34
          (le_trans hR.2.2.1 hmnR))
        have : (N : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N := by
        have hr1 : M₁ < r := lt_of_le_of_lt hR.2.2.2.2.1 (Finset.mem_Ioc.mp hr).1
        have hs1 : M₂ < s := lt_of_le_of_lt hR.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hs).1
        have hrsR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((r * s : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hr1.le) (by exact_mod_cast hs1.le)
            (by positivity) (by positivity)
        have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact le_abs_self _
        have : (N : ℝ) < ((r * s : ℕ) : ℝ) := lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34
          (le_trans hR.2.2.1 hrsR))
        have : (N : ℤ) < ((r * s : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hmn_le : (((m * n : ℕ) : ℤ) - N : ℝ) ≤ 5 * x := by
        have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hR.2.2.2.2.2.1
        have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hR.2.2.2.2.2.2.2
        have hmn4 : ((m * n : ℕ) : ℝ) ≤ 4 * x := by
          have : m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
          have h1 : ((m * n : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
            have : ((m * n : ℕ) : ℝ) ≤ (((2 * M₁) * (2 * M₂) : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at this ⊢; linarith
          linarith [hXle]
        have hNneg : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact neg_le_abs _
        push_cast at hmn4 ⊢; linarith [hN_le_x]
      have hPQ_iff := coprime_PQ_iff ha'1 hcop hmn_pos hrs_pos hmn_le
      have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by
        rw [abs_le]; omega
      have hsplit := arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' hab
      have hsub_eq : (if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' := by
        have h1 : (if PQ a' b' m r n s then W a' b' m r n s else 0) =
            W a' b' m r n s *
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N then 1 else 0) := by
          by_cases hq : PQ a' b' m r n s
          · rw [if_pos hq, if_pos (hPQ_iff.mp hq), mul_one]
          · rw [if_neg hq, if_neg (fun h => hq (hPQ_iff.mpr h)), mul_zero]
        rw [h1, ← hsplit]
        ring
      rw [hsub_eq]
      by_cases hpr : Pprim a' b' m r n s
      · rw [if_pos hpr, sub_self, norm_zero]; exact hnonneg
      · rw [if_neg hpr, sub_zero]
        by_cases hbn : Nat.Coprime b' s ∧ Nat.Coprime a' n
        ·
          have hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n) :=
            fun h => hpr ⟨hcop, hbn.1, hbn.2, h.1, h.2⟩
          have hm0 : m ≠ 0 := by
            have := (Finset.mem_Ioc.mp hm).1; omega
          have hr0 : r ≠ 0 := by
            have := (Finset.mem_Ioc.mp hr).1; omega
          have hb1 : 1 < b' := by
            by_contra hle1
            have hb_eq1 : b' = 1 := by omega
            rw [hb_eq1, Nat.primeFactors_one, Finset.card_empty] at hb'card
            omega
          have hm_rough : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) := by
            by_contra hc
            exact hαm (hCo.2.2.1 m (fun h => hc h.2.2))
          have hr_rough : r = 1 ∨ Real.exp (L ^ ζ) < (r.minFac : ℝ) := by
            by_contra hc
            exact hαr (hCo.2.2.1 r (fun h => hc h.2.2))
          have hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n :=
            (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).2
          have hHmin0 := Hmin_eq_zero_of_noncop_ms_rn (A₀ := A₀) hN hY hψ hm0 hr0 hb1
            hm_rough hr_rough hzero hbn.1 hNexp h5Yexp hnc
          rw [hHmin0, mul_zero, norm_zero]
          exact hnonneg
        ·
          have hgt : 1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n := by
            have hgb0 : 0 < Nat.gcd b' s := Nat.gcd_pos_of_pos_left s (by omega)
            have hga0 : 0 < Nat.gcd a' n := Nat.gcd_pos_of_pos_left n (by omega)
            by_cases h1 : Nat.Coprime b' s
            · right
              have h2 : Nat.gcd a' n ≠ 1 := fun h => hbn ⟨h1, h⟩
              omega
            · left
              have h2 : Nat.gcd b' s ≠ 1 := h1
              omega
          have hne_t : (b' : ℤ) * m * n - (a' : ℤ) * r * s ≠ ((b' : ℤ) - (a' : ℤ)) * N := by
            intro heq
            have h1 := (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).1 heq
            rcases hgt with h | h <;> omega
          rw [if_neg hne_t] at hsplit
          have hHmin_eq : Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
              - Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' :=
            eq_neg_of_add_eq_zero_right hsplit
          rw [hHmin_eq, norm_mul, norm_neg]
          have hle3 : ‖W a' b' m r n s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
              T3 a' b' m r n s := by
            dsimp [T3]
            rw [if_pos ⟨hcop, hgt⟩]
            exact mul_le_mul_of_nonneg_right (hW_norm_η a' b' m r n s) (norm_nonneg _)
          linarith [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s]
    ·
      have hpr_false : ¬ Pprim a' b' m r n s := fun h => hcop h.1
      rw [if_neg hpr_false, sub_zero]
      have htri := norm_sub_le (if PQ a' b' m r n s then W a' b' m r n s else 0)
        (W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b')
      have h1 : ‖if PQ a' b' m r n s then W a' b' m r n s else 0‖ ≤ T1 a' b' m r n s := by
        by_cases hq : PQ a' b' m r n s
        · rw [if_pos hq]
          obtain ⟨q, hqI, h1q, h2q⟩ := hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
          have ha0Z : (a' : ℤ) ≠ 0 := by exact_mod_cast (by omega : a' ≠ 0)
          have hb0Z : (b' : ℤ) ≠ 0 := by exact_mod_cast (by omega : b' ≠ 0)
          have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by
            rw [h1q]; positivity
          have hda : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨q, h1q⟩
          have hdb : (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N := ⟨q, h2q⟩
          have hdiv : (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) =
              (((r * s : ℕ) : ℤ) - N) / (b' : ℤ) := by
            rw [h1q, h2q, Int.mul_ediv_cancel_left _ ha0Z, Int.mul_ediv_cancel_left _ hb0Z]
          dsimp [T1]
          rw [if_pos ⟨hcop, hpos, hda, hdb, hdiv⟩]
          exact hW_norm a' b' m r n s
        · rw [if_neg hq, norm_zero]
          exact hT1_nonneg a' b' m r n s
      have h2 : ‖W a' b' m r n s *
          Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤ T2 a' b' m r n s := by
        dsimp [T2]
        rw [if_pos hcop, norm_mul]
        exact mul_le_mul_of_nonneg_right (hW_norm a' b' m r n s) (norm_nonneg _)
      linarith [hT3_nonneg a' b' m r n s]
  have hS1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T1 a' b' m r n s) ≤
      C32 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T1 a' b' m r n s) =
        ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
          QpairAbs N I₁ I₂ α β a' b' := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      unfold QpairAbs
      by_cases hcop : Nat.Coprime a' b'
      · rw [if_neg (not_not.mpr hcop)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        dsimp [T1]; rw [if_neg (fun h => h.1 hcop)]
      · rw [if_pos hcop]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        dsimp [T1]
        by_cases hc : 0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
            (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
            (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
        · rw [if_pos ⟨hcop, hc⟩]; push_cast at hc; rw [if_pos hc]
        · rw [if_neg (fun h => hc h.2)]; push_cast at hc; rw [if_neg hc]
    rw [heq]
    exact hlem32 x hx32 lam M₁ M₂ a b c₂ d₂ α β hD Y hY hne
  have hS2 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T2 a' b' m r n s) ≤
      7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        L ^ (-E) := by
    set Mp : ℝ := 224 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) with hMp
    have hMp0 : 0 ≤ Mp := by positivity
    have h1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T2 a' b' m r n s) =
        ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
          ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases hcop : Nat.Coprime a' b'
      · rw [if_neg (not_not.mpr hcop)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        dsimp [T2]; rw [if_neg (not_not.mpr hcop)]
      · rw [if_pos hcop]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        dsimp [T2]; rw [if_pos hcop]
    rw [h1]
    have h2 : (∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
        Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
      calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
            refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
            have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
            have ha'facts := (HA.AY_facts hF hB0pos hL1 ha').1
            exact noncop_Qmaj_pair_le hψ hN hY hL1.le hA₀ hC35 (le_trans hY ha'facts.1) ha'facts.2
              (fun t => hlem35 x hx35 lam M₁ M₂ a b c₂ d₂ α β hD Y hY a' ha' b' hb'A t)
        _ = Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0pos.le
    have hcount := HA.noncop_pairs_le A Y (L ^ B₀) hQ1
      (fun a' ha' => by
        have := (HA.AY_facts hF hB0pos hL1 ha').1
        exact ⟨le_trans hY this.1, this.2⟩)
      (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
    have hLexp : L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀ ≤ L ^ (-E) := by
      rw [← Real.rpow_sub hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) :=
          le_trans h2 (mul_le_mul_of_nonneg_left hcount hMp0)
      _ = 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            (L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀) := by
          rw [hMp]; field_simp [hYpos.ne']; ring
      _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = 7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  have hS3 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T3 a' b' m r n s) ≤
      C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T3 a' b' m r n s) =
        QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
          (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) := by
      unfold QmajAbsSel
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp [T3]
      by_cases hc : Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    rw [heq]
    have hLexp : L ^ (4 * C + 3 + 3 * A₀ - B₀) ≤ L ^ (-E) :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
          (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n))
        ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀ - B₀) := h36_sum
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  rw [hdiff]
  have hsum_add : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s)) =
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) := by
    simp only [Finset.sum_add_distrib]
  calc ‖∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0))‖
      ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
            W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
            (if Pprim a' b' m r n s then
              W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
            else 0)‖ := norm_sum6_le A I₁ I₂ _
    _ ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s) :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
          hpt a' ha' b' hb' m hm r hr n hn s hs
    _ = (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
        (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
        (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) :=
        hsum_add
    _ ≤ C32 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
        7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) +
        C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by linarith
    _ = (C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k) * Vmass x N k lam ^ 2 *
          ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
end C2Red
end KcShiftTII
end

end

section

namespace KcShiftTII

namespace C2Red

namespace SabsP
open Finset
end SabsP

set_option maxHeartbeats 4000000 in

theorem sabsPrimT70 : SabsPrimStmtT70 := by
  classical
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζh, hι, _hsum, _hϱ, hδ0, hδ1, hC, hE, _hζβ, hF0, hk, hιk⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀def
  set B₀ := B0parT70 δ C E ζ ζβ ι ϱ k with hB₀def
  have hA₀_pos : 0 < A₀ := by
    simp only [hA₀def, A0par, tpar]
    have h2 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by nlinarith
    have h3 := lt_min one_pos h2
    linarith
  have hB₀_ge2 : 2 ≤ B₀ := by
    have h1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ := by
      simp only [hB₀def, hA₀def, B0parT70]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have : (0 : ℝ) ≤ 2 * (k : ℝ) * ι := by positivity
    linarith
  set C' : ℝ := 1024 + 16384 * (10 * (N.natAbs : ℝ) + 1) with hC'def
  have hC'pos : 0 < C' := by positivity
  set L₁ : ℝ := max (max 4 ((N.natAbs : ℝ) + 1))
    ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) with hL₁def
  set x₀ : ℝ := max (max (max 14 ((N.natAbs : ℝ) + 10))
    (((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3))) (Real.exp L₁) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := by
    have h1 : (14 : ℝ) ≤ x₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  refine ⟨C', hC'pos, x₀, hx₀3, ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 _hAYne
  obtain ⟨hFam, hRng, hCoe⟩ := hD
  obtain ⟨hM₁_x, hM₂_x, hX34, hX1, hMa, hb, hMc, hd⟩ := hRng
  obtain ⟨hαb, hβb, _, _⟩ := hCoe
  set L := Real.log x with hLdef
  have hx14 : (14 : ℝ) ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
  have hxpos : 0 < x := by linarith
  have hxN10 : (N.natAbs : ℝ) + 10 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
  have hxN34 : ((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3) ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxexpL1 : Real.exp L₁ ≤ x := le_trans (le_max_right _ _) hx
  have hL_ge_L1 : L₁ ≤ L := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos L₁) hxexpL1
  have hL4 : (4 : ℝ) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_L1)
  have hLN : (N.natAbs : ℝ) + 1 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_L1)
  have hL_kδ : (4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂)) ≤ L :=
    le_trans (le_max_right _ _) hL_ge_L1
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hV0 : 0 ≤ Vmass x N k lam := by
    unfold Vmass
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nn : 0 ≤ C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
      L ^ (4 * C + 3 * A₀ + 8) := by positivity
  by_cases hab : a ≤ b
  swap
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrim, hemp]
    rw [hzero]; exact hrhs_nn
  by_cases hcd : c₂ ≤ d₂
  swap
  · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrim, hemp]
    rw [hzero]; exact hrhs_nn
  have hxδ1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hM₁_pos : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := hxδ1.trans hM₁_x
    exact_mod_cast this
  have hM₂_pos : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := hxδ1.trans hM₂_x
    exact_mod_cast this
  have hMN_gt : (N.natAbs : ℤ) < (M₁ : ℤ) * (M₂ : ℤ) := by
    have h1 : (N.natAbs : ℝ) + 1 ≤ x ^ (3 / 4 : ℝ) := by
      calc (N.natAbs : ℝ) + 1
          = (((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hxN34 (by norm_num)
    have h2 : (N.natAbs : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by linarith
    exact_mod_cast h2
  have hAdm : KcShiftTII.F.Adm k lam := by
    refine ⟨?_, hFam.2.2⟩
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have : B₀ * Real.log L ≤ lam 1 := hFam.1
    nlinarith
  have h4k_le : 4 * (k : ℝ) * L ^ θ₂ ≤ δ * L := by
    have h1θ : 0 < 1 - θ₂ := by linarith
    have hpow : 4 * (k : ℝ) / δ ≤ L ^ (1 - θ₂) := by
      calc 4 * (k : ℝ) / δ
          = ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_kδ h1θ.le
    have hLθ_pos : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos θ₂
    have h1 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) ≤ L ^ (1 - θ₂) * (δ * L ^ θ₂) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    have h2 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) = 4 * (k : ℝ) * L ^ θ₂ := by
      field_simp [hδ0.ne']
    have h3 : L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * L := by
      rw [show L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * (L ^ (1 - θ₂) * L ^ θ₂) by ring,
        ← Real.rpow_add hLpos, show (1 - θ₂) + θ₂ = 1 by ring, Real.rpow_one]
    linarith
  have hAY_sq : ∀ d ∈ AY x N k lam Y, d * d ≤ M₁ ∧ (d : ℝ) ≤ x := by
    intro d hd_mem
    have hInA := (Finset.mem_filter.mp hd_mem).2
    have hd_exp : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := KcShiftTII.F.le_exp_top hAdm hInA
    have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
    have hd_exp2 : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      hd_exp.trans (Real.exp_le_exp.mpr (by
        have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hlamk hk0))
    have hsq : ((d * d : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      push_cast
      calc (d : ℝ) * (d : ℝ)
          ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul hd_exp2 hd_exp2 (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (4 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr h4k_le
        _ = x ^ δ := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
        _ ≤ (M₁ : ℝ) := hM₁_x
    have hdx : (d : ℝ) ≤ x := by
      calc (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := hd_exp2
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
            have hLθ0 : 0 ≤ L ^ θ₂ := Real.rpow_nonneg hLpos.le θ₂
            nlinarith)
        _ = x := Real.exp_log hxpos
    exact ⟨by exact_mod_cast hsq, hdx⟩
  have hAY_copN : ∀ d ∈ AY x N k lam Y, Nat.Coprime d N.natAbs := by
    intro d hd_mem
    have hInA := (Finset.mem_filter.mp hd_mem).2
    apply Nat.coprime_of_dvd
    intro p hp hpd hpN
    have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hInA.1.ne_zero⟩
    rw [KcShiftTII.F.primeFactors_eq_image hAdm hInA] at hpf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpf
    have hm := KcShiftTII.F.pr_mem_markSet hInA i
    have hgt : Real.exp (lam ((i : ℕ) + 1)) < (KcShiftTII.F.pr x N k lam d i : ℝ) :=
      (Finset.mem_filter.mp hm).2.2.1
    have hlam_ge : lam 1 ≤ lam ((i : ℕ) + 1) := by
      rcases eq_or_lt_of_le (show 1 ≤ (i : ℕ) + 1 by omega) with h1 | h1
      · rw [← h1]
      · have := KcShiftTII.F.lam_mono hAdm 1 ((i : ℕ) + 1) le_rfl h1 (by omega)
        have := hAdm.1
        linarith
    have hexp_ge : L ≤ Real.exp (lam 1) := by
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    have hple : (KcShiftTII.F.pr x N k lam d i : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hpN
    have hexp_mono : Real.exp (lam 1) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr hlam_ge
    linarith
  set I₁' := Finset.Ioc a b with hI₁'def
  set I₁ := I₁'.filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) with hI₁def
  set I₂ := Finset.Ioc c₂ d₂ with hI₂def
  set DiagSum : ℝ :=
    ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
      if Nat.Coprime a' b' then
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0 with hDdef
  set WinSum : ℝ :=
    ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
      ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
            5 * (N.natAbs : ℝ) * (Y : ℝ)
        then (1 : ℝ) else 0 with hWdef
  have hL4C : L ^ (4 * C) = L ^ C * L ^ C * L ^ C * L ^ C := by
    rw [show 4 * C = C + C + C + C by ring, Real.rpow_add hLpos, Real.rpow_add hLpos,
      Real.rpow_add hLpos]
  have hsplit : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β ≤
      L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := by
    have hRHS : L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) =
        ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
          (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                  5 * (N.natAbs : ℝ) * (Y : ℝ) then (1 : ℝ) else 0)) := by
      rw [hDdef, hWdef]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [hRHS]
    unfold SabsPrim
    refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
    have hterm_le : ∀ m r n s : ℕ,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := by
      intro m r n s
      have hW0 : 0 ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
          (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
              5 * (N.natAbs : ℝ) * (Y : ℝ)
           then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have hD0 : 0 ≤ (if Nat.Coprime a' b' then
          (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
        else 0) := by
        split_ifs <;> norm_num
      by_cases hcond : Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n
      · rw [if_pos hcond]
        have hcop_ab : Nat.Coprime a' b' := hcond.1
        rw [if_pos hcop_ab]
        have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
        have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
        have hcoeff : ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            h a' * star (h b') * α m * star (α r) * β n * star (β s)‖ ≤ L ^ (4 * C) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          rw [abs_of_nonneg hηa.1, abs_of_nonneg hηb.1, hL4C]
          have h1 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by nlinarith
          have h2 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ ≤ 1 := by
            have := hh a'
            have := norm_nonneg (h a')
            nlinarith
          have h3 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ ≤ 1 := by
            have := hh b'
            have := norm_nonneg (h b')
            nlinarith
          have h4 : ‖α m‖ * ‖α r‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hαb m) (hαb r) (norm_nonneg _) (by positivity)
          have h5 : ‖β n‖ * ‖β s‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hβb n) (hβb s) (norm_nonneg _) (by positivity)
          have h6 : (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) ≤ (L ^ C * L ^ C) * (L ^ C * L ^ C) :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
          have h7 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ =
              (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖) *
              ((‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖)) := by ring
          rw [h7]
          have h8 : 0 ≤ (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) := by positivity
          calc _ ≤ 1 * ((L ^ C * L ^ C) * (L ^ C * L ^ C)) :=
                mul_le_mul h3 h6 h8 zero_le_one
            _ = L ^ C * L ^ C * L ^ C * L ^ C := by ring
        have hker := SabsP.hmin_norm_le x N hN ψ hψ A₀ hA₀_pos hL1 Y hY1
          ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        have hker_eq : (if |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
            then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) =
            (16 * L ^ (3 * A₀) / (Y : ℝ)) *
              (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                  5 * (N.natAbs : ℝ) * (Y : ℝ)
               then (1 : ℝ) else 0) := by
          have hiff : |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ) ↔
              |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                5 * (N.natAbs : ℝ) * (Y : ℝ) := by
            have h1 : ((|(b' : ℤ) * m * n - (a' : ℤ) * r * s| : ℤ) : ℝ) =
                |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| := by
              rw [Int.cast_abs]; push_cast; ring_nf
            have h2 : ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) = 5 * (N.natAbs : ℝ) * (Y : ℝ) := by
              rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring
            rw [← h1, ← h2]
            exact Int.cast_le.symm
          by_cases hcond' : |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
          · have hcond'' := hiff.mp hcond'
            simp only [hcond', hcond'', ↓reduceIte, mul_one]
          · have hcond'' : ¬ |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                5 * (N.natAbs : ℝ) * (Y : ℝ) := fun h => hcond' (hiff.mpr h)
            simp only [hcond', hcond'', ↓reduceIte, mul_zero]
        rw [hker_eq] at hker
        rw [norm_mul]
        exact mul_le_mul hcoeff hker (norm_nonneg _) (by positivity)
      · rw [if_neg hcond]
        exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg hD0 hW0)
    have hsub1 : I₁ ⊆ I₁' := Finset.filter_subset _ _
    have hinner : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := by
      have hnn : ∀ m r n s : ℕ, 0 ≤ L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := fun m r n s => by
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
      calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            L ^ (4 * C) *
              ((if Nat.Coprime a' b' then
                  (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
                else 0) +
               (16 * L ^ (3 * A₀) / (Y : ℝ)) *
                 (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                     5 * (N.natAbs : ℝ) * (Y : ℝ)
                  then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
              Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hterm_le m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
              Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun n _ =>
                Finset.sum_nonneg fun s _ => hnn m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun r _ _ =>
                Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => hnn m r n s
    refine hinner.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hcop : Nat.Coprime a' b'
    · simp [hcop]
    · simp [hcop]
  have hcardAY : ((AY x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * Vmass x N k lam :=
    SabsP.card_AY_le hAdm hY1
  have hWinSum : WinSum ≤
      1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) ^ 2 * L ^ 4 := by
    set X := 4 * M₁ * M₂ with hXdef
    have hI : ∀ m ∈ I₁', ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X := by
      intro m hm n hn
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
      have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
      refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = X := by ring
    have htau : ∑ v ∈ Finset.Ioc 0 X, (v.divisors.card : ℝ) ^ 2 ≤
        64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by
      have hIeq : Finset.Ioc 0 X = Finset.Icc 1 X := by
        ext v; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIeq]
      have h1 := KcThm26.MinRed.sum_tau_sq_le X
      have hXle4x : (X : ℝ) ≤ 4 * x := by
        simp only [X]; push_cast; linarith
      have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by
        have : 1 ≤ X := by nlinarith
        exact_mod_cast this
      have hlog4x : Real.log (max (X : ℝ) 1) + 1 ≤ 2 * L := by
        rw [max_eq_left hXge1]
        have hlog4 : Real.log 4 ≤ 2 := by
          have h2 : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        calc Real.log (X : ℝ) + 1 ≤ Real.log (4 * x) + 1 := by
              linarith [Real.log_le_log (by linarith) hXle4x]
          _ = Real.log 4 + L + 1 := by rw [Real.log_mul (by norm_num) hxpos.ne']
          _ ≤ 2 * L := by linarith
      have hpow : (Real.log (max (X : ℝ) 1) + 1) ^ 4 ≤ (2 * L) ^ 4 :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right (X : ℝ) 1); linarith) hlog4x 4
      calc ∑ v ∈ Finset.Icc 1 X, (v.divisors.card : ℝ) ^ 2
          ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := h1
        _ ≤ (X : ℝ) * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = 64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by simp only [X]; push_cast; ring
    have hpair_win : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
              5 * (N.natAbs : ℝ) * (Y : ℝ)
           then (1 : ℝ) else 0) ≤
        (10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) := by
      intro a' ha' b' hb'
      have haY : Y ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hbY : Y ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
      have ha1 : 1 ≤ a' := le_trans hY1 haY
      have hb1 : 1 ≤ b' := le_trans hY1 hbY
      have hw := SabsP.window_le I₁' I₂ X hI a' b' ha1 hb1 (5 * (N.natAbs : ℝ) * (Y : ℝ))
        (by positivity)
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have hfa : 5 * (N.natAbs : ℝ) * (Y : ℝ) / (a' : ℝ) ≤ 5 * (N.natAbs : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a')]
        have : (Y : ℝ) ≤ (a' : ℝ) := by exact_mod_cast haY
        nlinarith
      have hfb : 5 * (N.natAbs : ℝ) * (Y : ℝ) / (b' : ℝ) ≤ 5 * (N.natAbs : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hb1 : (0 : ℝ) < b')]
        have : (Y : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hbY
        nlinarith
      refine hw.trans ?_
      exact mul_le_mul (by linarith) htau (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    calc WinSum
        ≤ ∑ _a' ∈ AY x N k lam Y, ∑ _b' ∈ AY x N k lam Y,
            (10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_win a' ha' b' hb'
      _ = ((AY x N k lam Y).card : ℝ) ^ 2 *
            ((10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) := by
          simp [sq, mul_assoc]
      _ ≤ (4 * (Y : ℝ) * Vmass x N k lam) ^ 2 *
            ((10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2)
            (by positivity)
      _ = 1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) ^ 2 * L ^ 4 := by ring
  have hDiagSum : DiagSum ≤
      1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by
    have hcof : ∀ d ∈ AY x N k lam Y,
        ∑ q ∈ Finset.Icc 1 (4 * M₁ * M₂ + N.natAbs),
          (((I₁' ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2 ≤
        256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) := by
      intro d hd_mem
      have hdY : Y ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
      have hd1 : 1 ≤ d := le_trans hY1 hdY
      have hdsq := (hAY_sq d hd_mem).1
      have hdx := (hAY_sq d hd_mem).2
      have hcopN := hAY_copN d hd_mem
      have h1 := SabsP.cofactor_sq_sum_shift_le (N := N) hM₁_pos hM₂_pos hMa hab hb hMc hcd hd
        hd1 hcopN hdsq
      set K := 4 * M₁ * M₂ + N.natAbs + 10
      set H := ((K : ℤ) * (d : ℤ) + N).toNat
      have hH_le : 2 * (H : ℝ) ≤ x ^ 3 := by
        have hNle : N ≤ (N.natAbs : ℤ) := le_trans (le_abs_self N) (by rw [Int.abs_eq_natAbs])
        have hHz : (H : ℤ) ≤ (K : ℤ) * (d : ℤ) + (N.natAbs : ℤ) := by
          have h0 : (0 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
            have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
            have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
              have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
            have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
              simp only [K]; push_cast; ring
            linarith
          rw [Int.toNat_of_nonneg h0]; linarith
        have hHr : (H : ℝ) ≤ (K : ℝ) * (d : ℝ) + (N.natAbs : ℝ) := by exact_mod_cast hHz
        have hKr : (K : ℝ) ≤ 5 * x := by
          simp only [K]; push_cast; linarith
        have hH6 : (H : ℝ) ≤ 5 * x * x + x := by nlinarith
        have h2H : 2 * (H : ℝ) ≤ 14 * x ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have hHpos : (0 : ℝ) < 2 * (H : ℝ) := by
        have h0 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
          have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
          have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
            have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
            nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
          have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
            simp only [K]; push_cast; ring
          linarith
        have : 1 ≤ H := by omega
        exact_mod_cast (show 0 < 2 * H by omega)
      have hlogH : Real.log (2 * (H : ℝ)) + 1 ≤ 4 * L := by
        have hlog1 : Real.log (2 * (H : ℝ)) ≤ Real.log (x ^ 3) := Real.log_le_log hHpos hH_le
        rw [Real.log_pow] at hlog1; push_cast at hlog1; linarith
      have hlogH_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ 2 * (H : ℝ) := by
          have h0 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
            have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
            have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
              have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
            have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
              simp only [K]; push_cast; ring
            linarith
          exact_mod_cast (show 1 ≤ 2 * H by omega)
        linarith [Real.log_nonneg h1]
      have hsq : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ hlogH_nn hlogH 2
      refine h1.trans ?_
      rw [show 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) =
          16 * (M₁ : ℝ) * (M₂ : ℝ) * (4 * L) ^ 2 / (d : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (Nat.cast_nonneg _)
    have hpair_diag : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        (if Nat.Coprime a' b' then
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
        else 0) ≤
        128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
      intro a' ha' b' hb'
      split_ifs with hcop
      · have ha1 : 1 ≤ a' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
        have hb1 : 1 ≤ b' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
        have h1 := SabsP.diag_pair_le hMa hb hMc hd hMN_gt ha1 hb1 hcop
        have h2 := hcof a' ha'
        have h3 := hcof b' hb'
        have e1 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (a' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ))) := by ring
        have e2 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (b' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (b' : ℝ))) := by ring
        rw [e1] at h2
        rw [e2] at h3
        nlinarith
      · positivity
    have hsum_inv : ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤ Vmass x N k lam :=
      KcShiftTII.F.sum_inv_le_V hAdm (AY x N k lam Y) (fun a' ha' => (Finset.mem_filter.mp ha').2)
    have hsum_pair : ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
        ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) ≤ 8 * (Y : ℝ) * Vmass x N k lam ^ 2 := by
      have heq : ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
          ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) =
          2 * ((AY x N k lam Y).card : ℝ) * ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [heq]
      have h1 : ((AY x N k lam Y).card : ℝ) * ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤
          (4 * (Y : ℝ) * Vmass x N k lam) * Vmass x N k lam :=
        mul_le_mul hcardAY hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith
    calc DiagSum
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
            128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_diag a' ha' b' hb'
      _ = 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 *
            ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
              ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * (8 * (Y : ℝ) * Vmass x N k lam ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = 1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by ring
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hWinTerm : (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum ≤
      16384 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by
    calc (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum
        ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            (1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hWinSum (by positivity)
      _ = 16384 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by field_simp [hYpos.ne']; ring
  have hL2_le : L ^ (4 * C) * L ^ 2 ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hL4_le : L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4) ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hscale_nn : 0 ≤ Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) := by positivity
  calc SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β
      ≤ L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := hsplit
    _ ≤ L ^ (4 * C) * (1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 +
          16384 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiagSum hWinTerm) (by positivity)
    _ = 1024 * (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) * (L ^ (4 * C) * L ^ 2) +
          16384 * (10 * (N.natAbs : ℝ) + 1) *
            (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            (L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4)) := by ring
    _ ≤ 1024 * (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) +
          16384 * (10 * (N.natAbs : ℝ) + 1) *
            (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) := add_le_add
          (mul_le_mul_of_nonneg_left hL2_le (by positivity))
          (mul_le_mul_of_nonneg_left hL4_le (by positivity))
    _ = C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 8) := by simp only [hC'def]; ring
end C2Red
end KcShiftTII

end

section

namespace KcShiftTII.C2Red
open KcShiftTII
open Classical in

theorem lem93ShiftAbsT70 : Lem93ShiftAbsStmtT70 := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨hθ₂, hθ₂h, hθζ, hζ1, _hζh, hι, _hsum, _hϱ, hδ0, _hδ1, hC, hE, _hζβ, _hF0, hk,
    _hιk⟩ := hP
  have hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0parT70 δ C E ζ ζβ ι ϱ k := by
    unfold B0parT70
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hA₀ : 0 ≤ A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar
    have h1 : 0 < Fpar C E ζ ζβ := _hF0
    have h2 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by nlinarith
    have h3 := lt_min one_pos h2
    linarith
  have hB₀2 : 2 ≤ B0parT70 δ C E ζ ζβ ι ϱ k := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) * ι := by positivity
    linarith
  have hB0 : 0 < B0parT70 δ C E ζ ζβ ι ϱ k := by linarith
  obtain ⟨x₁, hx₁3, hx₁⟩ := HA.x_large (ζ := ζ) (k := k) N hθ₂ (by linarith) hθζ hk
  refine ⟨max x₁ ((2 : ℝ) ^ (1 / δ)), le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 hAYne
  obtain ⟨hxpos, h20, hNL, hθζL, hkL⟩ := hx₁ x (le_trans (le_max_left _ _) hx)
  obtain ⟨hF, hR, _hCo⟩ := hD
  obtain ⟨hM₁, _hM₂, _hX34, hX1, hMa, hb, hMc, hd⟩ := hR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at this; linarith
  have hL4 : (4 : ℝ) ≤ L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hx4 : (4 : ℝ) ≤ x := by
    have : Real.exp 2 ≤ x := by
      rw [← Real.exp_log hxpos]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  obtain ⟨h40, h2k, _⟩ := KcThm26.BadB.Sh.family_large_s hF hB₀2 hθ₂h h20
  have hlam1 : L ≤ Real.exp (lam 1) := by
    have h1 : B0parT70 δ C E ζ ζβ ι ϱ k * Real.log L ≤ lam 1 := hF.1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h2 : Real.log L ≤ lam 1 := by nlinarith
    calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.2 h2
  have hNm : ∀ i : Fin k, ∀ p ∈ markSet x N k lam i, ¬ p ∣ N.natAbs := by
    intro i p hp hdvd
    have hb' := (HA.mark_bounds hF hB0 hL1 hp).1
    have hle : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hdvd
    have hler : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hle
    linarith
  have hz : ∀ i : Fin k, ∀ p ∈ markSet x N k lam i, (p : ℝ) < Real.exp (Real.log x ^ ζ) := by
    intro i p hp
    have hb' := (HA.mark_bounds hF hB0 hL1 hp).2
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    exact lt_of_le_of_lt hb' (Real.exp_lt_exp.2 (by linarith))
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  have hlam : 0 < lam 1 := HA.lam_one_pos hF hB0 hL1
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.2 h2k
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hVj : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ) := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
    have hTk : T ≤ lam k := HA.lam_mono hF hB0 hL1 _ _ (by omega) (by omega) le_rfl
    have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
    refine le_trans (by norm_num) (le_trans hge
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp5 : (p : ℝ) ≤ 5 * x :=
      le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
    refine HA.mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
    have : p ≤ Nat.floor (5 * x) := Nat.le_floor hp5
    omega
  have hJ : 1 ≤ Jpar x ι := by
    unfold Jpar
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hHb : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hHx : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hxδ : 2 ≤ x ^ δ := by
    have h2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) h2 hδ0.le
  have hd2 : d₂ ≤ Nat.floor x := by
    apply Nat.le_floor
    have hM1r : (2 : ℝ) ≤ (M₁ : ℝ) := hxδ.trans hM₁
    have hM2r : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg _
    have h1 : (d₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hd
    nlinarith
  have h4Y : 4 * Y ≤ Nat.floor x := by
    apply Nat.le_floor
    obtain ⟨a₀, ha₀⟩ := hAYne
    have hYa := (HA.AY_facts hF hB0 hL1 ha₀).1.1
    have hae := HA.AY_le_exp hF hB0 hL1 ha₀
    have hYr : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    have h4 : (4 : ℝ) ≤ Real.exp 2 := he2
    have h5 : 2 + 2 * (k : ℝ) * L ^ θ₂ ≤ L := by linarith
    push_cast
    calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul h4 (hYr.trans hae) (by positivity) (by positivity)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.2 h5
      _ = x := Real.exp_log hxpos
  have key := L93.lemma93_dyadic_sum_bound_s (x := x) (N := N) (k := k) (J := Jpar x ι)
    (M := M₁) (N₀ := M₂) (M₁ := a) (M₂ := b) (N₁ := c₂) (N₂ := d₂) (Y := Y) (ζ := ζ)
    (A₀ := A0par C E ζ ζβ ι ϱ k) (lam := lam) (Hb := Nat.floor x) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ hNm hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hz hVj h α β hAYne
  have hcop_rough : ∀ m : ℕ, m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ) →
      Nat.Coprime m N.natAbs := by
    intro m hm
    have hzN : (N.natAbs : ℝ) < Real.exp (Real.log x ^ ζ) := by
      have h2 : L ≤ (L ^ ζ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (ζ * ((2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hL1.le (by push_cast; linarith)
      have h0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hLpos.le ζ
      have h3 := Real.quadratic_le_exp_of_nonneg h0
      linarith
    rcases hm with rfl | hm
    · exact Nat.coprime_one_left _
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      have hpf := Nat.minFac_dvd (Nat.gcd N.natAbs m)
      have hp := Nat.minFac_prime hg
      have h1 : (Nat.gcd N.natAbs m).minFac ∣ m := hpf.trans (Nat.gcd_dvd_right _ _)
      have h2 : (Nat.gcd N.natAbs m).minFac ∣ N.natAbs := hpf.trans (Nat.gcd_dvd_left _ _)
      have h3 : m.minFac ≤ (Nat.gcd N.natAbs m).minFac := Nat.minFac_le_of_dvd hp.two_le h1
      have h4 : (Nat.gcd N.natAbs m).minFac ≤ N.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) h2
      have h5 : (m.minFac : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h3.trans h4
      linarith
  dsimp only at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine congrArg norm (congrArg₂ (· - ·) ?_ ?_)
    · unfold SminPrim
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun r _ => ?_
      · ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough m h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      · ext r; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough r h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · refine Finset.sum_congr (by unfold DyadicR; ext r; simp only [Finset.mem_filter]) fun r _ =>
        congrArg _ ?_
      unfold pairTD kappaJ
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSet boxD inFiber isProdCard
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      · unfold stateSet boxD inFiber isProdCard
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg star ?_) ?_) ?_
      · unfold fD
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, hcop_rough _ h2⟩, h3⟩,
          fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      · unfold KT
        dsimp only
        refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
        unfold Hmin minorArcs
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
      · unfold fD
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, hcop_rough _ h2⟩, h3⟩,
          fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · refine congrArg _ ?_
    unfold SabsPrim
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun r _ => ?_
    · ext m; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough m h2⟩⟩
    · ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough r h2⟩⟩
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    refine ite_congr rfl (fun _ => congrArg norm (congrArg _ ?_)) (fun _ => rfl)
    unfold Hmin minorArcs
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
end KcShiftTII.C2Red

end
