import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Emp
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Marks
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Swap

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.TwinPrimes.OddtwinFourMarginCell in goldbach-proofs.
Both centers are 1/3. The restriction P on shifts is preserved under
polynomial multiples, so the same bound applies after the affine swap.
-/

namespace FruitG1Affine.PrimeBand

open scoped Classical Polynomial
open Polynomial
open OddTwin (singularSeries singularSeries_pos)
open OddtwinFourMarginCellProof
open Conjectures.Goldbach.DswProp26Bridge

noncomputable section

lemma rect_mark (n : ℕ) (a b : ℝ) :
    Zc n (1/3) (Set.Ico a b) = ZcBox n a b (1/3) := by
  funext m
  dsimp only [Zc, ZcBox, DswCubicOT.RoughDiscrepancy.partLabels,
    DswCubicOT.RoughDiscrepancy.partWeight, mLabels]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hm : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
  · simp only [hm, ↓reduceIte]
    by_cases ht : (∑ x ∈ S, (x.1.1 : ℝ) / n) = 1/2 <;> (simp only [ht, ↓reduceIte]; rfl)
  · simp only [hm, ↓reduceIte]

private lemma rect_cutoff {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hn : 4 ≤ n) :
    Hat.y κ n = ⌊κ * (n : ℝ)⌋₊ := by
  unfold Hat.y
  apply min_eq_left
  have hf : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hκ' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ ((n-1 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith only [hf, hn', hm])

section

variable {F : Type} [Field F] [Fintype F]

private def rectSum (n y : ℕ) (s : F) (h : F[X]) (f g : Multiset ℕ → ℝ) : ℝ :=
  ∑ P ∈ dswM F n,
    let Q := C s * P + h
    if dswRough F y (P * Q) then f (Hat.typ P) * g (Hat.typ Q) else 0

set_option maxHeartbeats 1500000 in
private lemma rect_emp_eq {κ : ℝ} {n y : ℕ} {s : Fˣ} {h : F[X]}
    (hv : h - C (1 - (s : F)) * X ^ n ∈ dswV F n) (hy : Hat.y κ n = y)
    (f g : Multiset ℕ → ℝ) :
    Hat.emp κ n s h f g = (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * singularSeries F h) *
      rectSum n y (s : F) h f g := by
  have hsing : Hat.sing h = singularSeries F h := FruitG1Affine.Reduction.sing_eq h
  unfold Hat.emp rectSum
  rw [hsing]
  refine congrArg (fun z : ℝ => (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * singularSeries F h) * z) ?_
  refine Finset.sum_bij (fun x _ => Hat.enc n x)
    (fun x _ => Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun _ _ _ _ heq => enc_inj n heq)
    (fun P hP => by
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv'
      exact ⟨x, Finset.mem_univ _, rfl⟩)
    (fun x _ => ?_)
  let P := Hat.enc n x
  let Q := C (s : F) * P + h
  have hP : P ∈ OddTwin.M F n :=
    mem_dswM_iff.mp (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
  have hQ : Q ∈ OddTwin.M F n := affine_mem_M hv hP
  have hcond :
      (Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ Hat.typ P, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Q, Hat.y κ n < j)) ↔
        dswRough F y (P * Q) := by
    rw [hy]
    constructor
    · exact fun hc => (rough_iff_typ hP.1 hQ.1).mp hc.2.2
    · exact fun hr => ⟨hQ.1, hQ.2, (rough_iff_typ hP.1 hQ.1).mpr hr⟩
  exact if_congr hcond rfl rfl

set_option maxHeartbeats 1200000 in
private lemma rect_scale {κ ε : ℝ} {n y : ℕ} {s : Fˣ} {h : F[X]}
    (hq : 3 ≤ Fintype.card F) (hε : 0 < ε) (hn : 0 < n) (hh : h ≠ 0)
    (hv : h - C (1 - (s : F)) * X ^ n ∈ dswV F n) (hy : Hat.y κ n = y)
    (f g : Multiset ℕ → ℝ)
    (hr : |rectSum n y (s : F) h f g| ≤
      (ε/2) * singularSeries F 1 * (Fintype.card F : ℝ)^n *
        ((y : ℝ) + 1)^2 * dswDensity F y h / (n : ℝ)^2) :
    |Hat.emp κ n s h f g| ≤ ε/2 := by
  have hq' : 2 < Fintype.card F := by omega
  have hs1 : 0 < singularSeries F 1 := singularSeries_pos F hq' one_ne_zero
  have hsh : 0 < singularSeries F h := singularSeries_pos F hq' hh
  have hqpos : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : 0 < (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * singularSeries F h) := by
    positivity
  rw [rect_emp_eq (s := s) hv hy, abs_mul, abs_of_pos hscale]
  refine (mul_le_mul_of_nonneg_left hr hscale.le).trans ?_
  calc
    _ = ((ε/2) * singularSeries F 1 / singularSeries F h) *
        (((y : ℝ) + 1)^2 * dswDensity F y h) := by
      field_simp [hnpos.ne', (pow_pos hqpos n).ne', hsh.ne']
    _ ≤ ((ε/2) * singularSeries F 1 / singularSeries F h) *
        ((singularSeries F 1)⁻¹ * singularSeries F h) :=
      mul_le_mul_of_nonneg_left (density_mul_y_succ_sq_le hq y hh) (by positivity)
    _ = ε/2 := by field_simp [hs1.ne', hsh.ne']

end

private lemma rect_average {x y m ε : ℝ}
    (hx : |x| ≤ ε/2) (hy : |y| ≤ ε/2) (hm : |m| ≤ ε/2) :
    |(x - m + (y - m)) / 2| ≤ ε := by
  rw [abs_le] at hx hy hm ⊢
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2, hm.1, hm.2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem rect_transfer (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (P : ℕ → F[X] → Prop) (mul : ∀ {n h}, P n h → ∀ U : F[X], P n (U*h))
    {a b l e : ℝ} (ha : 17/50 ≤ a) (hab : a < b) (hb : b ≤ 19/40)
    (hl : 17/50 ≤ l) (hle : l < e) (he : e ≤ 19/40)
    (bound : 3 ≤ ringChar F → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n : ℕ in Filter.atTop,
          let y := ⌊κ * (n : ℝ)⌋₊
          ∀ (s : Fˣ) (h : F[X]), h ≠ 0 → h - C (1 - (s : F)) * X ^ n ∈ dswV F n →
            P n h →
            ‖∑ A ∈ dswM F n,
              let B := C (s : F) * A + h
              if dswRough F y (A * B) then
                (ZcBox n l e (1/3) (Hat.typ A) : ℂ) * (ZcBox n a b (1/3) (Hat.typ B) : ℂ)
              else 0‖ ≤
            ε * (Fintype.card F : ℝ)^n * ((y : ℝ) + 1)^2 * dswDensity F y h / (n : ℝ)^2) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), Hat.good n s h → P n h →
        |Hat.D κ n s h (Zc n (1/3) (Set.Ico l e)) (Zc n (1/3) (Set.Ico a b))| ≤ ε := by
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro heq
      have hd := (FiniteField.even_card_iff_char_two (F := F)).mp heq
      have ho' := Nat.odd_iff.mp ho
      omega
    omega
  have hq : 3 ≤ Fintype.card F := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have ho' := Nat.odd_iff.mp ho
    omega
  have hs1 : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  intro ε hε
  obtain ⟨k₁, hk₁, mod₁⟩ := model_bound_on_box l e (1/3)
    hl hle he (by norm_num) (by norm_num)
    (ε := Real.sqrt (ε/2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k₂, hk₂, mod₂⟩ := model_bound_on_box a b (1/3)
    ha hab hb (by norm_num) (by norm_num)
    (ε := Real.sqrt (ε/2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k₃, hk₃, emp_ev⟩ := bound hp ((ε/2) * singularSeries F 1) (by positivity)
  refine ⟨min (min k₁ k₂) (min k₃ (1/2)), by positivity, fun κ hκ hκk => ?_⟩
  obtain ⟨hk₁₂, hk₃₄⟩ := le_min_iff.mp hκk
  obtain ⟨hκ₁, hκ₂⟩ := le_min_iff.mp hk₁₂
  obtain ⟨hκ₃, hκ₄⟩ := le_min_iff.mp hk₃₄
  filter_upwards [mod₁ κ hκ hκ₁, mod₂ κ hκ hκ₂, emp_ev κ hκ hκ₃,
    Filter.eventually_ge_atTop (4 : ℕ)] with n hm₁ hm₂ hemp hn s h hg hs
  have hv : h - C (1 - (s : F)) * X ^ n ∈ dswV F n := mem_dswV_iff.mpr hg.2
  let y := ⌊κ * (n : ℝ)⌋₊
  have hy : Hat.y κ n = y := rect_cutoff hκ hκ₄ hn
  let f := ZcBox n l e (1/3)
  let g := ZcBox n a b (1/3)
  have hf : |Hat.model κ n f| ≤ Real.sqrt (ε/2) := hm₁
  have hg' : |Hat.model κ n g| ≤ Real.sqrt (ε/2) := hm₂
  have hm : |Hat.model κ n f * Hat.model κ n g| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_mul hf hg' (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq, Real.sq_sqrt (by positivity)])
  let R := fun h₀ : F[X] => (ε/2) * singularSeries F 1 * (Fintype.card F : ℝ)^n *
    ((y : ℝ) + 1)^2 * dswDensity F y h₀ / (n : ℝ)^2
  have raw_bound (s₀ : Fˣ) (h₀ : F[X]) (hne : h₀ ≠ 0)
      (hv₀ : h₀ - C (1 - (s₀ : F)) * X ^ n ∈ dswV F n)
      (hs₀ : P n h₀) :
      |rectSum n y (s₀ : F) h₀ f g| ≤ R h₀ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    dsimp only [rectSum]
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
    exact hemp s₀ h₀ hne hv₀ hs₀
  have hfg := raw_bound s h hg.1 hv hs
  -- The inverse shift is a polynomial multiple of h, so the same cutoff works.
  have hgf : |rectSum n y (s : F) h g f| ≤ R h := by
    have hswap : rectSum n y (s : F) h g f =
        rectSum n y ((s : F)⁻¹) (-C ((s : F)⁻¹) * h) f g :=
      dsw_swap (y := y) s.ne_zero hv (fun P => g (Hat.typ P)) (fun P => f (Hat.typ P))
    rw [hswap]
    have hinv : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
    have hmem : -C ((s : F)⁻¹) * h - C (1 - (↑(s⁻¹) : F)) * X ^ n ∈ dswV F n := by
      rw [hinv]
      exact dsw_swap_mem s.ne_zero hv
    have hrev := raw_bound s⁻¹ (-C ((s : F)⁻¹) * h) (dsw_swap_ne s.ne_zero hg.1) hmem
      (mul hs (-C ((s : F)⁻¹)))
    rw [hinv] at hrev
    unfold R at hrev
    rw [dsw_swap_density s.ne_zero h] at hrev
    exact hrev
  have hnpos : 0 < n := by omega
  have he₁ := rect_scale (s := s) hq hε hnpos hg.1 hv hy f g hfg
  have he₂ := rect_scale (s := s) hq hε hnpos hg.1 hv hy g f hgf
  change |Hat.D κ n s h (Zc n (1/3) (Set.Ico l e)) (Zc n (1/3) (Set.Ico a b))| ≤ ε
  rw [rect_mark n l e, rect_mark n a b]
  change |(Hat.emp κ n s h f g - Hat.model κ n f * Hat.model κ n g +
    (Hat.emp κ n s h g f - Hat.model κ n g * Hat.model κ n f)) / 2| ≤ ε
  rw [mul_comm (Hat.model κ n g)]
  exact rect_average he₁ he₂ hm

theorem rect_bound (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {τ δ a b l e : ℝ} (ha : 17/50 ≤ a) (hab : a < b) (hb : b ≤ 19/40)
    (hl : 37/100 ≤ l) (hle : l < e) (he : e ≤ 19/40)
    (hr : FruitG1Affine.Reduction.Ready F τ δ a b l e) :
    FruitG1Affine.Reduction.Uniform F τ δ (fun κ n s h =>
      Hat.D κ n s h (Zc n (1/3) (Set.Ico l e)) (Zc n (1/3) (Set.Ico a b))) := by
  refine rect_transfer F ho (FruitG1Affine.Reduction.Small τ δ)
    (fun hs U => hs.mul U) ha hab hb (by linarith only [hl]) hle he ?_
  intro hp ε hε
  exact FruitG1Affine.Emp.emp_bound F (ringChar F) hp ha hab hb hl hle he hr hε

end
end FruitG1Affine.PrimeBand
end
