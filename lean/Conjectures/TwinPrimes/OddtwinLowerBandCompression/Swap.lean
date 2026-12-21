import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Defs
import Conjectures.TwinPrimes.OddtwinLowerBandCompression.ReducedCut
import Conjectures.TwinPrimes.OddtwinLowerBandCompression.SwitchFar
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace Compress

open Hat LowerRectSelected Finset
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open DswCubicOT.Char3UnsignedClosure Conjectures.Goldbach.DswCubic.ModelDecay
open scoped Classical

private lemma sel_eq_mark (c : ℝ) (n : ℕ) :
    sel (φ c) (1/2) n = unsignedMarkType n (19/40) (φ c) := by
  trans sel (φ c) (19/40) n
  · funext m
    unfold sel
    refine sum_congr rfl fun S _ => ?_
    by_cases hs : mass n m S ≤ 19/40
    · rw [ite_eq_left (show mass n m S ≤ 1/2 by linarith only [hs]), ite_eq_left hs]
    · have hhi : mass n m S ∉ high := fun h => hs (le_of_lt h.2)
      simp only [φ, ite_eq_right hhi, mul_zero, ite_self]
  · funext m
    unfold sel unsignedMarkType
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl

private lemma low_eq_raw (c : ℝ) (n : ℕ) :
    B c low n = ZRawType n low (w c) := by
  funext m
  unfold B raw ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
  refine sum_congr rfl fun S _ => ?_
  exact if_congr Iff.rfl rfl rfl

private lemma sel_model_bound (c : ℝ) (hc : 0 < c) {κ : ℝ}
    (hk : 0 < κ) (hk1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    |modelMeasure κ n (sel (φ c) (1/2) n)| ≤ 3 / κ^2 := by
  have hle : |modelMeasure κ n (sel (φ c) (1/2) n)| ≤
      modelMeasure κ n (fun m => (2 : ℝ)^m.card) := by
    unfold modelMeasure
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    have hw : 0 ≤ lambdaWeight n p :=
      mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg p.parts)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (sel_bound (φ c) (φ_bound c hc) _ n p.parts) hw
  refine (hle.trans (modelMeasure_two_pow_le hk hk1 hn)).trans ?_
  have hle' : 2 / κ ≤ 2 / κ^2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_of_le_one hk.le hk1.le (by decide : (2:ℕ) ≠ 0))
  rw [show (3:ℝ) / κ^2 = 2 / κ^2 + 1 / κ^2 by ring]
  exact add_le_add hle' le_rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma swap (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (sel (φ c) (1/2) n) (B c low n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hw : ∀ t ∈ low, |w c t| ≤ 1 := by
    intro t ht
    apply w_bound c hc t
    have h1 : 6/25 ≤ t := ht.1
    have h2 : t < 1/3 := ht.2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hb : ∀ t ∈ low, t ≤ 1 - 1/2 := fun t ht =>
    (show t < 1/3 from ht.2).le.trans (by norm_num)
  have hv := vanishesUniformly_unsignedMark_of_bounded hq (c := 19/40) (M_φ := 1)
    (C₁ := 0) (C₂ := 1) (by norm_num) (by norm_num) zero_le_one le_rfl zero_le_one
    (φ c) (φ_bound c hc) (B c low) (fun n _ m _ _ => by
      rw [zero_add, one_mul]
      exact raw_bound low (w c) hw n m)
  intro ε hε
  obtain ⟨k₁, hk₁, hv⟩ := hv _ (half_pos hε)
  obtain ⟨C, hC, k₂, hk₂, hm⟩ :=
    abs_modelMeasure_ZRawType_le (by norm_num : (0:ℝ) < 1/2) low (w c) hb hw 3
  refine ⟨min (min k₁ k₂) (min (1/2) ((ε/2)/(3*C))),
    lt_min (lt_min hk₁ hk₂) (lt_min (by norm_num) (by positivity)), fun κ hk hκ => ?_⟩
  obtain ⟨h12, h34⟩ := le_min_iff.mp hκ
  obtain ⟨h1, h2'⟩ := le_min_iff.mp h12
  obtain ⟨h3, h4⟩ := le_min_iff.mp h34
  filter_upwards [hv κ hk h1, hm κ hk h2', Filter.eventually_ge_atTop 1] with n hd hm' hn
  intro s h hh
  have hd' := hd s h ((BoxUnsigned.good_iff n s h).mp hh)
  unfold directedRoughDiscrepancy at hd'
  rw [← sel_eq_mark] at hd'
  rw [← low_eq_raw] at hm'
  have hprod : |modelMeasure κ n (sel (φ c) (1/2) n) * modelMeasure κ n (B c low n)| ≤ ε/2 := by
    rw [abs_mul]
    refine (mul_le_mul (sel_model_bound c hc hk (by linarith only [h3]) hn) hm'
      (abs_nonneg _) (by positivity)).trans ?_
    rw [show 3 / κ^2 * (C * κ^3) = 3*C*κ by field_simp <;> ring]
    exact (le_div_iff₀' (by positivity : 0 < 3*C)).mp h4
  have he : emp κ n s h (sel (φ c) (1/2) n) (B c low n) =
      empiricalPairMeasure F κ n s h (sel (φ c) (1/2) n) (B c low n) :=
    BoxUnsigned.emp_eq _ _ _ _ _ _
  rw [he]
  rw [abs_le] at hd' hprod ⊢
  constructor <;> linarith only [hd', hprod]

end Compress
