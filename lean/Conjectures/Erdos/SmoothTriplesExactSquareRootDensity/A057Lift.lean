import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A045Paths
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A055Lift

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Lift.Loss
/-! # Absorbing the two mixing errors with a uniform polynomial density loss -/

noncomputable section

namespace ArrayChowla.Lift

open Filter ArrayChowla.PrimeTwist.Spectrum
noncomputable section

def maxDen (k : ℕ) (t : ℝ) := (2 * residueCost k / t)^2

def retained (k : ℕ) (t : ℝ) := t^2 / maxDen k t

def errorBound (k : ℕ) (t : ℝ) := errorCost k locationCost (retained k t)

variable {Y Q t : ℝ} {k N : ℕ}

theorem maxDen_pos (hk : 0 < k) (ht : 0 < t) : 0 < maxDen k t := by
  have := residueCost_pos hk
  unfold maxDen
  positivity

theorem retained_pos (hk : 0 < k) (ht : 0 < t) : 0 < retained k t :=
  div_pos (pow_pos ht _) (maxDen_pos hk ht)

theorem errorBound_pos (hk : 0 < k) (ht : 0 < t) : 0 < errorBound k t := by
  have := retained_pos hk ht
  have := locationCost_pos
  have := zero_lt_one.trans_le (cost_pos k)
  unfold errorBound errorCost gain
  positivity

theorem retained_eq (k : ℕ) (t : ℝ) :
    retained k t = t^4 / (2*residueCost k)^2 := by
  unfold retained maxDen
  rw [div_pow,div_div_eq_mul_div]
  ring

/-- Numerical conditions at the last height. No condition here depends on
the graph, frequency values, initial height, or prescribed density. -/
structure MixingSize (N : ℝ) (k : ℕ) : Prop where
  residue : 4 * (discrepancyConst * 2) * N^(-(2:ℝ)/3) ≤ N^(-(1:ℝ)/10)
  modulus : 4 * (2 * residueCost k)^2 * N^((1:ℝ)/5) ≤ N^((1:ℝ))
  location : (2 * (2 * residueCost k)^2 *
    (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost)) * N^(-(2:ℝ)/3) ≤
      N^(-(2:ℝ)/5)

theorem eventually_mixing_size (k : ℕ) : ∀ᶠ N : ℝ in atTop, MixingSize N k := by
  filter_upwards [Paths.absorb (by norm_num : -(2:ℝ)/3 < -1/10)
    (4 * (discrepancyConst * 2)),
    Paths.absorb (by norm_num : (1:ℝ)/5 < 1) (4 * (2 * residueCost k)^2),
    Paths.absorb (by norm_num : -(2:ℝ)/3 < -2/5)
      (2 * (2 * residueCost k)^2 *
        (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost))] with N h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem MixingSize.residue_le (h : MixingSize N k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : residueError N ≤ t/4 := by
  unfold residueError
  linarith only [h.residue,ht]

theorem MixingSize.den_lt (h : MixingSize N k) (hs : Scale Y Q N)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : maxDen k t < Q := by
  have hn := hs.npos
  have ht0 := (Real.rpow_pos_of_pos hn _).trans_le ht
  have h1 : t⁻¹ ≤ (N:ℝ)^((1:ℝ)/10) := by
    rw [neg_div,Real.rpow_neg hn.le] at ht
    exact inv_le_of_inv_le₀ (by positivity) ht
  have h2 : (t⁻¹)^2 ≤ (N:ℝ)^((1:ℝ)/5) := by
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hm := h.modulus
  rw [Real.rpow_one] at hm
  unfold maxDen
  rw [div_eq_mul_inv,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * residueCost k)),
    hm,hs.count,hs.qpos]

theorem MixingSize.location_le (h : MixingSize N k) (hs : Scale Y Q N) (hk : 0 < k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    locationError (width k) N + locationCost / Y ≤ retained k t / 2 := by
  have hn := hs.npos
  have hY := hs.ypos
  have ha := residueCost_pos hk
  have hb := locationCost_pos
  have hu : Y⁻¹ ≤ (N:ℝ)^(-(2:ℝ)/3) := by
    have hdiv := one_div_le_one_div_of_le hn hs.size
    rw [one_div,one_div] at hdiv
    apply hdiv.trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.n16]) (by norm_num)
  have h4 : (N:ℝ)^(-(2:ℝ)/5) ≤ t^4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 4)
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hε := h.location.trans h4
  have hcost := mul_le_mul_of_nonneg_left hu hb.le
  rw [retained_eq, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  unfold locationError
  rw [div_eq_mul_inv locationCost Y]
  linarith only [hε,mul_le_mul_of_nonneg_right hcost (sq_nonneg (2*residueCost k))]

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Density
/-! # Polynomial dependence on the density of the prescribed graph -/

noncomputable section

namespace ArrayChowla.Lift

open Filter ArrayChowla.Paths ArrayChowla.PrimeTwist.Spectrum
noncomputable section

/-- The universal choices are deliberately small. -/
def densityGap : ℝ := 1 / 10^12

def cutFraction : ℝ := 1 / (1000 * arithmeticConst)

def cutoff (δ : ℝ) := testCut arithmeticConst cutFraction (δ/8) 0

def degree (δ : ℝ) := (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2) / 2

theorem arith_ge : 1 ≤ arithmeticConst := by unfold arithmeticConst; norm_num
theorem cut_pos : 0 < cutFraction := by
  have := arithmeticConst_pos
  unfold cutFraction
  positivity

theorem cut_small : 192 * cutFraction ≤ 1 ∧ 4 * arithmeticConst * cutFraction ≤ 1 := by
  unfold cutFraction arithmeticConst
  norm_num

variable {δ : ℝ}

theorem cutoff_bounds (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < cutoff δ ∧ arithmeticConst * cutoff δ ≤ (side arithmeticConst (δ/8) / 2) / 2 :=
  testCut_small arith_ge (by positivity) (by linarith) cut_pos cut_small.2 le_rfl

theorem degree_le_one (hδ : 0 < δ) (hδ' : δ ≤ 1) : degree δ ≤ 1 := by
  have hs := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  unfold degree
  linarith [show floorDeg arithmeticConst (δ/8) (cutoff δ) ≤ side arithmeticConst (δ/8)
    from min_le_left _ _]

theorem degree_lower : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    c * δ^256 ≤ degree δ := by
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  obtain ⟨c,hc,hc'⟩ := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).div (by norm_num : (0:ℝ) < 2)
  refine ⟨c/8^256,by positivity,?_⟩
  intro δ hδ hδ'
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact hc' (δ/8) _ (h _ 0 (by positivity) (by linarith) le_rfl (by linarith))

theorem eventually_degree :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → N^(-densityGap) ≤ δ →
      N^(-(1:ℝ)/10) ≤ degree δ := by
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).div (by norm_num : (0:ℝ) < 2)
  have hg : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1/10 := by
    unfold densityGap; norm_num
  filter_upwards [hp.absorb hg] with N hN
  intro δ hδ hδ' hlo
  have hh := hN (δ/8) (cutoff δ)
    (h _ 0 (by positivity) (by linarith) le_rfl (by linarith)) (by linarith)
  simpa only [neg_div,degree] using hh

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Polynomial
/-! # One common polynomial loss for all three conclusions -/

noncomputable section

namespace ArrayChowla.Lift

noncomputable section

variable {k : ℕ} {δ K Y Q H t : ℝ}

theorem density_retained (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < degree δ ∧ δ^1024 ≤ K * retained k (degree δ) := by
  obtain ⟨c,hc,h⟩ := degree_lower
  have hr := residueCost_pos hk
  refine ⟨(2*residueCost k)^2 / c^4,by positivity,?_⟩
  intro δ hδ hu
  have hd := h δ hδ hu
  refine ⟨(by positivity : 0 < c*δ^256).trans_le hd,?_⟩
  rw [retained_eq, div_mul_div_comm, mul_comm (c^4),mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [show δ^1024 * c^4 = (c * δ^256)^4 by
    rw [mul_pow,← pow_mul, mul_comm]]
  exact pow_le_pow_left₀ (by positivity) hd 4

def polynomialCost (k : ℕ) (K : ℝ) :=
  (2 * cost k)^5 * (1 + (1 + 2*locationCost*K) * 4^k)

theorem density_costs (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hK : 0 < K) (ht : 0 < t) (ht' : t ≤ 1)
    (h : δ^1024 ≤ K * retained k t) :
    maxDen k t ≤ K/δ^1024 ∧ errorBound k t ≤ polynomialCost k K / δ^1024 := by
  have hb := maxDen_pos hk ht
  have hμ := retained_pos hk ht
  have h1 : δ^1024 ≤ 1 := pow_le_one₀ hδ.le hδ'
  have h2 : δ^1024 / retained k t ≤ K := (div_le_iff₀ hμ).mpr h
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ maxDen k t * (K * retained k t) := mul_le_mul_of_nonneg_left h hb.le
      _ = K * t^2 := by unfold retained; field_simp
      _ ≤ K := mul_le_of_le_one_right hK.le (pow_le_one₀ ht.le ht')
  have hl := locationCost_pos
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*locationCost)
  rw [le_div_iff₀ (by positivity)]
  unfold errorBound errorCost polynomialCost gain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
  have h4 : (1 + 2 * locationCost / retained k t) * δ^1024 ≤ 1 + 2*locationCost*K := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add h1 h3
  rw [add_mul,one_mul,mul_right_comm _ ((4:ℝ)^k)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_right h4 (by positivity))

variable {α : Type*} {E : Edges α} {V : Finset α} {X φ : α → ℝ} {P : Finset ℕ}
  {B C μ B' C' μ' : ℝ}

theorem Synchronized.weaken
    (h : Synchronized E V X φ P k Y Q H B C μ)
    (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hH : 0 ≤ H)
    (hb : B ≤ B') (hc : C ≤ C') (hμ : μ' ≤ μ) :
    Synchronized E V X φ P k Y Q H B' C' μ' := by
  obtain ⟨S,b,z,hb0,hb1,hs,he,hz,hp⟩ := h
  refine ⟨S,b,z,hb0,hb1.trans hb,hs,le_trans ?_ he,hz.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hy) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)
  intro x hx
  obtain ⟨a,ha⟩ := hp x hx
  exact ⟨a,ha.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- Uniform power 1024. Its multiplicative constant is independent of Y, Q,
the phases and the graph. -/
theorem polynomial (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {α : Type*} {E : Edges α} {V : Finset α}
      {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ},
      0 < Y → 0 < Q → 0 < H → 0 < δ → δ ≤ 1 →
      Synchronized E V X φ P k Y Q H (maxDen k (degree δ))
        (errorBound k (degree δ)) (retained k (degree δ)) →
      Synchronized E V X φ P k Y Q H (A / δ^1024) (A / δ^1024) (δ^1024 / A) := by
  obtain ⟨K,hK,h⟩ := density_retained hk
  let A := max 1 (max K (polynomialCost k K))
  have ha : 1 ≤ A := le_max_left _ _
  have hka : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hca : polynomialCost k K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,ha,?_⟩
  intro α E V X φ P Y Q H δ hy hq hh hd hd' hsync
  obtain ⟨ht,hμ⟩ := h δ hd hd'
  obtain ⟨hb,hc⟩ := density_costs hk hd hd' hK ht (degree_le_one hd hd') hμ
  exact hsync.weaken hy.le hq.le hh.le
    (hb.trans (div_le_div_of_nonneg_right hka (by positivity)))
    (hc.trans (div_le_div_of_nonneg_right hca (by positivity)))
    ((div_le_iff₀ (zero_lt_one.trans_le ha)).mpr (hμ.trans (by
      rw [mul_comm _ A]
      exact mul_le_mul_of_nonneg_right hka (retained_pos hk ht).le)))

end
end ArrayChowla.Lift
end

-- Chowla.Lift.PrimeScale
/-! # Uniform dyadic scales from the prime number estimates -/

noncomputable section

namespace ArrayChowla.Lift

open Filter Finset ErdosGRH ArrayChowla.PrimeTwist
noncomputable section

theorem eventually_scale (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Scale Y Q (dyadicPrimes Q).card := by
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hy hy'
  intro Q hq hu
  have hl : 1 ≤ Real.log Y := by linarith
  have hLQ : Real.log Y ≤ Q := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hl (show 1 ≤ 1000000 by decide)).trans hq
  have hQ : 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQY : Q ≤ Y := by
    simpa only [pow_one] using (pow_le_pow_right₀ hQ1 (show 1 ≤ 3 by decide)).trans hu
  have hp := hQ₀ Q (hy'.trans hLQ)
  have hN := Paths.scale_card_lower (by linarith : 8 ≤ Real.log Y) hq hQY hp
  refine ⟨hy,(pow_le_pow_right₀ hl (show 44 ≤ 1000000 by decide)).trans hq,hQY,
    (pow_le_pow_right₀ hl (show 16 ≤ 440000 by decide)).trans hN,Paths.dyadic_upper hQ hu,?_,?_⟩
  · have hle : 16 * Real.log Q ≤ ((dyadicPrimes Q).card : ℝ) := by
      calc
        _ ≤ Real.log Y * Real.log Y :=
          mul_le_mul hy (Real.log_le_log (by linarith) hQY) (Real.log_nonneg hQ1)
            (zero_le_one.trans hl)
        _ ≤ _ := by
          rw [← sq]
          exact (pow_le_pow_right₀ hl (show 2 ≤ 440000 by decide)).trans hN
    have hq' := (div_le_iff₀ (Real.log_pos (by linarith : 1 < Q))).mp hp
    linarith only [hq',mul_le_mul_of_nonneg_left hle
      (Nat.cast_nonneg (α := ℝ) (dyadicPrimes Q).card)]
  have hcard : (dyadicPrimes Q).card ≤ ⌈2*Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans
    ((Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*Q)).le.trans (by linarith))

/-- Apply a large-N assertion uniformly over every admissible dyadic interval. -/
theorem eventually_counts (hGRH : DirichletLNonvanishingRightOfHalf)
    {A : ℝ → Prop} (ha : ∀ᶠ N : ℝ in atTop, A N) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      A (dyadicPrimes Q).card := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_scale hGRH, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop n)] with Y hs hy
  exact fun Q hQ hu => hn _ (hy.trans (hs Q hQ hu).log_n)

end
end ArrayChowla.Lift
end
