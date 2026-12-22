import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Entropy.Weighted
/-! # Finite weighted estimates for message selection

All weights are real and may vanish. The posterior is zero at a position
with zero total incidence weight.
-/

noncomputable section
noncomputable section

open Finset
namespace ArrayChowla.Entropy

variable {D : Type*} [Fintype D]

/-- Minimize a nonnegative potential with a linear penalty for retaining rows.
One subset controls the total cost and the sum of one-row improvements. -/
theorem select_rows [DecidableEq D] (Φ : Finset D → ℝ) (c : D → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hc : ∀ d, 0 ≤ c d) (hΦ : ∀ G, 0 ≤ Φ G)
    (hzero : (∑ d, c d) = 0 → Φ ∅ = 0) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      θ * (∑ d, (Φ G - Φ (insert d G))) ≤ Φ ∅ := by
  by_cases h : Φ ∅ = 0
  · refine ⟨∅, ?_, ?_⟩
    · rw [sum_empty]
      exact mul_nonneg hθ.le (sum_nonneg fun d _ => hc d)
    · rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos hθ.le (sum_nonpos fun d _ => sub_nonpos.mpr (hΦ _))
  have h0 : 0 < Φ ∅ := lt_of_le_of_ne (hΦ _) (Ne.symm h)
  have hK : 0 < ∑ d, c d := lt_of_le_of_ne (sum_nonneg fun d _ => hc d)
    (Ne.symm fun hz => h (hzero hz))
  let F (G : Finset D) := θ * (∑ d, c d) * Φ G + Φ ∅ * ∑ d ∈ G, c d
  obtain ⟨G, _, hmin⟩ := exists_min_image univ F univ_nonempty
  have hmin' : ∀ T, F G ≤ F T := fun T => hmin T (mem_univ T)
  refine ⟨G, ?_, ?_⟩
  · have he := hmin' ∅
    simp only [F, sum_empty, mul_zero, add_zero] at he
    apply le_of_mul_le_mul_left _ h0
    rw [mul_comm (Φ ∅) (θ * _)]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (mul_pos hθ hK).le (hΦ G))) he
  · have hstep (d : D) :
        θ * (∑ j, c j) * (Φ G - Φ (insert d G)) ≤ Φ ∅ * c d := by
      by_cases hd : d ∈ G
      · rw [insert_eq_of_mem hd, sub_self, mul_zero]
        exact mul_nonneg h0.le (hc d)
      have hi := hmin' (insert d G)
      simp only [F, sum_insert hd, mul_add] at hi
      rw [mul_sub]
      linarith only [hi]
    have hs := sum_le_sum (s := univ) (fun d _ => hstep d)
    rw [← mul_sum, ← mul_sum] at hs
    apply le_of_mul_le_mul_right _ hK
    rw [mul_right_comm]
    exact hs

/-- Total incidence mass at one position. -/
def rowMass (w : D → ℝ) : ℝ := ∑ d, w d

/-- Row posterior at one position. -/
def post (w : D → ℝ) (d : D) : ℝ := w d / rowMass w

/-- Average of the predictions at a position. -/
def blend (w a : D → ℝ) : ℝ := ∑ d, post w d * a d

variable {w : D → ℝ}

theorem rowMass_nonneg (hw : ∀ d, 0 ≤ w d) : 0 ≤ rowMass w :=
  sum_nonneg fun d _ => hw d

theorem post_nonneg (hw : ∀ d, 0 ≤ w d) (d : D) : 0 ≤ post w d :=
  div_nonneg (hw d) (rowMass_nonneg hw)

theorem rowMass_mul_post (hw : ∀ d, 0 ≤ w d) (d : D) :
    rowMass w * post w d = w d := by
  unfold post
  by_cases h : rowMass w = 0
  · have hd := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp h d (mem_univ _)
    rw [h, zero_mul, hd]
  · exact mul_div_cancel₀ _ h

theorem sum_post_le_one (w : D → ℝ) : (∑ d, post w d) ≤ 1 := by
  unfold post
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  change rowMass w / rowMass w ≤ 1
  by_cases h : rowMass w = 0
  · simp [h]
  · rw [div_self h]

theorem rowMass_mul_blend (hw : ∀ d, 0 ≤ w d) (a : D → ℝ) :
    rowMass w * blend w a = ∑ d, w d * a d := by
  simp only [blend, mul_sum, ← mul_assoc, rowMass_mul_post hw]

theorem abs_blend_le_one (hw : ∀ d, 0 ≤ w d) {a : D → ℝ} (ha : ∀ d, |a d| ≤ 1) :
    |blend w a| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := post w) ?_).trans (sum_post_le_one w))
  intro d _
  rw [abs_mul, abs_of_nonneg (post_nonneg hw d)]
  exact mul_le_of_le_one_right (post_nonneg hw d) (ha d)

theorem rowMass_mul_blend_sq_le (hw : ∀ d, 0 ≤ w d) (a : D → ℝ) (y : ℝ) :
    rowMass w * (y - blend w a)^2 ≤ ∑ d, w d * (y - a d)^2 := by
  let z := blend w a
  have hz : (∑ d, w d * (z - a d)) = 0 := by
    rw [show (∑ d, w d * (z - a d)) = (∑ d, w d) * z - ∑ d, w d * a d by
      simp only [mul_sub, sum_sub_distrib, sum_mul]]
    exact sub_eq_zero.mpr (rowMass_mul_blend hw a)
  calc
    _ = ∑ d, (w d * (y - z)^2 + 2 * (y - z) * (w d * (z - a d))) := by
      rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, ← sum_mul]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun d _ => ?_
      linarith only [mul_nonneg (hw d) (sq_nonneg (z - a d))]

/-- Pair expansion with a single power of the position mass. -/
theorem rowMass_mul_blend_sub_sq (hw : ∀ d, 0 ≤ w d) (a b : D → ℝ) :
    rowMass w * (blend w a - blend w b)^2 =
      ∑ d, ∑ d', w d * post w d' * ((a d - b d) * (a d' - b d')) := by
  have hs : blend w a - blend w b = blend w (fun d => a d - b d) := by
    simp only [blend, mul_sub, sum_sub_distrib]
  rw [hs, sq, ← mul_assoc, rowMass_mul_blend hw, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [blend, mul_sum]
  exact sum_congr rfl fun d' _ => by ring

/-- Weighted Euclidean triangle inequality with no loss on either input. -/
theorem sqrt_weighted_triangle {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (x y z : ι → ℝ) :
    √(∑ i, p i * (x i - z i)^2) ≤
      √(∑ i, p i * (x i - y i)^2) + √(∑ i, p i * (y i - z i)^2) := by
  let f i := p i * (x i - y i)^2
  let g i := p i * (y i - z i)^2
  let r i := p i * ((x i - y i) * (y i - z i))
  have hf : ∀ i ∈ (univ : Finset ι), 0 ≤ f i := fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hg : ∀ i ∈ (univ : Finset ι), 0 ≤ g i := fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := r) hf hg
    (fun i _ => le_of_eq (by unfold r f g; ring))
  have h := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul (sum_nonneg hf)] at h
  change _ ≤ √(∑ i, f i) + √(∑ i, g i)
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (sum_nonneg hf),
    Real.sq_sqrt (sum_nonneg hg)]
  calc
    _ = (∑ i, f i) + 2 * (∑ i, r i) + ∑ i, g i := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f r g
      ring
    _ ≤ _ := by linarith only [h]

end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Variance
/-! # Summing the information estimates over incidences

We prove the quadratic estimate by testing against a nonnegative scalar.
This gives the square root in the off-diagonal bound even for zero total
information, without dividing by any conditional probability.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

variable {B D V Ω : Type*} [Fintype D] [Fintype Ω] [Fintype V] [Fintype B]

/-- Weighted mass of all incidences. Public labels have unnormalized
conditional weights, so their probability is the sum over their fibre. -/
def totalWeight (p : B → Ω → ℝ) (w : B → V → D → ℝ) : ℝ :=
  ∑ b, ∑ v, rowMass (w b v) * ∑ i, p b i

/-- Integrated squared error of a single prediction per position. -/
def mse (p : B → Ω → ℝ) (w : B → V → D → ℝ) (x y : B → V → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ i, p b i * rowMass (w b v) * (x b v i - y b v i)^2

/-- Integrated squared error before averaging the predictions of incident rows. -/
def rowMse (p : B → Ω → ℝ) (w : B → V → D → ℝ) (x : B → V → Ω → ℝ)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ i, p b i * ∑ d, w b v d * (x b v i - a b v d i)^2

/-- Posterior average, at each public label, position and sample. -/
def predict (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) (b : B) (v : V) (i : Ω) : ℝ :=
  blend (w b v) fun d => a b v d i

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}

theorem mse_triangle (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (x y z : B → V → Ω → ℝ) :
    √(mse p w x z) ≤ √(mse p w x y) + √(mse p w y z) := by
  let u (s : B × V × Ω) := p s.1 s.2.2 * rowMass (w s.1 s.2.1)
  have hu (s : B × V × Ω) : 0 ≤ u s := mul_nonneg (hp _ _) (rowMass_nonneg (hw _ _))
  simpa only [u, Fintype.sum_prod_type, mse] using
    (sqrt_weighted_triangle hu (fun s => x s.1 s.2.1 s.2.2) (fun s => y s.1 s.2.1 s.2.2)
      (fun s => z s.1 s.2.1 s.2.2))

theorem mse_predict_le (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (x : B → V → Ω → ℝ) (a : B → V → D → Ω → ℝ) :
    mse p w x (predict w a) ≤ rowMse p w x a := by
  refine sum_le_sum fun b _ => sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rowMass_mul_blend_sq_le (hw b v) (fun d => a b v d i) (x b v i)) (hp b i)

omit [Fintype B] [Fintype V] in
private theorem row_product_expansion (p : Ω → ℝ) {w : D → ℝ}
    (hw : ∀ d, 0 ≤ w d) (a c : D → Ω → ℝ) (t : ℝ) :
    2*t * (∑ i, p i * rowMass w *
         (blend w (fun d => a d i) - blend w (fun d => c d i))^2) =
      ∑ d, ∑ e, w d * post w e * (2*t * ∑ i, p i * (a d i - c d i) * (a e i - c e i)) := by
  calc
    _ = ∑ i, ∑ d, ∑ e, w d * post w e *
        (2*t * (p i * (a d i - c d i) * (a e i - c e i))) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc (p i), rowMass_mul_blend_sub_sq hw]
      simp only [mul_sum]
      exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      simp only [mul_sum]

omit [Fintype B] [Fintype V] [Fintype Ω] in
theorem sum_pair_mass {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) :
    (∑ d, ∑ e, w d * post w e) = rowMass w := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  change (∑ e, rowMass w * post w e) = _
  simp only [rowMass_mul_post hw]
  rfl

/-- One ordered pair of rows. Only a distinct pair incurs an information
loss, and only a coincident pair incurs a posterior loss. -/
private theorem pair_bound [DecidableEq D] {w : V → D → ℝ} {β μ I σ τ : ℝ}
    (d e : D) (u : V → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v, post (w v) e ≤ β)
    (hμ : 0 ≤ μ) (hover : d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ)
    (hI : 0 ≤ I) (hτ : 0 ≤ τ)
    (hdiag : d = e → ∀ v, u v ≤ σ + τ)
    (hoff : d ≠ e → ∀ v, u v ≤ σ + 2*I) :
    (∑ v, w v d * post (w v) e * u v) ≤
      2 * (μ * I) + (if e = d then β*τ * ∑ v, w v d else 0) +
        σ * (∑ v, w v d * post (w v) e) := by
  let W := ∑ v, w v d * post (w v) e
  have hbound (s : ℝ) (hs : ∀ v, u v ≤ σ + s) :
      (∑ v, w v d * post (w v) e * u v) ≤ (σ + s) * W := by
    unfold W
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_comm (σ+s)]
    exact mul_le_mul_of_nonneg_left (hs v) (mul_nonneg (hw _ _) (post_nonneg (hw _) _))
  by_cases h : d = e
  · rw [ite_eq_left h.symm]
    have hW : W ≤ β * ∑ v, w v d := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [mul_comm β]
      exact mul_le_mul_of_nonneg_left (hβ v) (hw v d)
    apply le_trans (hbound τ (hdiag h))
    unfold W at *
    linarith only [mul_le_mul_of_nonneg_left hW hτ, mul_nonneg hμ hI]
  · rw [ite_eq_right (Ne.symm h), add_zero]
    apply le_trans (hbound (2*I) (hoff h))
    unfold W
    linarith only [mul_le_mul_of_nonneg_right (hover h) hI]

private theorem sum_pairs_bound {w : V → D → ℝ} {μ : D → ℝ} {I : D → D → ℝ}
    {β σ τ : ℝ} (u : V → D → D → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v e, post (w v) e ≤ β)
    (hμ : ∀ d, 0 ≤ μ d)
    (hover : ∀ d e, d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ d)
    (hI : ∀ d e, 0 ≤ I d e) (hτ : 0 ≤ τ)
    (hdiag : ∀ v d, u v d d ≤ σ + τ)
    (hoff : ∀ d e, d ≠ e → ∀ v, u v d e ≤ σ + 2*I d e) :
    (∑ v, ∑ d, ∑ e, w v d * post (w v) e * u v d e) ≤
      2 * (∑ d, ∑ e, μ d * I d e) + (σ + β*τ) * (∑ v, rowMass (w v)) := by
  classical
  have hs (d e : D) := pair_bound d e (fun v => u v d e)
    hw (fun v => hβ v e) (hμ d) (hover d e) (hI d e) hτ
    (fun h v => by subst e; exact hdiag v d) (hoff d e)
  have hswap (f : V → D → D → ℝ) :
      (∑ v, ∑ d, ∑ e, f v d e) = ∑ d, ∑ e, ∑ v, f v d e := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  have hM : (∑ d, ∑ e, ∑ v, w v d * post (w v) e) = ∑ v, rowMass (w v) := by
    rw [← hswap (fun v d e => w v d * post (w v) e)]
    exact sum_congr rfl fun v _ => sum_pair_mass (hw v)
  have hW : (∑ d, ∑ v, w v d) = ∑ v, rowMass (w v) := sum_comm
  rw [hswap (fun v d e => w v d * post (w v) e * u v d e)]
  refine le_trans (sum_le_sum fun d _ => sum_le_sum fun e _ => hs d e) ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  rw [hM, hW]
  exact le_of_eq (by ring)

private theorem local_bound {p : Ω → ℝ} {w : V → D → ℝ} {a c : V → D → Ω → ℝ}
    {μ : D → ℝ} {I : D → D → ℝ} {β t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v e, post (w v) e ≤ β)
    (hμ : ∀ d, 0 ≤ μ d)
    (hover : ∀ d e, d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ d)
    (hI : ∀ d e, 0 ≤ I d e) (ht : 0 ≤ t)
    (hdiag : ∀ v d i, |a v d i - c v d i| ≤ 2)
    (hoff : ∀ d e, d ≠ e → ∀ v,
      2*t * (∑ i, p i * (a v d i - c v d i) * (a v e i - c v e i)) ≤
        4*t^2 * (∑ i, p i) + 2*I d e) :
    2*t * (∑ v, ∑ i, p i * rowMass (w v) *
      (blend (w v) (fun d => a v d i) - blend (w v) (fun d => c v d i))^2) ≤
        2 * (∑ d, ∑ e, μ d * I d e) +
          (4*t^2 + 8*t*β) * (∑ v, rowMass (w v) * ∑ i, p i) := by
  let u (v : V) (d e : D) := 2*t * ∑ i, p i * (a v d i - c v d i) * (a v e i - c v e i)
  have hm : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => hp i
  have hD (v : V) (d : D) : u v d d ≤ 4*t^2 * (∑ i, p i) + 8*t * ∑ i, p i := by
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hm))
    unfold u
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hs : (a v d i - c v d i)^2 ≤ 2^2 :=
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdiag v d i) 2
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ht (hp i))]
  rw [mul_sum]
  calc
    _ = ∑ v, ∑ d, ∑ e, w v d * post (w v) e * u v d e :=
      sum_congr rfl fun v _ => row_product_expansion p (hw v) (a v) (c v) t
    _ ≤ _ := by
      refine le_trans (sum_pairs_bound u hw hβ hμ hover hI
        (mul_nonneg (by positivity) hm) hD hoff) ?_
      rw [← sum_mul]
      exact le_of_eq (by ring)

/-- Optimizing the auxiliary scalar yields a variance bound with a
square-root information term. Taking one more root gives the error bound. -/
private theorem sqrt_variance_bound {E β J : ℝ} (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t * E ≤ 2*J + (4*t^2 + 8*t*β)) :
    √E ≤ 2 * √β + √(√(8*J)) := by
  have hvar : E ≤ 4*β + √(8*J) := by
    by_cases hm : E ≤ 4*β
    · exact hm.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have ht := h ((E - 4*β) / 4) (div_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (by norm_num))
    have hs : (E - 4*β)^2 ≤ 8*J := by linarith only [ht]
    linarith only [Real.le_sqrt_of_sq_le hs]
  rw [Real.sqrt_le_left (by positivity), add_sq, mul_pow, Real.sq_sqrt hβ,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith only [hvar, mul_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg (√(8*J)))]

/-- A contraction from the conditional covariance bounds. No independence of the
messages or of the target is required. -/
theorem contraction_of_pairs {x : B → V → Ω → ℝ} {a c : B → V → D → Ω → ℝ}
    {μ : B → D → ℝ} {I : B → D → D → ℝ} {β J : ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : totalWeight p w ≤ 1) (hb : 0 ≤ β)
    (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hI : ∀ b d e, 0 ≤ I b d e)
    (hJ : (∑ b, ∑ d, ∑ e, μ b d * I b d e) ≤ J)
    (hdiag : ∀ b v d i, |a b v d i - c b v d i| ≤ 2)
    (hoff : ∀ b d e, d ≠ e → ∀ v t, 0 ≤ t →
        2*t * (∑ i, p b i * (a b v d i - c b v d i) * (a b v e i - c b v e i)) ≤
          4*t^2 * (∑ i, p b i) + 2*I b d e) :
    √(mse p w x (predict w c)) ≤ √(rowMse p w x a) + 2*√β + √(√(8*J)) := by
  rw [add_assoc]
  refine le_trans (mse_triangle hp hw x (predict w a) (predict w c))
    (add_le_add (Real.sqrt_le_sqrt (mse_predict_le hp hw x a)) (sqrt_variance_bound hb ?_))
  intro t ht
  unfold mse predict
  rw [mul_sum]
  have hl (b : B) := local_bound (hp b) (hw b) (hβ b) (hμ b) (hover b) (hI b) ht
    (hdiag b) (fun d e h v => hoff b d e h v t ht)
  refine le_trans (sum_le_sum fun b _ => hl b) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num))
    (mul_le_of_le_one_right (by positivity) hmass)

end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Residual
/-! # Root mean square bounds with an unresolved conditional variance -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

/-- The same nonnegative variance on both sides can only reduce a positive
difference of root mean square errors. -/
theorem sqrt_add_residual {a b r δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) (h : √a ≤ √b + δ) : √(a + r) ≤ √(b + r) + δ := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ha, add_sq, Real.sq_sqrt hb] at hs
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (add_nonneg hb hr)]
  have hsr := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := b) hr)
  linarith only [hs, mul_le_mul_of_nonneg_right hsr hδ]

variable {B D V Ω : Type*} [Fintype B] [Fintype D] [Fintype V] [Fintype Ω]

/-- If a target varies on the fibres of the message label, adding its
within-fibre variance preserves the estimate with coefficient one. -/
theorem transfer_residual_bound {p : B → Ω → ℝ} {w : B → V → D → ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    {a : B → V → D → Ω → ℝ} {z : B → V → Ω → ℝ} {δ r : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse p w y z) ≤ √(rowMse p w y a) + δ) (y : B → V → Ω → ℝ) :
    √(mse p w y z + r) ≤ √(rowMse p w y a + r) + δ := by
  refine sqrt_add_residual ?_ ?_ hr hδ (h y)
  · exact sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp b i) (rowMass_nonneg (hw b v))) (sq_nonneg _)
  · exact sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
      mul_nonneg (hp b i) (sum_nonneg fun d _ => mul_nonneg (hw b v d) (sq_nonneg _))

end ArrayChowla.Entropy
end
end

-- Chowla.Ascent.RMS
/-! # Averaging conditional root mean square bounds -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Entropy
namespace ArrayChowla.Ascent

theorem weighted_rms {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E) :
    √(∑ i, p i * x i) ≤ K * √(∑ i, p i * y i) + E := by
  have htri := sqrt_weighted_triangle hp (fun i => K * √(y i)) (fun _ => 0) (fun _ => -E)
  simp only [sub_neg_eq_add, sub_zero, zero_add, mul_pow, Real.sq_sqrt (hy _)] at htri
  have h₁ : (∑ i, p i * (K^2 * y i)) = K^2 * ∑ i, p i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h₁, ← sum_mul, hn, one_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK,
    Real.sqrt_sq hE] at htri
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hp i))) htri
  exact (Real.sq_sqrt (hx i)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2)

theorem sqrt_add_four {x R : ℝ} (hx : 0 ≤ x) :
    √(x + 4 * √R) ≤ √x + 2 * √(√R) := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx,
    mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith [show 0 ≤ 2 * √x * (2 * √(√R)) by positivity]

theorem weighted_rms_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E c R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E)
    (hc : 0 ≤ c) (havg : (∑ i, p i * y i) ≤ c + 4 * √R) :
    √(∑ i, p i * x i) ≤ K * (√c + 2 * √(√R)) + E :=
  (weighted_rms hp hn hx hy hK hE h).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt havg).trans
      (sqrt_add_four hc)) hK) le_rfl)

end ArrayChowla.Ascent
end
end

-- Chowla.Erase.CRT
/-! # Independent residues of a complete period

The explicit map from a complete interval to the product of residue spaces
lets us use the ordinary counting measure on both sides.
-/

noncomputable section
open Finset
namespace ArrayChowla.Erase

/-- Product of the primes in the given set. -/
def modulus (S : Finset ℕ) := ∏ p ∈ S, p

variable {S : Finset ℕ}

lemma modulus_pos (hp : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero))

lemma dvd_modulus {p : ℕ} (h : p ∈ S) : p ∣ modulus S :=
  Finset.dvd_prod_of_mem (fun n => n) h

/-- The residue vector, indexed by membership in the prime set. -/
def residues (hp : ∀ p ∈ S, Nat.Prime p) (x : Fin (modulus S)) (p : S) : Fin p.val :=
  ⟨x.val % p.val, Nat.mod_lt _ (hp _ p.property).pos⟩

theorem residues_bijective (hp : ∀ p ∈ S, Nat.Prime p) :
    Function.Bijective (residues hp) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro y
    let a : ℕ → ℕ := fun p => if h : p ∈ S then (y ⟨p,h⟩).val else 0
    have hn : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).ne_zero
    have hc : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne
    let z := Nat.chineseRemainderOfFinset a id S hn hc
    refine ⟨⟨z.val, Nat.chineseRemainderOfFinset_lt_prod a id hn hc⟩, ?_⟩
    funext p
    apply Fin.ext
    have he : z.val % p.val = a p.val % p.val := z.property p.val p.property
    change z.val % p.val = (y p).val
    rw [he]
    simp only [a, dite_eq_left p.property, Nat.mod_eq_of_lt (y p).isLt]
  · rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact (prod_coe_sort S (fun n => n)).symm

/-- The complete-period sum of a product factors exactly. -/
theorem sum_prod_residues {R : Type*} [CommSemiring R]
    (hp : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ → R) :
    (∑ z ∈ range (modulus S), ∏ p ∈ S, f p (z % p)) =
      ∏ p ∈ S, ∑ r ∈ range p, f p r := by
  let g (p : S) (r : Fin p.val) := f p.val r.val
  calc
    _ = ∑ z : Fin (modulus S), ∏ p ∈ S, f p (z.val % p) :=
      (Fin.sum_univ_eq_sum_range (fun z => ∏ p ∈ S, f p (z % p)) _).symm
    _ = ∑ y : ((p : S) → Fin p.val), ∏ p : S, g p (y p) := by
      refine Fintype.sum_bijective _ (residues_bijective hp) _ _ ?_
      exact fun z => (prod_coe_sort S (fun p => f p (z.val % p))).symm
    _ = ∏ p : S, ∑ r : Fin p.val, g p r := (Fintype.prod_sum g).symm
    _ = ∏ p : S, ∑ r ∈ range p.val, f p.val r :=
      prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (f p.val) p.val
    _ = _ := prod_coe_sort S (fun p => ∑ r ∈ range p, f p r)

end ArrayChowla.Erase
end

-- Chowla.Erase.Concentration
/-! # A finite maximal inequality on a product of prime residue spaces

We use exponential moments at a small real parameter. Independence follows
from the explicit residue bijection. The only cost for choosing an array
after seeing all the residues is logarithmic in the dictionary size.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
namespace ArrayChowla.Erase

variable {S : Finset ℕ} {t : ℝ}

lemma exp_le_quadratic (ht : |t| ≤ 1 / 3) {x : ℝ} (hx : |x| ≤ 3) :
    exp (t * x) ≤ 1 + t * x + 9 * t ^ 2 := by
  have h : |t * x| ≤ 3 * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg t)
  have hs : |t * x| ^ 2 ≤ (3 * |t|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h _
  rw [sq_abs, mul_pow (3 : ℝ), sq_abs] at hs
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |t * x| ≤ 1 by linarith))).2
  linarith

lemma sum_exp_centered {p : ℕ} {f : ℕ → ℝ} (ht : |t| ≤ 1 / 3)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ 3) :
    ∑ r ∈ range p, exp (t * f r) ≤ p * exp (9 * t ^ 2) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t * f r + 9 * t ^ 2) :=
      sum_le_sum fun r hr => exp_le_quadratic ht (hb r hr)
    _ = p * (9 * t ^ 2 + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

/-- The real moment estimate for independent, centered, bounded tests. -/
lemma sum_exp_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (9 * t ^ 2) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => sum_exp_centered ht (h0 p h) fun r _ => hb p h r)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, modulus, Nat.cast_prod]

/-- A two-sided exponential moment. -/
def twoSided (t x : ℝ) := exp (t*x) + exp (-t*x)

lemma twoSided_nonneg (t x : ℝ) : 0 ≤ twoSided t x :=
  (add_nonneg) (Real.exp_pos _).le (Real.exp_pos _).le

lemma exp_abs_le (t x : ℝ) : exp (t * |x|) ≤ twoSided t x := by
  unfold twoSided
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma exp_half_norm_le (ht : 0 ≤ t) (w : ℂ) :
    exp (t / 2 * ‖w‖) ≤ twoSided t w.re + twoSided t w.im := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rcases le_total |w.re| |w.im| with h|h
  · apply le_trans _ (le_add_of_nonneg_left (twoSided_nonneg t w.re))
    apply le_trans _ (exp_abs_le t w.im)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · apply le_trans _ (le_add_of_nonneg_right (twoSided_nonneg t w.im))
    apply le_trans _ (exp_abs_le t w.re)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht

lemma sum_twoSided_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := sum_exp_le hp (show |-t| ≤ 1 / 3 by rwa [abs_neg]) f hr h0 hb
  rw [neg_sq] at hn
  linarith only [hn, sum_exp_le hp ht f hr h0 hb]

lemma sum_exp_norm_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t / 2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  have hta : |t| ≤ 1 / 3 := by rwa [abs_of_nonneg ht]
  have hre := sum_twoSided_le hp hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
  have him := sum_twoSided_le hp hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Maximum over the test dictionary. -/
def maximum (x : D → ℂ) := univ.sup' univ_nonempty (fun d => ‖x d‖)

lemma norm_le_maximum (x : D → ℂ) (d : D) : ‖x d‖ ≤ maximum x :=
  Finset.le_sup' (fun i => ‖x i‖) (mem_univ d)

lemma maximum_nonneg (x : D → ℂ) : 0 ≤ maximum x := by
  obtain ⟨d⟩ := ‹Nonempty D›
  exact (norm_nonneg _).trans (norm_le_maximum x d)

lemma exp_maximum_le (t : ℝ) (x : D → ℂ) :
    exp (t * maximum x) ≤ ∑ d, exp (t * ‖x d‖) := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  rw [maximum, he]
  exact single_le_sum (f := fun i => exp (t * ‖x i‖)) (fun _ _ => (Real.exp_pos _).le) hd

lemma maximum_div_nat (x : D → ℂ) (m : ℕ) :
    maximum (fun d => x d / (m : ℂ)) = maximum x / m := by
  obtain ⟨d, _, hd⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  have hd' : maximum x = ‖x d‖ := hd
  obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d / (m : ℂ)‖)
  apply le_antisymm
  · rw [maximum, he, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_maximum x e) (Nat.cast_nonneg _)
  · have hh := norm_le_maximum (fun i => x i / (m : ℂ)) d
    rw [norm_div, Complex.norm_natCast] at hh
    rwa [hd']

lemma sum_le_of_exp_sum_le {n : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : ∑ z ∈ range n, exp (f z) ≤ n * exp a) :
    ∑ z ∈ range n, f z ≤ n * a := by
  have he : (∑ z ∈ range n, (f z - a + 1)) ≤ n := by
    calc
      _ ≤ ∑ z ∈ range n, exp (f z - a) := sum_le_sum fun z _ => Real.add_one_le_exp _
      _ = (∑ z ∈ range n, exp (f z)) / exp a := by simp only [Real.exp_sub, sum_div]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr h
  rw [sum_add_distrib, sum_sub_distrib] at he
  simp only [sum_const, card_range, nsmul_eq_mul] at he
  linarith

/-- An explicit bound at fixed prime set and dictionary size. -/
def price (m d : ℕ) (t : ℝ) := 18 * t + 2 * (log (4 * (d : ℝ)) / m) / t

/-- Complete-period maximal inequality with arbitrary centered single-prime terms. -/
theorem max_bound (hp : ∀ p ∈ S, Nat.Prime p) (hs : S.Nonempty)
    (ht : 0 < t) (ht' : t ≤ 1 / 3)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S),
      maximum (fun d => (∑ p ∈ S, f d p z) / (S.card : ℂ))) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE :
      (∑ z ∈ range (modulus S), exp (t / 2 * maximum (X z))) ≤
        (modulus S : ℝ) * exp (log (4 * Fintype.card D) + S.card * (9 * t ^ 2)) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t / 2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      sum_exp_norm_le hp ht.le ht' (f d) (hr d) (h0 d) (hb d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (fun d => X z d / (S.card : ℂ))) /
    (modulus S : ℝ) ≤ _
  simp_rw [maximum_div_nat]
  rw [← sum_div, price]
  field_simp
  linarith only [h]

end ArrayChowla.Erase
end
end

-- Chowla.Erase.Prime
/-! # Removing a divisibility condition

For each possible array evaluate the discrepancy between the weighted
and unweighted prime averages, sliding over the positions of one word.
The complete-period estimate is uniform over all entries of the dictionary.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Erase

/-- Prime divisor weight at the integer `z`. -/
def mark (p z : ℕ) : ℝ := if p ∣ z then (p : ℝ) else 0

lemma mark_nonneg (p z : ℕ) : 0 ≤ mark p z := by
  unfold mark
  split <;> positivity

lemma mark_mod (p z v : ℕ) : mark p (z % p + v) = mark p (z + v) := by
  simp only [mark, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- Exactly one residue is hit. -/
lemma sum_mark {p : ℕ} (hp : 0 < p) (v : ℕ) :
    ∑ z ∈ range p, mark p (z + v) = p := by
  let r := (p - v % p) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hd : p ∣ r + v := by
    rw [Nat.dvd_iff_mod_eq_zero, show r = (p - v % p) % p from rfl,
      Nat.mod_add_mod, ← Nat.add_mod_mod (p - v % p) v p,
      Nat.sub_add_cancel (Nat.mod_lt v hp).le, Nat.mod_self]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · simp [mark, hd]
  · intro z hz hne
    have hnd : ¬ p ∣ z + v := by
      intro hh
      have he : z + v ≡ r + v [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact hne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) he).eq_of_lt_of_lt
        (mem_range.mp hz) hr)
    simp [mark, hnd]

lemma sum_mark_comm {p : ℕ} (hp : 0 < p) (z : ℕ) :
    ∑ v ∈ range p, mark p (z + v) = p := by
  simpa only [Nat.add_comm z] using sum_mark hp z

/-- The contribution of one prime and a single row. -/
def row (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ v ∈ range P, ((mark p (z + v) : ℂ) - 1) * a v) / (P : ℂ)

lemma row_mod (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) :
    row P p a (z % p) = row P p a z := by simp only [row, mark_mod]

lemma row_sum (P : ℕ) {p : ℕ} (hp : 0 < p) (a : ℕ → ℂ) :
    ∑ z ∈ range p, row P p a z = 0 := by
  unfold row
  rw [← sum_div, sum_comm]
  suffices h : ∀ v : ℕ, (∑ z ∈ range p, ((mark p (z + v) : ℂ) - 1) * a v) = 0 by
    simp only [h, sum_const_zero, zero_div]
  intro v
  rw [← sum_mul, sum_sub_distrib, ← Complex.ofReal_sum, sum_mark hp]
  simp

lemma norm_row_le {P p : ℕ} (hP : 0 < P) (hl : P ≤ p) (hu : p ≤ 2 * P)
    {a : ℕ → ℂ} (ha : ∀ v ∈ range P, ‖a v‖ ≤ 1) (z : ℕ) :
    ‖row P p a z‖ ≤ 3 := by
  have hp : 0 < p := hP.trans_le hl
  have hpos : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [row, norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  have hh : (∑ v ∈ range P, mark p (z + v)) ≤ (p : ℝ) := by
    rw [← sum_mark_comm hp z]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => mark_nonneg _ _
  calc
    _ ≤ ∑ v ∈ range P, ‖((mark p (z+v) : ℂ) - 1) * a v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ v ∈ range P, (mark p (z+v) + 1) := by
      refine sum_le_sum fun v hv => ?_
      rw [norm_mul]
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (ha v hv))
      apply le_trans (norm_sub_le _ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mark_nonneg _ _), norm_one]
    _ ≤ _ := by
      have hu' : (p : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hu
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith

variable {D : Type*} [Fintype D] [Nonempty D] {S : Finset ℕ} {P : ℕ}

/-- A deterministic dictionary, with rows indexed by primes and columns by positions. -/
def Bounded (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : Prop :=
  ∀ d p, p ∈ S → ∀ v ∈ range P, ‖A d p v‖ ≤ 1

/-- The difference of the two normalized pairings. -/
def discrepancy (P : ℕ) (S : Finset ℕ) (A : ℕ → ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ p ∈ S, row P p (A p) z) / (S.card : ℂ)

/-- The largest absolute discrepancy after `z` has been revealed. -/
def worst (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) (z : ℕ) : ℝ :=
  maximum fun d => discrepancy P S (A d) z

lemma norm_discrepancy_le (A : D → ℕ → ℕ → ℂ) (d : D) (z : ℕ) :
    ‖discrepancy P S (A d) z‖ ≤ worst P S A z :=
  norm_le_maximum (fun i => discrepancy P S (A i) z) d

lemma worst_nonneg (A : D → ℕ → ℕ → ℂ) (z : ℕ) :
    0 ≤ worst P S A z := maximum_nonneg _

/-- The exact complete-period form of the prime deletion bound. -/
theorem period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), worst P S A z) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  max_bound hp hs ht ht' (fun d p => row P p (A d p))
    (fun d p _ z => row_mod P p (A d p) z)
    (fun d p h => row_sum P (hp p h).pos (A d p))
    (fun d p h => norm_row_le hP (hb p h).1 (hb p h).2 (hA d p h))

lemma discrepancy_eq_sub (A : ℕ → ℕ → ℂ) (z : ℕ) :
    discrepancy P S A z =
      (∑ p ∈ S, (∑ v ∈ range P, (mark p (z+v) : ℂ) * A p v) / (P : ℂ)) /
        (S.card : ℂ) -
      (∑ p ∈ S, (∑ v ∈ range P, A p v) / (P : ℂ)) / (S.card : ℂ) := by
  simp only [discrepancy, row, sub_mul, one_mul, sum_sub_distrib, sub_div]

lemma discrepancy_periodic (A : ℕ → ℕ → ℂ) :
    Function.Periodic (discrepancy P S A) (modulus S) := by
  intro z
  unfold discrepancy
  refine congrArg (fun w : ℂ => w / (S.card : ℂ)) (sum_congr rfl fun p hp => ?_)
  rw [← row_mod P p (A p) (z + modulus S), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_modulus hp), Nat.add_zero, Nat.mod_mod, row_mod]

lemma worst_periodic (A : D → ℕ → ℕ → ℂ) :
    Function.Periodic (worst P S A) (modulus S) := by
  intro z
  exact congrArg maximum (funext fun d => discrepancy_periodic (P := P) (S := S) (A d) z)

/-- Exact bound for a test selected separately at each residue. -/
theorem adaptive_period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), ‖discrepancy P S (A (which z)) z‖) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  (div_le_div_of_nonneg_right (sum_le_sum (fun z _ => norm_discrepancy_le A (which z) z))
    (Nat.cast_nonneg _)).trans (period_bound hP hp hs hb hA ht ht')

end ArrayChowla.Erase
end
end

-- Chowla.Gram.Exponential
/-! # A maximal inequality with individual first moments

The first moments are used together with a common bound to control
quadratic terms. This remains effective when a single prime usually
does not put a point in the block at all.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)

namespace ArrayChowla.Gram
open Erase

variable {S : Finset ℕ} {t A : ℝ} {b : ℕ → ℝ}

private lemma exp_le (ht : |t| * A ≤ 1) {x : ℝ} (hx : |x| ≤ A) :
    exp (t*x) ≤ 1 + t*x + t^2*A*|x| := by
  have htx : |t*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ht
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htx)).2
  have hs : |t*x|^2 ≤ t^2*A*|x| := by
    rw [abs_mul,mul_pow,sq_abs, mul_assoc (t^2)]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (sq_nonneg t)
  rw [sq_abs] at hs
  linarith only [hh,hs]

private lemma exp_single {p : ℕ} {f : ℕ → ℝ} {B : ℝ} (ht : |t| * A ≤ 1) (ha : 0 ≤ A)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ A)
    (hm : ∑ r ∈ range p, |f r| ≤ p*B) :
    ∑ r ∈ range p, exp (t*f r) ≤ p * exp (t^2*A*B) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t*f r + t^2*A*|f r|) :=
      sum_le_sum fun r hr => exp_le ht (hb r hr)
    _ ≤ p * (t^2*A*B + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ t^2*A by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

private lemma exp_real (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p*b p) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (t^2*A*b p) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => exp_single ht ha (h0 p h) (fun r _ => hb p h r) (hm p h))
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, modulus, Nat.cast_prod]

private lemma exp_two (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p*b p) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := exp_real hp ha (show |-t| * A ≤ 1 by rwa [abs_neg]) f hr h0 hb hm
  rw [neg_sq] at hn
  linarith only [hn, exp_real hp ha ht f hr h0 hb hm]

private lemma exp_norm (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 ≤ t) (ht' : t*A ≤ 1)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, ‖f p z‖ ≤ p*b p) :
    (∑ z ∈ range (modulus S), exp (t/2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  have hta : |t| * A ≤ 1 := by rwa [abs_of_nonneg ht]
  have hre := exp_two hp ha hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_re_le_norm (f p z)).trans (hm p h))
  have him := exp_two hp ha hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_im_le_norm (f p z)).trans (hm p h))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- A logarithmic maximal bound for complete periods of centered prime sums.
Here A is a pointwise bound for each prime, b p its mean absolute bound. -/
theorem maximal (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 < t) (ht' : t*A ≤ 1)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ A)
    (hm : ∀ d p, p ∈ S → ∑ z ∈ range p, ‖f d p z‖ ≤ p*b p) :
    (∑ z ∈ range (modulus S), maximum (fun d => ∑ p ∈ S, f d p z)) / (modulus S : ℝ) ≤
      2*log (4*(Fintype.card D:ℝ))/t + 2*t*A*∑ p ∈ S, b p := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE : (∑ z ∈ range (modulus S), exp (t/2 * maximum (X z))) ≤
      (modulus S : ℝ) * exp (log (4 * Fintype.card D) + t^2*A*∑ p ∈ S, b p) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t/2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      exp_norm hp ha ht.le ht' (f d) (hr d) (h0 d) (hb d) (hm d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (X z)) / (modulus S : ℝ) ≤ _
  field_simp
  linarith only [h]

end ArrayChowla.Gram
end
end

-- Chowla.Swap.Division
/-! # Counting divisibility slices of positive prefixes -/

noncomputable section

open Finset
namespace ArrayChowla.Swap

/-- Sum on a divisibility slice after division by the divisor. -/
lemma sum_dvd_div (N d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then f ((i + 1) / d) else 0) =
      ∑ i ∈ range (N / d), f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hd : d ∣ N + 1
    · rw [ite_eq_left hd, Nat.succ_div_of_dvd hd, sum_range_succ]
    · rw [ite_eq_right hd, Nat.succ_div_of_not_dvd hd, add_zero]

/-- The exact count on an initial segment, with the natural quotient on the right. -/
lemma sum_dvd (N d : ℕ) :
    (∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  simpa using sum_dvd_div N d (fun _ => 1)

/-- A pair of distinct prime labels singles out multiples of their product. -/
lemma sum_dvd_pair (N : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∑ i ∈ range N, (if p ∣ i + 1 then (1 : ℝ) else 0) *
      (if q ∣ i + 1 then (1 : ℝ) else 0)) = ((N / (p * q) : ℕ) : ℝ) := by
  rw [← sum_dvd]
  refine sum_congr rfl fun i _ => ?_
  have hd : p * q ∣ i + 1 ↔ p ∣ i + 1 ∧ q ∣ i + 1 :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
      fun h => ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hpi : p ∣ i + 1 <;> by_cases hqi : q ∣ i + 1 <;> simp [hd, hpi, hqi]

end ArrayChowla.Swap
end

-- Chowla.LinearForms.Phase
/-! # Local phases and the normalization of interval Gowers norms

A unit phase on a subset suffices if its derivative is constant on each
family of parallel pairs in the subset. The phase need not extend to
a character of the ambient group.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace ArrayChowla.LinearForms

variable {G : Type*} [AddCommGroup G]

/-- Unit phases with constant increments along parallel pairs in Q. -/
structure IsFreimanPhase (Q : Finset G) (χ : G → ℂ) : Prop where
  unit : ∀ x ∈ Q, ‖χ x‖ = 1
  parallel : ∀ h x y, x ∈ Q → x + h ∈ Q → y ∈ Q → y + h ∈ Q →
    χ x * star (χ (x + h)) = χ y * star (χ (y + h))

private theorem unit_mul_star {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  change c * starRingEnd ℂ c = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- Pull back any character by a map preserving equal pair sums on Q. -/
theorem phase_of_pair_sums {A : Type*} [AddCommMonoid A]
    (Q : Finset G) (L : G → A)
    (hL : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q,
      x + y = z + w → L x + L y = L z + L w)
    (e : A → ℂ) (he : ∀ u v, e (u + v) = e u * e v) (hu : ∀ u, ‖e u‖ = 1) :
    IsFreimanPhase Q (fun x => e (L x)) := by
  refine ⟨fun x _ => hu _, ?_⟩
  intro h x y hx hxh hy hyh
  have heq : e (L x) * e (L (y + h)) = e (L y) * e (L (x + h)) := by
    rw [← he, ← he, hL x hx (y + h) hyh y hy (x + h) hxh (by abel)]
  calc
    _ = e (L x) * star (e (L (x + h))) * (e (L (y + h)) * star (e (L (y + h)))) := by
      rw [unit_mul_star (hu _), mul_one]
    _ = (e (L x) * e (L (y + h))) * (star (e (L (x + h))) * star (e (L (y + h)))) :=
      mul_mul_mul_comm _ _ _ _
    _ = e (L y) * star (e (L (y + h))) * (e (L (x + h)) * star (e (L (x + h)))) := by
      rw [heq]
      ring
    _ = _ := by rw [unit_mul_star (hu _), mul_one]

theorem IsFreimanPhase.derivative {Q : Finset G} {χ : G → ℂ}
    (hp : IsFreimanPhase Q χ) (h : G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ Q, x + h ∈ Q → χ x * star (χ (x + h)) = c := by
  by_cases he : ∃ x ∈ Q, x + h ∈ Q
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨χ y * star (χ (y + h)), ?_, fun x hx hxh => hp.parallel h x y hx hxh hy hyh⟩
    rw [norm_mul, norm_star, hp.unit _ hy, hp.unit _ hyh, mul_one]
  · exact ⟨1, by simp, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

variable [Fintype G]

/-- A supported function may be multiplied by a Freiman phase without
    changing its Gowers norm at any order at least two. -/
theorem gowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) (hf : ∀ x ∉ Q, f x = 0) :
    gowersNorm s (fun x => χ x * f x) = gowersNorm s f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hs
  apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _) (gowersNorm_nonneg (j + 1) _)
    (pow_ne_zero (j + 2) (by decide : (2 : ℕ) ≠ 0))).mp
  rw [gowersNorm_derivative, gowersNorm_derivative]
  apply Finset.expect_congr rfl
  intro h _
  obtain ⟨c, hc, hd⟩ := hp.derivative h
  have hder : multiplicativeDerivative (fun x => χ x * f x) h =
      fun x => c * multiplicativeDerivative f h x := by
    funext x
    simp only [multiplicativeDerivative, star_mul]
    by_cases hx : x ∈ Q
    · by_cases hxh : x + h ∈ Q
      · rw [← hd x hx hxh]
        ring
      · simp [hf _ hxh]
    · simp [hf _ hx]
  rw [hder, gowersNorm_const_mul, hc, one_mul]

variable [DecidableEq G]

theorem restrictedGowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) :
    restrictedGowersNorm s Q (fun x => χ x * f x) = restrictedGowersNorm s Q f := by
  have he : restrictTo Q (fun x => χ x * f x) = fun x => χ x * restrictTo Q f x := by
    funext x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  unfold restrictedGowersNorm
  rw [he, gowersNorm_mul_phase hs hp _ (by intro x hx; simp [restrictTo, hx])]

/-- The ambient norm of the zero extension is at most the relative norm. -/
theorem gowersNorm_le_restricted {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    gowersNorm s (restrictTo Q f) ≤ restrictedGowersNorm s Q f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · unfold restrictedGowersNorm
    apply (le_div_iff₀ (gowersNorm_restrict_one_pos j hQ)).mpr
    apply mul_le_of_le_one_right (gowersNorm_nonneg _ _)
    apply gowersNorm_le_one
    intro x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he, restrictedGowersNorm]

/-- The reverse comparison costs at most the reciprocal density of Q. -/
theorem density_mul_restricted_le {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    (Q.card : ℝ) / Fintype.card G * restrictedGowersNorm s Q f ≤
      gowersNorm s (restrictTo Q f) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · have hden := norm_expect_le_gowersNorm j (restrictTo Q (fun _ => 1))
    rw [norm_expect_restrict_one] at hden
    refine (mul_le_mul_of_nonneg_right hden (restrictedGowersNorm_nonneg j Q f)).trans_eq ?_
    rw [restrictedGowersNorm, mul_div_cancel₀ _ (gowersNorm_restrict_one_pos j hQ).ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he]

/-- A real-frequency wave, with frequency in radians. -/
noncomputable def wave (β : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((↑(β * n) : ℂ) * Complex.I)

theorem wave_add (β : ℝ) (m n : ℕ) : wave β (m + n) = wave β m * wave β n := by
  rw [wave, Nat.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem norm_wave (β : ℝ) (n : ℕ) : ‖wave β n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

section Window

variable {q a N : ℕ} [NeZero q]

/-- Pair sums on a window of length at most half the period lift to ℕ.
    The individual sums may lie beyond the first period. -/
theorem window_pair_sums {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) :
    ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, x + y = z + w →
      x.val + y.val = z.val + w.val := by
  have lift (u v : ZMod q) :
      u.val + v.val = (u + v).val ∨ u.val + v.val = (u + v).val + q := by
    rcases lt_or_ge (u.val + v.val) q with h | h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  intro x hx y hy z hz w hw he
  have hxy := lift x y
  rw [he] at hxy
  have hzw := lift z w
  have hx' := hQ x hx
  have hy' := hQ y hy
  have hz' := hQ z hz
  have hw' := hQ w hw
  omega

/-- Arbitrary real frequencies give Freiman phases on short windows.
    The frequency may be unrelated to q. -/
theorem phase_of_window {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) (β : ℝ) :
    IsFreimanPhase Q (fun x => wave β x.val) :=
  phase_of_pair_sums Q ZMod.val (window_pair_sums hq hQ) (wave β) (wave_add β) (norm_wave β)

theorem restrictedGowersNorm_wave {s : ℕ} (hs : 2 ≤ s) {Q : Finset (ZMod q)}
    (hq : 2 * N ≤ q) (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N)
    (β : ℝ) (f : ZMod q → ℂ) :
    restrictedGowersNorm s Q (fun x => wave β x.val * f x) = restrictedGowersNorm s Q f :=
  restrictedGowersNorm_mul_phase hs (phase_of_window hq hQ β) f

end Window

end ArrayChowla.LinearForms
end

-- Chowla.LinearForms.VonNeumann
/-! # Generalized von Neumann inequality by invariant directions

An unbounded distinguished function is tested against a product of bounded
functions on a finite abelian group. Each test function is invariant under
a family of translations giving arbitrary increments of the distinguished
argument. The other test functions need not be independent of one another.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace ArrayChowla.LinearForms

variable {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G]

/-- Jensen's inequality for powers of two, by repeated Cauchy–Schwarz. -/
private theorem mean_pow_two {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (𝔼 x, F x) ^ (2 ^ n) ≤ 𝔼 x, F x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg fun x _ => hF x) _) ih 2).trans
      (expect_square_le _)

/-- Bound the average of the lower Gowers norms of the derivatives. -/
theorem mean_derivative (n : ℕ) (f : G → ℂ) :
    (𝔼 h, gowersNorm (n + 1) (multiplicativeDerivative f h)) ≤
      gowersNorm (n + 2) f ^ 2 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (n + 1) (by decide : (2 : ℕ) ≠ 0))
    (sq_nonneg _)
  rw [← pow_mul, ← pow_succ', gowersNorm_derivative]
  exact mean_pow_two _ _ (fun _ => gowersNorm_nonneg _ _)

/-- Insert the translation average while keeping an invariant factor fixed. -/
theorem average_invariant (T : G →+ V) (B F : V → ℂ)
    (hi : ∀ x h, B (x + T h) = B x) :
    (𝔼 x, B x * F x) = 𝔼 x, B x * (𝔼 h, F (x + T h)) := by
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  conv_lhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, B x * F x)]
  apply Finset.expect_congr rfl
  intro h _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, hi]

/-- Eliminate one invariant factor and leave a uniform difference step. -/
theorem cauchy_invariant (T : G →+ V) (B F : V → ℂ)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * F x‖ ^ 2 ≤ 𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖ := by
  rw [average_invariant T B F hi]
  have hcs := finite_family_cauchy_schwarz B (fun h x => F (x + T h)) hB
  rw [one_pow, one_mul] at hcs
  refine hcs.trans_eq ?_
  conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖)]
  apply Finset.expect_congr rfl
  intro h _
  apply Fintype.expect_equiv (Equiv.subRight h)
  intro k
  congr 1
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, Equiv.subRight_apply, multiplicativeDerivative, map_sub]
  rw [show x + T h + (T k - T h) = x + T k by abel]

/-- A product tested against one invariant factor is bounded by the
    absolute mean of the distinguished function. -/
theorem norm_one (T : G →+ V) (L : V → G) (f : G → ℂ) (B : V → ℂ)
    (hL : ∀ x h, L (x + T h) = L x + h)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * f (L x)‖ ≤ gowersNorm 1 f := by
  rw [average_invariant T B (fun x => f (L x)) hi, gowersNorm_one]
  simp_rw [hL, expect_translate]
  rw [← Finset.expect_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun x _ => hB x))

omit [Fintype V] [Fintype G] in
/-- Differencing keeps the product structure and preserves all invariances
    of the remaining bounded factors. -/
theorem derivative_product {k : ℕ} (T : G →+ V) (L : V → G) (f : G → ℂ)
    (B : Fin k → V → ℂ) (hL : ∀ x h, L (x + T h) = L x + h) (h : G) (x : V) :
    multiplicativeDerivative (fun y => f (L y) * ∏ i, B i y) (T h) x =
      multiplicativeDerivative f h (L x) * ∏ i, multiplicativeDerivative (B i) (T h) x := by
  simp only [multiplicativeDerivative, hL, star_mul, Finset.prod_mul_distrib]
  rw [← starRingEnd_apply, map_prod]
  simp only [starRingEnd_apply]
  ring

/-- Generalized von Neumann bound over finite abelian groups.
    The factor indexed by i is invariant under its own translations.
    Each translation adds its parameter to the distinguished argument.
    The function f has no pointwise bound hypothesis. -/
theorem invariant_bound {k : ℕ} (hk : 0 < k) (L : V → G) (f : G → ℂ)
    (T : Fin k → G →+ V) (B : Fin k → V → ℂ)
    (hL : ∀ i x h, L (x + T i h) = L x + h)
    (hB : ∀ i x, ‖B i x‖ ≤ 1)
    (hi : ∀ i x h, B i (x + T i h) = B i x) :
    ‖𝔼 x, f (L x) * ∏ i, B i x‖ ≤ gowersNorm k f := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ n =>
    clear hk
    induction n generalizing f with
    | zero =>
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_comm (f _)]
      exact norm_one (T 0) L f (B 0) (hL 0) (hB 0) (hi 0)
    | succ n ih =>
      let C : Fin (n + 1) → V → ℂ := fun i => B i.succ
      let F : V → ℂ := fun x => f (L x) * ∏ i, C i x
      have he (x : V) : f (L x) * (∏ i, B i x) = B 0 x * F x := by
        rw [Fin.prod_univ_succ]
        exact mul_left_comm _ _ _
      simp only [he]
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (gowersNorm_nonneg _ _)
      refine (cauchy_invariant (T 0) (B 0) F (hB 0) (hi 0)).trans ?_
      refine le_trans ?_ (mean_derivative n f)
      apply Finset.expect_le_expect
      intro h _
      have hder := derivative_product (T 0) L f C (hL 0) h
      simp only [F, hder]
      apply ih (multiplicativeDerivative f h) (fun i => T i.succ)
        (fun i => multiplicativeDerivative (C i) (T 0 h)) (fun i => hL i.succ)
      · exact fun i => multiplicativeDerivative_norm_le_one (C i) (hB i.succ) (T 0 h)
      · intro i x t
        simp only [multiplicativeDerivative, C, hi,
          (add_right_comm) x (T i.succ t)]

/-- The special case of additive forms. It suffices that the distinguished
    map split along a subgroup of the kernel of each other form. -/
theorem additive_bound {k : ℕ} (hk : 0 < k) (L : V →+ G) (M : Fin k → V →+ G)
    (T : Fin k → G →+ V) (hL : ∀ i h, L (T i h) = h)
    (hM : ∀ i h, M i (T i h) = 0)
    (f : G → ℂ) (g : Fin k → G → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, f (L x) * ∏ i, g i (M i x)‖ ≤ gowersNorm k f := by
  apply invariant_bound hk L f T (fun i x => g i (M i x))
  · intro i x h
    rw [map_add, hL]
  · exact fun i x => hg i _
  · intro i x h
    rw [map_add, hM, add_zero]

/-- The Gowers bounds may be weakened to any higher order. -/
theorem gowersNorm_mono {k s : ℕ} (hk : 0 < k) (hks : k ≤ s) (f : G → ℂ) :
    gowersNorm k f ≤ gowersNorm s f := by
  induction s, hks using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    cases s with
    | zero => exact absurd hs (Nat.not_le_of_gt hk)
    | succ s => exact ih.trans (gowersNorm_le_succ s f)

end ArrayChowla.LinearForms
end

-- Chowla.LinearForms.Field
/-! # The two-variable generalized von Neumann inequality

The direction version works already over finite commutative rings. Over a
field the directions are supplied by the nonzero cross determinants.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace ArrayChowla.LinearForms

section Ring

variable {R : Type*} [CommRing R] [Fintype R]

/-- Each direction has value one under the distinguished form and zero
    under the corresponding test form. -/
theorem of_directions {k : ℕ} (hk : 0 < k) (A B : R) (a b u v : Fin k → R)
    (hL : ∀ i, A * u i + B * v i = 1) (hM : ∀ i, a i * u i + b i * v i = 0)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let T : Fin k → R →+ R × R := fun i =>
    { toFun := fun h => (u i * h, v i * h)
      map_zero' := by simp
      map_add' := by intro h t; exact Prod.ext (mul_add _ _ _) (mul_add _ _ _) }
  let L : R × R → R := fun z => A * z.1 + B * z.2
  let C : Fin k → R × R → ℂ := fun i z => g i (a i * z.1 + b i * z.2)
  have h₁ (i : Fin k) (z : R × R) (h : R) : L (z + T i h) = L z + h := by
    change A * (z.1 + u i * h) + B * (z.2 + v i * h) = A * z.1 + B * z.2 + h
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hL, one_mul]
  have h₂ (i : Fin k) (z : R × R) (h : R) : C i (z + T i h) = C i z := by
    change g i (a i * (z.1 + u i * h) + b i * (z.2 + v i * h)) =
      g i (a i * z.1 + b i * z.2)
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hM, zero_mul, add_zero]
  have h := invariant_bound hk L f T C h₁ (fun i z => hg i _) h₂
  simpa only [← Finset.univ_product_univ, Finset.expect_product, L, C] using h

/-- Distinguished variable p in the forms p and v + hᵢ p.
    The slopes may coincide. No field inverses or bound on f are needed. -/
theorem progression_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_directions hk 1 0 h (fun _ => 1) (fun _ => 1) (fun i => -h i)
    (by simp) (by simp) f g hg
  simpa only [one_mul, zero_mul, add_zero, add_comm (_ * _)] using he

end Ring

section Field

variable {K : Type*} [Field K] [Fintype K]

/-- Generalized von Neumann inequality for nonproportional forms over a
    finite field. Only the determinants with the distinguished form occur. -/
theorem of_determinants {k : ℕ} (hk : 0 < k) (A B : K) (a b : Fin k → K)
    (hd : ∀ i, A * b i - B * a i ≠ 0)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let D := fun i => A * b i - B * a i
  apply of_directions hk A B a b (fun i => b i / D i) (fun i => -a i / D i) _ _ f g hg
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, ← sub_eq_add_neg]
    exact div_self (hd i)
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm (b i), add_neg_cancel,
      zero_div]

/-- Choose any distinguished index in a family of at least two forms.
    Nonproportionality and boundedness are required only relative to d. -/
theorem generalized_von_neumann {k : ℕ} (hk : 0 < k)
    (a b : Fin (k + 1) → K) (d : Fin (k + 1))
    (hd : ∀ i, i ≠ d → a d * b i - b d * a i ≠ 0)
    (g : Fin (k + 1) → K → ℂ) (hg : ∀ i, i ≠ d → ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, ∏ i, g i (a i * x + b i * y)‖ ≤ gowersNorm k (g d) := by
  have he (x y : K) := Fin.prod_univ_succAbove (fun i => g i (a i * x + b i * y)) d
  simp only [he]
  exact of_determinants hk (a d) (b d) (fun i => a (d.succAbove i))
    (fun i => b (d.succAbove i)) (fun i => hd _ (d.succAbove_ne i))
    (g d) (fun i => g (d.succAbove i)) (fun i => hg _ (d.succAbove_ne i))

/-- Distinguish v + r p after removing the separate function of p.
    The special case r = 0 distinguishes the starting value v. -/
theorem progression_start_bound {k : ℕ} (hk : 0 < k) (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f (v + r * p) * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_determinants hk r 1 h (fun _ => 1)
    (fun i => by simpa only [mul_one, one_mul] using sub_ne_zero.mpr (hr i)) f g hg
  simpa only [one_mul, add_comm (_ * _)] using he

/-- Distinguish v + r p when the factor depending on p is still present.
    Here k may be zero, corresponding to the two forms p and v + r p. -/
theorem progression_weighted_bound {k : ℕ} (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i) (f w : K → ℂ) (g : Fin k → K → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, w p * (f (v + r * p) * ∏ i, g i (v + h i * p))‖ ≤
      gowersNorm (k + 1) f := by
  let a : Fin (k + 1) → K := Fin.cons 1 h
  let b : Fin (k + 1) → K := Fin.cons 0 (fun _ => 1)
  let G : Fin (k + 1) → K → ℂ := Fin.cons w g
  have hd (i : Fin (k + 1)) : r * b i - 1 * a i ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [a, b]
    | succ i => simpa [a, b] using sub_ne_zero.mpr (hr i)
  have hG (i : Fin (k + 1)) (x : K) : ‖G i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact hw x
    | succ i => exact hg i x
  have he := of_determinants (Nat.succ_pos k) r 1 a b hd f G hG
  have hprod (p v : K) :
      (∏ i, G i (a i * p + b i * v)) = w p * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [a, b, G, Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul, add_zero,
      (add_comm) (_ * _)]
  have hpoint (p v : K) :
      w p * (f (v + r * p) * ∏ i, g i (v + h i * p)) =
        f (r * p + 1 * v) * ∏ i, G i (a i * p + b i * v) := by
    rw [hprod, one_mul, add_comm (r * p), mul_left_comm]
  simp only [hpoint]
  exact he

end Field

/-- Prime-field instance for the prime variable in the ordinary ArrayChowla argument. -/
theorem zmod_progression_bound {q k : ℕ} [Fact q.Prime] (hk : 0 < k)
    (h : Fin k → ZMod q) (f : ZMod q → ℂ) (g : Fin k → ZMod q → ℂ)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f :=
  progression_bound hk h f g hg

end ArrayChowla.LinearForms
end
