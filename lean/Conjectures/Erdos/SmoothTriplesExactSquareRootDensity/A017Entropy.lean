import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A000Entropy

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Entropy.RowMoment
/-! # Second moment of the total overlap incident to a fixed row

Under the independent uniform law, one coordinate can be resampled without
changing the expectation. This proves the pair and triple estimates for
different residue moduli by a finite permutation.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row

section Means

variable {I J : Type*} [Fintype I] [Fintype J]

lemma avg_square_expand (w : I → ℝ) (p : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => (avg p (F i)) ^ 2) =
      avg p (fun j => avg p (fun k => avg w (fun i => F i j * F i k))) := by
  simp_rw [avg_swap p w]
  apply avg_congr
  intro i
  simp only [mul_avg, avg_mul, sq]

lemma avg_density_le [DecidableEq J] {p : I → ℝ} {X : I → J} {c : ℝ}
    (hc : ∀ t, atom p X t ≤ c / Fintype.card J) {f : J → ℝ} (hf : ∀ t, 0 ≤ f t) :
    avg p (fun i => f (X i)) ≤ c * avg (uniformLaw J) f := by
  rw [← avg_atom]
  unfold avg
  rw [mul_sum]
  exact sum_le_sum fun t _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [uniformLaw, div_eq_mul_inv] using hc t) (hf t)

end Means

section Overlap

variable {I : Type*} [Fintype I] {B : I → Type*} {w : I → ℝ}
  {L : ∀ i j, B i → B j → ℝ} {R A W : ℝ}

/-- Total normalized overlap of row `i` with all others. The diagonal is
encoded as zero. -/
def degree (w : I → ℝ) (L : ∀ i j, B i → B j → ℝ) (i : I) (x : ∀ j, B j) : ℝ :=
  avg w fun j => L i j (x i) (x j)

variable [DecidableEq I] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

lemma resample_coord (j : I) (f : (∀ i, B i) → ℝ) :
    avg (uniformLaw _) f =
      avg (uniformLaw _) (fun x => avg (uniformLaw (B j)) (fun t => f (Function.update x j t))) := by
  let σ : ((∀ i, B i) × B j) → ((∀ i, B i) × B j) := fun z =>
    (Function.update z.1 j z.2, z.1 j)
  have hσ : Function.Involutive σ := by
    intro z
    simp [σ, Function.update_idem]
  let e : ((∀ i, B i) × B j) ≃ ((∀ i, B i) × B j) := ⟨σ, σ, hσ, hσ⟩
  let u := uniformLaw (∀ i, B i)
  let v := uniformLaw (B j)
  calc
    _ = avg (productLaw u v) (fun z => f z.1) := by
      rw [avg_productLaw]
      exact avg_congr fun x => (avg_const (sum_uniformLaw (B j)) _).symm
    _ = avg (productLaw u v) (fun z => f (e z).1) :=
      (Equiv.sum_comp e (fun z => productLaw u v z * f z.1)).symm
    _ = _ := avg_productLaw _ _ _

lemma uniform_edge (hdiag : ∀ i a b, L i i a b = 0)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i j : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => L i j (x i) (x j)) ≤ R := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, avg_const (sum_uniformLaw _), hR]
  rw [resample_coord j]
  apply avg_le uniformLaw_nonneg (sum_uniformLaw _)
  intro x
  simp only [Function.update_of_ne hij, Function.update_self]
  exact hmean i j _

lemma uniform_cross (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hR : 0 ≤ R)
    (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (i j k : I) (hjk : j ≠ k) :
    avg (uniformLaw (∀ l, B l)) (fun x => L i j (x i) (x j) * L i k (x i) (x k)) ≤ R ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, zero_mul, avg_const (sum_uniformLaw _)]
    exact sq_nonneg _
  rw [resample_coord j]
  calc
    _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => R * L i k (x i) (x k)) := by
      refine avg_mono uniformLaw_nonneg fun x => ?_
      simp only [Function.update_of_ne hij, Function.update_of_ne hjk.symm, Function.update_self,
        avg_mul]
      exact mul_le_mul_of_nonneg_right (hmean i j _) (hL i k _ _)
    _ ≤ R ^ 2 := by
      rw [mul_avg, sq]
      exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i k) hR

lemma uniform_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => degree w L i x ^ 2) ≤ R ^ 2 + W * (A * R) := by
  unfold degree
  rw [avg_square_expand]
  refine avg_le hw hw1 fun j => ?_
  calc
    _ ≤ avg w (fun k => R ^ 2 + if k = j then A * R else 0) := by
      refine avg_mono hw fun k => ?_
      by_cases hjk : j = k
      · subst k
        rw [ite_eq_left rfl]
        refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
        calc
          _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => A * L i j (x i) (x j)) :=
            avg_mono uniformLaw_nonneg fun x =>
              mul_le_mul_of_nonneg_right (hLA i j _ _) (hL i j _ _)
          _ ≤ A * R := by
            rw [mul_avg]
            exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i j) hA
      · rw [ite_eq_right (Ne.symm hjk), add_zero]
        exact uniform_cross hdiag hL hR hmean i j k hjk
    _ ≤ _ := by
      rw [avg_add, avg_const hw1]
      apply add_le_add le_rfl
      simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (hwW j) (mul_nonneg hA hR)

variable {Ω : Type*} [Fintype Ω] [∀ i, DecidableEq (B i)]
  {p : Ω → ℝ} {X : ∀ i, Ω → B i} {c : ℝ}

/-- Transfer the second moment from the independent model to the given law. -/
theorem degree_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (hc : 0 ≤ c) (hd : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    avg w (fun i => avg p (fun x => degree w L i (fun j => X j x) ^ 2)) ≤
      c * (R ^ 2 + W * (A * R)) := by
  refine avg_le hw hw1 fun i => ?_
  refine (avg_density_le hd (f := fun t => degree w L i t ^ 2) (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (uniform_second hw hw1 hwW hdiag hL hA hLA hR hmean i) hc

end Overlap

/-- A constant independent of the overlap cap when the row error is small. -/
lemma second_constant {m A D χ C : ℝ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (he : rowError m A D χ ≤ 1) :
    (1 + χ) * (3 ^ 2 + (C / m) * (A * 3)) ≤ 2 * (9 + C * 3) := by
  unfold rowError at he
  have h0 := Real.sqrt_nonneg (A / m)
  have h1 := le_mul_of_one_le_left h0 hD
  have h2 : A / m ≤ 1 := by
    have h : Real.sqrt (A / m) ≤ 1 := by linarith
    simpa using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp h
  have h3 : 1 + χ ≤ 2 := by linarith
  refine mul_le_mul h3 ?_ (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  rw [show C / m * (A * 3) = C * (A / m) * 3 by ring]
  linarith

end ArrayChowla.Entropy.Row
end
end

-- Chowla.Entropy.RowModel
/-! # Conditioning a finite family of rows

A model records the messages, residue readouts and the overlap kernel. The
overlap kernel has zero diagonal and is symmetric. Its mean in one uniform
residue is at most three. These are the only geometric hypotheses.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row

/-- Data of a row experiment. The message alphabets can differ between rows. -/
structure Model (Ω I : Type*) (M B : I → Type*) where
  p : Ω → ℝ
  w : I → ℝ
  Y : ∀ i, Ω → M i
  b : ∀ i, M i → B i
  d : ∀ i, B i → M i
  L : ∀ i j, B i → B j → ℝ
  m : ℝ
  A : ℝ
  D : ℝ
  χ : ℝ
  C : ℝ

variable {Ω I R : Type*} {M B : I → Type*}

namespace Model

variable (F : Model Ω I M B)

/-- Residue coordinate observed at row `i`. -/
def X (i : I) : Ω → B i := F.b i ∘ F.Y i

/-- The error parameter and the second moment bound used below. -/
def ε : ℝ := rowError F.m F.A F.D F.χ

def H : ℝ := 2 * (9 + F.C * 3)

/-- Overlap as a function of a pair of messages. -/
def K (i j : I) (z : M i × M j) : ℝ := F.L i j (F.b i z.1) (F.b j z.2)

variable [Fintype I]

/-- Total incident overlap evaluated at the original sample. -/
def incident (i : I) (x : Ω) : ℝ := degree F.w F.L i (fun j => F.X j x)

variable [Fintype Ω] [DecidableEq R] [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]

/-- The entropy minimizer is fixed before any test is chosen. -/
abbrev Min (G : Ω → R) : Prop := IsMinLabel F.p F.Y F.w (rowPenalty F.m F.A) G

/-- The actual conditional law of a row message. -/
def law (G : Ω → R) (i : I) (x : Ω) : M i → ℝ := prob F.p G (F.Y i) x

/-- The actual conditional law of a residue. -/
def residue (G : Ω → R) (i : I) (x : Ω) : B i → ℝ := prob F.p G (F.X i) x

/-- Resample a uniform residue, then the actual conditional word. -/
def aux (G : Ω → R) (i : I) (x : Ω) : M i → ℝ :=
  replaceLaw (F.law G i x) (F.b i) (F.d i) (uniformLaw (B i))

/-- The conditional joint law for two rows. -/
def actual (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  prob F.p G (joint (F.Y i) (F.Y j)) x

/-- The product of two independently resampled row laws. -/
def independent (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  productLaw (F.aux G i x) (F.aux G j x)

/-- Unhalved ℓ¹ cost of the residue replacement. -/
def resCost (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  ∑ t, |F.residue G i x t - uniformLaw (B i) t|

/-- Fractional loss at the sampled residue. -/
def removed (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  loss (F.residue G i x (F.X i x)) (uniformLaw (B i) (F.X i x))

/-- The discrepancy up to the intermediate product of conditional marginals. -/
def delta (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j)

/-- Weighted discrepancy between the original pair law and the auxiliary law. -/
def pairCost (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => avg F.p fun x =>
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)

variable [DecidableEq I]

/-- Assumptions on probabilities, entropy, and overlap in Appendix A.4. -/
structure Hyp : Prop where
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwC : ∀ i, F.w i ≤ F.C / F.m
  hm : 1 ≤ F.m
  hA : 1 ≤ F.A
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hC : 0 ≤ F.C
  he : F.ε ≤ 1
  hY : ∀ i, entropy F.p (F.Y i) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.X i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, B i)
  hd : ∀ i t, F.b i (F.d i t) = t
  hdiag : ∀ i a b, F.L i i a b = 0
  hsymm : ∀ i j a b, F.L i j a b = F.L j i b a
  hL : ∀ i j a b, 0 ≤ F.L i j a b
  hLA : ∀ i j a b, F.L i j a b ≤ F.A
  hmean : ∀ i j a, avg (uniformLaw (B j)) (F.L i j a) ≤ 3

variable {F} {G : Ω → R}

omit [∀ i, Fintype (M i)]

namespace Hyp

lemma nonempty (h : F.Hyp) (i : I) : Nonempty (B i) := by
  by_contra! h₀
  have : IsEmpty Ω := ⟨fun x => h₀.false (F.X i x)⟩
  have h₁ := h.hp1
  simp [sum_of_isEmpty] at h₁

lemma ε_nonneg (h : F.Hyp) : 0 ≤ F.ε :=
  (add_nonneg) (mul_nonneg (zero_le_one.trans h.hD) (Real.sqrt_nonneg _)) h.hχ

lemma H_nonneg (h : F.Hyp) : 0 ≤ F.H := by
  have := h.hC
  unfold H
  positivity

lemma incident_nonneg (h : F.Hyp) (i : I) (x : Ω) : 0 ≤ F.incident i x :=
  avg_nonneg h.hw fun j => h.hL i j _ _

lemma second (h : F.Hyp) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x ^ 2)) ≤ F.H := by
  let : ∀ i, Nonempty (B i) := h.nonempty
  exact (degree_second h.hw h.hw1 h.hwC h.hdiag h.hL (zero_le_one.trans h.hA)
    h.hLA (by norm_num : (0 : ℝ) ≤ 3) h.hmean (by linarith [h.hχ]) h.hc).trans
      (second_constant h.hm h.hA h.hD h.hχ h.hC h.he)

lemma first (h : F.Hyp) :
    avg F.w (fun i => avg F.p (F.incident i)) ≤ Real.sqrt F.H :=
  Real.le_sqrt_of_sq_le ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 F.incident).trans h.second)

lemma resCost_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.resCost G i x ^ 2)) ≤ 2 * (F.C * F.ε) :=
  hG.row_uniform_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc

lemma resCost_mean (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (F.resCost G i)) ≤ Real.sqrt (2 * (F.C * F.ε)) :=
  Real.le_sqrt_of_sq_le
    ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 (F.resCost G)).trans (h.resCost_sq hG))

lemma removed_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.removed G i x ^ 2)) ≤ 2 * (F.C * F.ε) := by
  have hb := hG.row_deficit_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ 2 * avg F.w (fun i => deficit F.p G (F.X i))
  rw [← mul_avg]
  refine avg_mono h.hw fun i => ?_
  let := h.nonempty i
  let f := fun x t => loss (F.residue G i x t) (uniformLaw (B i) t) ^ 2
  have hf : ∀ x y, G x = G y → f x = f y := by
    intro x y hxy
    unfold f residue
    rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]
  change avg F.p (fun x => f x (F.X i x)) ≤ _
  rw [← avg_prob h.hp hf, deficit_eq_sum_kl h.hp, mul_sum]
  unfold avg
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (loss_sq_le_kl (prob_nonneg h.hp x) uniformLaw_nonneg
    (sum_prob_eq_one h.hp hx) (sum_uniformLaw _) (fun i _ => uniformLaw_pos i)) hx.le

lemma incident_removed (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) ≤
      Real.sqrt (F.H * (2 * (F.C * F.ε))) := by
  apply Real.le_sqrt_of_sq_le
  refine (avg_avg_mul_le h.hw h.hp F.incident (F.removed G)).trans ?_
  exact mul_le_mul h.second (h.removed_sq hG)
    (avg_nonneg h.hw fun _ => avg_nonneg h.hp fun _ => sq_nonneg _) h.H_nonneg

end Hyp
end Model
end ArrayChowla.Entropy.Row
end
end

-- Chowla.Entropy.RowCompare
/-! # Comparison with an independent test and with the conditional product law -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)] {F : Model Ω I M B} {G : Ω → R}

section Test

variable [Fintype S] [DecidableEq S]

/-- Mean ℓ¹ cost of replacing the joint row and test distribution by an
independent uniform-residue row and the conditional test marginal. -/
def testCost (F : Model Ω I M B) (G : Ω → R) (Z : Ω → S) : ℝ :=
  avg F.w fun i => avg F.p fun x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.aux G i x) (prob F.p G Z x) z|

lemma Hyp.test_bound (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ Real.sqrt (2 * F.ε) + Real.sqrt (2 * (F.C * F.ε)) := by
  let f := fun i x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.law G i x) (prob F.p G Z x) z|
  have hf : avg F.w (fun i => avg F.p (f i)) ≤ Real.sqrt (2 * F.ε) := by
    apply Real.le_sqrt_of_sq_le
    exact (avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 f).trans
      (hG.row_test_bound h.hp h.hw h.hm h.hA (zero_le_one.trans h.hD) h.hχ hZ)
  refine le_trans ?_ (add_le_add hf (h.resCost_mean hG))
  rw [← avg_add]
  refine avg_mono h.hw fun i => ?_
  rw [← avg_add]
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  calc
    _ ≤ ∑ z, (|prob F.p G (joint (F.Y i) Z) x z -
            productLaw (F.law G i x) (prob F.p G Z x) z| +
          |productLaw (F.law G i x) (prob F.p G Z x) z -
            productLaw (F.aux G i x) (prob F.p G Z x) z|) :=
      sum_le_sum fun _ _ => abs_sub_le ..
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [productLaw, ← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg h.hp x _),
        ← mul_sum, sum_prob_eq_one h.hp hx, mul_one]
      unfold aux law
      rw [replaceLaw_cost (prob_nonneg h.hp x) (h.hd i), atom_prob]
      rfl

end Test

/-- Bound the first moment term in weighted Pinsker by its actual marginal
and the same discrepancy we seek to bound. -/
lemma Hyp.mass_bound (h : F.Hyp) (G : Ω → R) :
    avg F.w (fun j => avg F.w (fun i =>
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j))) ≤
      2 * Real.sqrt F.H + F.delta G := by
  have hpair (i j : I) :
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) ≤
        2 * avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) +
          pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) := by
    have hactual :
        avg F.p (fun x => avg (F.actual G i j x) (F.K i j)) =
          avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) := by
      unfold actual
      rw [avg_prob (F := fun _ => F.K i j) h.hp (fun _ _ _ => rfl)]
      exact avg_congr fun x => h.hsymm i j _ _
    rw [← hactual, ← mul_avg]
    unfold pairMass pairDiff
    simp only [avg, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (law_mass_le (K := F.K i j) (fun z => h.hL i j _ _)) (h.hp x)
  refine le_trans (avg_mono h.hw fun j => avg_mono h.hw fun i => hpair i j) ?_
  simp only [avg_add, mul_avg, delta]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  refine le_trans (le_of_eq ?_) h.first
  exact avg_congr fun j => avg_swap F.w F.p (fun i x => F.L j i (F.X j x) (F.X i x))

/-- Total variation with the full overlap weight, without excluding any residues. -/
lemma Hyp.delta_bound (h : F.Hyp) (hG : F.Min G) :
    F.delta G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) := by
  refine discrepancy_le (Real.sqrt_nonneg _) h.ε_nonneg ?_
  have hb := hG.row_overlap_bound (K := fun i j _ => F.K i j) h.hp h.hw h.hw1
    h.hm h.hA h.hχ h.hY (fun i j _ _ => h.hL i j _ _) (fun i j _ _ => h.hLA i j _ _)
  exact hb.trans (mul_le_mul_of_nonneg_right (h.mass_bound G)
    (mul_nonneg (by norm_num) h.ε_nonneg))

end ArrayChowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.PairLoss
/-! # Comparing a pair of rows under residue resampling -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

/-- Fraction of an actual message's mass removed on switching its residue law. -/
def outLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (F.residue G i x (F.b i y)) (uniformLaw (B i) (F.b i y))

/-- Fraction of an auxiliary message's mass newly added in the switch. -/
def inLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (uniformLaw (B i) (F.b i y)) (F.residue G i x (F.b i y))

/-- Contribution to the loss in row `i` from its overlap with row `j`. -/
def incidentLoss (F : Model Ω I M B) (G : Ω → R) (i j : I) : ℝ :=
  avg F.p fun x => F.L i j (F.X i x) (F.X j x) * F.removed G i x

namespace Hyp

lemma retain_aux (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.law G i x y * (1 - F.outLoss G i x y) ≤ F.aux G i x y := by
  have ht := retain_replaceLaw (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma retain_law (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.aux G i x y * (1 - F.inLoss G i x y) ≤ F.law G i x y := by
  have ht := retain_replaceLaw_rev (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma aux_nonneg (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    0 ≤ F.aux G i x y := replaceLaw_nonneg (prob_nonneg h.hp x) uniformLaw_nonneg y

lemma aux_sum (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) : (∑ y, F.aux G i x y) = 1 := by
  let := h.nonempty i
  rw [aux, sum_replaceLaw (h.hd i), sum_uniformLaw]

lemma pair_point (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (z : M i × M j) :
    |F.actual G i j x z - F.independent G i j x z| ≤
      |F.actual G i j x z - productLaw (F.law G i x) (F.law G j x) z| +
      F.actual G i j x z * (F.outLoss G i x z.1 + F.outLoss G j x z.2) +
      F.independent G i j x z * (F.inLoss G i x z.1 + F.inLoss G j x z.2) := by
  have hv (k : I) (y : M k) : 0 ≤ F.residue G k x (F.b k y) := prob_nonneg h.hp x _
  exact abs_sub_product_le_loss (prob_nonneg h.hp x z) (prob_nonneg h.hp x z.1)
    (prob_nonneg h.hp x z.2) (h.aux_nonneg G i x z.1) (h.aux_nonneg G j x z.2)
    (loss_nonneg (hv i z.1) _) (loss_le_one (hv i z.1) (uniformLaw_nonneg _))
    (loss_nonneg (hv j z.2) _) (loss_le_one (hv j z.2) (uniformLaw_nonneg _))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv i z.1))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv j z.2))
    (h.retain_aux G i x z.1) (h.retain_aux G j x z.2)
    (h.retain_law G i x z.1) (h.retain_law G j x z.2)

lemma pair_weighted (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x) ≤
      weightedDiff (F.K i j) (F.actual G i j x) (productLaw (F.law G i x) (F.law G j x)) +
      (avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1) +
       avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) +
      (avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) +
       avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2)) := by
  simp only [weightedDiff, avg, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hk : 0 ≤ F.K i j z := h.hL i j _ _
  linarith only [mul_le_mul_of_nonneg_left (h.pair_point G i j x z) hk]

lemma aux_mean (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (y : M i) :
    avg (F.aux G j x) (fun z => F.K i j (y,z)) ≤ 3 := by
  unfold K aux
  rw [avg_replaceLaw (h.hd j) _ _ (F.L i j (F.b i y))]
  exact h.hmean i j _

lemma inLoss_mean (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    avg (F.aux G i x) (F.inLoss G i x) ≤ F.resCost G i x := by
  unfold aux inLoss
  rw [avg_replaceLaw (h.hd i) _ _
    (fun t => loss (uniformLaw (B i) t) (F.residue G i x t))]
  refine sum_le_sum fun t _ => ?_
  rw [abs_sub_comm]
  exact mul_loss_le_abs (uniformLaw_nonneg _) (prob_nonneg h.hp x _)

lemma aux_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) ≤
      3 * F.resCost G i x := by
  unfold independent
  rw [avg_productLaw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.inLoss_mean G i x) (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_avg]
  refine avg_mono (h.aux_nonneg G i x) fun y => ?_
  rw [avg_mul _ (fun z => F.K i j (y,z)) (F.inLoss G i x y)]
  exact mul_le_mul_of_nonneg_right (h.aux_mean G i j x y) (loss_nonneg (uniformLaw_nonneg _) _)

lemma aux_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2) ≤
      3 * F.resCost G j x := by
  refine le_trans (le_of_eq ?_) (h.aux_loss_first G j i x)
  unfold independent
  rw [avg_productLaw, avg_productLaw, avg_swap]
  exact avg_congr fun y => avg_congr fun z =>
    congrArg (· * F.inLoss G j x y) (h.hsymm i j _ _)

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (M i)] [∀ i, Fintype (M i)] in
lemma outLoss_eq (G : Ω → R) (i : I) {x y : Ω} (hxy : G x = G y) :
    F.outLoss G i x = F.outLoss G i y := by
  unfold outLoss residue
  rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]

lemma actual_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1)) =
      F.incidentLoss G i j := by
  unfold actual
  rw [avg_prob h.hp]
  · rfl
  intro x y hxy
  rw [outLoss_eq G i hxy]

lemma actual_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) =
      F.incidentLoss G j i := by
  unfold actual
  rw [avg_prob h.hp]
  · exact avg_congr fun x => congrArg (· * F.removed G j x) (h.hsymm i j _ _)
  intro x y hxy
  rw [outLoss_eq G j hxy]

/-- Cost of one pair under the two marginal changes. -/
lemma pair_bound (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)) ≤
      pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) +
      (F.incidentLoss G i j + F.incidentLoss G j i) +
      (3 * avg F.p (F.resCost G i) + 3 * avg F.p (F.resCost G j)) := by
  refine (avg_mono h.hp (h.pair_weighted G i j)).trans ?_
  simp only [avg_add, h.actual_loss_first, h.actual_loss_second]
  refine add_le_add le_rfl ?_
  rw [← mul_avg, ← mul_avg]
  exact add_le_add (avg_mono h.hp (h.aux_loss_first G i j)) (avg_mono h.hp (h.aux_loss_second G i j))

end Hyp
end ArrayChowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.PairLaw
/-! # Simultaneous finite row comparisons

The full weighted ℓ¹ error of the off-diagonal pair law is bounded by a
constant times the square root of the row error. The constant depends only
on the bound for the weights. The same partition works for any test word
of bounded conditional entropy.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row

/-- Constant for the comparison with one test. -/
def testFactor (C : ℝ) : ℝ := Real.sqrt 2 + Real.sqrt (2 * C)

/-- Constant for the comparison of pairs, where the second moment bound
for the total overlap of a row is `2 * (9 + C * 3)`. -/
def pairFactor (C : ℝ) : ℝ :=
  2 + 2 * Real.sqrt (Real.sqrt (2 * (9 + C * 3))) +
  2 * Real.sqrt (2 * (9 + C * 3) * (2 * C)) + 6 * Real.sqrt (2 * C)

namespace Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

omit [DecidableEq I] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
lemma incidentLoss_sum (F : Model Ω I M B) (G : Ω → R) :
    avg F.w (fun i => avg F.w (F.incidentLoss G i)) =
      avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) := by
  exact avg_congr fun i => avg_swap_weight F.w F.p (F.removed G i)
    (fun j x => F.L i j (F.X i x) (F.X j x))

namespace Hyp

lemma testCost_le {S : Type*} [Fintype S] [DecidableEq S]
    (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  refine (h.test_bound hG hZ).trans_eq ?_
  rw [testFactor, add_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.hC), mul_assoc]

lemma pairCost_raw (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) +
      2 * Real.sqrt (F.H * (2 * (F.C * F.ε))) + 6 * Real.sqrt (2 * (F.C * F.ε)) := by
  have hb := avg_mono h.hw fun j => avg_mono h.hw fun i => h.pair_bound G i j
  have h₁ := h.incident_removed hG
  rw [← incidentLoss_sum] at h₁
  have h₂ := h₁
  rw [avg_swap] at h₂
  refine hb.trans ?_
  simp only [avg_add, mul_avg, avg_const h.hw1]
  have hδ := h.delta_bound hG
  unfold delta at hδ
  linarith only [hδ, h₁, h₂, h.resCost_mean hG]

lemma pairCost_le (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hc : 0 ≤ 2 * F.C := mul_nonneg (by norm_num) h.hC
  have hv : Real.sqrt (2 * (F.C * F.ε)) = Real.sqrt (2 * F.C) * Real.sqrt F.ε :=
    by rw [← mul_assoc, Real.sqrt_mul hc]
  have hu : Real.sqrt (F.H * (2 * (F.C * F.ε))) =
      Real.sqrt (F.H * (2 * F.C)) * Real.sqrt F.ε := by
    rw [← mul_assoc 2, ← mul_assoc, Real.sqrt_mul (mul_nonneg h.H_nonneg hc)]
  refine (h.pairCost_raw hG).trans ?_
  rw [hv, hu, Real.sqrt_mul (Real.sqrt_nonneg _)]
  change _ ≤ (2 + 2 * Real.sqrt (Real.sqrt F.H) + 2 * Real.sqrt (F.H * (2 * F.C)) +
    6 * Real.sqrt (2 * F.C)) * Real.sqrt F.ε
  linarith only [hε]

/-- The same deterministic finite partition controls both replacements,
uniformly in any finite test alphabet chosen afterwards. -/
theorem exists_comparison (h : F.Hyp) :
    ∃ G : Ω → Label Ω, F.Min G ∧
      F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε ∧
      ∀ {S : Type*} [Fintype S] [DecidableEq S] (Z : Ω → S), ent F.p G Z ≤ F.D →
        F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  obtain ⟨G, hG⟩ := exists_minLabel F.p F.Y F.w (rowPenalty F.m F.A)
  exact ⟨G, hG, h.pairCost_le hG, fun _ => h.testCost_le hG⟩

end Hyp
end Model
end ArrayChowla.Entropy.Row
end
end

-- Chowla.Entropy.RowGeometry
/-! # Arithmetic overlap of prime rows on a finite block -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row

section Counting

variable {N d q r : ℕ}

/-- A residue class in the first `N` integers meets at most `N / d + 1` blocks. -/
lemma class_card_le (s : Finset (Fin N))
    (h : ∀ x ∈ s, ∀ y ∈ s, x.val ≡ y.val [MOD d]) : s.card * d ≤ N + d := by
  have hc : s.card ≤ (range (N / d + 1)).card := by
    refine card_le_card_of_injOn (fun x => x.val / d) ?_ ?_
    · exact fun x _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))
    intro x hx y hy hxy
    apply Fin.ext
    change x.val / d = y.val / d at hxy
    have hm : x.val % d = y.val % d := h x hx y hy
    exact (Nat.mod_add_div x.val d).symm.trans (by rw [hm, hxy, Nat.mod_add_div])
  rw [card_range] at hc
  refine (Nat.mul_le_mul_right d hc).trans ?_
  rw [add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self N d) _

lemma class_mean_le (hN : 0 < N) (s : Fin N → Prop) [DecidablePred s]
    (h : ∀ x, s x → ∀ y, s y → x.val ≡ y.val [MOD d]) :
    avg (uniformLaw (Fin N)) (fun x => if s x then (d : ℝ) else 0) ≤
      1 + (d : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := class_card_le (d := d) (univ.filter s) fun x hx y hy =>
    h x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
  simp only [avg, uniformLaw, Fintype.card_fin, ← mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul]
  rw [inv_mul_eq_div, div_le_iff₀ hN', add_mul, one_mul, div_mul_cancel₀ _ hN'.ne']
  exact_mod_cast hc

/-- The normalized indicator of the residue class `b`. -/
def spike (b : Fin q) (x : Fin N) : ℝ :=
  if x.val % q = b.val then (q : ℝ) else 0

lemma spike_nonneg (b : Fin q) (x : Fin N) : 0 ≤ spike b x := by
  unfold spike
  split <;> positivity

lemma uniform_spike (hq : 0 < q) (x : Fin N) :
    avg (uniformLaw (Fin q)) (fun b => spike b x) = 1 := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have he (b : Fin q) : x.val % q = b.val ↔ t = b := by exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [avg, spike, he, uniformLaw, mul_ite, hq']

lemma spike_mean_le (hN : 0 < N) (hq : q ≤ 2 * N) (b : Fin q) :
    avg (uniformLaw (Fin N)) (spike b) ≤ 3 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (q : ℝ) / N ≤ 2 := (div_le_iff₀ hN').mpr (by exact_mod_cast hq)
  refine (class_mean_le (d := q) hN (fun x => x.val % q = b.val)
    (fun _ hx _ hy => hx.trans hy.symm)).trans ?_
  linarith

/-- Normalized overlap of two specified residues. -/
def overlap (N : ℕ) (b : Fin q) (c : Fin r) : ℝ :=
  avg (uniformLaw (Fin N)) (fun x => spike b x * spike c x)

lemma overlap_comm (N : ℕ) (b : Fin q) (c : Fin r) : overlap N b c = overlap N c b :=
  avg_congr fun _ => mul_comm ..

lemma overlap_nonneg (N : ℕ) (b : Fin q) (c : Fin r) : 0 ≤ overlap N b c :=
  avg_nonneg uniformLaw_nonneg fun x => mul_nonneg (spike_nonneg b x) (spike_nonneg c x)

lemma overlap_mean_le (hN : 0 < N) (hq : q ≤ 2 * N) (hr : 0 < r) (b : Fin q) :
    avg (uniformLaw (Fin r)) (overlap N b) ≤ 3 := by
  unfold overlap
  rw [avg_swap]
  simp only [mul_avg, uniform_spike hr, mul_one]
  exact spike_mean_le hN hq b

lemma overlap_le (hN : 0 < N) (hcop : Nat.Coprime q r) (b : Fin q) (c : Fin r) :
    overlap N b c ≤ 1 + (q * r : ℝ) / N := by
  have he : ∀ x : Fin N, spike b x * spike c x =
      if x.val % q = b.val ∧ x.val % r = c.val then ((q * r : ℕ) : ℝ) else 0 := by
    intro x
    by_cases hb : x.val % q = b.val <;> by_cases hc : x.val % r = c.val <;> simp [spike, hb, hc]
  unfold overlap
  simp_rw [he]
  rw [← Nat.cast_mul]
  exact class_mean_le hN _ fun x hx y hy => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

end Counting

/-- Pairwise coprime moduli up to `2P` on a block of length `N ≥ P`. -/
structure Geometry {I : Type*} (N P : ℕ) (q : I → ℕ) : Prop where
  hN : 0 < N
  hPN : P ≤ N
  hq : ∀ i, 0 < q i
  hqP : ∀ i, q i ≤ 2 * P
  hcop : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)

/-- Cap on the off-diagonal overlap. -/
def overlapCap (N P : ℕ) : ℝ := 1 + 4 * (P : ℝ)^2 / N

lemma one_le_overlapCap (N P : ℕ) : 1 ≤ overlapCap N P :=
  le_add_of_nonneg_right (by positivity)

variable {I : Type*} {N P : ℕ} {q : I → ℕ}

lemma Geometry.of_primes (hP : 2 ≤ P) (hPN : P ≤ N) (hq : ∀ i, (q i).Prime)
    (hqP : ∀ i, q i < 2 * P) (hinj : Function.Injective q) : Geometry N P q := by
  refine ⟨by omega, hPN, fun i => (hq i).pos, fun i => (hqP i).le, ?_⟩
  intro i j hij
  exact (hq i).coprime_iff_not_dvd.mpr fun h =>
    hij (hinj ((Nat.prime_dvd_prime_iff_eq (hq i) (hq j)).mp h))

lemma Geometry.small (h : Geometry N P q) (i : I) : q i ≤ 2 * N :=
  (h.hqP i).trans (Nat.mul_le_mul_left _ h.hPN)

variable [DecidableEq I]

/-- Off-diagonal overlap, set to zero on coincident indices. -/
def rowOverlap (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) : ℝ :=
  if i = j then 0 else overlap N b c

lemma rowOverlap_diag (N : ℕ) (q : I → ℕ) (i : I) (b c : Fin (q i)) :
    rowOverlap N q i i b c = 0 := by simp [rowOverlap]

lemma rowOverlap_symm (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    rowOverlap N q i j b c = rowOverlap N q j i c b := by
  unfold rowOverlap
  by_cases h : i = j
  · simp [h]
  simp [h, Ne.symm h, overlap_comm N b c]

lemma rowOverlap_nonneg (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    0 ≤ rowOverlap N q i j b c := ite_nonneg le_rfl (overlap_nonneg ..)

lemma Geometry.bound (h : Geometry N P q) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    rowOverlap N q i j b c ≤ overlapCap N P := by
  unfold rowOverlap
  split
  · exact zero_le_one.trans (one_le_overlapCap N P)
  rename_i hij
  refine (overlap_le h.hN (h.hcop i j hij) b c).trans ?_
  unfold overlapCap
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  have hu : (q i : ℝ) * q j ≤ 2 * (P : ℝ) * (2 * P) := by
    exact_mod_cast Nat.mul_le_mul (h.hqP i) (h.hqP j)
  linarith

lemma Geometry.mean (h : Geometry N P q) (i j : I) (b : Fin (q i)) :
    avg (uniformLaw (Fin (q j))) (rowOverlap N q i j b) ≤ 3 := by
  refine le_trans ?_ (overlap_mean_le h.hN (h.small i) (h.hq j) b)
  refine avg_mono uniformLaw_nonneg fun c => ?_
  unfold rowOverlap
  split
  · exact overlap_nonneg ..
  exact le_rfl

end ArrayChowla.Entropy.Row
end
end

-- Chowla.Entropy.ComplexAverage
/-! # Complex averages and the normalized block pairing -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Entropy.Row

section Average

variable {I J : Type*} [Fintype I] [Fintype J]
  {w u v : I → ℝ} {f g : I → ℂ} {A : ℝ}

/-- A finite complex integral with real weights. -/
def cav (w : I → ℝ) (f : I → ℂ) : ℂ := ∑ i, (w i : ℂ) * f i

lemma cav_congr (h : ∀ i, f i = g i) : cav w f = cav w g := congrArg (cav w) (funext h)

lemma cav_const (hw : ∑ i, w i = 1) (c : ℂ) : cav w (fun _ => c) = c := by
  rw [cav, ← sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]

lemma cav_ofReal (w f : I → ℝ) : cav w (fun i => (f i : ℂ)) = (avg w f : ℂ) := by
  simp only [avg, cav, Complex.ofReal_sum, Complex.ofReal_mul]

lemma cav_add (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i + g i) = cav w f + cav w g := by
  simp only [cav, mul_add, sum_add_distrib]

lemma cav_sub (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i - g i) = cav w f - cav w g := by
  simp only [cav, mul_sub, sum_sub_distrib]

lemma cav_mul (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => f i * c) = cav w f * c := by
  simp only [cav, sum_mul, mul_assoc]

lemma mul_cav (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => c * f i) = c * cav w f := by
  unfold cav
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma conj_cav (w : I → ℝ) (f : I → ℂ) : conj (cav w f) = cav w (fun i => conj (f i)) := by
  simp only [cav, map_sum, map_mul, Complex.conj_ofReal]

lemma cav_swap (w : I → ℝ) (p : J → ℝ) (F : I → J → ℂ) :
    cav w (fun i => cav p (F i)) = cav p (fun j => cav w (fun i => F i j)) := by
  simp only [cav, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cav_productLaw (w : I → ℝ) (p : J → ℝ) (F : I × J → ℂ) :
    cav (productLaw w p) F = cav w (fun i => cav p (fun j => F (i,j))) := by
  unfold cav
  rw [Fintype.sum_prod_type]
  simp only [productLaw, Complex.ofReal_mul, mul_assoc, mul_sum]

lemma cav_prob [DecidableEq J] {R : Type*} [DecidableEq R] {G : I → R} {A : I → J}
    {F : I → J → ℂ} (hw : ∀ i, 0 ≤ w i) (hF : ∀ i j, G i = G j → F i = F j) :
    cav w (fun i => cav (prob w G A i) (F i)) = cav w (fun i => F i (A i)) := by
  apply Complex.ext
  · simpa only [avg, cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).re) hw
        (fun i j h => by rw [hF i j h]))
  · simpa only [avg, cav, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).im) hw
        (fun i j h => by rw [hF i j h]))

lemma norm_cav_le_avg (hw : ∀ i, 0 ≤ w i) (f : I → ℂ) :
    ‖cav w f‖ ≤ avg w (fun i => ‖f i‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]

lemma norm_cav_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav w f‖ ≤ A := (norm_cav_le_avg hw f).trans (avg_le hw hw1 hf)

lemma norm_cav_change (u v : I → ℝ) (f : I → ℂ) :
    ‖cav u f - cav v f‖ ≤ ∑ i, |u i - v i| * ‖f i‖ := by
  unfold cav
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_cav_change_le (u v : I → ℝ) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav u f - cav v f‖ ≤ A * ∑ i, |u i - v i| := by
  refine (norm_cav_change u v f).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)

lemma norm_cav_change_weighted (u v : I → ℝ) {K : I → ℝ} (hf : ∀ i, ‖f i‖ ≤ A * K i) :
    ‖cav u f - cav v f‖ ≤ A * weightedDiff K u v := by
  refine (norm_cav_change u v f).trans ?_
  rw [weightedDiff, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm (A * _)]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end Average

section Block

variable {N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Uniform normalized complex pairing, linear in the first word. -/
def pair (f g : Fin N → ℂ) : ℂ := cav (uniformLaw _) fun x => f x * conj (g x)

/-- Squared normalized block norm. -/
def energy (f : Fin N → ℂ) : ℝ := avg (uniformLaw _) fun x => ‖f x‖ ^ 2

lemma pair_self (f : Fin N → ℂ) : pair f f = (energy f : ℂ) := by
  unfold pair energy
  rw [← cav_ofReal]
  exact cav_congr fun x => by rw [Complex.mul_conj', Complex.ofReal_pow]

lemma pair_sub (f g h : Fin N → ℂ) : pair (f - g) h = pair f h - pair g h := by
  simp only [pair, Pi.sub_apply, sub_mul, cav_sub]

lemma pair_cav_left (w : I → ℝ) (F : I → Fin N → ℂ) (g : Fin N → ℂ) :
    pair (fun x => cav w (fun i => F i x)) g = cav w (fun i => pair (F i) g) := by
  unfold pair
  simp_rw [← cav_mul]
  rw [cav_swap]

lemma pair_cav_right (f : Fin N → ℂ) (w : I → ℝ) (G : I → Fin N → ℂ) :
    pair f (fun x => cav w (fun i => G i x)) = cav w (fun i => pair f (G i)) := by
  unfold pair
  simp_rw [conj_cav, ← mul_cav]
  rw [cav_swap]

lemma pair_productLaw (w : I → ℝ) (p : J → ℝ) (F : I → Fin N → ℂ) (G : J → Fin N → ℂ) :
    cav (productLaw w p) (fun z => pair (F z.1) (G z.2)) =
      pair (fun x => cav w (fun i => F i x)) (fun x => cav p (fun j => G j x)) := by
  rw [cav_productLaw, pair_cav_left]
  exact cav_congr fun i => (pair_cav_right (F i) p G).symm

lemma norm_pair_le (f g : Fin N → ℂ) :
    ‖pair f g‖ ≤ avg (uniformLaw _) (fun x => ‖f x‖ * ‖g x‖) := by
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans_eq ?_
  exact avg_congr fun i => by rw [norm_mul, Complex.norm_conj]

lemma norm_pair_le_mul (hN : 0 < N) {f g : Fin N → ℂ} {A B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ B) : ‖pair f g‖ ≤ A * B := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine (norm_pair_le _ _).trans (avg_le uniformLaw_nonneg (sum_uniformLaw _) fun x => ?_)
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

end Block
end ArrayChowla.Entropy.Row
end
end

-- Chowla.Entropy.RowTest
/-! # Pairing row mixtures against a test chosen after conditioning -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Mixture formed from the observed messages. -/
def observed (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => V i (F.Y i x) n

/-- Conditional auxiliary mean of one row. -/
def meanRow (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (i : I) (x : Ω) (n : Fin N) : ℂ :=
  cav (F.aux G i x) fun y => V i y n

/-- Mixture of the auxiliary means. -/
def predicted (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => F.meanRow G V i x n

omit [Fintype I] [DecidableEq I] in
lemma aux_eq_of_eq (F : Model Ω I M B) {x y : Ω} (h : G x = G y) (i : I) :
    F.aux G i x = F.aux G i y := by
  unfold aux law
  rw [prob_eq_of_eq (p := F.p) (A := F.Y i) h]

namespace Hyp

section Finite

variable [Fintype S] [DecidableEq S]

lemma test_identity (h : F.Hyp) (G : Ω → R) (Z : Ω → S) (i : I) (f : M i × S → ℂ) :
    cav F.p (fun x => f (F.Y i x, Z x) - cav (F.aux G i x) (fun y => f (y, Z x))) =
      cav F.p (fun x => cav (prob F.p G (joint (F.Y i) Z) x) f -
        cav (productLaw (F.aux G i x) (prob F.p G Z x)) f) := by
  let g := fun x z => cav (F.aux G i x) (fun y => f (y,z))
  have hg : ∀ x y, G x = G y → g x = g y := by
    intro x y hxy
    unfold g
    rw [F.aux_eq_of_eq hxy]
  rw [cav_sub, cav_sub, cav_prob (F := fun _ => f) h.hp (fun _ _ _ => rfl)]
  apply congrArg (fun c => cav F.p (fun x => f (F.Y i x, Z x)) - c)
  refine (cav_prob (A := Z) h.hp hg).symm.trans ?_
  exact cav_congr fun x => by
    rw [cav_productLaw, cav_swap]

/-- Comparison of a row and a bounded test, integrated over all rows. -/
lemma test_change (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D)
    (f : ∀ i, M i × S → ℂ) (hE : 0 ≤ E) (hf : ∀ i z, ‖f i z‖ ≤ E) :
    ‖cav F.w (fun i => cav F.p (fun x => f i (F.Y i x, Z x) -
      cav (F.aux G i x) (fun y => f i (y, Z x))))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.testCost_le hG hZ) hE)
  rw [testCost, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  rw [h.test_identity, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  exact norm_cav_change_le _ _ (hf i)

end Finite

/-- Only the observed values of a test word enter its entropy. Its ambient
complex alphabet may be infinite. -/
theorem block_test (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) {Z : Ω → Fin N → ℂ} (hZ : ent F.p G Z ≤ F.D)
    (hE : 0 ≤ E) (hV : ∀ i y x, ‖pair (V i y) (Z x)‖ ≤ E) :
    ‖cav F.p (fun x => pair (F.observed V x - F.predicted G V x) (Z x))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  let Z' := Set.rangeFactorization Z
  have hZ' : ent F.p G Z' ≤ F.D := by
    rw [ent_congr_letter (A := Z') (B := Z) (fun x y => by simp [Z'])]
    exact hZ
  let f := fun i (z : M i × Set.range Z) => pair (V i z.1) z.2.val
  have hf : ∀ i z, ‖f i z‖ ≤ E := by
    intro i z
    obtain ⟨x, hx⟩ := z.2.property
    unfold f
    rw [← hx]
    exact hV i z.1 x
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.test_change hG hZ' f hE hf)
  rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [pair_sub, cav_sub]
  congr 1
  · exact pair_cav_left F.w (fun i => V i (F.Y i x)) (Z x)
  · exact (pair_cav_left F.w (fun i => F.meanRow G V i x) (Z x)).trans
      (cav_congr fun i => pair_cav_left (F.aux G i x) (V i) (Z x))

end Hyp
end ArrayChowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.RowEnergy
/-! # Recovering the energy of the conditional mean from distinct rows -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Pair test supported on distinct indices. -/
def distinctPair (V : ∀ i, M i → Fin N → ℂ) (i j : I) (z : M i × M j) : ℂ :=
  if i = j then 0 else pair (V i z.1) (V j z.2)

/-- The actual off-diagonal sum of the expected pairings. -/
def offDiag (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    distinctPair V i j (F.Y i x, F.Y j x)

/-- The corresponding off-diagonal sum in the auxiliary experiment. -/
def auxOffDiag (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x)

omit [Fintype I] in
lemma independent_pair (F : Model Ω I M B) (G : Ω → R)
    (V : ∀ i, M i → Fin N → ℂ) (i j : I) (x : Ω) :
    cav (F.independent G i j x) (distinctPair V i j) =
      if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x) := by
  by_cases hij : i = j
  · simp [distinctPair, hij, cav]
  unfold distinctPair
  simp only [ite_eq_right hij]
  exact pair_productLaw (F.aux G i x) (F.aux G j x) (V i) (V j)

omit [DecidableEq I] in
lemma full_energy (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) :
    (avg F.p (fun x => energy (F.predicted G V x)) : ℂ) =
      cav F.w (fun j => cav F.w (fun i => cav F.p (fun x =>
        pair (F.meanRow G V i x) (F.meanRow G V j x)))) := by
  rw [← cav_ofReal]
  simp_rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [← pair_self]
  refine (pair_cav_right (F.predicted G V x) F.w (fun j => F.meanRow G V j x)).trans ?_
  exact cav_congr fun j => pair_cav_left F.w (fun i => F.meanRow G V i x) (F.meanRow G V j x)

namespace Hyp

lemma pair_change (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z) :
    ‖F.offDiag V - F.auxOffDiag G V‖ ≤ E * (pairFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pairCost_le hG) hE)
  rw [offDiag, auxOffDiag, pairCost, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  have hact :
      cav F.p (fun x => distinctPair V i j (F.Y i x, F.Y j x)) =
      cav F.p (fun x => cav (F.actual G i j x) (distinctPair V i j)) :=
    (cav_prob (G := G) (A := joint (F.Y i) (F.Y j)) (F := fun _ => distinctPair V i j)
      h.hp (fun _ _ _ => rfl)).symm
  rw [hact, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  rw [← independent_pair F G V i j x]
  exact norm_cav_change_weighted _ _ (hV i j)

lemma diagonal_gap (h : F.Hyp) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.auxOffDiag G V‖ ≤
      (F.C / F.m) * E := by
  rw [full_energy, auxOffDiag, ← cav_sub]
  refine norm_cav_le h.hw h.hw1 fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg h.hw _).trans ?_
  refine le_trans (b := avg F.w (fun i => if i = j then E else 0)) ?_ ?_
  · refine avg_mono h.hw fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, cav_const h.hp1, sub_zero]
      exact norm_cav_le h.hp h.hp1 (hV j)
    · simp [hij]
  · simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (h.hwC j) hE

/-- Comparison of block energy with actual distinct-row pairings, including
the cost of restoring the diagonal of the conditional means. -/
theorem block_energy (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z)
    (hd : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.offDiag V‖ ≤
      E * ((pairFactor F.C + F.C) * Real.sqrt F.ε) := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hi : F.m⁻¹ ≤ Real.sqrt F.ε := (inv_le_rowError h.hm h.hA h.hD h.hχ).trans hε
  have h₁ := h.pair_change hG V hE hV
  rw [norm_sub_rev] at h₁
  rw [← sub_add_sub_cancel _ (F.auxOffDiag G V) (F.offDiag V)]
  refine (norm_add_le _ _).trans ((add_le_add (h.diagonal_gap G V hE hd) h₁).trans ?_)
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi h.hC) hE]

end Hyp
end ArrayChowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.RowResponse
/-! # Prime-row responses and conditional words -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Entropy.Row

section Response

variable {M M' : Type*} {N q r : ℕ} {K T : ℝ}
  {b : M → Fin q} {a : M → ℕ → ℂ} {b' : M' → Fin r} {a' : M' → ℕ → ℂ}

/-- Row contribution, including the divisibility multiplier. -/
def response (b : M → Fin q) (a : M → ℕ → ℂ) (y : M) (x : Fin N) : ℂ :=
  (spike (b y) x : ℂ) * a y (x.val / q)

lemma norm_response_le (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) (x : Fin N) :
    ‖response b a y x‖ ≤ spike (b y) x * K := by
  rw [response, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (ha _ _) (spike_nonneg ..)

lemma response_test_le (hN : 0 < N) (hq : q ≤ 2 * N) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) {Z : Fin N → ℂ} (hZ : ∀ x, ‖Z x‖ ≤ T) :
    ‖pair (response b a y) Z‖ ≤ 3 * (K * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw _) (fun x : Fin N => spike (b y) x * (K * T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul (norm_response_le ha y x) (hZ x) (norm_nonneg _)
      (mul_nonneg (spike_nonneg ..) hK)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hq _) (mul_nonneg hK hT)

lemma response_pair_le (ha : ∀ y k, ‖a y k‖ ≤ K) (ha' : ∀ y k, ‖a' y k‖ ≤ K)
    (y : M) (z : M') :
    ‖pair (N := N) (response b a y) (response b' a' z)‖ ≤ K ^ 2 * overlap N (b y) (b' z) := by
  refine (norm_pair_le _ _).trans ?_
  rw [overlap, ← mul_avg]
  refine avg_mono uniformLaw_nonneg fun x => ?_
  have h := norm_response_le (b := b) ha y x
  refine (mul_le_mul h (norm_response_le (b := b') ha' z x)
    (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq ?_
  ring

end Response

section Kernel

variable {M : Type*} [Fintype M] [DecidableEq M]
  {N q : ℕ} {K : ℝ} {u : M → ℝ} {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}

lemma aux_spike (hq : 0 < q) (hd : ∀ t, b (d t) = t) (u : M → ℝ) (x : Fin N) :
    avg (replaceLaw u b d (uniformLaw _)) (fun y => spike (b y) x) = 1 := by
  rw [avg_replaceLaw hd _ _ (fun t => spike t x)]
  exact uniform_spike hq x

lemma aux_response_le (hq : 0 < q) (hd : ∀ t, b (d t) = t)
    (hu : ∀ y, 0 ≤ u y) (ha : ∀ y k, ‖a y k‖ ≤ K) (x : Fin N) :
    ‖cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x)‖ ≤ K := by
  have h := replaceLaw_nonneg (b := b) (d := d) hu uniformLaw_nonneg
  refine ((norm_cav_le_avg h _).trans (avg_mono h (fun y => norm_response_le ha y x))).trans_eq ?_
  rw [avg_mul, aux_spike hq hd, one_mul]

/-- Conditional mean on the requested residue, with the zero word on a
null residue. Here `u` is the conditional distribution of the message. -/
lemma aux_response_eq (hq : 0 < q) (u : M → ℝ)
    (ha₀ : ∀ t k, a (d t) k = 0) (x : Fin N) :
    cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x) =
      cav u (fun y => if (b y).val = x.val % q then a y (x.val / q) else 0) /
        (atom u b ⟨x.val % q, Nat.mod_lt _ hq⟩ : ℂ) := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  change _ = _ / (atom u b t : ℂ)
  rw [div_eq_mul_inv, ← cav_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (b y).val = x.val % q
  · have ht : b y = t := Fin.ext hy
    dsimp only
    rw [response, spike, ite_eq_left hy.symm, ite_eq_left hy]
    unfold replaceLaw fiberDensity
    rw [ht]
    by_cases hm : atom u b t = 0
    · by_cases hy' : y = d t
      · simp [hm, hy', ha₀]
      simp [hm, hy']
    rw [ite_eq_right hm, uniformLaw, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv]
    have hq'' : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'
    field_simp
  · simp [response, spike, hy, Ne.symm hy]

end Kernel

section Conditional

variable {Ω R M : Type*} [Fintype Ω] [DecidableEq R] {N q : ℕ}

/-- Weights for the fibre of the common label intersected with a residue event. -/
def conditionalWeights (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (x : Ω) (n : Fin N) (y : Ω) :
    ℝ := if G y = G x ∧ (b y).val = n.val % q then p y else 0

/-- Conditional word on the requested residue. Division by zero gives zero. -/
def conditionalWord (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (a : Ω → ℕ → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav (conditionalWeights p G b x n) (fun y => a y (n.val / q)) /
    ((∑ y, conditionalWeights p G b x n y : ℝ) : ℂ)

variable [Fintype M] [DecidableEq M]

lemma cav_prob_eq_div (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (f : M → ℂ) :
    cav (prob p G Y x) f =
      cav (fun y => if G y = G x then p y else 0) (fun y => f (Y y)) / (mass p G x : ℂ) := by
  simp only [cav, prob, cond, fiber, sum_filter, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : G y = G x
  · simp [hy, mul_ite, apply_ite Complex.ofReal, ite_mul]
    ring
  simp [hy]

/-- The computed conditional row is the auxiliary mean on every fibre,
including null fibres and null residue events. -/
lemma aux_response_conditional {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (G : Ω → R) (Y : Ω → M) {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}
    (hq : 0 < q) (ha₀ : ∀ t k, a (d t) k = 0) (x : Ω) (n : Fin N) :
    cav (replaceLaw (prob p G Y x) b d (uniformLaw _)) (fun y => response b a y n) =
      conditionalWord p G (b ∘ Y) (a ∘ Y) x n := by
  let w := conditionalWeights p G (b ∘ Y) x n
  let t : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
  have hden : prob p G (b ∘ Y) x t = (∑ y, w y) / mass p G x := by
    unfold prob cond
    congr 1
    rw [fiber, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> simp [hy, w, conditionalWeights, Fin.ext_iff, t]
  have hnum : cav (fun y => if G y = G x then p y else 0)
      (fun y => if (b (Y y)).val = n.val % q then a (Y y) (n.val / q) else 0) =
      cav w (fun y => a (Y y) (n.val / q)) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
      simp [hy, ht, w, conditionalWeights]
  rw [aux_response_eq hq _ ha₀, atom_prob, hden, cav_prob_eq_div, hnum, Complex.ofReal_div]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with hx | hx
  · have hw : ∑ y, w y = 0 := by
      refine le_antisymm (le_trans ?_ hx.ge) (sum_nonneg fun y _ => ite_nonneg (hp y) le_rfl)
      rw [mass, fiber, sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
        simp [w, conditionalWeights, hy, ht, hp y]
    change _ = cav w (fun y => a (Y y) (n.val / q)) / ((∑ y, w y : ℝ) : ℂ)
    simp [hw]
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rfl

end Conditional
end ArrayChowla.Entropy.Row
end
end

-- Chowla.Entropy.RowFamily
/-! # Finite prime-row experiments

The sample space carries arbitrary real nonnegative probabilities. The
residue moduli can be any pairwise coprime integers at most twice the scale.
Word entries use natural number indices. A finite word can be extended by
zero outside its indexing interval. Only indices of the form `n / q i`
for `n < N` are read in the block calculations.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Entropy.Row

/-- Prime rows on a block, with weight, entropy and word bounds. -/
structure Family (Ω I : Type*) where
  N : ℕ
  P : ℕ
  q : I → ℕ
  p : Ω → ℝ
  w : I → ℝ
  b : ∀ i, Ω → Fin (q i)
  a : I → Ω → ℕ → ℂ
  K : ℝ
  D : ℝ
  W : ℝ
  χ : ℝ

namespace Family

variable {Ω I R : Type*} (F : Family Ω I)

/-- The single-row word in the actual experiment. -/
def row (i : I) (x : Ω) (n : Fin F.N) : ℂ := response (F.b i) (F.a i) x n

/-- The observed alphabet plus a zero-word message for each residue. -/
abbrev Msg (i : I) := Set.range (joint (F.b i) (F.a i)) ⊕ Fin (F.q i)

/-- Encoding of the residue and the entire word. -/
def message (i : I) (x : Ω) : F.Msg i :=
  Sum.inl (Set.rangeFactorization (joint (F.b i) (F.a i)) x)

/-- Read the residue, including for the fallback word. -/
def read (i : I) : F.Msg i → Fin (F.q i) := Sum.elim (fun z => z.val.1) id

/-- Read the word, with zeros on the extra messages. -/
def word (i : I) : F.Msg i → ℕ → ℂ := Sum.elim (fun z => z.val.2) (fun _ _ => 0)

/-- Row including the divisibility multiplier, as a function of the message. -/
def value (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (F.word i)

/-- Divisibility multiplier, as a function of the message. -/
def mark (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (fun _ _ => 1)

variable [Fintype I]

/-- Error parameter with the number of rows and the actual overlap cap. -/
def ε : ℝ := rowError (Fintype.card I) (overlapCap F.N F.P) F.D F.χ

/-- Mixture of rows. -/
def B (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.row i x n

/-- Mixture of normalized divisibility indicators, viewed as a complex word. -/
def ν (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => (spike (F.b i x) n : ℂ)

variable [Fintype Ω] [DecidableEq R]

/-- Row evaluated by conditional expectation, zero on null events. -/
def CRow (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) : ℂ :=
  conditionalWord F.p G (F.b i) (F.a i) x n

/-- Mixture of the conditional rows. -/
def C (G : Ω → R) (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.CRow G i x n

variable [DecidableEq I]

/-- Off-diagonal term in the row-pair identity. -/
def off : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.row i x) (F.row j x)

/-- The finite-message model of this experiment. -/
def model : Model Ω I F.Msg (fun i => Fin (F.q i)) where
  p := F.p
  w := F.w
  Y := F.message
  b := F.read
  d := fun _ => Sum.inr
  L := rowOverlap F.N F.q
  m := Fintype.card I
  A := overlapCap F.N F.P
  D := F.D
  χ := F.χ
  C := F.W

/-- Input assumptions. Only the upper half of the residue density bound is used. -/
structure Hyp : Prop where
  geo : Geometry F.N F.P F.q
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwW : ∀ i, F.w i ≤ F.W / Fintype.card I
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hW : 0 ≤ F.W
  hK : 0 ≤ F.K
  he : F.ε ≤ 1
  ha : ∀ i x k, ‖F.a i x k‖ ≤ F.K
  hY : ∀ i, entropy F.p (joint (F.b i) (F.a i)) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.b i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, Fin (F.q i))

omit [Fintype Ω] in
lemma observed_values : F.model.observed F.value = F.B := rfl

omit [Fintype Ω] in
lemma observed_marks : F.model.observed F.mark = F.ν := by
  funext x n
  refine cav_congr fun i => ?_
  change response (F.read i) (fun _ _ => 1) (F.message i x) n = (spike (F.b i x) n : ℂ)
  rw [response, mul_one]
  rfl

lemma offDiag_eq : F.model.offDiag F.value = F.off := rfl

variable {F}

namespace Hyp

lemma model_hyp (h : F.Hyp) : F.model.Hyp := by
  have hI : Nonempty I := by
    by_contra! h₀
    have h₁ := h.hw1
    simp [sum_of_isEmpty] at h₁
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨h.hp, h.hp1, h.hw, h.hw1, h.hwW, hm, one_le_overlapCap .., h.hD, h.hχ,
    h.hW, h.he, ?_, h.hc, (fun _ _ => rfl), rowOverlap_diag F.N F.q, rowOverlap_symm F.N F.q,
    rowOverlap_nonneg F.N F.q, h.geo.bound, h.geo.mean⟩
  intro i
  refine le_trans (le_of_eq ?_) (h.hY i)
  apply entropy_congr
  intro x y
  change F.message i x = F.message i y ↔ _
  simp [message]

lemma word_bound (h : F.Hyp) (i : I) (y : F.Msg i) (k : ℕ) : ‖F.word i y k‖ ≤ F.K := by
  cases y with
  | inl z =>
    obtain ⟨x, hx⟩ := z.property
    change ‖z.val.2 k‖ ≤ _
    rw [← hx]
    exact h.ha i x k
  | inr _ => simpa [word] using h.hK

lemma conditional_values (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    F.model.meanRow G F.value i x = F.CRow G i x := by
  funext n
  exact aux_response_conditional h.hp G (F.message i) (b := F.read i) (d := Sum.inr)
    (a := F.word i) (h.geo.hq i) (fun _ _ => rfl) x n

lemma predicted_values (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.value = F.C G := by
  funext x n
  exact cav_congr fun i => congrFun (h.conditional_values G i x) n

lemma conditional_bound (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) :
    ‖F.CRow G i x n‖ ≤ F.K := by
  rw [← h.conditional_values]
  exact aux_response_le (h.geo.hq i) (b := F.read i) (d := Sum.inr)
    (fun _ => rfl) (prob_nonneg (A := F.message i) (G := G) h.hp x) (h.word_bound i) n

lemma predicted_marks (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.mark = fun _ _ => 1 := by
  funext x n
  refine (cav_congr (g := fun _ => 1) fun i => ?_).trans (cav_const h.hw1 _)
  change cav (replaceLaw (prob F.p G (F.message i) x) (F.read i) Sum.inr (uniformLaw _))
    (fun y => response (F.read i) (fun _ _ => 1) y n) = 1
  simp only [response, mul_one, cav_ofReal]
  rw [aux_spike (h.geo.hq i) (fun _ => rfl), Complex.ofReal_one]

lemma distinct_bound (h : F.Hyp) (i j : I) (z : F.Msg i × F.Msg j) :
    ‖Model.distinctPair F.value i j z‖ ≤ F.K ^ 2 * F.model.K i j z := by
  change ‖if i = j then (0 : ℂ) else pair (F.value i z.1) (F.value j z.2)‖ ≤
    F.K ^ 2 * rowOverlap F.N F.q i j (F.read i z.1) (F.read j z.2)
  by_cases hij : i = j
  · simp [rowOverlap, hij]
  simp only [rowOverlap, ite_eq_right hij]
  exact response_pair_le (b := F.read i) (b' := F.read j) (h.word_bound i)
    (h.word_bound j) z.1 z.2

end Hyp
end Family
end ArrayChowla.Entropy.Row
end
end
