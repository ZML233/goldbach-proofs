import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteChannelSchur
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.Topology.MetricSpace.Lipschitz

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueAttenuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem residueChannel_square_bound {Ω D R : Type*}
    [Fintype Ω] [Fintype D] [Fintype R] [Nonempty R]
    (w : Ω → ℝ) (μ : D → ℝ) (p : Ω → D × R → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hμ : ∀ d, 0 < μ d)
    (G : D → D → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ d e r s,
      |finiteTwoSplitKernel w (fun a : D × R => μ a.1) p (d, r) (e, s) - G d e| ≤ ε)
    (f : Ω → ℝ) :
    (∑ a : D × R, μ a.1 *
      (finiteChannel w (fun a : D × R => μ a.1) p f a -
        finiteResidueAverage (fun t => finiteChannel w (fun a : D × R => μ a.1) p f (a.1, t))) ^ 2) ≤
      (4 * ε * ∑ a : D × R, μ a.1) * ∑ s, w s * f s ^ 2 := by
  have hrow (a : D × R) :
      (∑ b : D × R, μ b.1 * |finiteTwoSplitKernel w (fun a : D × R => μ a.1)
        (residueCenteredTransition p) a b|) ≤ 4 * ε * ∑ b : D × R, μ b.1 := by
    calc
      _ ≤ ∑ b : D × R, μ b.1 * (4 * ε) := by
        apply sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left
          (finiteTwoSplitKernel_centered_abs_le w μ p G hK a.1 b.1 a.2 b.2)
          (hμ b.1).le
      _ = _ := by rw [← sum_mul]; ring
  have hbound := finiteChannel_square_of_kernel_rows w (fun a : D × R => μ a.1)
    (residueCenteredTransition p) hw (fun a => hμ a.1)
    (mul_nonneg (mul_nonneg (by norm_num) hε)
      (sum_nonneg fun a _ => (hμ a.1).le)) hrow f
  convert hbound using 1
  apply sum_congr rfl
  intro a _
  rw [finiteChannel_residueCentered]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CenteredKernelRows.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

theorem finiteResidueAverage_nonneg {R : Type*} [Fintype R]
    (f : R → ℝ) (hf : ∀ r, 0 ≤ f r) : 0 ≤ finiteResidueAverage f := by
  exact div_nonneg (Finset.sum_nonneg fun r _ => hf r) (Nat.cast_nonneg _)

theorem finiteResidueAverage_mono {R : Type*} [Fintype R]
    (f g : R → ℝ) (hfg : ∀ r, f r ≤ g r) :
    finiteResidueAverage f ≤ finiteResidueAverage g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hfg r)
    (Nat.cast_nonneg _)

theorem finiteResidueAverage_le {R : Type*} [Fintype R] [Nonempty R]
    (f : R → ℝ) {C : ℝ} (hf : ∀ r, f r ≤ C) : finiteResidueAverage f ≤ C := by
  simpa only [finiteResidueAverage_const] using
    finiteResidueAverage_mono f (fun _ => C) hf

theorem sum_finiteResidueAverage {R : Type*} [Fintype R] [Nonempty R]
    (f : R → ℝ) : (∑ _r : R, finiteResidueAverage f) = ∑ r, f r := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, finiteResidueAverage]
  field_simp

theorem weighted_sum_residueAverage {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R] (μ : D → ℝ) (f : D × R → ℝ) :
    (∑ a : D × R, μ a.1 * finiteResidueAverage (fun t => f (a.1, t))) =
      ∑ a : D × R, μ a.1 * f a := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [← finiteResidueAverage_const_mul]
  exact sum_finiteResidueAverage (fun t => μ d * f (d, t))

theorem residueCenteredKernel_add {D R : Type*} [Fintype R]
    (K L : D × R → D × R → ℝ) (a b : D × R) :
    residueCenteredKernel (fun a b => K a b + L a b) a b =
      residueCenteredKernel K a b + residueCenteredKernel L a b := by
  unfold residueCenteredKernel
  simp only [finiteResidueAverage_add]
  ring


theorem residueCenteredKernel_nonneg_rows {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R]
    (μ : D → ℝ) (K : D × R → D × R → ℝ)
    (hμ : ∀ d, 0 ≤ μ d) (hK : ∀ a b, 0 ≤ K a b) {C : ℝ}
    (hrow : ∀ a, (∑ b : D × R, μ b.1 * K a b) ≤ C) (a : D × R) :
    (∑ b : D × R, μ b.1 * |residueCenteredKernel K a b|) ≤ 4 * C := by
  have hfirst : (∑ b : D × R, μ b.1 *
      finiteResidueAverage (fun t => K (a.1, t) b)) ≤ C := by
    simp_rw [← finiteResidueAverage_const_mul]
    rw [← finiteResidueAverage_sum]
    exact finiteResidueAverage_le _ (fun t => hrow (a.1, t))
  have hsecond : (∑ b : D × R, μ b.1 *
      finiteResidueAverage (fun u => K a (b.1, u))) ≤ C := by
    rw [weighted_sum_residueAverage]
    exact hrow a
  have hboth : (∑ b : D × R, μ b.1 *
      finiteResidueAverage (fun t =>
        finiteResidueAverage (fun u => K (a.1, t) (b.1, u)))) ≤ C := by
    simp_rw [← finiteResidueAverage_const_mul]
    rw [← finiteResidueAverage_sum]
    apply finiteResidueAverage_le
    intro t
    simp_rw [finiteResidueAverage_const_mul]
    rw [weighted_sum_residueAverage]
    exact hrow (a.1, t)
  have hp (b : D × R) : |residueCenteredKernel K a b| ≤
      K a b + finiteResidueAverage (fun t => K (a.1, t) b) +
        finiteResidueAverage (fun u => K a (b.1, u)) +
          finiteResidueAverage (fun t =>
            finiteResidueAverage (fun u => K (a.1, t) (b.1, u))) := by
    have h₀ := hK a b
    have h₁ := finiteResidueAverage_nonneg _ (fun t => hK (a.1, t) b)
    have h₂ := finiteResidueAverage_nonneg _ (fun u => hK a (b.1, u))
    have h₃ := finiteResidueAverage_nonneg _ (fun t =>
      finiteResidueAverage_nonneg _ (fun u => hK (a.1, t) (b.1, u)))
    unfold residueCenteredKernel
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ b : D × R, μ b.1 *
        (K a b + finiteResidueAverage (fun t => K (a.1, t) b) +
          finiteResidueAverage (fun u => K a (b.1, u)) +
            finiteResidueAverage (fun t =>
              finiteResidueAverage (fun u => K (a.1, t) (b.1, u)))) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hp b) (hμ b.1)
    _ ≤ 4 * C := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith [hrow a]


theorem residueCenteredKernel_rows_of_discarded {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R]
    (μ : D → ℝ) (K L H : D × R → D × R → ℝ) (G : D → D → ℝ)
    (hμ : ∀ d, 0 ≤ μ d) (hL : ∀ a b, 0 ≤ L a b)
    (hdecomp : ∀ a b, K a b = L a b + H a b) {C ε : ℝ}
    (hrow : ∀ a, (∑ b : D × R, μ b.1 * L a b) ≤ C)
    (hflat : ∀ d e r s, |H (d, r) (e, s) - G d e| ≤ ε) (a : D × R) :
    (∑ b : D × R, μ b.1 * |residueCenteredKernel K a b|) ≤
      4 * C + 4 * ε * ∑ b : D × R, μ b.1 := by
  have hKeq : K = fun a b => L a b + H a b := by
    funext a b
    exact hdecomp a b
  rw [hKeq]
  simp_rw [residueCenteredKernel_add]
  calc
    _ ≤ ∑ b : D × R, μ b.1 *
        (|residueCenteredKernel L a b| + |residueCenteredKernel H a b|) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (abs_add_le _ _) (hμ b.1)
    _ = (∑ b : D × R, μ b.1 * |residueCenteredKernel L a b|) +
        ∑ b : D × R, μ b.1 * |residueCenteredKernel H a b| := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ 4 * C + ∑ b : D × R, μ b.1 * (4 * ε) := by
      apply add_le_add (residueCenteredKernel_nonneg_rows μ L hμ hL hrow a)
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (residueCenteredKernel_abs_le H G hflat a.1 b.1 a.2 b.2) (hμ b.1)
    _ = _ := by rw [← Finset.sum_mul]; ring


theorem residueChannel_square_of_discarded {Ω D R : Type*}
    [Fintype Ω] [Fintype D] [Fintype R] [Nonempty R]
    (w : Ω → ℝ) (μ : D → ℝ) (p : Ω → D × R → ℝ)
    (L H : D × R → D × R → ℝ) (G : D → D → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ d, 0 < μ d) (hL : ∀ a b, 0 ≤ L a b)
    (hdecomp : ∀ a b, finiteTwoSplitKernel w (fun a : D × R => μ a.1) p a b =
      L a b + H a b) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hrow : ∀ a, (∑ b : D × R, μ b.1 * L a b) ≤ C)
    (hflat : ∀ d e r s, |H (d, r) (e, s) - G d e| ≤ ε) (f : Ω → ℝ) :
    (∑ a : D × R, μ a.1 *
      (finiteChannel w (fun a : D × R => μ a.1) p f a -
        finiteResidueAverage (fun t =>
          finiteChannel w (fun a : D × R => μ a.1) p f (a.1, t))) ^ 2) ≤
      (4 * C + 4 * ε * ∑ a : D × R, μ a.1) * ∑ x, w x * f x ^ 2 := by
  have hrows (a : D × R) :
      (∑ b : D × R, μ b.1 * |finiteTwoSplitKernel w (fun a : D × R => μ a.1)
        (residueCenteredTransition p) a b|) ≤
        4 * C + 4 * ε * ∑ b : D × R, μ b.1 := by
    have hk (a b : D × R) :
        finiteTwoSplitKernel w (fun a : D × R => μ a.1)
          (residueCenteredTransition p) a b =
          residueCenteredKernel (finiteTwoSplitKernel w (fun a : D × R => μ a.1) p) a b := by
      rcases a with ⟨d, r⟩
      rcases b with ⟨e, s⟩
      exact finiteTwoSplitKernel_residueCentered w μ p d e r s
    simp_rw [hk]
    exact residueCenteredKernel_rows_of_discarded μ _ L H G
      (fun d => (hμ d).le) hL hdecomp hrow hflat a
  have hbound := finiteChannel_square_of_kernel_rows w (fun a : D × R => μ a.1)
    (residueCenteredTransition p) hw (fun a => hμ a.1)
    (add_nonneg (mul_nonneg (by norm_num) hC)
      (mul_nonneg (mul_nonneg (by norm_num) hε)
        (Finset.sum_nonneg fun a _ => (hμ a.1).le))) hrows f
  convert hbound using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [finiteChannel_residueCentered]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FlatExclusiveKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators


noncomputable def exclusiveProductKernel {C D R : Type*} [Fintype C]
    (w : C → ℝ) (μ : D → ℝ) (p : C → D × R → ℝ) (a b : D × R) : ℝ :=
  (∑ c, w c * p c a * p c b) / (μ a.1 * μ b.1)

noncomputable def flatExclusiveKernel {C D : Type*} [Fintype C]
    (w : C → ℝ) (μ : D → ℝ) (v : C → D → ℝ) (d e : D) : ℝ :=
  (∑ c, w c * v c d * v c e) / (μ d * μ e)

theorem exclusiveProductKernel_eq_finiteTwoSplitKernel {C D R : Type*}
    [Fintype C] [Fintype D] [Fintype R]
    (w : C → ℝ) (μ : D → ℝ) (p : C → D × R → ℝ) (a b : D × R) :
    exclusiveProductKernel w μ p a b =
      finiteTwoSplitKernel w (fun a : D × R => μ a.1) p a b := rfl

theorem local_profile_abs_le {a v η : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hlocal : |a - v| ≤ η) : |v| ≤ 1 + η := by
  calc
    |v| = |a + (v - a)| := by congr 1; ring
    _ ≤ |a| + |v - a| := abs_add_le _ _
    _ = a + |a - v| := by rw [abs_of_nonneg ha₀, abs_sub_comm]
    _ ≤ 1 + η := add_le_add ha₁ hlocal


theorem exclusive_probability_product_error {a b u v η : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hη : 0 ≤ η) (ha : |a - u| ≤ η) (hb : |b - v| ≤ η) :
    |a * b - u * v| ≤ 2 * η + η ^ 2 := by
  have hu := local_profile_abs_le ha₀ ha₁ ha
  have hbabs : |b| ≤ 1 := by simpa only [abs_of_nonneg hb₀] using hb₁
  calc
    |a * b - u * v| = |(a - u) * b + u * (b - v)| := by congr 1; ring
    _ ≤ |(a - u) * b| + |u * (b - v)| := abs_add_le _ _
    _ = |a - u| * |b| + |u| * |b - v| := by rw [abs_mul, abs_mul]
    _ ≤ η * 1 + (1 + η) * η := add_le_add
      (mul_le_mul ha hbabs (abs_nonneg _) hη)
      (mul_le_mul hu hb (abs_nonneg _) (by linarith))
    _ = 2 * η + η ^ 2 := by ring


theorem exclusiveProductKernel_flat_error {C D R : Type*} [Fintype C]
    (w : C → ℝ) (μ : D → ℝ) (p : C → D × R → ℝ) (v : C → D → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hwnorm : ∑ c, w c = 1)
    (hμ : ∀ d, 0 < μ d) (hp₀ : ∀ c a, 0 ≤ p c a) (hp₁ : ∀ c a, p c a ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hlocal : ∀ c d r, |p c (d, r) - v c d| ≤ η) (d e : D) (r s : R) :
    |exclusiveProductKernel w μ p (d, r) (e, s) - flatExclusiveKernel w μ v d e| ≤
      (2 * η + η ^ 2) / (μ d * μ e) := by
  have hnum : |(∑ c, w c * p c (d, r) * p c (e, s)) -
      ∑ c, w c * v c d * v c e| ≤ 2 * η + η ^ 2 := by
    calc
      _ = |∑ c, w c * (p c (d, r) * p c (e, s) - v c d * v c e)| := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ ≤ ∑ c, |w c * (p c (d, r) * p c (e, s) - v c d * v c e)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c, w c * |p c (d, r) * p c (e, s) - v c d * v c e| := by
        simp_rw [abs_mul, abs_of_nonneg (hw _)]
      _ ≤ ∑ c, w c * (2 * η + η ^ 2) := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_left
          (exclusive_probability_product_error (hp₀ c _) (hp₁ c _) (hp₀ c _) (hp₁ c _)
            hη (hlocal c d r) (hlocal c e s)) (hw c)
      _ = 2 * η + η ^ 2 := by rw [← Finset.sum_mul, hwnorm, one_mul]
  unfold exclusiveProductKernel flatExclusiveKernel
  rw [← sub_div, abs_div, abs_of_pos (mul_pos (hμ d) (hμ e))]
  exact div_le_div_of_nonneg_right hnum (mul_nonneg (hμ d).le (hμ e).le)


theorem exclusiveProductKernel_flat_error_uniform {C D R : Type*} [Fintype C]
    (w : C → ℝ) (μ : D → ℝ) (p : C → D × R → ℝ) (v : C → D → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hwnorm : ∑ c, w c = 1)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ d, m ≤ μ d)
    (hp₀ : ∀ c a, 0 ≤ p c a) (hp₁ : ∀ c a, p c a ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hlocal : ∀ c d r, |p c (d, r) - v c d| ≤ η) (d e : D) (r s : R) :
    |exclusiveProductKernel w μ p (d, r) (e, s) - flatExclusiveKernel w μ v d e| ≤
      (2 * η + η ^ 2) / (m * m) := by
  have hμ (d : D) : 0 < μ d := hm.trans_le (hmin d)
  exact (exclusiveProductKernel_flat_error w μ p v hw hwnorm hμ hp₀ hp₁ hη hlocal
    d e r s).trans (div_le_div_of_nonneg_left
      (add_nonneg (mul_nonneg (by norm_num) hη) (sq_nonneg η)) (mul_pos hm hm)
      (mul_le_mul (hmin d) (hmin e) hm.le (hμ d).le))


theorem residueChannel_square_of_exclusive_local_law {Ω C D R : Type*}
    [Fintype Ω] [Fintype C] [Fintype D] [Fintype R] [Nonempty R]
    (wΩ : Ω → ℝ) (μ : D → ℝ) (q : Ω → D × R → ℝ)
    (w : C → ℝ) (p : C → D × R → ℝ) (v : C → D → ℝ)
    (L : D × R → D × R → ℝ)
    (hwΩ : ∀ x, 0 ≤ wΩ x) (hw : ∀ c, 0 ≤ w c) (hwnorm : ∑ c, w c = 1)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ d, m ≤ μ d)
    (hp₀ : ∀ c a, 0 ≤ p c a) (hp₁ : ∀ c a, p c a ≤ 1)
    (hL : ∀ a b, 0 ≤ L a b)
    (hdecomp : ∀ a b, finiteTwoSplitKernel wΩ (fun a : D × R => μ a.1) q a b =
      L a b + exclusiveProductKernel w μ p a b)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hrow : ∀ a, (∑ b : D × R, μ b.1 * L a b) ≤ B)
    (hlocal : ∀ c d r, |p c (d, r) - v c d| ≤ η) (f : Ω → ℝ) :
    (∑ a : D × R, μ a.1 *
      (finiteChannel wΩ (fun a : D × R => μ a.1) q f a -
        finiteResidueAverage (fun t =>
          finiteChannel wΩ (fun a : D × R => μ a.1) q f (a.1, t))) ^ 2) ≤
      (4 * B + 4 * ((2 * η + η ^ 2) / (m * m)) * ∑ a : D × R, μ a.1) *
        ∑ x, wΩ x * f x ^ 2 := by
  exact residueChannel_square_of_discarded wΩ μ q L (exclusiveProductKernel w μ p)
    (flatExclusiveKernel w μ v) hwΩ (fun d => hm.trans_le (hmin d)) hL hdecomp hB
    (div_nonneg (add_nonneg (mul_nonneg (by norm_num) hη) (sq_nonneg η))
      (mul_nonneg hm.le hm.le)) hrow
    (exclusiveProductKernel_flat_error_uniform w μ p v hw hwnorm hm hmin hp₀ hp₁ hη hlocal) f

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/IndependentKernelSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

def categoryToTriple (S : SplitCategories) : Bool × Bool × Bool :=
  (decide ((0 : Fin 3) ∈ S.val), decide ((1 : Fin 3) ∈ S.val),
    decide ((2 : Fin 3) ∈ S.val))

def tripleToCategory (b : Bool × Bool × Bool) : SplitCategories :=
  ⟨Finset.univ.filter (fun j : Fin 3 =>
    (if j = 0 then b.1 else if j = 1 then b.2.1 else b.2.2) = true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem tripleToCategory_categoryToTriple (S : SplitCategories) :
    tripleToCategory (categoryToTriple S) = S := by
  apply Subtype.ext
  apply Finset.ext
  intro j
  fin_cases j <;> simp [tripleToCategory, categoryToTriple]

theorem categoryToTriple_tripleToCategory (b : Bool × Bool × Bool) :
    categoryToTriple (tripleToCategory b) = b := by
  rcases b with ⟨b₀, b₁, b₂⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

def categoryTripleEquiv (ι : Type*) :
    (ι → SplitCategories) ≃ (ι → Bool) × (ι → Bool) × (ι → Bool) where
  toFun y := (fun i => (categoryToTriple (y i)).1,
    fun i => (categoryToTriple (y i)).2.1, fun i => (categoryToTriple (y i)).2.2)
  invFun x i := tripleToCategory (x.1 i, x.2.1 i, x.2.2 i)
  left_inv y := by
    funext i
    exact tripleToCategory_categoryToTriple (y i)
  right_inv x := by
    rcases x with ⟨c, e₁, e₂⟩
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (categoryToTriple_tripleToCategory (c i, e₁ i, e₂ i))
    · apply Prod.ext <;> funext i
      · exact congrArg (fun b => b.2.1) (categoryToTriple_tripleToCategory (c i, e₁ i, e₂ i))
      · exact congrArg (fun b => b.2.2) (categoryToTriple_tripleToCategory (c i, e₁ i, e₂ i))


theorem independentCategoryMass_triple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y : ι → SplitCategories) :
    bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i) y =
      bernoulliSiteMass q ((categoryTripleEquiv ι y).1) *
      bernoulliSiteMass q ((categoryTripleEquiv ι y).2.1) *
      bernoulliSiteMass q ((categoryTripleEquiv ι y).2.2) :=
  independentCategoryProductMass_factor q y

theorem independentCategory_triple_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (F : (ι → Bool) → (ι → Bool) → (ι → Bool) → ℝ) :
    (∑ y, bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i) y *
      F ((categoryTripleEquiv ι y).1) ((categoryTripleEquiv ι y).2.1)
        ((categoryTripleEquiv ι y).2.2)) =
      ∑ c, ∑ e₁, ∑ e₂,
        bernoulliSiteMass q c * bernoulliSiteMass q e₁ * bernoulliSiteMass q e₂ * F c e₁ e₂ := by
  simp_rw [independentCategoryMass_triple]
  rw [(categoryTripleEquiv ι).sum_comp
    (fun x => bernoulliSiteMass q x.1 * bernoulliSiteMass q x.2.1 *
      bernoulliSiteMass q x.2.2 * F x.1 x.2.1 x.2.2)]
  simp only [Fintype.sum_prod_type]

theorem categoryPrimeProduct_eq_retained (Q : Finset ℕ) (y : Q → SplitCategories) :
    independentSplitProducts Q y =
      (retainedPrimeProduct Q ((categoryTripleEquiv Q y).1) *
        retainedPrimeProduct Q ((categoryTripleEquiv Q y).2.1),
       retainedPrimeProduct Q ((categoryTripleEquiv Q y).1) *
        retainedPrimeProduct Q ((categoryTripleEquiv Q y).2.2)) := by
  simp [independentSplitProducts, categoryPrimeProduct, retainedPrimeProduct,
    categoryTripleEquiv, categoryToTriple]

section Cutoff

variable {C E A : Type*} [Fintype C] [Fintype E] [DecidableEq A]

noncomputable def independentPairMass (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (a b : A) : ℝ :=
  ∑ c, w c * optionCellMass v (cell c) a * optionCellMass v (cell c) b

theorem independentPairMass_eq_triple (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (a b : A) :
    independentPairMass w v cell a b =
      ∑ c, ∑ e₁, ∑ e₂,
        if cell c e₁ = some a ∧ cell c e₂ = some b then w c * v e₁ * v e₂ else 0 := by
  unfold independentPairMass optionCellMass
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e₁ _
  apply Finset.sum_congr rfl
  intro e₂ _
  by_cases ha : cell c e₁ = some a <;> by_cases hb : cell c e₂ = some b <;>
    simp [ha, hb]

noncomputable def lowUnionExclusiveMass (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low] (a b : A) : ℝ :=
  ∑ c, ∑ e₁, ∑ e₂,
    if (low e₁ ∨ low e₂) ∧ cell c e₁ = some a ∧ cell c e₂ = some b
      then w c * v e₁ * v e₂ else 0

noncomputable def highExclusiveCell (v : E → ℝ) (cell : C → E → Option A)
    (low : E → Prop) [DecidablePred low] (c : C) (a : A) : ℝ :=
  optionCellMass (fun e => if low e then 0 else v e) (cell c) a

omit [Fintype C] in
theorem highExclusiveCell_eq_sum (v : E → ℝ) (cell : C → E → Option A)
    (low : E → Prop) [DecidablePred low] (c : C) (a : A) :
    highExclusiveCell v cell low c a =
      ∑ e, if ¬low e ∧ cell c e = some a then v e else 0 := by
  unfold highExclusiveCell optionCellMass
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : low e <;> by_cases hc : cell c e = some a <;> simp [hl, hc]

omit [Fintype C] in
theorem highExclusiveCell_nonneg (v : E → ℝ) (cell : C → E → Option A)
    (low : E → Prop) [DecidablePred low] (hv : ∀ e, 0 ≤ v e) (c : C) (a : A) :
    0 ≤ highExclusiveCell v cell low c a := by
  apply optionCellMass_nonneg
  intro e
  split_ifs <;> [exact le_rfl; exact hv e]

omit [Fintype C] in
theorem highExclusiveCell_le_one (v : E → ℝ) (cell : C → E → Option A)
    (low : E → Prop) [DecidablePred low] (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1)
    (c : C) (a : A) : highExclusiveCell v cell low c a ≤ 1 := by
  rw [highExclusiveCell_eq_sum, ← hv1]
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> [exact le_rfl; exact hv e]

theorem independentPairMass_cutoff (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low] (a b : A) :
    independentPairMass w v cell a b = lowUnionExclusiveMass w v cell low a b +
      ∑ c, w c * highExclusiveCell v cell low c a * highExclusiveCell v cell low c b := by
  rw [independentPairMass_eq_triple]
  unfold lowUnionExclusiveMass
  simp_rw [highExclusiveCell_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm (f := fun e₂ e₁ =>
    w c * (if ¬low e₁ ∧ cell c e₁ = some a then v e₁ else 0) *
      (if ¬low e₂ ∧ cell c e₂ = some b then v e₂ else 0))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e₁ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e₂ _
  by_cases hl₁ : low e₁ <;> by_cases hl₂ : low e₂ <;>
    by_cases ha : cell c e₁ = some a <;> by_cases hb : cell c e₂ = some b <;>
    simp [hl₁, hl₂, ha, hb]

theorem lowUnionExclusiveMass_nonneg (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (a b : A) :
    0 ≤ lowUnionExclusiveMass w v cell low a b := by
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro e₁ _
  apply Finset.sum_nonneg
  intro e₂ _
  split_ifs <;> [exact mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂); exact le_rfl]

theorem lowUnionExclusiveMass_le_sides (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (a b : A) :
    lowUnionExclusiveMass w v cell low a b ≤
      lowExclusiveMass w v cell low a b + lowExclusiveMass w v cell low b a := by
  rw [lowExclusiveMass_eq_triple, lowExclusiveMass_eq_triple]
  unfold lowUnionExclusiveMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [Finset.sum_comm (f := fun e₂ e₁ =>
    if low e₂ ∧ cell c e₁ = some a ∧ cell c e₂ = some b then w c * v e₁ * v e₂ else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e₁ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e₂ _
  have h := mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂)
  by_cases hl₁ : low e₁ <;> by_cases hl₂ : low e₂ <;>
    by_cases ha : cell c e₁ = some a <;> by_cases hb : cell c e₂ = some b <;>
    simp [hl₁, hl₂, ha, hb] <;> nlinarith

noncomputable def lowUnionExclusiveKernel (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (μ : A → ℝ) (a b : A) : ℝ := lowUnionExclusiveMass w v cell low a b / (μ a * μ b)

theorem lowUnionExclusiveKernel_nonneg (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low] (μ : A → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (hμ : ∀ a, 0 ≤ μ a) (a b : A) :
    0 ≤ lowUnionExclusiveKernel w v cell low μ a b :=
  div_nonneg (lowUnionExclusiveMass_nonneg w v cell low hw hv a b)
    (mul_nonneg (hμ a) (hμ b))


theorem lowUnionExclusiveKernel_weighted_rows [Fintype A]
    (w : C → ℝ) (v : E → ℝ) (cell : C → E → Option A)
    (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1)
    {m H : ℝ} (hm : 0 < m)
    (hmarginal : ∀ a, independentCellMarginal w v cell a ≤ H * m)
    (hcommon : ∀ e, low e → ∀ b, optionCellMass w (fun c => cell c e) b ≤ H * m)
    (a : A) :
    (∑ b, m * lowUnionExclusiveKernel w v cell low (fun _ => m) a b) ≤
      2 * lowExclusiveProbability v low * H := by
  have hσ := lowExclusiveProbability_nonneg v low hv
  have he (b : A) : m * lowUnionExclusiveKernel w v cell low (fun _ => m) a b =
      lowUnionExclusiveMass w v cell low a b / m := by
    unfold lowUnionExclusiveKernel
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div]
  have hsum : (∑ b, lowUnionExclusiveMass w v cell low a b) ≤
      lowExclusiveProbability v low * independentCellMarginal w v cell a +
        lowExclusiveProbability v low * (H * m) := by
    calc
      _ ≤ ∑ b, (lowExclusiveMass w v cell low a b + lowExclusiveMass w v cell low b a) :=
        Finset.sum_le_sum fun b _ => lowUnionExclusiveMass_le_sides w v cell low hw hv a b
      _ = (∑ b, lowExclusiveMass w v cell low a b) +
          ∑ b, lowExclusiveMass w v cell low b a := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (lowExclusiveMass_row w v cell low hw hv a)
        (lowExclusiveMass_column w v cell low hw hv hv1 hcommon a)
  calc
    _ ≤ (lowExclusiveProbability v low * independentCellMarginal w v cell a +
        lowExclusiveProbability v low * (H * m)) / m := div_le_div_of_nonneg_right hsum hm.le
    _ ≤ (lowExclusiveProbability v low * (H * m) +
        lowExclusiveProbability v low * (H * m)) / m :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (hmarginal a) hσ) le_rfl) hm.le
    _ = _ := by field_simp; ring

end Cutoff

noncomputable def primeProductCell {A : Type*} (Q : Finset ℕ) (cell : ℕ → Option A)
    (c e : Q → Bool) : Option A := cell (retainedPrimeProduct Q c * retainedPrimeProduct Q e)

theorem independentPrimeCellMass_eq_pair {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (q : Q → ℝ) (cell : ℕ → Option A) (a b : A) :
    (∑ y, if cell (independentSplitProducts Q y).1 = some a ∧
        cell (independentSplitProducts Q y).2 = some b then
      bernoulliProductMass Finset.univ (fun p (_ : Fin 3) => q p) y else 0) =
      independentPairMass (bernoulliSiteMass q) (bernoulliSiteMass q)
        (primeProductCell Q cell) a b := by
  have h := independentCategory_triple_test q
    (fun c e₁ e₂ => if primeProductCell Q cell c e₁ = some a ∧
      primeProductCell Q cell c e₂ = some b then 1 else 0)
  rw [independentPairMass_eq_triple]
  convert h using 1
  · apply Finset.sum_congr rfl
    intro y _
    rw [categoryPrimeProduct_eq_retained]
    change (if primeProductCell Q cell ((categoryTripleEquiv Q y).1)
        ((categoryTripleEquiv Q y).2.1) = some a ∧
      primeProductCell Q cell ((categoryTripleEquiv Q y).1)
        ((categoryTripleEquiv Q y).2.2) = some b then
      bernoulliProductMass Finset.univ (fun p (_ : Fin 3) => q p) y else 0) = _
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e₁ _
    apply Finset.sum_congr rfl
    intro e₂ _
    simp only [mul_ite, mul_one, mul_zero]

theorem independentPairKernel_cutoff {C E D R : Type*}
    [Fintype C] [Fintype E] [DecidableEq D] [DecidableEq R]
    (w : C → ℝ) (v : E → ℝ) (cell : C → E → Option (D × R))
    (low : E → Prop) [DecidablePred low] (μ : D → ℝ) (a b : D × R) :
    independentPairMass w v cell a b / (μ a.1 * μ b.1) =
      lowUnionExclusiveKernel w v cell low (fun a : D × R => μ a.1) a b +
      exclusiveProductKernel w μ (highExclusiveCell v cell low) a b := by
  rw [independentPairMass_cutoff w v cell low a b]
  exact add_div _ _ _


theorem independentPrimeKernel_cutoff {D R : Type*} [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (q : Q → ℝ) (cell : ℕ → Option (D × R))
    (low : (Q → Bool) → Prop) [DecidablePred low] (μ : D → ℝ) (a b : D × R) :
    (∑ y, if cell (independentSplitProducts Q y).1 = some a ∧
        cell (independentSplitProducts Q y).2 = some b then
      bernoulliProductMass Finset.univ (fun p (_ : Fin 3) => q p) y else 0) /
        (μ a.1 * μ b.1) =
      lowUnionExclusiveKernel (bernoulliSiteMass q) (bernoulliSiteMass q)
        (primeProductCell Q cell) low (fun a : D × R => μ a.1) a b +
      exclusiveProductKernel (bernoulliSiteMass q) μ
        (highExclusiveCell (bernoulliSiteMass q) (primeProductCell Q cell) low) a b := by
  rw [independentPrimeCellMass_eq_pair]
  exact independentPairKernel_cutoff _ _ _ _ _ _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/WeightedKernelCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

section
variable {C E A : Type*} [Fintype C] [Fintype E] [DecidableEq A]

noncomputable def weightedDiscardedMass (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ) (a b : A) : ℝ :=
  independentPairMass w v cell a b -
    independentPairMass w (fun e => v e * weight e) cell a b

theorem weightedDiscardedMass_eq (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ) (a b : A) :
    weightedDiscardedMass w v cell weight a b =
      ∑ c, ∑ e₁, ∑ e₂, if cell c e₁ = some a ∧ cell c e₂ = some b then
        w c * v e₁ * v e₂ * (1 - weight e₁ * weight e₂) else 0 := by
  unfold weightedDiscardedMass
  simp only [independentPairMass_eq_triple, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e₁ _
  apply Finset.sum_congr rfl
  intro e₂ _
  split_ifs <;> ring

theorem weightedDiscardedMass_nonneg (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e)
    (hweight : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1) (a b : A) :
    0 ≤ weightedDiscardedMass w v cell weight a b := by
  rw [weightedDiscardedMass_eq]
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro e₁ _
  apply Finset.sum_nonneg
  intro e₂ _
  split_ifs
  · have hp : weight e₁ * weight e₂ ≤ 1 := by
      nlinarith [(hweight e₁).1, (hweight e₁).2, (hweight e₂).1, (hweight e₂).2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂)) (sub_nonneg.mpr hp)
  · exact le_rfl

theorem weightedDiscardedMass_le_lowUnion (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ)
    (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e)
    (hweight : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1)
    (hhigh : ∀ e, ¬low e → weight e = 1) (a b : A) :
    weightedDiscardedMass w v cell weight a b ≤ lowUnionExclusiveMass w v cell low a b := by
  rw [weightedDiscardedMass_eq]
  unfold lowUnionExclusiveMass
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro e₁ _
  apply Finset.sum_le_sum
  intro e₂ _
  by_cases hc : cell c e₁ = some a ∧ cell c e₂ = some b
  · simp only [hc, and_true, ↓reduceIte]
    by_cases hl : low e₁ ∨ low e₂
    · rw [ite_eq_left hl]
      have hp : 0 ≤ weight e₁ * weight e₂ := mul_nonneg (hweight e₁).1 (hweight e₂).1
      have hm := mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂)
      nlinarith
    · rw [ite_eq_right hl]
      have hl' := not_or.mp hl
      rw [hhigh e₁ hl'.1, hhigh e₂ hl'.2]
      simp
  · have hc' : ¬((low e₁ ∨ low e₂) ∧ cell c e₁ = some a ∧ cell c e₂ = some b) := by tauto
    rw [ite_eq_right hc, ite_eq_right hc']

noncomputable def weightedDiscardedKernel (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ) (m : ℝ) (a b : A) : ℝ :=
  weightedDiscardedMass w v cell weight a b / (m * m)

theorem weightedDiscardedKernel_nonneg (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e)
    (hweight : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1) {m : ℝ} (hm : 0 ≤ m) (a b : A) :
    0 ≤ weightedDiscardedKernel w v cell weight m a b :=
  div_nonneg (weightedDiscardedMass_nonneg w v cell weight hw hv hweight a b) (mul_nonneg hm hm)

theorem weightedDiscardedKernel_le_lowUnion (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (weight : E → ℝ)
    (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e)
    (hweight : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1)
    (hhigh : ∀ e, ¬low e → weight e = 1) {m : ℝ} (hm : 0 ≤ m) (a b : A) :
    weightedDiscardedKernel w v cell weight m a b ≤
      lowUnionExclusiveKernel w v cell low (fun _ => m) a b :=
  div_le_div_of_nonneg_right (weightedDiscardedMass_le_lowUnion w v cell weight low hw hv
    hweight hhigh a b) (mul_nonneg hm hm)

end
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TwoSplitKernelComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def uniformProbabilityKernel {A : Type*} (m : ℝ)
    (q : A → A → ℝ) (a b : A) : ℝ := q a b / (m * m)


theorem uniformProbabilityKernel_error {A : Type*} [Fintype A]
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) (q r : A → A → ℝ)
    (hqr : ∀ a b, |q a b - r a b| ≤ δ) (g : A → ℝ) :
    (∑ a, m * (finiteKernelAction (fun _ => m)
      (fun a b => uniformProbabilityKernel m q a b - uniformProbabilityKernel m r a b) g a) ^ 2) ≤
      ((Fintype.card A : ℝ) * δ / m) ^ 2 * ∑ a, m * g a ^ 2 := by
  let K := fun a b => uniformProbabilityKernel m q a b - uniformProbabilityKernel m r a b
  have hentry (a b : A) : m * |K a b| ≤ δ / m := by
    have heq : m * |K a b| = |q a b - r a b| / m := by
      dsimp [K, uniformProbabilityKernel]
      rw [← sub_div, abs_div, abs_of_pos (mul_pos hm hm)]
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (hqr a b) hm.le
  have hrow (a : A) : (∑ b, m * |K a b|) ≤ (Fintype.card A : ℝ) * δ / m := by
    calc
      _ ≤ ∑ _b : A, δ / m := sum_le_sum fun b _ => hentry a b
      _ = _ := by simp [mul_div_assoc]
  have hcol (b : A) : (∑ a, m * |K a b|) ≤ (Fintype.card A : ℝ) * δ / m := by
    calc
      _ ≤ ∑ _a : A, δ / m := sum_le_sum fun a _ => hentry a b
      _ = _ := by simp [mul_div_assoc]
  exact finiteKernelAction_square_bound (fun _ => m) K (fun _ => hm.le)
    (by positivity) hrow hcol g

open Classical in
noncomputable def actualTwoSplitCellMass {A : Type*} (Q : Finset ℕ)
    (cells : A → Set ℕ) (a b : A) : ℝ :=
  ∑ x, if (actualSplitProducts Q x).1 ∈ cells a ∧ (actualSplitProducts Q x).2 ∈ cells b then
    sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0

open Classical in
noncomputable def independentTwoSplitCellMass {A : Type*} (Q : Finset ℕ)
    (cells : A → Set ℕ) (a b : A) : ℝ :=
  ∑ y, if (independentSplitProducts Q y).1 ∈ cells a ∧
      (independentSplitProducts Q y).2 ∈ cells b then
    bernoulliProductMass univ (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0


theorem twoSplitKernel_error {A : Type*} [Fintype A] (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cells : A → Set ℕ) {m : ℝ} (hm : 0 < m)
    (g : A → ℝ) :
    (∑ a, m * (finiteKernelAction (fun _ => m)
      (fun a b => uniformProbabilityKernel m (actualTwoSplitCellMass Q cells) a b -
        uniformProbabilityKernel m (independentTwoSplitCellMass Q cells) a b) g a) ^ 2) ≤
      ((Fintype.card A : ℝ) * (9 / (8 * N : ℝ)) / m) ^ 2 * ∑ a, m * g a ^ 2 := by
  apply uniformProbabilityKernel_error hm (by positivity)
  intro a b
  exact twoSplitPrimeProducts_cell_tail_bound Q hQ hN hcut (cells a) (cells b)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CoarseChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators NNReal

noncomputable def smoothMixtureKernel {C A : Type*} [Fintype C]
    (w : C → ℝ) (f : C → ℝ → ℝ) (location : A → ℝ) (a b : A) : ℝ :=
  ∑ c, w c * f c (location a) * f c (location b)


theorem smoothMixtureKernel_oscillation {C A : Type*} [Fintype C]
    (w : C → ℝ) (f : C → ℝ → ℝ) (location : A → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {M mesh : ℝ} {L₀ : ℝ≥0} (hM : 0 ≤ M) (hmesh : 0 ≤ mesh)
    (hf : ∀ c x, |f c x| ≤ M) (hLip : ∀ c, LipschitzWith L₀ (f c))
    (a a' b b' : A) (ha : |location a - location a'| ≤ mesh)
    (hb : |location b - location b'| ≤ mesh) :
    |smoothMixtureKernel w f location a b - smoothMixtureKernel w f location a' b'| ≤
      2 * M * (L₀ : ℝ) * mesh := by
  have hLM : 0 ≤ (L₀ : ℝ) * mesh := mul_nonneg L₀.coe_nonneg hmesh
  have hpoint (c : C) :
      |f c (location a) * f c (location b) - f c (location a') * f c (location b')| ≤
        2 * M * (L₀ : ℝ) * mesh := by
    have ha' : |f c (location a) - f c (location a')| ≤ (L₀ : ℝ) * mesh := by
      have h := (hLip c).dist_le_mul (location a) (location a')
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left ha L₀.coe_nonneg)
    have hb' : |f c (location b) - f c (location b')| ≤ (L₀ : ℝ) * mesh := by
      have h := (hLip c).dist_le_mul (location b) (location b')
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hb L₀.coe_nonneg)
    calc
      _ = |(f c (location a) - f c (location a')) * f c (location b) +
          f c (location a') * (f c (location b) - f c (location b'))| := by congr 1; ring
      _ ≤ |(f c (location a) - f c (location a')) * f c (location b)| +
          |f c (location a') * (f c (location b) - f c (location b'))| := abs_add_le _ _
      _ = |f c (location a) - f c (location a')| * |f c (location b)| +
          |f c (location a')| * |f c (location b) - f c (location b')| := by
        rw [abs_mul, abs_mul]
      _ ≤ ((L₀ : ℝ) * mesh) * M + M * ((L₀ : ℝ) * mesh) := add_le_add
        (mul_le_mul ha' (hf c _) (abs_nonneg _) hLM)
        (mul_le_mul (hf c _) hb' (abs_nonneg _) hM)
      _ = _ := by ring
  calc
    _ = |∑ c, w c *
        (f c (location a) * f c (location b) - f c (location a') * f c (location b'))| := by
      unfold smoothMixtureKernel
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ ∑ c, |w c *
        (f c (location a) * f c (location b) - f c (location a') * f c (location b'))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, w c *
        |f c (location a) * f c (location b) - f c (location a') * f c (location b')| := by
      simp_rw [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ c, w c * (2 * M * (L₀ : ℝ) * mesh) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpoint c) (hw c)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]


theorem smoothMixtureKernel_coarse_error {C D R : Type*} [Fintype C]
    (w : C → ℝ) (f : C → ℝ → ℝ) (location : D × R → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {M mesh : ℝ} {L₀ : ℝ≥0} (hM : 0 ≤ M) (hmesh : 0 ≤ mesh)
    (hf : ∀ c x, |f c x| ≤ M) (hLip : ∀ c, LipschitzWith L₀ (f c))
    (hdiam : ∀ d r s, |location (d, r) - location (d, s)| ≤ mesh)
    (r₀ : R) (d e : D) (r s : R) :
    |smoothMixtureKernel w f location (d, r) (e, s) -
      smoothMixtureKernel w f location (d, r₀) (e, r₀)| ≤ 2 * M * (L₀ : ℝ) * mesh :=
  smoothMixtureKernel_oscillation w f location hw hw1 hM hmesh hf hLip
    (d, r) (d, r₀) (e, s) (e, r₀) (hdiam d r r₀) (hdiam e s r₀)


theorem coarseChannel_square_bound {Ω C D R : Type*}
    [Fintype Ω] [Fintype C] [Fintype D] [Fintype R] [Nonempty R]
    (wΩ : Ω → ℝ) (p : Ω → D × R → ℝ) (w : C → ℝ)
    (f : C → ℝ → ℝ) (location : D × R → ℝ)
    (discarded retained : D × R → D × R → ℝ)
    (hwΩ : ∀ x, 0 ≤ wΩ x) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {m B ε M mesh : ℝ} {L₀ : ℝ≥0}
    (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hmesh : 0 ≤ mesh)
    (hf : ∀ c x, |f c x| ≤ M) (hLip : ∀ c, LipschitzWith L₀ (f c))
    (hdiam : ∀ d r s, |location (d, r) - location (d, s)| ≤ mesh)
    (hdiscarded : ∀ a b, 0 ≤ discarded a b)
    (hrows : ∀ a, (∑ b : D × R, m * discarded a b) ≤ B)
    (hdecomp : ∀ a b, finiteTwoSplitKernel wΩ (fun _ => m) p a b =
      discarded a b + retained a b)
    (happrox : ∀ a b, |retained a b - smoothMixtureKernel w f location a b| ≤ ε)
    (g : Ω → ℝ) :
    (∑ a : D × R, m *
      (finiteChannel wΩ (fun _ => m) p g a - finiteResidueAverage (fun r =>
        finiteChannel wΩ (fun _ => m) p g (a.1, r))) ^ 2) ≤
      (4 * B + 4 * (ε + 2 * M * (L₀ : ℝ) * mesh) * ∑ _a : D × R, m) *
        ∑ x, wΩ x * g x ^ 2 := by
  let r₀ : R := Classical.choice inferInstance
  let G : D → D → ℝ := fun d e => smoothMixtureKernel w f location (d, r₀) (e, r₀)
  have hflat (d e : D) (r s : R) : |retained (d, r) (e, s) - G d e| ≤
      ε + 2 * M * (L₀ : ℝ) * mesh := by
    have hosc := smoothMixtureKernel_coarse_error w f location hw hw1 hM hmesh hf hLip
      hdiam r₀ d e r s
    calc
      _ = |(retained (d, r) (e, s) - smoothMixtureKernel w f location (d, r) (e, s)) +
          (smoothMixtureKernel w f location (d, r) (e, s) - G d e)| := by congr 1; ring
      _ ≤ |retained (d, r) (e, s) - smoothMixtureKernel w f location (d, r) (e, s)| +
          |smoothMixtureKernel w f location (d, r) (e, s) - G d e| := abs_add_le _ _
      _ ≤ _ := add_le_add (happrox (d, r) (e, s)) hosc
  exact residueChannel_square_of_discarded wΩ (fun _ : D => m) p discarded retained G
    hwΩ (fun _ => hm) hdiscarded hdecomp hB
    (add_nonneg hε (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
      L₀.coe_nonneg) hmesh)) hrows hflat g

end JointDickman

end OAI

end
