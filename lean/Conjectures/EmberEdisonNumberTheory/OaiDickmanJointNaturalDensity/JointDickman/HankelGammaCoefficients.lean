import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicNonnegative
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicAverages
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ColumnResponseMean
import Mathlib.Topology.UniformSpace.HeineCantor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem nonnegative_periodic_rectangle_error {q : ℕ} (hq : 0 < q)
    (F : ZMod q → ZMod q → ℝ) (hF : ∀ r s, 0 ≤ F r s)
    {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    |(∑ m ∈ Ico a b, ∑ n ∈ Ico c d, F m n) -
        (((b : ℝ) - a) * ((d : ℝ) - c) / (q : ℝ) ^ 2) *
          ∑ r ∈ range q, ∑ s ∈ range q, F r s| ≤
      2 * ((((b : ℝ) - a) + ((d : ℝ) - c)) / q + 2) *
        ∑ r ∈ range q, ∑ s ∈ range q, F r s := by
  let G := fun r : ZMod q => ∑ s ∈ range q, F r s
  let M := ∑ r ∈ range q, G r
  let L₁ : ℝ := (b : ℝ) - a
  let L₂ : ℝ := (d : ℝ) - c
  have hL₁ : 0 ≤ L₁ := sub_nonneg.mpr (by exact_mod_cast hab)
  have hL₂ : 0 ≤ L₂ := sub_nonneg.mpr (by exact_mod_cast hcd)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hG (r : ZMod q) : 0 ≤ G r := sum_nonneg (fun s _ => hF r s)
  have hmass : 0 ≤ M := sum_nonneg (fun r _ => hG r)
  have hrow (m : ℕ) := nonnegative_periodic_interval_error hq (F m) (hF m) hcd
  have houter := nonnegative_periodic_interval_error hq G hG hab
  change |(∑ m ∈ Ico a b, G m) - L₁ / q * M| ≤ 2 * M at houter
  have hsumG : (∑ m ∈ Ico a b, G m) ≤ (L₁ / q + 2) * M := by
    linarith [(abs_le.mp houter).2]
  have hsumrow : |(∑ m ∈ Ico a b, ∑ n ∈ Ico c d, F m n) -
      L₂ / q * ∑ m ∈ Ico a b, G m| ≤ 2 * ∑ m ∈ Ico a b, G m := by
    rw [mul_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ m ∈ Ico a b, 2 * G m := by
        apply sum_le_sum
        intro m _
        exact hrow m
      _ = _ := (mul_sum _ _ _).symm
  have hscaled : |L₂ / q * ((∑ m ∈ Ico a b, G m) - L₁ / q * M)| ≤
      L₂ / q * (2 * M) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hL₂ hq0.le)]
    exact mul_le_mul_of_nonneg_left houter (div_nonneg hL₂ hq0.le)
  change |(∑ m ∈ Ico a b, ∑ n ∈ Ico c d, F m n) -
    (L₁ * L₂ / (q : ℝ) ^ 2) * M| ≤ 2 * ((L₁ + L₂) / q + 2) * M
  calc
    _ = |((∑ m ∈ Ico a b, ∑ n ∈ Ico c d, F m n) -
        L₂ / q * ∑ m ∈ Ico a b, G m) +
        L₂ / q * ((∑ m ∈ Ico a b, G m) - L₁ / q * M)| := by
      congr 1
      field_simp
      ring
    _ ≤ |(∑ m ∈ Ico a b, ∑ n ∈ Ico c d, F m n) -
        L₂ / q * ∑ m ∈ Ico a b, G m| +
        |L₂ / q * ((∑ m ∈ Ico a b, G m) - L₁ / q * M)| := abs_add_le _ _
    _ ≤ 2 * (∑ m ∈ Ico a b, G m) + L₂ / q * (2 * M) :=
      (add_le_add) hsumrow hscaled
    _ ≤ 2 * ((L₁ / q + 2) * M) + L₂ / q * (2 * M) := by linarith
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/RealPeriodicMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem real_periodic_moment_tendsto {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, (f n)^k) / (N : ℝ))
      atTop (nhds ((∑ a : ZMod q, (f a)^k) / (q : ℝ))) := by
  have h := periodicAverage_tendsto (fun a => (((f a)^k : ℝ) : ℂ))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, periodicAverage, residueMean,
    Complex.div_natCast_re, Complex.re_sum, Complex.ofReal_re] using hr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicProfileMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem real_periodic_prefix_error {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) (N : ℕ) :
    |(∑ n ∈ range N, f n) - (N : ℝ)*((∑ a, f a)/(q : ℝ))| ≤ (q : ℝ)*C := by
  by_cases hN : N = 0
  · simp only [hN,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_self,abs_zero]
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let fc : ZMod q → ℂ := fun a => f a
  have hfc : ‖fc‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr (fun a => by
    simpa only [fc,Complex.norm_real,Real.norm_eq_abs] using hf a)
  have herr := periodicAverage_error fc (Nat.pos_of_ne_zero hN)
  have heq : periodicAverage fc N-residueMean fc =
      (((∑ n ∈ range N, f n)/(N : ℝ)-(∑ a, f a)/(q : ℝ) : ℝ) : ℂ) := by
    simp [periodicAverage,residueMean,fc]
  rw [heq,Complex.norm_real,Real.norm_eq_abs] at herr
  have hh := mul_le_mul_of_nonneg_right herr hNr.le
  have halg : |(∑ n ∈ range N, f n)-(N : ℝ)*((∑ a, f a)/(q : ℝ))| =
      |(∑ n ∈ range N, f n)/(N : ℝ)-(∑ a, f a)/(q : ℝ)| * (N : ℝ) := by
    calc
      _ = |((∑ n ∈ range N, f n)/(N : ℝ)-(∑ a, f a)/(q : ℝ))*(N : ℝ)| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_mul,abs_of_pos hNr]
  rw [halg]
  calc
    _ ≤ ((q : ℝ)*‖fc‖/(N : ℝ))*(N : ℝ) := hh
    _ = (q : ℝ)*‖fc‖ := div_mul_cancel₀ _ hNr.ne'
    _ ≤ (q : ℝ)*C := mul_le_mul_of_nonneg_left hfc (Nat.cast_nonneg q)

theorem real_periodic_interval_error {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C)
    {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, f n) - ((b-a : ℕ) : ℝ)*((∑ x, f x)/(q : ℝ))| ≤ 2*q*C := by
  have ha := real_periodic_prefix_error f hC hf a
  have hb := real_periodic_prefix_error f hC hf b
  rw [sum_Ico_eq_sub _ hab,Nat.cast_sub hab]
  calc
    _ = |((∑ n ∈ range b, f n)-(b : ℝ)*((∑ x, f x)/(q : ℝ)))-
        ((∑ n ∈ range a, f n)-(a : ℝ)*((∑ x, f x)/(q : ℝ)))| := by congr 1; ring
    _ ≤ |(∑ n ∈ range b, f n)-(b : ℝ)*((∑ x, f x)/(q : ℝ))|+
        |(∑ n ∈ range a, f n)-(a : ℝ)*((∑ x, f x)/(q : ℝ))| := abs_sub _ _
    _ ≤ (q : ℝ)*C+(q : ℝ)*C := add_le_add hb ha
    _ = _ := by ring

theorem finite_nat_convex_eq_interval (S : Finset ℕ)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ n, a ≤ n → n ≤ b → n ∈ S) :
    ∃ a b, a ≤ b ∧ S = Ico a b := by
  by_cases hs : S.Nonempty
  · refine ⟨S.min' hs,S.max' hs+1,?_,?_⟩
    · exact (min'_le S _ (max'_mem S hs)).trans (Nat.le_succ _)
    · ext n
      constructor
      · intro hn
        exact mem_Ico.mpr ⟨min'_le S n hn,Nat.lt_succ_of_le (le_max' S n hn)⟩
      · intro hn
        obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
        exact hc _ (min'_mem S hs) _ (max'_mem S hs) n hlo (Nat.le_of_lt_succ hhi)
  · exact ⟨0,0,le_rfl,by simp [not_nonempty_iff_eq_empty.mp hs]⟩


theorem periodic_interval_profile_bound {q : ℕ} [NeZero q]
    {α : Type*} [Fintype α] (F : α → ZMod q → ℝ)
    {C E : ℝ} (hC : 0 ≤ C) (hF : ∀ a r, |F a r| ≤ C)
    (hmean : ∀ a, (∑ r, F a r)/(q : ℝ) ≤ E)
    (profile : ℕ → α)
    (hconv : ∀ u v w, u ≤ v → v ≤ w → profile u = profile w → profile v = profile u)
    (N : ℕ) :
    (∑ n ∈ range N, F (profile n) n) ≤
      (N : ℝ)*E+(Fintype.card α : ℝ)*(2*q*C) := by
  let S : α → Finset ℕ := fun a => (range N).filter (fun n => profile n = a)
  have hlocal (a : α) : (∑ n ∈ S a, F a n) ≤ (S a).card*E+2*q*C := by
    obtain ⟨lo,hi,hle,hI⟩ := finite_nat_convex_eq_interval (S a) (by
      intro u hu w hw v huv hvw
      obtain ⟨huN,hua⟩ := mem_filter.mp hu
      obtain ⟨hwN,hwa⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_range.mpr (hvw.trans_lt (mem_range.mp hwN)),
        (hconv u v w huv hvw (hua.trans hwa.symm)).trans hua⟩)
    rw [hI,Nat.card_Ico]
    have herr := (le_abs_self _).trans (real_periodic_interval_error (F a) hC (hF a) hle)
    have hm := mul_le_mul_of_nonneg_left (hmean a) (Nat.cast_nonneg (hi-lo))
    linarith
  have hsum : (∑ a, ∑ n ∈ S a, F a n) = ∑ n ∈ range N, F (profile n) n := by
    dsimp only [S]
    convert sum_fiberwise_of_maps_to (g := profile) (s := range N) (t := univ)
      (fun _ _ => mem_univ _) (fun n => F (profile n) n) using 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  have hcard : (∑ a, (S a).card) = N := by
    exact (card_eq_sum_card_fiberwise (s := range N) (t := univ) (f := profile)
      (fun _ _ => mem_univ _)).symm.trans (card_range N)
  rw [← hsum]
  calc
    _ ≤ ∑ a, ((S a).card*E+2*q*C) := sum_le_sum (fun a _ => hlocal a)
    _ = (N : ℝ)*E+(Fintype.card α : ℝ)*(2*q*C) := by
      rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,hcard]
      simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicPositiveSums.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma residue_real_sum_eq_range {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    (∑ x : ZMod q, f x) = ∑ n ∈ range q, f (n:ZMod q) := by
  apply Complex.ofReal_injective
  push_cast
  exact residue_sum_eq_range (fun x => (f x:ℂ))

lemma periodic_real_sum_div_mod {q : ℕ} (f : ZMod q → ℝ) (L : ℕ) :
    (∑ n ∈ range L, f (n:ZMod q)) = ((L/q:ℕ):ℝ) *
      (∑ n ∈ range q, f (n:ZMod q)) + ∑ n ∈ range (L % q), f (n:ZMod q) := by
  apply Complex.ofReal_injective
  push_cast
  exact periodic_sum_div_mod (fun x => (f x:ℂ)) L

lemma periodic_nonnegative_prefix_bound {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) (hf : ∀ x, 0 ≤ f x) {A : ℝ} (hA : 0 ≤ A)
    (hperiod : (∑ x : ZMod q, f x) ≤ (q:ℝ)*A) (L : ℕ) :
    (∑ n ∈ range L, f (n:ZMod q)) ≤ ((L:ℝ)+q)*A := by
  rw [periodic_real_sum_div_mod]
  have hrem : (∑ n ∈ range (L % q), f (n:ZMod q)) ≤ ∑ n ∈ range q, f (n:ZMod q) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt L (NeZero.pos q)).le)
      (fun n _ _ => hf _)
  have hdiv : ((L/q:ℕ):ℝ)*(q:ℝ) ≤ L := by exact_mod_cast Nat.div_mul_le_self L q
  have hp : (∑ n ∈ range q, f (n:ZMod q)) ≤ (q:ℝ)*A := by
    rw [←residue_real_sum_eq_range]
    exact hperiod
  calc
    _ ≤ ((L/q:ℕ):ℝ)*(∑ n ∈ range q, f (n:ZMod q)) +
        ∑ n ∈ range q, f (n:ZMod q) := add_le_add le_rfl hrem
    _ = (((L/q:ℕ):ℝ)+1)*(∑ n ∈ range q, f (n:ZMod q)) := by ring
    _ ≤ (((L/q:ℕ):ℝ)+1)*((q:ℝ)*A) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hdiv hA]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EntropyWindowStability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Set


theorem entropy_window_stability {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (τ x y r : ℝ), 0 ≤ τ → τ ≤ τ₀ →
      0 ≤ r → r ≤ 1/2 → |x-g/2| ≤ τ → |y-g*r| ≤ 3*τ →
      x*Real.binEntropy (y/x) ≤ (g/2)*Real.binEntropy (2*r)+ε := by
  let D : Set (ℝ × ℝ) := (Icc (g/4) (2*g)) ×ˢ (Icc (-g) (2*g))
  let F : ℝ × ℝ → ℝ := fun z => z.1*Real.binEntropy (z.2/z.1)
  have hcont : ContinuousOn F D := by
    intro z hz
    have hzne : z.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith : 0 < g/4) hz.1.1)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_fst
    apply Real.binEntropy_continuous.continuousAt.comp
    exact continuousAt_snd.div continuousAt_fst hzne
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let τ₀ := min (g/4) (δ/4)
  have hτ₀ : 0 < τ₀ := lt_min (by positivity) (by positivity)
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ x y r hτ hτsmall hr hr1 hx hy
  have hτg : τ ≤ g/4 := hτsmall.trans (min_le_left _ _)
  have hτδ : τ ≤ δ/4 := hτsmall.trans (min_le_right _ _)
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hz : (x,y) ∈ D := by
    change (g/4 ≤ x ∧ x ≤ 2*g) ∧ (-g ≤ y ∧ y ≤ 2*g)
    constructor
    · constructor <;> linarith
    · constructor <;> nlinarith
  have hw : (g/2,g*r) ∈ D := by
    change (g/4 ≤ g/2 ∧ g/2 ≤ 2*g) ∧ (-g ≤ g*r ∧ g*r ≤ 2*g)
    constructor
    · constructor <;> linarith
    · constructor <;> nlinarith
  have hd : dist (x,y) (g/2,g*r) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have he := hclose (x,y) hz (g/2,g*r) hw hd
  have hratio : g*r/(g/2) = 2*r := by field_simp
  change |x*Real.binEntropy (y/x)-(g/2)*Real.binEntropy (g*r/(g/2))| < ε at he
  rw [hratio] at he
  linarith [(abs_lt.mp he).2]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SubsetWindowEntropy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def subsetCardWindow (P : Finset ℕ) (ℓ g r τ : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun A => |(A.card : ℝ)/ℓ-g*r| ≤ 3*τ)

theorem subset_card_window_entropy {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (P : Finset ℕ) (ℓ r τ : ℝ),
      0 < ℓ → 0 ≤ τ → τ ≤ τ₀ → 0 ≤ r → r ≤ 1/2 →
      |(P.card : ℝ)/ℓ-g/2| ≤ τ →
      ((subsetCardWindow P ℓ g r τ).card : ℝ) ≤
        ((P.card : ℝ)+1)*Real.exp (((g/2)*Real.binEntropy (2*r)+ε)*ℓ) := by
  obtain ⟨τ₁,hτ₁,hstab⟩ := entropy_window_stability hg hε
  let τ₀ := min τ₁ (g/4)
  refine ⟨τ₀,lt_min hτ₁ (by positivity),?_⟩
  intro P ℓ r τ hℓ hτ hτsmall hr hr1 hP
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hτg : τ ≤ g/4 := hτsmall.trans (min_le_right _ _)
  have hPpos : (0 : ℝ) < P.card := by
    have ha := (abs_le.mp hP).1
    have hx : 0 < (P.card : ℝ)/ℓ := by linarith
    exact ((div_pos_iff.mp hx).resolve_right (by intro h; linarith)).1
  have hbound (k : ℕ) (hk : k ≤ P.card) (hwin : |(k : ℝ)/ℓ-g*r| ≤ 3*τ) :
      ((P.powerset.filter (fun A => A.card = k)).card : ℝ) ≤
        Real.exp (((g/2)*Real.binEntropy (2*r)+ε)*ℓ) := by
    have he := hstab τ ((P.card : ℝ)/ℓ) ((k : ℝ)/ℓ) r hτ hτ₁' hr hr1 hP hwin
    have hd : ((k : ℝ)/ℓ)/((P.card : ℝ)/ℓ) = (k : ℝ)/P.card := by
      field_simp
    rw [hd] at he
    have hm := mul_le_mul_of_nonneg_right he hℓ.le
    have hn : (P.card : ℝ)/ℓ*Real.binEntropy ((k : ℝ)/P.card)*ℓ =
        (P.card : ℝ)*Real.binEntropy ((k : ℝ)/P.card) := by field_simp
    rw [hn] at hm
    exact (subset_exact_count_entropy P hk).trans (Real.exp_le_exp.mpr hm)
  let F := subsetCardWindow P ℓ g r τ
  have hcard : F.card = ∑ k ∈ range (P.card+1), (F.filter (fun A => A.card = k)).card := by
    apply card_eq_sum_card_fiberwise
    intro A hA
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hA).1)))
  rw [hcard,Nat.cast_sum]
  calc
    _ ≤ ∑ _k ∈ range (P.card+1), Real.exp (((g/2)*Real.binEntropy (2*r)+ε)*ℓ) := by
      apply sum_le_sum
      intro k hk
      by_cases hwin : |(k : ℝ)/ℓ-g*r| ≤ 3*τ
      · have hsub : F.filter (fun A => A.card = k) ⊆ P.powerset.filter (fun A => A.card = k) := by
          intro A hA
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hA).1).1,(mem_filter.mp hA).2⟩
        exact (show ((F.filter (fun A => A.card = k)).card : ℝ) ≤
          (P.powerset.filter (fun A => A.card = k)).card by exact_mod_cast card_le_card hsub).trans
            (hbound k (Nat.le_of_lt_succ (mem_range.mp hk)) hwin)
      · have hf : F.filter (fun A => A.card = k) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro A hA
          have ha := mem_filter.mp hA
          have hw := (mem_filter.mp ha.1).2
          rw [ha.2] at hw
          exact hwin hw
        rw [hf,card_empty,Nat.cast_zero]
        exact (Real.exp_pos _).le
    _ = _ := by simp [Nat.cast_add,Nat.cast_one]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ForwardLagSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem forward_lag_singular_sum {M : ℕ} (i : Fin M) (T : ℕ) :
    (∑ k : Fin M, if i < k ∧ k.val-i.val < T then singularFactor 24 (k.val-i.val) else 0) ≤
      Real.exp 24*(T : ℝ) := by
  let I : Finset (Fin M) := univ.filter (fun k => i < k ∧ k.val-i.val < T)
  have hinj : Set.InjOn (fun k : Fin M => k.val-i.val) I := by
    intro k hk l hl he
    have hk' : i.val < k.val := (mem_filter.mp hk).2.1
    have hl' : i.val < l.val := (mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub : I.image (fun k => k.val-i.val) ⊆ Ioc 0 T := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hk := (mem_filter.mp hk).2
    have hik : i.val < k.val := hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I, singularFactor 24 (k.val-i.val) := (sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val), singularFactor 24 j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T, singularFactor 24 j := sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (singularFactor_one_le (by norm_num) j))
    _ ≤ _ := by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        singularFactor_nat_moment (by norm_num : (0 : ℝ) ≤ 24) 1 T

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ComplexFiniteShortAverages.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory
open scoped Topology

theorem measurable_complexShortAverage (f : ArithmeticFunction ℂ) (H : ℝ) :
    Measurable (complexShortAverage f H) := by
  have hm : Measurable (fun p : ℕ × ℕ => ∑ n ∈ Ioc p.1 p.2, f n) := measurable_of_countable _
  exact (hm.comp (Nat.measurable_floor.prodMk
    (measurable_id.add_const H).nat_floor)).div_const (H : ℂ)

theorem norm_complexShortAverage_le (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {H z b : ℝ} (hH : 0 < H) (hz : z ≤ b) :
    ‖complexShortAverage f H z‖ ≤ (⌊b+H⌋₊ : ℝ)/H := by
  rw [complexShortAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  calc
    _ ≤ ∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => hf n)
    _ = ((Ioc ⌊z⌋₊ ⌊z+H⌋₊).card : ℝ) := by simp
    _ ≤ (⌊b+H⌋₊ : ℝ) := by
      exact_mod_cast (show (Ioc ⌊z⌋₊ ⌊z+H⌋₊).card ≤ ⌊b+H⌋₊ from by
        simpa only [Nat.card_Ioc] using (Nat.sub_le ⌊z+H⌋₊ ⌊z⌋₊).trans
          (Nat.floor_mono (by linarith : z+H ≤ b+H)))

theorem complexShortAverage_sq_integrable (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖complexShortAverage f H z‖^2) volume a b := by
  let K : ℝ := (⌊max a b+H⌋₊ : ℝ)/H
  refine (intervalIntegrable_const (c := K^2)).mono_fun'
    (((measurable_complexShortAverage f H).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hh := norm_complexShortAverage_le f hf hH hz.2
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using
    pow_le_pow_left₀ (norm_nonneg _) hh 2

noncomputable def complexFiniteShort {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ι → ArithmeticFunction ℂ) (H z : ℝ) : ℂ :=
  ∑ i ∈ S, c i*complexShortAverage (f i) H z

theorem complexFiniteShort_norm_sq_le {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ι → ArithmeticFunction ℂ) (H z : ℝ) :
    ‖complexFiniteShort S c f H z‖^2 ≤
      (∑ i ∈ S, ‖c i‖^2)*(∑ i ∈ S, ‖complexShortAverage (f i) H z‖^2) := by
  have hn : ‖complexFiniteShort S c f H z‖ ≤ ∑ i ∈ S, ‖c i‖*‖complexShortAverage (f i) H z‖ := by
    simpa only [complexFiniteShort,norm_mul] using norm_sum_le S (fun i => c i*complexShortAverage (f i) H z)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖) (fun i => ‖complexShortAverage (f i) H z‖))

theorem complexFiniteShort_energy_le {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ S, ∀ n, ‖f i n‖ ≤ 1)
    {H X : ℝ} (hH : 0 < H) (hX : 0 < X) :
    (1/X)*(∫ z in X..2*X, ‖complexFiniteShort S c f H z‖^2) ≤
      (∑ i ∈ S, ‖c i‖^2)*∑ i ∈ S, (1/X)*(∫ z in X..2*X, ‖complexShortAverage (f i) H z‖^2) := by
  have hK : 0 ≤ ∑ i ∈ S, ‖c i‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hfi i hi := complexShortAverage_sq_integrable (f i) (hf i hi) hH X (2*X)
  have hsum : IntervalIntegrable (fun z => (∑ i ∈ S, ‖c i‖^2)*
      ∑ i ∈ S, ‖complexShortAverage (f i) H z‖^2) volume X (2*X) := by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum S hfi).const_mul (∑ i ∈ S, ‖c i‖^2)
  have hc : IntervalIntegrable (fun z => ‖complexFiniteShort S c f H z‖^2) volume X (2*X) := by
    apply hsum.mono_fun'
    · exact ((Finset.measurable_sum S (fun i _ =>
        (measurable_complexShortAverage (f i) H).const_mul (c i))).norm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using complexFiniteShort_norm_sq_le S c f H z)
  have hi := intervalIntegral.integral_mono (by linarith : X ≤ 2*X) hc hsum
    (complexFiniteShort_norm_sq_le S c f H)
  have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/X)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hfi] at hh
  simpa only [mul_sum,mul_assoc,mul_left_comm (1/X)] using hh

theorem complexFiniteShort_eventually_eventually
    (hMRT : ComplexShortIntervalInput) {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ℕ → ℕ → ι → ArithmeticFunction ℂ)
    (hmult : ∀ B n i, i ∈ S → (f B n i).IsMultiplicative)
    (hf : ∀ B n i, i ∈ S → ∀ k, ‖f B n i k‖ ≤ 1)
    (H : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
    (hH : Tendsto H atTop atTop) (hX : ∀ B, Tendsto (X B) atTop atTop)
    (hdist : ∀ B i, i ∈ S → Tendsto (fun n => minimumDistance (f B n i) (X B n)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/X B n)*(∫ z in X B n..2*X B n, ‖complexFiniteShort S c (f B n) (H B) z‖^2) < ε := by
  intro ε hε
  let K := (∑ i ∈ S, ‖c i‖^2)*(S.card : ℝ)
  have hK : 0 ≤ K := mul_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  let δ := ε/(K+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall i (hi : i ∈ S) := complexShortAverage_eventually_eventually hMRT
    (fun B n => f B n i) (fun B n => hmult B n i hi) (fun B n k => hf B n i hi k)
    H X hH hX (fun B => hdist B i hi) δ hδ
  filter_upwards [(eventually_all_finset S).mpr hsmall,hH.eventually_gt_atTop 0] with B hsmall hHB
  filter_upwards [(eventually_all_finset S).mpr hsmall,(hX B).eventually_gt_atTop 0] with n hsmall hXB
  have he := complexFiniteShort_energy_le S c (f B n) (hf B n) hHB hXB
  have hs : (∑ i ∈ S, (1/X B n)*(∫ z in X B n..2*X B n,
      ‖complexShortAverage (f B n i) (H B) z‖^2)) ≤ (S.card : ℝ)*δ := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun i hi => (hsmall i hi).le)
  have he' := he.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hkδ : K*δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < K+1)).mpr
    nlinarith
  exact he'.trans_lt (by simpa only [K,mul_assoc] using hkδ)

end JointDickman.PublishedInputs

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ComplexShortIntegrability.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory Classical

theorem complexShortAverage_sq_integrable_any (f : ArithmeticFunction ℂ)
    {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖complexShortAverage f H z‖^2) volume a b := by
  let S := range (⌊max a b+H⌋₊+1)
  let K := (∑ n ∈ S, ‖f n‖)/H
  have hK : 0 ≤ K := div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) hH.le
  refine (intervalIntegrable_const (c := K^2)).mono_fun'
    (((measurable_complexShortAverage f H).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hbnd : ‖complexShortAverage f H z‖ ≤ K := by
    rw [complexShortAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
    apply div_le_div_of_nonneg_right _ hH.le
    refine (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.floor_mono (by linarith [hz.2])))
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm,abs_of_nonneg hK] using
    pow_le_pow_left₀ (norm_nonneg _) hbnd 2

end JointDickman.PublishedInputs

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortWindowEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical

noncomputable def shortWindowEnergy (E : ℕ → ℝ) (H : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ range N, (Set.Ico ((n : ℝ)-H) n).indicator (fun _ => E n) z

theorem shortWindowEnergy_integrable (E : ℕ → ℝ) (H : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (shortWindowEnergy E H N) volume a b := by
  have hi (n : ℕ) : IntervalIntegrable
      ((Set.Ico ((n : ℝ)-H) n).indicator (fun _ => E n)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_const (c := E n)).def'.indicator measurableSet_Ico)
  convert (IntervalIntegrable.sum (range N) (fun n _ => hi n)) using 1
  ext z
  simp only [shortWindowEnergy,Finset.sum_apply]

theorem shortWindowEnergy_integral_le (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n)
    {H a b : ℝ} (hH : 0 ≤ H) (hab : a ≤ b) (N : ℕ) :
    (∫ z in a..b, shortWindowEnergy E H N z) ≤ H*∑ n ∈ range N, E n := by
  unfold shortWindowEnergy
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_le_sum
    intro n _
    rw [intervalIntegral.integral_of_le hab,integral_indicator measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico,setIntegral_const,smul_eq_mul]
    have hm := measureReal_mono (μ := volume)
      (show Set.Ico ((n : ℝ)-H) n ∩ Set.Ioc a b ⊆ Set.Ico ((n : ℝ)-H) n from Set.inter_subset_left)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Ico_of_le (by linarith)] at hm
    convert mul_le_mul_of_nonneg_right hm (hE n) using 1
    ring
  · intro n _
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_const (c := E n)).def'.indicator measurableSet_Ico

theorem shortWindowEnergy_eq (E : ℕ → ℝ) {H z : ℝ} (hH : 0 ≤ H) (hz : 0 ≤ z)
    {N : ℕ} (hN : ⌊z+H⌋₊ < N) :
    shortWindowEnergy E H N z = ∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, E n := by
  have he (n : ℕ) : z ∈ Set.Ico ((n : ℝ)-H) n ↔ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊ := by
    rw [Set.mem_Ico,mem_Ioc,Nat.floor_lt hz,Nat.le_floor_iff (by linarith : 0 ≤ z+H)]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  unfold shortWindowEnergy
  simp only [Set.indicator_apply,he]
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter,mem_range,mem_Ioc]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨lt_of_le_of_lt h.2 hN,h⟩

theorem short_interval_card_le {H z : ℝ} (hH : 0 ≤ H) (hz : 0 ≤ z) :
    ((Ioc ⌊z⌋₊ ⌊z+H⌋₊).card : ℝ) ≤ H+1 := by
  rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : z ≤ z+H))]
  have hu := Nat.floor_le (by linarith : 0 ≤ z+H)
  have hl := Nat.lt_floor_add_one z
  linarith

theorem complexShortAverage_sq_le_window (f : ArithmeticFunction ℂ) (E : ℕ → ℝ)
    (hE : ∀ n, ‖f n‖^2 ≤ E n) {H z : ℝ} (hH : 1 ≤ H) (hz : 0 ≤ z)
    {N : ℕ} (hN : ⌊z+H⌋₊ < N) :
    ‖PublishedInputs.complexShortAverage f H z‖^2 ≤ (2/H)*shortWindowEnergy E H N z := by
  have hH0 : 0 < H := by linarith
  rw [shortWindowEnergy_eq E hH0.le hz hN]
  let S := Ioc ⌊z⌋₊ ⌊z+H⌋₊
  have hn := norm_sum_le S (fun n => f n)
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ‖f n‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have hs := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc
  have he := sum_le_sum (s := S) (fun n _ => hE n)
  have hEn : 0 ≤ ∑ n ∈ S, E n := sum_nonneg (fun n _ => (sq_nonneg ‖f n‖).trans (hE n))
  have hcard : (S.card : ℝ) ≤ 2*H := (short_interval_card_le hH0.le hz).trans (by linarith)
  have hb : ‖∑ n ∈ S, f n‖^2 ≤ 2*H*∑ n ∈ S, E n :=
    hs.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard hEn))
  rw [PublishedInputs.complexShortAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hH0,div_pow]
  change ‖∑ n ∈ S, f n‖^2 / H^2 ≤ (2/H)*∑ n ∈ S, E n
  apply (div_le_iff₀ (sq_pos_of_pos hH0)).mpr
  convert hb using 1
  field_simp

theorem complexShortAverage_energy_le_prefix (f : ArithmeticFunction ℂ) (E : ℕ → ℝ)
    (hE : ∀ n, ‖f n‖^2 ≤ E n) {H X : ℝ} (hH : 1 ≤ H) (hX : 0 < X) (hHX : H ≤ X) :
    (1/X)*(∫ z in X..2*X, ‖PublishedInputs.complexShortAverage f H z‖^2) ≤
      2*(∑ n ∈ range (⌊3*X⌋₊+1), E n)/X := by
  have hH0 : 0 < H := by linarith
  have hE0 n : 0 ≤ E n := (sq_nonneg ‖f n‖).trans (hE n)
  have hi := intervalIntegral.integral_mono_on (by linarith : X ≤ 2*X)
    (PublishedInputs.complexShortAverage_sq_integrable_any f hH0 X (2*X))
    ((shortWindowEnergy_integrable E H (⌊3*X⌋₊+1) X (2*X)).const_mul (2/H))
    (fun z hz => complexShortAverage_sq_le_window f E hE hH (by linarith [hz.1])
      (show ⌊z+H⌋₊ < ⌊3*X⌋₊+1 from Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hz.2]))))
  rw [intervalIntegral.integral_const_mul] at hi
  have he := shortWindowEnergy_integral_le E hE0 hH0.le (by linarith : X ≤ 2*X) (⌊3*X⌋₊+1)
  have h := hi.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2/H))
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/X)
  convert hh using 1
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteForwardLagSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem sum_fin_forward_lags {M : ℕ} (i : Fin M) (H T : ℕ) (f : ℕ → ℂ) :
    (∑ k : Fin M, if i < k ∧ H < k.val-i.val ∧ k.val-i.val < T then f (k.val-i.val) else 0) =
      ∑ j ∈ range (T+1), if H < j ∧ j < min T (M-i.val) then f j else 0 := by
  rw [← sum_filter,← sum_filter]
  apply sum_bij (fun k _ => k.val-i.val)
  · intro k hk
    have hh := (mem_filter.mp hk).2
    have hik : i.val < k.val := hh.1
    simp only [mem_filter,mem_range,lt_min_iff]
    exact ⟨by omega,hh.2.1,hh.2.2,by omega⟩
  · intro k hk l hl hkl
    have hk' : i.val < k.val := (mem_filter.mp hk).2.1
    have hl' : i.val < l.val := (mem_filter.mp hl).2.1
    apply Fin.ext
    omega
  · intro j hj
    have hh := mem_filter.mp hj
    have hb := lt_min_iff.mp hh.2.2
    have hij : i.val+j < M := by omega
    refine ⟨⟨i.val+j,hij⟩,?_,?_⟩
    · simp only [mem_filter,mem_univ,true_and,Fin.lt_def]
      exact ⟨by omega,by simpa using hh.2.1,by simpa using hb.1⟩
    · simp
  · intro k _
    rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteShortComponents.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory
open scoped Topology

theorem complexFiniteShort_of_components {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ℕ → ℕ → ι → ArithmeticFunction ℂ)
    (hf : ∀ B n i, i∈S → ∀ k, ‖f B n i k‖≤1)
    (H : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
    (hH : Tendsto H atTop atTop) (hX : ∀ B, Tendsto (X B) atTop atTop)
    (hcomponent : ∀ i∈S, ∀ ε : ℝ, 0<ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/X B n)*(∫ z in X B n..2*X B n, ‖complexShortAverage (f B n i) (H B) z‖^2)<ε) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/X B n)*(∫ z in X B n..2*X B n, ‖complexFiniteShort S c (f B n) (H B) z‖^2)<ε := by
  intro ε hε
  let K := (∑ i ∈ S, ‖c i‖^2)*(S.card : ℝ)
  have hK : 0 ≤ K := mul_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  let δ := ε/(K+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall i (hi : i ∈ S) := hcomponent i hi δ hδ
  filter_upwards [(eventually_all_finset S).mpr hsmall,hH.eventually_gt_atTop 0] with B hsmall hHB
  filter_upwards [(eventually_all_finset S).mpr hsmall,(hX B).eventually_gt_atTop 0] with n hsmall hXB
  have he := complexFiniteShort_energy_le S c (f B n) (hf B n) hHB hXB
  have hs : (∑ i ∈ S, (1/X B n)*(∫ z in X B n..2*X B n,
      ‖complexShortAverage (f B n i) (H B) z‖^2)) ≤ (S.card : ℝ)*δ := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun i hi => (hsmall i hi).le)
  have he' := he.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hkδ : K*δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < K+1)).mpr
    nlinarith
  exact he'.trans_lt (by simpa only [K,mul_assoc] using hkδ)

end JointDickman.PublishedInputs

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HankelGammaCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory Set

 theorem gamma_sub_nat_ne_zero {z : ℝ} (hz : 0 < z) (hz1 : z < 1) (j : ℕ) :
    Real.Gamma (z-j) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m he
  rcases lt_or_ge m j with hmj | hjm
  · have hh : (m:ℝ)+1 ≤ j := by exact_mod_cast hmj
    linarith
  · have hh : (j:ℝ) ≤ m := by exact_mod_cast hjm
    linarith

 theorem gamma_reflection_coefficient {z : ℝ} (hz : 0 < z) (hz1 : z < 1) (j : ℕ) :
    Real.sin (Real.pi*(z-j))/Real.pi * Real.Gamma ((j:ℝ)+1-z) = 1/Real.Gamma (z-j) := by
  have ha := gamma_sub_nat_ne_zero hz hz1 j
  have hb : 0 < Real.Gamma ((j:ℝ)+1-z) := Real.Gamma_pos_of_pos (by have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  have hr := Real.Gamma_mul_Gamma_one_sub (z-j)
  rw [show 1-(z-j) = (j:ℝ)+1-z by ring] at hr
  have hs : Real.sin (Real.pi*(z-j)) ≠ 0 := by
    intro he
    rw [he,div_zero] at hr
    exact (mul_ne_zero ha hb.ne') hr
  apply (eq_div_iff ha).mpr
  calc
    _ = (Real.Gamma (z-j)*Real.Gamma ((j:ℝ)+1-z))*Real.sin (Real.pi*(z-j))/Real.pi := by ring
    _ = 1 := by rw [hr]; field_simp

 theorem fractional_laplace_integrable {z L : ℝ} (hz1 : z < 1) (hL : 0 < L) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t^((j:ℝ)-z)*Real.exp (-(L*t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j:ℝ)-z)
    (by have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith) (by norm_num) hL
  simpa only [Real.rpow_one,neg_mul] using h

 theorem fractional_laplace_gamma {z L : ℝ} (hz1 : z < 1) (hL : 0 < L) (j : ℕ) :
    (∫ t : ℝ in Ioi 0, t^((j:ℝ)-z)*Real.exp (-(L*t))) =
      L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j:ℝ)+1-z)
    (by have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith) hL
  have hp : (1/L)^((j:ℝ)+1-z) = L^(z-j-1) := by
    rw [one_div,Real.inv_rpow hL.le,← Real.rpow_neg hL.le]
    congr 1
    ring
  simpa only [show (j:ℝ)+1-z-1 = j-z by ring,hp] using h

 theorem hankel_gamma_coefficient {z L : ℝ} (hz : 0 < z) (hz1 : z < 1) (hL : 0 < L) (j : ℕ) :
    Real.sin (Real.pi*(z-j))/Real.pi *
      (∫ t : ℝ in Ioi 0, t^((j:ℝ)-z)*Real.exp (-(L*t))) =
      L^(z-j-1)/Real.Gamma (z-j) := by
  rw [fractional_laplace_gamma hz1 hL j]
  calc
    _ = L^(z-j-1)*(Real.sin (Real.pi*(z-j))/Real.pi*Real.Gamma ((j:ℝ)+1-z)) := by ring
    _ = _ := by rw [gamma_reflection_coefficient hz hz1 j]; ring

end JointDickman

end OAI

end
