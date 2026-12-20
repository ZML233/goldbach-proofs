import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Fin.Tuple

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RegularityPrimeSums.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem auxiliaryCutoff_le_exp_rpow {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∀ᶠ B : ℕ in atTop, (auxiliaryCutoff B : ℝ) ≤ Real.exp (c * (B : ℝ) ^ g) := by
  have hlim : Tendsto (fun B : ℕ => (1000 / c) * (Real.log B / (B : ℝ) ^ g)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (1000 / c)
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hpow : 0 < (B : ℝ) ^ g := Real.rpow_pos_of_pos hB0 g
  have hsmall' : 1000 * Real.log B ≤ c * (B : ℝ) ^ g := by
    have hh : (1000 * Real.log B) / (c * (B : ℝ) ^ g) ≤ 1 := by
      convert hsmall using 1; field_simp
    exact (div_le_one (mul_pos hc hpow)).mp hh
  have hP : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast pow_pos (by omega : 0 < B) 1000
  calc
    _ = Real.exp (Real.log (auxiliaryCutoff B)) := (Real.exp_log hP).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [log_auxiliaryCutoff] using hsmall')


theorem regularity_prefix_prime_sum_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {c g : ℝ}
    (hc : 0 < c) (hg : 0 < g) :
    Tendsto (fun B : ℕ =>
      (∑ p ∈ largePrimeSet (Real.exp (c * (B : ℝ) ^ g)) (auxiliaryCutoff B), 1 / (p : ℝ)) /
        auxiliaryLogLength B) atTop (𝓝 g) := by
  obtain ⟨M, hrem⟩ := primeReciprocalSum_remainder_tendsto hM
  have hpow : Tendsto (fun B : ℕ => c * (B : ℝ) ^ g) atTop atTop :=
    ((tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hupper := Real.tendsto_exp_atTop.comp hpow
  have hcut : Tendsto (fun B : ℕ => (auxiliaryCutoff B : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto
  have herr : Tendsto (fun B : ℕ =>
      ((primeReciprocalSum (Real.exp (c * (B : ℝ) ^ g)) - Real.log (Real.log (Real.exp (c * (B : ℝ) ^ g)))) -
        (primeReciprocalSum (auxiliaryCutoff B) - Real.log (Real.log (auxiliaryCutoff B)))) /
          auxiliaryLogLength B) atTop (𝓝 0) :=
    ((hrem.comp hupper).sub (hrem.comp hcut)).div_atTop auxiliaryLogLength_tendsto
  have hconst : Tendsto (fun B : ℕ => Real.log c / auxiliaryLogLength B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop auxiliaryLogLength_tendsto
  have hmain := (hconst.add (log_div_auxiliaryLogLength_tendsto.const_mul g)).sub
    logLogCutoff_div_auxiliaryLogLength_tendsto_zero
  have h := herr.add hmain
  norm_num only [zero_add, mul_one, sub_zero] at h
  apply h.congr'
  filter_upwards [auxiliaryCutoff_le_exp_rpow hc hg, eventually_gt_atTop 1] with B hPY hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  rw [largePrimeSet_reciprocal_eq (Nat.cast_nonneg _) hPY, Real.log_exp,
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hB0 g).ne', Real.log_rpow hB0]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RegularityTailPrimeSums.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem regularity_tail_prime_sum_lower
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B X Y : ℝ, 0 < B → 2 ≤ X → c * B ≤ Real.log X → 1 ≤ Y →
      Real.log (B / Y) - K ≤ ∑ p ∈ largePrimeSet X (Real.exp Y), 1 / (p : ℝ) := by
  obtain ⟨C, hC, hm⟩ := prime_interval_mertens_error hM
  refine ⟨2 * C + |Real.log c|, by positivity, ?_⟩
  intro B X Y hB hX hlog hY
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hEY : 2 ≤ Real.exp Y := by
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ _ := Real.exp_le_exp.mpr hY
  have hlogB : Real.log (c * B) = Real.log c + Real.log B :=
    Real.log_mul hc.ne' hB.ne'
  by_cases hYX : Real.exp Y ≤ X
  · have hlogXY : Y ≤ Real.log X := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Y) hYX
    have hlogX1 : 1 ≤ Real.log X := hY.trans hlogXY
    have herr := hm (Real.exp Y) X hEY hYX
    rw [Real.log_exp] at herr
    have hCY : C / Y ≤ C := div_le_self hC hY
    have hCX : C / Real.log X ≤ C := div_le_self hC hlogX1
    have hcompare : Real.log c + Real.log B ≤ Real.log (Real.log X) := by
      rw [← hlogB]
      exact Real.log_le_log (mul_pos hc hB) hlog
    rw [Real.log_div hB.ne' hY0.ne']
    have hlo := (abs_le.mp herr).1
    have habs := neg_abs_le (Real.log c)
    linarith
  · have hXY : X < Real.exp Y := lt_of_not_ge hYX
    have hlogXY : Real.log X < Y := by
      simpa only [Real.log_exp] using Real.log_lt_log hX0 hXY
    have hcompare : Real.log c + Real.log B ≤ Real.log Y := by
      rw [← hlogB]
      exact Real.log_le_log (mul_pos hc hB) (hlog.trans hlogXY.le)
    have hsum : 0 ≤ ∑ p ∈ largePrimeSet X (Real.exp Y), 1 / (p : ℝ) :=
      sum_nonneg (fun _ _ => by positivity)
    rw [Real.log_div hB.ne' hY0.ne']
    have habs := neg_abs_le (Real.log c)
    linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SieveRemainderDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem coefficient_rectangle_remainder_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, ∀ L H : ℝ,
      Real.exp (δ * B) ≤ L → Real.exp (δ * B) ≤ H →
      coefficientScale B ^ 3 *
        (2 * (L + H + 2 * sieveCutoff (δ / 8) B) *
          (sieveCutoff (δ / 8) B + 1 : ℝ) * (sieveCutoff (δ / 8) B : ℝ) ^ 3) ≤ (L * H) / (B : ℝ) ^ 10 := by
  have hlim : Tendsto (fun B : ℕ => 16 * ((B : ℝ) ^ 13 /
      Real.exp ((δ / 2) * B))) atTop (𝓝 0) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 13 (by linarith : 0 < δ / 2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 16
  have hsmall := hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, coefficientScale_eventually_le,
    sieveCutoff_eventually (by linarith : 0 < δ / 8), eventually_gt_atTop 0]
    with B hsmallB hscale hcut hBpos
  intro L H hL hH
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hF : Real.exp ((δ / 8) * B) ≤ Real.exp (δ * B) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz1 : (1 : ℝ) ≤ sieveCutoff (δ / 8) B := by exact_mod_cast (by omega : 1 ≤ sieveCutoff (δ / 8) B)
  have hbound := rectangle_remainder_bound (Real.exp_pos _) hL hH hz1 hcut.2.2.2 hF
  have heq : Real.exp ((δ / 8) * B) ^ 4 / Real.exp (δ * B) =
      (Real.exp ((δ / 2) * B))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_neg]
    congr 1
    ring
  have hLH : 0 ≤ L * H := mul_nonneg ((Real.exp_pos _).le.trans hL)
    ((Real.exp_pos _).le.trans hH)
  have hL0 : 0 ≤ L := (Real.exp_pos _).le.trans hL
  have hH0 : 0 ≤ H := (Real.exp_pos _).le.trans hH
  calc
    _ ≤ (B : ℝ) ^ 3 * (16 * L * H * Real.exp ((δ / 8) * B) ^ 4 / Real.exp (δ * B)) :=
      mul_le_mul (pow_le_pow_left₀ (coefficientScale_nonneg B) hscale 3) hbound
        (by positivity) (pow_nonneg hB0 _)
    _ = (16 * ((B : ℝ) ^ 3 / Real.exp ((δ / 2) * B))) * (L * H) := by
      calc
        _ = 16 * (B : ℝ) ^ 3 * (Real.exp ((δ / 8) * B) ^ 4 / Real.exp (δ * B)) * (L * H) := by ring
        _ = _ := by rw [heq]; ring
    _ ≤ (1 / (B : ℝ) ^ 10) * (L * H) := by
      apply mul_le_mul_of_nonneg_right ?_ hLH
      have hBp : (0 : ℝ) < B := by exact_mod_cast hBpos
      apply (le_div_iff₀ (pow_pos hBp 10)).mpr
      convert hsmallB using 1; ring
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MixedTwoFormSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem formRootWeight_two_mixed {p : ℕ} (a b x : ZMod p) (t u : ℝ) :
    formRootWeight ![a,b] ![t,u] x = residueWeight t a x*residueWeight u b x := by
  unfold formRootWeight
  rw [prod_filter,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,residueWeight]
  apply congrArg₂ (fun v w : ℝ => v*w)
  · exact @ite_cond_congr ℝ (a = x) (x = a) _ (Classical.propDecidable (x = a)) t 1 (propext eq_comm)
  · exact @ite_cond_congr ℝ (b = x) (x = b) _ (Classical.propDecidable (x = b)) u 1 (propext eq_comm)

theorem mixed_two_root_mean {p : ℕ} [NeZero p] (a b : ZMod p) (hab : a ≠ b) (q : ℝ) :
    (∑ n ∈ range p, residueWeight q a (n : ZMod p)*residueWeight (1/2) b (n : ZMod p))/(p : ℝ) =
      1-(3/2-q)/(p : ℝ) := by
  rw [← real_residue_sum_eq_range (fun x : ZMod p => residueWeight q a x*residueWeight (1/2) b x),sum_two_residueWeights q (1/2) a b hab,ZMod.card]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp
  ring


theorem mixed_two_root_interval_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ)
      (a b : (p : P) → ZMod p.val) (q : ℝ) (u v Z : ℕ),
      0 ≤ q → q ≤ 1 → u ≤ v → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 4 ≤ p) → (∀ p, a p ≠ b p) →
      (∑ n ∈ Ico u v, ∏ p : P,
        residueWeight q (a p) (n : ZMod p.val)*residueWeight (1/2) (b p) (n : ZMod p.val)) ≤
        K*((v : ℝ)-u)*(∏ p ∈ P, (1-(3/2-q)/(p : ℝ)))+2*(Z+1 : ℝ)*(Z : ℝ)^2 := by
  obtain ⟨K,hK,hbound⟩ := form_interval_sieve hFord hM (by norm_num : 0 < (2 : ℕ))
  refine ⟨K,hK,?_⟩
  intro P a b q u v Z hq hq1 huv hZ hP hab
  let root : (p : P) → Fin 2 → ZMod p.val := fun p => ![a p,b p]
  let θ : P → Fin 2 → ℝ := fun _ => ![q,1/2]
  have hθ (p : P) (i : Fin 2) : 0 ≤ θ p i ∧ θ p i ≤ 1 := by
    fin_cases i
    · exact ⟨hq,hq1⟩
    · norm_num [θ]
  have hh := hbound P root θ u v Z huv hZ hP hθ
  have hpoint (p : P) (x : ZMod p.val) : formRootWeight (root p) (θ p) x =
      residueWeight q (a p) x*residueWeight (1/2) (b p) x := formRootWeight_two_mixed _ _ _ _ _
  simp_rw [hpoint] at hh
  have hmean (p : P) :
      (∑ n ∈ range p.val, residueWeight q (a p) (n : ZMod p.val)*
        residueWeight (1/2) (b p) (n : ZMod p.val))/(p.val : ℝ) =
      1-(3/2-q)/(p.val : ℝ) := by
    let : NeZero p.val := ⟨(hP p.val p.property).1.ne_zero⟩
    exact mixed_two_root_mean (a p) (b p) (hab p) q
  simp_rw [hmean] at hh
  rw [P.prod_coe_sort (fun p : ℕ => 1-(3/2-q)/(p : ℝ))] at hh
  exact hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MixedAffineSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem affine_two_roots_ne {p : ℕ} [Fact p.Prime] (a b c d : ZMod p)
    (hb : b ≠ 0) (hd : d ≠ 0) (hdet : a*d-c*b ≠ 0) : -a/b ≠ -c/d := by
  intro h
  have he := (div_eq_div_iff hb hd).mp h
  apply hdet
  linear_combination -he

theorem residueWeight_affine {p : ℕ} [Fact p.Prime] (a b x : ZMod p)
    (hb : b ≠ 0) (q : ℝ) :
    residueWeight q 0 (a+b*x) = residueWeight q (-a/b) x := by
  have he := affine_residue_root a b x hb
  simp only [residueWeight,he]
  split_ifs <;> rfl


theorem mixed_affine_interval_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ) (a b c d : ℤ) (q : ℝ) (u v Z : ℕ),
      0 ≤ q → q ≤ 1 → u ≤ v → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 4 ≤ p) →
      (∀ p ∈ P, (b : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧
        (a : ZMod p)*d-c*b ≠ 0) →
      (∑ n ∈ Ico u v, ∏ p ∈ P,
        residueWeight q 0 ((a : ZMod p)+b*n)*residueWeight (1/2) 0 ((c : ZMod p)+d*n)) ≤
        K*((v : ℝ)-u)*(∏ p ∈ P, (1-(3/2-q)/(p : ℝ)))+2*(Z+1 : ℝ)*(Z : ℝ)^2 := by
  obtain ⟨K,hK,hbound⟩ := mixed_two_root_interval_sieve hFord hM
  refine ⟨K,hK,?_⟩
  intro P a b c d q u v Z hq hq1 huv hZ hP hdet
  let : ∀ p : P, Fact p.val.Prime := fun p => ⟨(hP p.val p.property).1⟩
  let r₁ := fun p : P => -(a : ZMod p.val)/(b : ZMod p.val)
  let r₂ := fun p : P => -(c : ZMod p.val)/(d : ZMod p.val)
  have hr (p : P) : r₁ p ≠ r₂ p :=
    affine_two_roots_ne _ _ _ _ (hdet p.val p.property).1 (hdet p.val p.property).2.1
      (hdet p.val p.property).2.2
  have hh := hbound P r₁ r₂ q u v Z hq hq1 huv hZ hP hr
  have hterm (n : ℕ) : (∏ p : P,
      residueWeight q (r₁ p) (n : ZMod p.val)*residueWeight (1/2) (r₂ p) (n : ZMod p.val)) =
      ∏ p ∈ P, residueWeight q 0 ((a : ZMod p)+b*n)*
        residueWeight (1/2) 0 ((c : ZMod p)+d*n) := by
    rw [← P.prod_coe_sort]
    apply prod_congr rfl
    intro p _
    rw [residueWeight_affine _ _ _ (hdet p.val p.property).1,
      residueWeight_affine _ _ _ (hdet p.val p.property).2.1]
  simpa only [hterm] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MixedAffineHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem mixed_affine_harmonic_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ) (a b c d : ℤ) (q W : ℝ) (u v Z : ℕ),
      0 ≤ q → q ≤ 1 → 0 < W → u ≤ v → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 4 ≤ p) →
      (∀ p ∈ P, (b : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧
        (a : ZMod p)*d-c*b ≠ 0) →
      (∀ n ∈ Ico u v, W ≤ (a : ℝ)+(b : ℝ)*n) →
      (∑ n ∈ Ico u v, (∏ p ∈ P,
        residueWeight q 0 ((a : ZMod p)+b*n)*residueWeight (1/2) 0 ((c : ZMod p)+d*n))/
          ((a : ℝ)+(b : ℝ)*n)) ≤
        (K*((v : ℝ)-u)*(∏ p ∈ P, (1-(3/2-q)/(p : ℝ)))+2*(Z+1 : ℝ)*(Z : ℝ)^2)/W := by
  obtain ⟨K,hK,hbound⟩ := mixed_affine_interval_sieve hFord hM
  refine ⟨K,hK,?_⟩
  intro P a b c d q W u v Z hq hq1 hW huv hZ hP hdet hden
  have hh := hbound P a b c d q u v Z hq hq1 huv hZ hP hdet
  calc
    _ ≤ (∑ n ∈ Ico u v, ∏ p ∈ P,
        residueWeight q 0 ((a : ZMod p)+b*n)*residueWeight (1/2) 0 ((c : ZMod p)+d*n))/W := by
      rw [sum_div]
      apply sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_left (prod_nonneg (fun p _ => mul_nonneg
        (residueWeight_nonneg _ _ hq) (residueWeight_nonneg _ _ (by norm_num)))) hW (hden n hn)
    _ ≤ _ := div_le_div_of_nonneg_right hh hW.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeTupleIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

open Classical in
theorem primeLogProduct_apply (c x : ℝ) (h : ℕ) (s : Set (Fin h → ℝ)) :
    ((FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) s : ℝ) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin h => largePrimeSet x (x^c)),
        if (fun i => Real.log (v i)/Real.log x) ∈ s then
          ∏ i, 1/(v i : ℝ) else 0 := by
  have he : primeLogMeasure c x = finiteAtomicMeasure (largePrimeSet x (x^c))
      (fun p => Real.toNNReal (1/(p : ℝ))) (fun p => Real.log p/Real.log x) := rfl
  simp only [he, finiteAtomicMeasure_pi, atomicTupleMeasure_apply, NNReal.coe_sum]
  apply sum_congr rfl
  intro v hv
  split_ifs <;> simp

theorem logPrimeTuple_sum_le {x : ℝ} (hx : 1 < x) {h : ℕ}
    (v : Fin h → ℕ) (hv : ∀ i, 0 < v i) (u : ℝ) :
    (∑ i, Real.log (v i)/Real.log x) ≤ u ↔ (∏ i, (v i : ℝ)) ≤ x^u := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp : ∀ i, (0 : ℝ) < v i := fun i => by exact_mod_cast hv i
  have hprod : 0 < ∏ i, (v i : ℝ) := prod_pos (fun i _ => hp i)
  rw [← sum_div, div_le_iff₀ (Real.log_pos hx)]
  rw [← Real.log_prod (fun i _ => (hp i).ne')]
  rw [← Real.log_rpow hx0, Real.log_le_log_iff hprod (Real.rpow_pos_of_pos hx0 u)]

open Classical in
theorem primeLogProduct_box_apply {c x : ℝ} (hx : 1 < x) (h : ℕ)
    (a b : Fin h → ℝ) (u : ℝ) :
    ((FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) (primeBoxCutoff h a b u) : ℝ) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin h => largePrimeSet x (x^c)),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ x^u then ∏ i, 1/(v i : ℝ) else 0 := by
  rw [primeLogProduct_apply]
  apply sum_congr rfl
  intro v hv
  have hp : ∀ i, 0 < v i := by
    intro i
    have hvi := Fintype.mem_piFinset.mp hv i
    exact (Nat.mem_primesLE.mp (mem_filter.mp hvi).1).2.pos
  have he : (fun i => Real.log (v i)/Real.log x) ∈ primeBoxCutoff h a b u ↔
      (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
        (∏ i, (v i : ℝ)) ≤ x^u := by
    simp only [primeBoxCutoff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq, logPrimeLocation_mem_Ioc hx (hp _),
      logPrimeTuple_sum_le hx v hp u]
  rw [he]
  split_ifs <;> rfl

open Classical in
theorem reciprocalPrimeTuple_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    Tendsto (fun x : ℝ =>
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (n+1) => largePrimeSet x (x^c)),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ x^u then ∏ i, 1/(v i : ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  apply (primeLogProduct_box_tendsto hc hc1 n a b u).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact primeLogProduct_box_apply hx (n+1) a b u

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MovingPrimeTuple.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem primeLogProduct_moving_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) {v : ℝ → ℝ} {u : ℝ}
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (primeBoxCutoff (n+1) a b (v x)) : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  apply moving_monotone_tendsto _ (primeLogProduct_box_tendsto hc hc1 n a b)
    (primeBoxCutoff_measure_continuous n a b).continuousAt hv
  intro x s t hst
  apply NNReal.coe_le_coe.mpr
  apply FiniteMeasure.apply_mono
  rintro y ⟨hy,hys⟩
  exact ⟨hy,hys.trans hst⟩

theorem log_scaled_ratio_tendsto {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ => Real.log (A*x)/Real.log x) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
    Tendsto (fun x : ℝ => Real.log A/Real.log x) atTop (𝓝 0)).const_add 1
  apply (show Tendsto (fun x : ℝ => 1+Real.log A/Real.log x) atTop (𝓝 1) by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.log_mul hA.ne' (zero_lt_one.trans hx).ne']
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp
  ring

theorem rpow_log_ratio {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x^(Real.log y/Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  have he : Real.log x*(Real.log y/Real.log x) = Real.log y := by
    field_simp [(Real.log_pos hx).ne']
  rw [he, Real.exp_log hy]

open Classical in
theorem reciprocalPrimeTuple_scaled_box_tendsto {c A : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hA : 0 < A) (n : ℕ) (a b : Fin (n+1) → ℝ) :
    Tendsto (fun x : ℝ =>
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (n+1) => largePrimeSet x (x^c)),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ A*x then ∏ i, 1/(v i : ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b 1) : ℝ)) := by
  apply (primeLogProduct_moving_box_tendsto hc hc1 n a b (log_scaled_ratio_tendsto hA)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [primeLogProduct_box_apply hx, rpow_log_ratio hx (mul_pos hA (zero_lt_one.trans hx))]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/OrderedPrimeBoundary.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem strictMono_isOpen (n : ℕ) : IsOpen {t : Fin n → ℝ | StrictMono t} := by
  classical
  have he : {t : Fin n → ℝ | StrictMono t} =
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {t | t i < t j} else Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro ht i j
      split_ifs with hij
      · exact ht hij
      · exact Set.mem_univ _
    · intro ht i j hij
      simpa only [hij, ite_true, Set.mem_ofPred_eq] using ht i j
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  split_ifs
  · exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_univ

theorem strictMono_frontier_subset (n : ℕ) :
    frontier {t : Fin n → ℝ | StrictMono t} ⊆ tupleDiagonal n := by
  have hcl : closure {t : Fin n → ℝ | StrictMono t} ⊆ {t | Monotone t} :=
    closure_minimal (fun _ ht => ht.monotone) isClosed_monotone
  intro t ht hinj
  have hm : Monotone t := hcl (frontier_subset_closure ht)
  have hs := hm.strictMono_of_injective hinj
  have hnot : t ∉ interior {t : Fin n → ℝ | StrictMono t} := ht.2
  exact hnot (by rw [(strictMono_isOpen n).interior_eq]; exact hs)

theorem orderedPrimeRegion_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) : (Measure.pi (fun _ : Fin (n+1) => μ))
      (frontier {t | StrictMono t}) = 0 :=
  measure_mono_null (strictMono_frontier_subset (n+1)) (pi_tupleDiagonal_null μ n)

noncomputable def orderedPrimeBox (h : ℕ) (a b : Fin h → ℝ) (u : ℝ) : Set (Fin h → ℝ) :=
  {t | StrictMono t} ∩ primeBoxCutoff h a b u

theorem orderedPrimeBox_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (frontier (orderedPrimeBox (n+1) a b u)) = 0 :=
  null_frontier_inter (orderedPrimeRegion_null_frontier μ n)
    (primeBoxCutoff_null_frontier μ n a b u)

theorem orderedPrimeBox_measure_continuous {c : ℝ} (n : ℕ)
    (a b : Fin (n+1) → ℝ) :
    Continuous (fun u : ℝ => ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (orderedPrimeBox (n+1) a b u) : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have he (u : ℝ) : orderedPrimeBox (n+1) a b u =
      ({t | StrictMono t} ∩ Set.pi Set.univ (fun i => Set.Ioc (a i) (b i))) ∩
        {t | ∑ i, t i ≤ u} := by
    exact (Set.inter_assoc _ _ _).symm
  simp only [he]
  apply sublevel_measure_continuousAt _
    ((strictMono_isOpen (n+1)).measurableSet.inter (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)))
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  exact pi_sum_level_null _ n u

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/OrderedPrimeTupleLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem orderedPrimeLogProduct_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) {v : ℝ → ℝ} {u : ℝ}
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (orderedPrimeBox (n+1) a b (v x)) : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (orderedPrimeBox (n+1) a b u) : ℝ)) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  apply moving_monotone_tendsto
    (F := fun x t => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (orderedPrimeBox (n+1) a b t) : ℝ)) _ _
    (orderedPrimeBox_measure_continuous (c := c) n a b).continuousAt hv
  · intro x s t hst
    apply NNReal.coe_le_coe.mpr
    apply FiniteMeasure.apply_mono
    rintro y ⟨hym,hyb,hys⟩
    exact ⟨hym,hyb,hys.trans hst⟩
  · intro t
    apply NNReal.tendsto_coe.mpr
    apply finiteMeasure_set_tendsto (primeLogProduct_tendsto hc hc1 (n+1)) hne
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    exact orderedPrimeBox_null_frontier _ n a b t

theorem strictMono_logPrimeTuple_iff {x : ℝ} (hx : 1 < x) {h : ℕ}
    (v : Fin h → ℕ) (hv : ∀ i, 0 < v i) :
    StrictMono (fun i => Real.log (v i)/Real.log x) ↔ StrictMono v := by
  have he (i j : Fin h) : Real.log (v i)/Real.log x < Real.log (v j)/Real.log x ↔ v i < v j := by
    rw [div_lt_div_iff_of_pos_right (Real.log_pos hx),
      Real.log_lt_log_iff (by exact_mod_cast hv i) (by exact_mod_cast hv j)]
    exact_mod_cast (Iff.rfl : v i < v j ↔ v i < v j)
  constructor <;> intro hm i j hij
  · exact (he i j).mp (hm hij)
  · exact (he i j).mpr (hm hij)

open Classical in
theorem orderedPrimeLogProduct_box_apply {c x : ℝ} (hx : 1 < x) (h : ℕ)
    (a b : Fin h → ℝ) (u : ℝ) :
    ((FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) (orderedPrimeBox h a b u) : ℝ) =
      ∑ v ∈ orderedPrimeTuples (largePrimeSet x (x^c)) h,
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ x^u then ∏ i, 1/(v i : ℝ) else 0 := by
  rw [primeLogProduct_apply, orderedPrimeTuples, sum_filter]
  apply sum_congr rfl
  intro v hv
  have hp : ∀ i, 0 < v i := by
    intro i
    have hvi := Fintype.mem_piFinset.mp hv i
    exact (Nat.mem_primesLE.mp (mem_filter.mp hvi).1).2.pos
  have hm := strictMono_logPrimeTuple_iff hx v hp
  have hb : (fun i => Real.log (v i)/Real.log x) ∈ primeBoxCutoff h a b u ↔
      (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
        (∏ i, (v i : ℝ)) ≤ x^u := by
    simp only [primeBoxCutoff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq, logPrimeLocation_mem_Ioc hx (hp _),
      logPrimeTuple_sum_le hx v hp u]
  simp only [orderedPrimeBox, Set.mem_inter_iff, Set.mem_ofPred_eq, hm, hb]
  split_ifs <;> simp_all

open Classical in
theorem orderedReciprocalPrimeTuple_scaled_box_tendsto {c A : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hA : 0 < A) (n : ℕ) (a b : Fin (n+1) → ℝ) :
    Tendsto (fun x : ℝ =>
      ∑ v ∈ orderedPrimeTuples (largePrimeSet x (x^c)) (n+1),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ A*x then ∏ i, 1/(v i : ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (orderedPrimeBox (n+1) a b 1) : ℝ)) := by
  apply (orderedPrimeLogProduct_box_tendsto hc hc1 n a b (log_scaled_ratio_tendsto hA)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [orderedPrimeLogProduct_box_apply hx, rpow_log_ratio hx (mul_pos hA (zero_lt_one.trans hx))]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/OrderedSimplex.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped ENNReal

noncomputable def orderedTupleRegion (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t} ∩ {t | ∑ i, t i ≤ u}

theorem orderedTupleRegion_measurable (n : ℕ) (u : ℝ) :
    MeasurableSet (orderedTupleRegion n u) :=
  (strictMono_isOpen n).measurableSet.inter
    (measurableSet_le (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const)

theorem orderedTupleRegion_cons (n : ℕ) (s u : ℝ) (t : Fin n → ℝ) :
    Fin.cons s t ∈ orderedTupleRegion (n+1) u ↔
      t ∈ orderedTupleRegion n (u-s) ∩ Set.pi Set.univ (fun _ => Set.Ioi s) := by
  simp only [orderedTupleRegion, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Fin.strictMono_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioi]
  constructor
  · rintro ⟨⟨hmin, hmono⟩, hsum⟩
    exact ⟨⟨hmono, by linarith⟩, hmin⟩
  · rintro ⟨⟨hmono, hsum⟩, hmin⟩
    exact ⟨⟨hmin, hmono⟩, by linarith⟩

noncomputable def orderedSimplexMass (μ : Measure ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin n => μ)).real (orderedTupleRegion n u)

theorem orderedSimplexMass_succ (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (u : ℝ) :
    orderedSimplexMass μ (n+1) u =
      ∫ s, orderedSimplexMass (μ.restrict (Set.Ioi s)) n (u-s) ∂μ := by
  let E : Set (ℝ × (Fin n → ℝ)) :=
    (fun z => Fin.cons z.1 z.2) ⁻¹' orderedTupleRegion (n+1) u
  have hcons : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hE : MeasurableSet E := (orderedTupleRegion_measurable _ _).preimage hcons
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' E =
      orderedTupleRegion (n+1) u := by
    ext t
    change (Fin.cons (t 0) (fun i : Fin n => t i.succ) : Fin (n+1) → ℝ) ∈ orderedTupleRegion (n+1) u ↔ t ∈ orderedTupleRegion (n+1) u
    have ht : (Fin.cons (t 0) (fun i : Fin n => t i.succ) : Fin (n+1) → ℝ) = t := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [ht]
  unfold orderedSimplexMass
  rw [measureReal_def, ← he,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE]
  rw [← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable]
  · apply integral_congr_ae
    filter_upwards [] with s
    change ((Measure.pi (fun _ : Fin n => μ)) ((fun t => (s,t)) ⁻¹' E)).toReal = _
    have hs : (fun t => (s,t)) ⁻¹' E =
        orderedTupleRegion n (u-s) ∩ Set.pi Set.univ (fun _ => Set.Ioi s) := by
      ext t
      exact orderedTupleRegion_cons n s u t
    rw [hs, ← Measure.restrict_apply (orderedTupleRegion_measurable _ _), Measure.restrict_pi_pi]
    rfl
  · filter_upwards [] with s
    exact measure_lt_top _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicSimplexScaling.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory Filter

 theorem orderedSimplexMass_restrict_upper (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (n : ℕ) (u : ℝ) :
    orderedSimplexMass (μ.restrict (Set.Iic u)) n u = orderedSimplexMass μ n u := by
  unfold orderedSimplexMass
  rw [← Measure.restrict_pi_pi, measureReal_def, measureReal_def,
    Measure.restrict_apply (orderedTupleRegion_measurable _ _)]
  congr 1
  apply measure_congr
  have hp : ∀ᵐ t : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ), ∀ i, 0 ≤ t i :=
    eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually hμ)
  filter_upwards [hp] with t ht
  constructor
  · exact And.left
  · intro hr
    refine ⟨hr, ?_⟩
    intro i _
    exact (single_le_sum (fun j _ => ht j) (mem_univ i)).trans hr.2

 theorem orderedTupleRegion_div {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (fun t : Fin n → ℝ => fun i => t i/u) ⁻¹' orderedTupleRegion n 1 =
      orderedTupleRegion n u := by
  ext t
  have hm : StrictMono (fun i => t i/u) ↔ StrictMono t := by
    constructor
    · intro h i j hij
      exact (div_lt_div_iff_of_pos_right hu).mp (h hij)
    · intro h i j hij
      exact (div_lt_div_iff_of_pos_right hu).mpr (h hij)
  simp only [orderedTupleRegion, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
    hm, ← sum_div, div_le_one hu]

 theorem logarithmicSimplexMass_scale {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hu1 : u ≤ 1) (n : ℕ) :
    orderedSimplexMass (logarithmicPrimeMeasure c) n u =
      orderedSimplexMass (logarithmicPrimeMeasure (c/u)) n 1 := by
  have hμ : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), 0 ≤ t := by
    have hs : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), t ∈ Set.Ioc c 1 := by
      rw [ae_iff]
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (logarithmicPrimeMeasure_support hc)
    exact hs.mono (fun t ht => (hc.trans ht.1).le)
  rw [← orderedSimplexMass_restrict_upper _ hμ n u]
  have hm : Measure.map (fun t : Fin n → ℝ => fun i => t i/u)
      (Measure.pi (fun _ : Fin n => (logarithmicPrimeMeasure c : Measure ℝ).restrict (Set.Iic u))) =
      Measure.pi (fun _ : Fin n => (logarithmicPrimeMeasure (c/u) : Measure ℝ)) := by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun t : ℝ => t/u)).aemeasurable)]
    congr 1
    funext i
    exact logarithmicPrimeMeasure_scale hc hu hu1
  unfold orderedSimplexMass
  rw [measureReal_def, measureReal_def, ← hm,
    Measure.map_apply (by fun_prop) (orderedTupleRegion_measurable _ _), orderedTupleRegion_div hu]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/OrderedSimplexIntegrable.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Filter

 theorem orderedSimplexMass_succ_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (u : ℝ) :
    Integrable (fun s => orderedSimplexMass (μ.restrict (Set.Ioi s)) n (u-s)) μ := by
  let E : Set (ℝ × (Fin n → ℝ)) :=
    (fun z => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) ⁻¹' orderedTupleRegion (n+1) u
  have hcons : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hE : MeasurableSet E := (orderedTupleRegion_measurable _ _).preimage hcons
  have he (s : ℝ) : orderedSimplexMass (μ.restrict (Set.Ioi s)) n (u-s) =
      (Measure.pi (fun _ : Fin n => μ)).real ((fun t => (s,t)) ⁻¹' E) := by
    unfold orderedSimplexMass
    rw [← Measure.restrict_pi_pi, measureReal_def,
      Measure.restrict_apply (orderedTupleRegion_measurable _ _)]
    congr 2
    ext t
    exact (orderedTupleRegion_cons n s u t).symm
  simp_rw [he]
  apply Integrable.of_bound (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable
    ((Measure.pi (fun _ : Fin n => μ)).real Set.univ)
  filter_upwards [] with s
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicSimplexRecurrence.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set

noncomputable def logarithmicSimplex (n : ℕ) (c : ℝ) : ℝ :=
  orderedSimplexMass (logarithmicPrimeMeasure c) n 1

 theorem logarithmicSimplex_slice {c s : ℝ} (hc : 0 < c) (hcs : c ≤ s) (hs : s < 1)
    (n : ℕ) :
    orderedSimplexMass ((logarithmicPrimeMeasure c : Measure ℝ).restrict (Ioi s)) n (1-s) =
      logarithmicSimplex n (s/(1-s)) := by
  rw [logarithmicPrimeMeasure_restrict_Ioi hc hcs]
  exact logarithmicSimplexMass_scale (hc.trans_le hcs) (by linarith) (by linarith [hc.trans_le hcs]) n

 theorem logarithmicSimplex_succ {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    logarithmicSimplex (n+1) c =
      ∫ s in c..1, logarithmicSimplex n (s/(1-s))/s := by
  rw [logarithmicSimplex, orderedSimplexMass_succ, logarithmicPrimeMeasure_integral hc hc1]
  apply intervalIntegral.integral_congr_Ioo_of_le hc1
  intro s hs
  dsimp only
  rw [logarithmicSimplex_slice hc hs.1.le hs.2]

 theorem logarithmicSimplex_integrable {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    IntervalIntegrable (fun s => logarithmicSimplex n (s/(1-s))/s) volume c 1 := by
  have hi := (logarithmicPrimeMeasure_integrable_iff hc hc1 _).mp
    (orderedSimplexMass_succ_integrable (logarithmicPrimeMeasure c) n 1)
  apply hi.congr_uIoo
  intro s hs
  rw [uIoo_of_le hc1] at hs
  dsimp only
  rw [logarithmicSimplex_slice hc hs.1.le hs.2]

 theorem logarithmicSimplex_zero (c : ℝ) : logarithmicSimplex 0 c = 1 := by
  have he : orderedTupleRegion 0 1 = Set.univ := by
    ext t
    simp [orderedTupleRegion, StrictMono]
  simp [logarithmicSimplex, orderedSimplexMass, he, measureReal_def]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicSimplexCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory

 theorem logarithmicSimplex_eq_zero {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hnc : 1 ≤ ((n+1 : ℕ) : ℝ)*c) : logarithmicSimplex (n+1) c = 0 := by
  have hs : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), c < t := by
    have hs' : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), t ∈ Set.Ioc c 1 := by
      rw [ae_iff]
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (logarithmicPrimeMeasure_support hc)
    exact hs'.mono (fun _ ht => ht.1)
  have hp : ∀ᵐ t : Fin (n+1) → ℝ ∂Measure.pi (fun _ : Fin (n+1) =>
      (logarithmicPrimeMeasure c : Measure ℝ)), ∀ i, c < t i :=
    eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually hs)
  have hz : (Measure.pi (fun _ : Fin (n+1) => (logarithmicPrimeMeasure c : Measure ℝ)))
      (orderedTupleRegion (n+1) 1) = 0 := by
    have ha : ∀ᵐ t : Fin (n+1) → ℝ ∂Measure.pi (fun _ : Fin (n+1) =>
        (logarithmicPrimeMeasure c : Measure ℝ)), t ∉ orderedTupleRegion (n+1) 1 := by
      filter_upwards [hp] with t ht hmem
      have hh := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+1))))
        univ_nonempty (fun i _ => ht i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      exact (not_lt_of_ge hnc) (hh.trans_le hmem.2)
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp ha)
  simp only [logarithmicSimplex, orderedSimplexMass, measureReal_def, hz, ENNReal.toReal_zero]

noncomputable def logarithmicAvoidance (N : ℕ) (c : ℝ) : ℝ :=
  ∑ n ∈ range (N+1), (-1 : ℝ)^n * logarithmicSimplex n c

 theorem logarithmicAvoidance_zero (c : ℝ) : logarithmicAvoidance 0 c = 1 := by
  simp [logarithmicAvoidance, logarithmicSimplex_zero]

 theorem logarithmicAvoidance_initial {c : ℝ} (hc : 1 ≤ c) (N : ℕ) :
    logarithmicAvoidance N c = 1 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  induction N with
  | zero => exact logarithmicAvoidance_zero c
  | succ N ih =>
    rw [logarithmicAvoidance, sum_range_succ]
    change logarithmicAvoidance N c + _ = 1
    rw [ih, logarithmicSimplex_eq_zero hc0 N, mul_zero, add_zero]
    have hN : (1 : ℝ) ≤ (N+1 : ℕ) := by exact_mod_cast (Nat.succ_pos N)
    exact hc.trans (le_mul_of_one_le_left hc0.le hN)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicAvoidanceRecurrence.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory

 theorem logarithmicAvoidance_succ {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (N : ℕ) :
    logarithmicAvoidance (N+1) c =
      1 - ∫ s in c..1, logarithmicAvoidance N (s/(1-s))/s := by
  have hi (n : ℕ) : IntervalIntegrable
      (fun s => (-1 : ℝ)^n * (logarithmicSimplex n (s/(1-s))/s)) volume c 1 :=
    (logarithmicSimplex_integrable hc hc1 n).const_mul _
  have hs : (∫ s in c..1, logarithmicAvoidance N (s/(1-s))/s) =
      ∑ n ∈ range (N+1), (-1 : ℝ)^n * logarithmicSimplex (n+1) c := by
    simp only [logarithmicAvoidance, sum_div]
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_finsetSum (fun n _ => hi n)]
    apply sum_congr rfl
    intro n _
    rw [intervalIntegral.integral_const_mul, ← logarithmicSimplex_succ hc hc1]
  rw [hs, logarithmicAvoidance, sum_range_succ']
  simp only [pow_zero, logarithmicSimplex_zero, one_mul]
  have he : (∑ k ∈ range (N+1), (-1 : ℝ)^(k+1)*logarithmicSimplex (k+1) c) =
      -(∑ k ∈ range (N+1), (-1 : ℝ)^k*logarithmicSimplex (k+1) c) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [he]
  ring

end JointDickman

end OAI

end
