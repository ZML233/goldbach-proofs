import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PartialWeightedChannel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Mathlib.Topology.MetricSpace.Lipschitz

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def arithmeticResidueWeight (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
  regularResidueWeight B L τ C (coefficientPrimeSet B n)

open Classical in
noncomputable def amplificationDivisorForm (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (H : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
    let a := ∏ p ∈ A, p
    let c := ∏ p ∈ D, p
    ∑ m ∈ range N, if a*m < N ∧ c ∣ a*m+1 then
      H (a*m) * (((regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C m) *
        (regularCoefficientWeight B L τ C c * arithmeticResidueWeight B L τ C ((a*m+1)/c)) *
        w a c : ℝ) : ℂ) else 0

theorem sum_two_divisors_reindex {a c : ℕ} (ha : 0 < a) (N : ℕ)
    (H : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ range N, if a ∣ n ∧ c ∣ n+1 then H n * F (n/a) ((n+1)/c) else 0) =
      ∑ m ∈ range N, if a*m < N ∧ c ∣ a*m+1 then H (a*m) * F m ((a*m+1)/c) else 0 := by
  classical
  have h := sum_dvd_ite_reindex ha N
    (fun n => if c ∣ n+1 then H n * F (n/a) ((n+1)/c) else 0)
  simpa only [ite_and, Nat.mul_div_cancel_left _ ha, ite_self] using h

theorem arithmeticAmplification_reindex (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (H : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, H n * (arithmeticSubsetAmplification B L τ C w n : ℂ)) =
      (1 / (B : ℂ)) * amplificationDivisorForm B L τ C w H N := by
  classical
  let F (n : ℕ) (A D : Finset ℕ) : ℂ :=
    if (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ D, p) ∣ n+1 then
      H n * (((regularCoefficientWeight B L τ C (∏ p ∈ A, p) *
        arithmeticResidueWeight B L τ C (n/(∏ p ∈ A, p))) *
        (regularCoefficientWeight B L τ C (∏ p ∈ D, p) *
          arithmeticResidueWeight B L τ C ((n+1)/(∏ p ∈ D, p))) *
        w (∏ p ∈ A, p) (∏ p ∈ D, p) : ℝ) : ℂ) else 0
  have he (n : ℕ) : H n * (arithmeticSubsetAmplification B L τ C w n : ℂ) =
      (1 / (B : ℂ)) * ∑ A ∈ (auxiliaryPrimes B).powerset,
        ∑ D ∈ (auxiliaryPrimes B).powerset, F n A D := by
    unfold arithmeticSubsetAmplification
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [mul_left_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro A _
    rw [mul_sum]
    apply sum_congr rfl
    intro D _
    dsimp only [F, arithmeticResidueWeight]
    split_ifs <;> simp only [Complex.ofReal_mul, Complex.ofReal_zero, mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  unfold amplificationDivisorForm
  apply sum_congr rfl
  intro A hA
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  have ha : 0 < ∏ p ∈ A, p := prod_pos (fun p hp =>
    (auxiliaryPrimes_prime B p (mem_powerset.mp hA hp)).pos)
  exact sum_two_divisors_reindex ha N H
    (fun m l => (((regularCoefficientWeight B L τ C (∏ p ∈ A, p) *
      arithmeticResidueWeight B L τ C m) *
      (regularCoefficientWeight B L τ C (∏ p ∈ D, p) * arithmeticResidueWeight B L τ C l) *
      w (∏ p ∈ A, p) (∏ p ∈ D, p) : ℝ) : ℂ))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset


theorem weighted_complex_cauchy {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (g F : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * g i * F i‖ ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖F i‖ ^ 2 := by
  have hn : ‖∑ i ∈ s, (w i : ℂ) * g i * F i‖ ≤ ∑ i ∈ s, w i * ‖F i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
    nlinarith [norm_nonneg (F i), mul_nonneg (hw i hi) (norm_nonneg (F i)), hg i hi]
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := w) (g := fun i => w i * ‖F i‖^2) (r := fun i => w i * ‖F i‖)
    hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => by ring_nf; exact le_rfl)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

theorem normalized_weighted_complex_cauchy {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (g F : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) {N : ℝ} (hN : 0 ≤ N) :
    ‖(∑ i ∈ s, (w i : ℂ) * g i * F i) / (N : ℂ)‖ ^ 2 ≤
      ((∑ i ∈ s, w i) / N) * ((∑ i ∈ s, w i * ‖F i‖ ^ 2) / N) := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN,
    div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (weighted_complex_cauchy s w g F hw hg) (sq_nonneg N)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationFirstForm.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def firstFormWeight (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (D : Finset ℕ) (m : ℕ) : ℝ :=
  u (∏ p ∈ D, p) * regularCoefficientWeight B L τ C (∏ p ∈ D, p) *
    arithmeticResidueWeight B L τ C m

open Classical in
noncomputable def firstFormInner (B L : ℕ) (τ C : ℝ) (v : ℕ → ℕ → ℝ)
    (J : ℕ → ℂ) (N : ℕ) (D : Finset ℕ) (m : ℕ) : ℂ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset,
    let a := ∏ p ∈ A, p
    let c := ∏ p ∈ D, p
    if a*m < N ∧ c ∣ a*m+1 then
      ((regularCoefficientWeight B L τ C a *
        arithmeticResidueWeight B L τ C ((a*m+1)/c) * v a c : ℝ) : ℂ) * J (a*m)
    else 0

noncomputable def firstDivisorForm (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (g J : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ i ∈ (auxiliaryPrimes B).powerset ×ˢ range N,
    (firstFormWeight B L τ C u i.1 i.2 : ℂ) * star (g i.2) *
      firstFormInner B L τ C v J N i.1 i.2) / (N : ℂ)

noncomputable def firstFormVolume (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ (auxiliaryPrimes B).powerset ×ˢ range N,
    firstFormWeight B L τ C u i.1 i.2) / (N : ℝ)

noncomputable def firstFormEnergy (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (J : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ i ∈ (auxiliaryPrimes B).powerset ×ˢ range N,
    firstFormWeight B L τ C u i.1 i.2 * ‖firstFormInner B L τ C v J N i.1 i.2‖^2) / (N : ℝ)

theorem amplification_first_form (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (g J : ℕ → ℂ) (N : ℕ)
    (hg : ∀ A ∈ (auxiliaryPrimes B).powerset, ∀ m : ℕ, g ((∏ p ∈ A, p)*m) = g m) :
    amplificationDivisorForm B L τ C (fun a c => u c * v a c)
      (fun n => star (g n) * J n) N / (N : ℂ) = firstDivisorForm B L τ C u v g J N := by
  unfold amplificationDivisorForm firstDivisorForm
  congr 1
  rw [sum_product, sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  unfold firstFormInner
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  dsimp only
  by_cases h : (∏ p ∈ A, p)*m < N ∧ (∏ p ∈ D, p) ∣ (∏ p ∈ A, p)*m+1
  · rw [ite_eq_left h, ite_eq_left h, hg A hA m]
    unfold firstFormWeight
    push_cast
    ring
  · simp only [ite_eq_right h, mul_zero]

theorem firstFormWeight_nonneg (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (hu : ∀ c, 0 ≤ u c) (D : Finset ℕ) (m : ℕ) :
    0 ≤ firstFormWeight B L τ C u D m :=
  mul_nonneg (mul_nonneg (hu _) (regularCoefficientWeight_nonneg B L τ C _))
    (regularResidueWeight_nonneg B L τ C _)

theorem firstDivisorForm_cauchy (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (g J : ℕ → ℂ) (N : ℕ)
    (hu : ∀ c, 0 ≤ u c) (hg : ∀ m, ‖g m‖ ≤ 1) :
    ‖firstDivisorForm B L τ C u v g J N‖^2 ≤
      firstFormVolume B L τ C u N * firstFormEnergy B L τ C u v J N := by
  exact normalized_weighted_complex_cauchy (ι := Finset ℕ × ℕ)
    ((auxiliaryPrimes B).powerset ×ˢ range N)
    (fun i => firstFormWeight B L τ C u i.1 i.2) (fun i => star (g i.2))
    (fun i => firstFormInner B L τ C v J N i.1 i.2)
    (fun i _ => firstFormWeight_nonneg B L τ C u hu i.1 i.2)
    (fun i _ => by simpa only [norm_star] using hg i.2) (N := (N : ℝ)) (Nat.cast_nonneg N)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActiveFirstForm.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def activeFirstFormWeight (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (T N : ℕ) (D : Finset ℕ) (m : ℕ) : ℝ :=
  if T*(∏ p ∈ D, p)*m < N then firstFormWeight B L τ C u D m else 0

noncomputable def activeFirstFormVolume (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ) (T N : ℕ) : ℝ :=
  (∑ i ∈ (auxiliaryPrimes B).powerset ×ˢ range N,
    activeFirstFormWeight B L τ C u T N i.1 i.2) / (N : ℝ)

theorem firstFormInner_eq_zero_of_inactive (B L : ℕ) (τ C : ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (T N : ℕ)
    (hv : ∀ a c, v a c ≠ 0 → T*c ≤ a) (D : Finset ℕ) (m : ℕ)
    (hm : ¬ T*(∏ p ∈ D, p)*m < N) : firstFormInner B L τ C v J N D m = 0 := by
  classical
  unfold firstFormInner
  apply sum_eq_zero
  intro A _
  dsimp only
  split_ifs with h
  · have hz : v (∏ p ∈ A, p) (∏ p ∈ D, p) = 0 := by
      by_contra hn
      have hle := Nat.mul_le_mul_right m (hv _ _ hn)
      exact hm (hle.trans_lt h.1)
    simp only [hz, mul_zero, Complex.ofReal_zero, zero_mul]
  · rfl

theorem activeFirstFormWeight_nonneg (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (hu : ∀ c, 0 ≤ u c) (T N : ℕ) (D : Finset ℕ) (m : ℕ) :
    0 ≤ activeFirstFormWeight B L τ C u T N D m := by
  unfold activeFirstFormWeight
  split_ifs
  · exact firstFormWeight_nonneg B L τ C u hu D m
  · rfl


theorem firstDivisorForm_active_cauchy (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (g J : ℕ → ℂ) (T N : ℕ)
    (hu : ∀ c, 0 ≤ u c) (hg : ∀ m, ‖g m‖ ≤ 1)
    (hv : ∀ a c, v a c ≠ 0 → T*c ≤ a) :
    ‖firstDivisorForm B L τ C u v g J N‖^2 ≤
      activeFirstFormVolume B L τ C u T N * firstFormEnergy B L τ C u v J N := by
  classical
  have hp (D : Finset ℕ) (m : ℕ) :
      (activeFirstFormWeight B L τ C u T N D m : ℂ) * star (g m) *
        firstFormInner B L τ C v J N D m =
      (firstFormWeight B L τ C u D m : ℂ) * star (g m) *
        firstFormInner B L τ C v J N D m := by
    unfold activeFirstFormWeight
    split_ifs with hm
    · rfl
    · rw [firstFormInner_eq_zero_of_inactive B L τ C v J T N hv D m hm]
      simp
  have he (D : Finset ℕ) (m : ℕ) :
      activeFirstFormWeight B L τ C u T N D m * ‖firstFormInner B L τ C v J N D m‖^2 =
      firstFormWeight B L τ C u D m * ‖firstFormInner B L τ C v J N D m‖^2 := by
    unfold activeFirstFormWeight
    split_ifs with hm
    · rfl
    · rw [firstFormInner_eq_zero_of_inactive B L τ C v J T N hv D m hm]
      simp
  have h := normalized_weighted_complex_cauchy (ι := Finset ℕ × ℕ)
    ((auxiliaryPrimes B).powerset ×ˢ range N)
    (fun i => activeFirstFormWeight B L τ C u T N i.1 i.2) (fun i => star (g i.2))
    (fun i => firstFormInner B L τ C v J N i.1 i.2)
    (fun i _ => activeFirstFormWeight_nonneg B L τ C u hu T N i.1 i.2)
    (fun i _ => by simpa only [norm_star] using hg i.2) (N := (N : ℝ)) (Nat.cast_nonneg N)
  simpa only [hp, he, firstDivisorForm, activeFirstFormVolume, firstFormEnergy,
    Complex.ofReal_natCast] using h

theorem amplificationBump_ratio_lower (T a c : ℕ)
    (h : amplificationBump (((a : ℝ) / ((T : ℝ)*c))) ≠ 0) : T*c ≤ a := by
  have hs := (amplificationBump_support h).1
  by_cases hc : T*c = 0
  · omega
  have hc0 : (0 : ℝ) < (T : ℝ)*c := by exact_mod_cast (Nat.pos_of_ne_zero hc)
  have ha := (lt_div_iff₀ hc0).mp hs
  norm_num at ha
  exact_mod_cast ha.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ProductLogCells.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
noncomputable def logResidueCell {D : Type*} (B q : ℕ) (lower upper : D → ℝ)
    (n : ℕ) : Option (D × (ZMod q)ˣ) :=
  if hn : n.Coprime q then
    if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
      some (hi.choose, ZMod.unitOfCoprime n hn)
    else none
  else none

open Classical in
theorem logResidueCell_eq_some {D : Type*} (B q : ℕ) (lower upper : D → ℝ)
    (hdisjoint : ∀ d e s, s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (n : ℕ) (d : D) (r : (ZMod q)ˣ) :
    logResidueCell B q lower upper n = some (d, r) ↔
      Real.log n / B ∈ Set.Ioc (lower d) (upper d) ∧ (n : ZMod q) = r := by
  unfold logResidueCell
  by_cases hn : n.Coprime q
  · rw [dite_eq_left hn]
    by_cases hi : ∃ e, Real.log n / B ∈ Set.Ioc (lower e) (upper e)
    · rw [dite_eq_left hi, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hd, hr⟩
        subst d
        exact ⟨hi.choose_spec, by rw [← hr]; rfl⟩
      · rintro ⟨hd, hr⟩
        exact ⟨hdisjoint hi.choose d _ hi.choose_spec hd, Units.ext hr⟩
    · rw [dite_eq_right hi]
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun hd => False.elim (hi ⟨d, hd⟩)
  · rw [dite_eq_right hn]
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ hr
    have hu : IsUnit (n : ZMod q) := hr ▸ r.isUnit
    exact hn ((ZMod.isUnit_iff_coprime n q).mp hu)


theorem high_product_cell_iff {B c n q : ℕ} (hc : 0 < c) (hn : 0 < n)
    (u r : (ZMod q)ˣ) (hu : (c : ZMod q) = u) (a b θ : ℝ) :
    (θ < Real.log n / B ∧
      Real.log (c * n : ℕ) / B ∈ Set.Ioc a b ∧ ((c * n : ℕ) : ZMod q) = (r : ZMod q)) ↔
    (Real.log n / B ∈ Set.Ioc (max θ (a - Real.log c / B)) (b - Real.log c / B) ∧
      (n : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (c * n : ℕ) / B = Real.log c / B + Real.log n / B := by
    rw [Nat.cast_mul, Real.log_mul hc0.ne' hn0.ne', add_div]
  have hmod : ((c * n : ℕ) : ZMod q) = r ↔ (n : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ) := by
    rw [Nat.cast_mul, hu]
    constructor
    · intro h
      have h' := congrArg (fun t : ZMod q => (u⁻¹ : (ZMod q)ˣ) * t) h
      simpa [mul_assoc] using h'
    · intro h
      rw [h]
      simp [← Units.val_mul]
  rw [hlog, hmod]
  simp only [Set.mem_Ioc, max_lt_iff]
  constructor
  · rintro ⟨hθ, hab, hr⟩
    exact ⟨⟨⟨hθ, by linarith [hab.1]⟩, by linarith [hab.2]⟩, hr⟩
  · rintro ⟨⟨⟨hθ, ha⟩, hb⟩, hr⟩
    exact ⟨hθ, ⟨by linarith, by linarith⟩, hr⟩

theorem product_cell_iff {B c n q : ℕ} (hc : 0 < c) (hn : 0 < n)
    (u r : (ZMod q)ˣ) (hu : (c : ZMod q) = u) (a b : ℝ) :
    (Real.log (c * n : ℕ) / B ∈ Set.Ioc a b ∧ ((c * n : ℕ) : ZMod q) = (r : ZMod q)) ↔
    (Real.log n / B ∈ Set.Ioc (a - Real.log c / B) (b - Real.log c / B) ∧
      (n : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)) := by
  let θ := min (a - Real.log c / B) 0 - 1
  have hθ : θ < Real.log n / B := by
    have ht : 0 ≤ Real.log n / (B : ℝ) :=
      div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg B)
    dsimp [θ]
    linarith [min_le_right (a - Real.log c / B) 0]
  have hm : max θ (a - Real.log c / B) = a - Real.log c / B := by
    apply max_eq_right
    dsimp [θ]
    linarith [min_le_left (a - Real.log c / B) 0]
  have h := high_product_cell_iff (B := B) hc hn u r hu a b θ
  simpa only [hθ, true_and, hm] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HighExclusiveLocalLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

def lowPrimeLog (Q : Finset ℕ) (B : ℕ) (θ : ℝ) (x : Q → Bool) : Prop :=
  Real.log (retainedPrimeProduct Q x) / B ≤ θ

open Classical in
noncomputable def clippedIntervalIntegral (f : ℝ → ℝ) (θ a b t : ℝ) : ℝ :=
  if max θ (a - t) ≤ b - t then ∫ s in max θ (a - t)..b - t, f s else 0

open Classical in
theorem highExclusiveLogCell_eq {D : Type*} [DecidableEq D]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (B q : ℕ) (lower upper : D → ℝ)
    (hdisjoint : ∀ d e s, s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (θ : ℝ) (c : Q → Bool) (u r : (ZMod q)ˣ)
    (hu : (retainedPrimeProduct Q c : ZMod q) = u) (d : D) :
    highExclusiveCell (quarterPrimeMass Q)
      (primeProductCell Q (logResidueCell B q lower upper)) (lowPrimeLog Q B θ) c (d, r) =
      ∑ e : Q → Bool,
        if Real.log (retainedPrimeProduct Q e) / B ∈
            Set.Ioc (max θ (lower d - Real.log (retainedPrimeProduct Q c) / B))
              (upper d - Real.log (retainedPrimeProduct Q c) / B) ∧
          (retainedPrimeProduct Q e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ) then
          quarterPrimeMass Q e else 0 := by
  rw [highExclusiveCell_eq_sum]
  apply sum_congr rfl
  intro e _
  have hiff : (¬lowPrimeLog Q B θ e ∧
      primeProductCell Q (logResidueCell B q lower upper) c e = some (d, r)) ↔
      (Real.log (retainedPrimeProduct Q e) / B ∈
        Set.Ioc (max θ (lower d - Real.log (retainedPrimeProduct Q c) / B))
          (upper d - Real.log (retainedPrimeProduct Q c) / B) ∧
        (retainedPrimeProduct Q e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)) := by
    dsimp only [lowPrimeLog, primeProductCell]
    rw [not_le, logResidueCell_eq_some B q lower upper hdisjoint]
    exact high_product_cell_iff (retainedPrimeProduct_pos Q hQ c)
      (retainedPrimeProduct_pos Q hQ e) u r hu (lower d) (upper d) θ
  simp only [hiff]

open Classical in

theorem highExclusiveLogCell_local_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ v : ℕ → ℝ, v 0 = squarefreeLeadingConstant (1 / 4) ∧ 0 < v 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (D : Type*) [DecidableEq D], ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ lower upper : D → ℝ,
        (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
        (∀ d, upper d ≤ 16 / 5) → ∀ c : auxiliaryPrimes B → Bool, ∀ d : D, ∀ r : (ZMod q)ˣ,
        |highExclusiveCell (quarterPrimeMass (auxiliaryPrimes B))
            (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper))
            (lowPrimeLog (auxiliaryPrimes B) B ((B : ℝ) ^ (-(1 / 10 : ℝ)))) c (d, r) -
          clippedIntervalIntegral (scaledRoughDensity v (1 / 4) H B)
            ((B : ℝ) ^ (-(1 / 10 : ℝ))) (lower d) (upper d)
            (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B) / q.totient| ≤
          C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨v, hv, hvpos, H, C, hC, hbound⟩ := quarterPrimeSite_local_law hSD hSW hM
  refine ⟨v, hv, hvpos, H, C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro D _ q _ hq lower upper hdisjoint hupper c d r
  have hqP := auxiliary_modulus_le_cutoff hB hq
  have hcut : ∀ p ∈ auxiliaryPrimes B, q < p := by
    intro p hp
    have hP : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp hp).2
    exact hqP.trans_lt hP
  let u := ZMod.unitOfCoprime (retainedPrimeProduct (auxiliaryPrimes B) c)
    (retainedPrimeProduct_coprime (auxiliaryPrimes B) (auxiliaryPrimes_prime B) (NeZero.ne q) hcut c)
  rw [highExclusiveLogCell_eq (auxiliaryPrimes B) (auxiliaryPrimes_prime B) B q lower upper
    hdisjoint _ c u r rfl d]
  let t := Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / (B : ℝ)
  have ht : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  let a := max ((B : ℝ) ^ (-(1 / 10 : ℝ))) (lower d - t)
  let b := upper d - t
  by_cases hab : a ≤ b
  · have ha : (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ a := le_max_left _ _
    have hb : b ≤ 16 / 5 := by dsimp [b]; linarith [hupper d]
    have hh := hboundB a b ha hab hb q hq (u⁻¹ * r)
    simpa only [clippedIntervalIntegral, t, a, b, ite_eq_left hab] using hh
  · have hempty : ∀ e : auxiliaryPrimes B → Bool,
        ¬(Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)) := by
      rintro e ⟨he, _⟩
      exact hab (le_trans he.1.le he.2)
    have hsum : (∑ e : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)
        then quarterPrimeMass (auxiliaryPrimes B) e else 0) = 0 := by
      apply sum_eq_zero
      intro e _
      exact ite_eq_right (hempty e)
    change |(∑ e : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)
        then quarterPrimeMass (auxiliaryPrimes B) e else 0) - _| ≤ _
    have hclip : clippedIntervalIntegral (scaledRoughDensity v (1 / 4) H B)
        ((B : ℝ) ^ (-(1 / 10 : ℝ))) (lower d) (upper d)
        (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B) = 0 := by
      change (if a ≤ b then _ else 0) = 0
      exact ite_eq_right hab
    rw [hsum, hclip]
    simp only [zero_div, sub_self, abs_zero]
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HighExclusiveThreshold.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in

theorem highExclusiveLogCell_threshold_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ v : ℕ → ℝ, v 0 = squarefreeLeadingConstant (1 / 4) ∧ 0 < v 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (D : Type*) [DecidableEq D], ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ θ : ℝ, (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ θ →
        ∀ lower upper : D → ℝ,
        (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
        (∀ d, upper d ≤ 16 / 5) → ∀ c : auxiliaryPrimes B → Bool, ∀ d : D, ∀ r : (ZMod q)ˣ,
        |highExclusiveCell (quarterPrimeMass (auxiliaryPrimes B))
            (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper))
            (lowPrimeLog (auxiliaryPrimes B) B θ) c (d, r) -
          clippedIntervalIntegral (scaledRoughDensity v (1 / 4) H B)
            θ (lower d) (upper d)
            (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B) / q.totient| ≤
          C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨v, hv, hvpos, H, C, hC, hbound⟩ := quarterPrimeSite_local_law hSD hSW hM
  refine ⟨v, hv, hvpos, H, C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro D _ q _ hq θ hθ lower upper hdisjoint hupper c d r
  have hqP := auxiliary_modulus_le_cutoff hB hq
  have hcut : ∀ p ∈ auxiliaryPrimes B, q < p := by
    intro p hp
    have hP : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp hp).2
    exact hqP.trans_lt hP
  let u := ZMod.unitOfCoprime (retainedPrimeProduct (auxiliaryPrimes B) c)
    (retainedPrimeProduct_coprime (auxiliaryPrimes B) (auxiliaryPrimes_prime B) (NeZero.ne q) hcut c)
  rw [highExclusiveLogCell_eq (auxiliaryPrimes B) (auxiliaryPrimes_prime B) B q lower upper
    hdisjoint _ c u r rfl d]
  let t := Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / (B : ℝ)
  have ht : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  let a := max θ (lower d - t)
  let b := upper d - t
  by_cases hab : a ≤ b
  · have ha : (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ a := hθ.trans (le_max_left _ _)
    have hb : b ≤ 16 / 5 := by dsimp [b]; linarith [hupper d]
    have hh := hboundB a b ha hab hb q hq (u⁻¹ * r)
    simpa only [clippedIntervalIntegral, t, a, b, ite_eq_left hab] using hh
  · have hempty : ∀ e : auxiliaryPrimes B → Bool,
        ¬(Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)) := by
      rintro e ⟨he, _⟩
      exact hab (le_trans he.1.le he.2)
    have hsum : (∑ e : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)
        then quarterPrimeMass (auxiliaryPrimes B) e else 0) = 0 := by
      apply sum_eq_zero
      intro e _
      exact ite_eq_right (hempty e)
    change |(∑ e : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ)
        then quarterPrimeMass (auxiliaryPrimes B) e else 0) - _| ≤ _
    have hclip : clippedIntervalIntegral (scaledRoughDensity v (1 / 4) H B)
        θ (lower d) (upper d)
        (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B) = 0 := by
      change (if a ≤ b then _ else 0) = 0
      exact ite_eq_right hab
    rw [hsum, hclip]
    simp only [zero_div, sub_self, abs_zero]
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory
open scoped NNReal

noncomputable def averagingRamp (a b x : ℝ) : ℝ :=
  (min b (max a x) - a) / (b - a)

theorem averagingRamp_bounds {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 ≤ averagingRamp a b x ∧ averagingRamp a b x ≤ 1 := by
  have hlo : a ≤ min b (max a x) := le_min hab.le (le_max_left _ _)
  have hhi : min b (max a x) ≤ b := min_le_left _ _
  unfold averagingRamp
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hab).le
  · apply (div_le_one (sub_pos.mpr hab)).mpr
    linarith

theorem averagingRamp_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    averagingRamp a b x = 0 := by simp [averagingRamp, max_eq_left hx, min_eq_right hab.le]

theorem averagingRamp_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    averagingRamp a b x = 1 := by
  rw [averagingRamp, min_eq_left (hx.trans (le_max_right _ _))]
  exact div_self (sub_pos.mpr hab).ne'

open Classical in
theorem integral_strict_cutoff {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (∫ t in a..b, if t < x then (1 : ℝ) else 0) = min b (max a x) - a := by
  have hae : (fun t : ℝ => if t < x then (1 : ℝ) else 0) =ᵐ[volume]
      (fun t : ℝ => if t ≤ x then (1 : ℝ) else 0) := by
    filter_upwards [volume.ae_ne x] with t ht
    have he : (t < x) ↔ t ≤ x := ⟨le_of_lt, fun h => lt_of_le_of_ne h ht⟩
    simp only [he]
  rw [intervalIntegral.integral_congr_ae (hae.mono (fun _ h _ => h))]
  by_cases hxa : x < a
  · have hi : (∫ t in a..b, if t ≤ x then (1 : ℝ) else 0) = 0 := by
      calc
        _ = ∫ _t in a..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hab
          intro t ht
          exact ite_eq_right (by linarith [ht.1])
        _ = 0 := intervalIntegral.integral_zero
    rw [hi, max_eq_left hxa.le, min_eq_right hab, sub_self]
  · have hax := le_of_not_gt hxa
    by_cases hbx : b ≤ x
    · have hi : (∫ t in a..b, if t ≤ x then (1 : ℝ) else 0) = b - a := by
        calc
          _ = ∫ _t in a..b, (1 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have ht' : t ≤ b := (Set.uIcc_of_le hab ▸ ht).2
            exact ite_eq_left (ht'.trans hbx)
          _ = _ := by simp
      rw [hi, max_eq_right hax, min_eq_left hbx]
    · have hxb := le_of_not_ge hbx
      have h := intervalIntegral.integral_indicator (μ := volume) (f := fun _ : ℝ => (1 : ℝ))
        (show x ∈ Set.Icc a b from ⟨hax, hxb⟩)
      simpa [Set.indicator, max_eq_right hax, min_eq_right hxb] using h

open Classical in
theorem averagingRamp_integral {a b : ℝ} (hab : a < b) (x : ℝ) :
    averagingRamp a b x = (∫ t in a..b, if t < x then (1 : ℝ) else 0) / (b - a) := by
  rw [integral_strict_cutoff hab.le]
  rfl

theorem averagingRamp_lipschitz {a b : ℝ} (hab : a < b) :
    LipschitzWith ⟨1 / (b - a), by positivity⟩ (averagingRamp a b) := by
  have hclip := (LipschitzWith.id.const_max a).const_min b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc := hclip.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hc
  change |averagingRamp a b x - averagingRamp a b y| ≤ (1 / (b - a)) * |x - y|
  have heq : averagingRamp a b x - averagingRamp a b y =
      (min b (max a x) - min b (max a y)) / (b - a) := by unfold averagingRamp; ring
  rw [heq, abs_div, abs_of_pos (sub_pos.mpr hab), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hc (sub_pos.mpr hab).le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampLocalLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory Finset

open Classical in
theorem intervalIntegrable_strict_cutoff (x a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t < x then (1 : ℝ) else 0) volume a b := by
  have h := (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b)
  have heq : (Set.Iio x).indicator (fun _ : ℝ => (1 : ℝ)) =
      (fun t => if t < x then (1 : ℝ) else 0) := by
    funext t
    rfl
  rw [← heq]
  exact intervalIntegrable_iff.mpr (h.def'.indicator measurableSet_Iio)

open Classical in
theorem highExclusiveCell_intervalIntegrable {C E A : Type*} [Fintype E] [DecidableEq A]
    (v : E → ℝ) (cell : C → E → Option A) (location : E → ℝ)
    (c : C) (a : A) (lo hi : ℝ) :
    IntervalIntegrable
      (fun t => highExclusiveCell v cell (fun e => location e ≤ t) c a) volume lo hi := by
  simp only [highExclusiveCell_eq_sum, not_le]
  have hs : IntervalIntegrable (∑ e : E, fun t =>
      if t < location e ∧ cell c e = some a then v e else 0) volume lo hi := by
    apply IntervalIntegrable.sum
    intro e _
    by_cases he : cell c e = some a
    · simpa only [he, and_true, mul_ite, mul_one, mul_zero] using
        (intervalIntegrable_strict_cutoff (location e) lo hi).const_mul (v e)
    · simp only [he, and_false, ↓reduceIte]
      exact intervalIntegrable_const
  convert hs using 1
  funext t
  exact (Finset.sum_apply t Finset.univ
    (fun e : E => fun s : ℝ => if s < location e ∧ cell c e = some a then v e else 0)).symm

open Classical in

theorem rampCellMass_eq_average {C E A : Type*} [Fintype E] [DecidableEq A]
    (v : E → ℝ) (cell : C → E → Option A) (location : E → ℝ)
    (c : C) (a : A) {lo hi : ℝ} (hlohi : lo < hi) :
    optionCellMass (fun e => v e * averagingRamp lo hi (location e)) (cell c) a =
      (∫ t in lo..hi, highExclusiveCell v cell (fun e => location e ≤ t) c a) / (hi - lo) := by
  simp only [highExclusiveCell_eq_sum, not_le]
  rw [intervalIntegral.integral_finsetSum]
  · unfold optionCellMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : cell c e = some a
    · simp only [he, and_true, ↓reduceIte]
      rw [averagingRamp_integral hlohi]
      have heq : (fun t => if t < location e then v e else 0) =
          (fun t => v e * (if t < location e then 1 else 0)) := by funext t; split_ifs <;> simp
      rw [heq, intervalIntegral.integral_const_mul]
      ring
    · simp [he]
  · intro e _
    by_cases he : cell c e = some a
    · simpa only [he, and_true, mul_ite, mul_one, mul_zero] using
        (intervalIntegrable_strict_cutoff (location e) lo hi).const_mul (v e)
    · simp only [he, and_false, ↓reduceIte]
      exact intervalIntegrable_const

open Classical in

theorem rampCellMass_local_error {C E A : Type*} [Fintype E] [DecidableEq A]
    (v : E → ℝ) (cell : C → E → Option A) (location : E → ℝ)
    (c : C) (a : A) {lo hi ε : ℝ} (hlohi : lo < hi) (profile : ℝ → ℝ)
    (hprofile : IntervalIntegrable profile volume lo hi)
    (herror : ∀ t ∈ Set.Icc lo hi,
      |highExclusiveCell v cell (fun e => location e ≤ t) c a - profile t| ≤ ε) :
    |optionCellMass (fun e => v e * averagingRamp lo hi (location e)) (cell c) a -
      (∫ t in lo..hi, profile t) / (hi - lo)| ≤ ε := by
  rw [rampCellMass_eq_average v cell location c a hlohi, ← sub_div,
    ← intervalIntegral.integral_sub
      (highExclusiveCell_intervalIntegrable v cell location c a lo hi) hprofile]
  rw [abs_div, abs_of_pos (sub_pos.mpr hlohi)]
  apply (div_le_iff₀ (sub_pos.mpr hlohi)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := lo) (b := hi) (f := fun t =>
      highExclusiveCell v cell (fun e => location e ≤ t) c a - profile t)
    (C := ε) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact herror t (Set.uIcc_of_le hlohi.le ▸ Set.uIoc_subset_uIcc ht))
  simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlohi)] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ClippedProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory Set

open Classical in
theorem clippedIntervalIntegral_eq_clamp (f : ℝ → ℝ) (θ a b t : ℝ) :
    clippedIntervalIntegral f θ a b t = ∫ s in min (b - t) (max θ (a - t))..b - t, f s := by
  unfold clippedIntervalIntegral
  by_cases h : max θ (a - t) ≤ b - t
  · rw [ite_eq_left h, min_eq_right h]
  · rw [ite_eq_right h, min_eq_left (le_of_not_ge h)]
    simp

open Classical in
theorem clippedIntervalIntegral_continuousOn (f : ℝ → ℝ) {lo hi : ℝ}
    (hf : ContinuousOn f (Ici lo)) (a b t : ℝ) :
    ContinuousOn (fun θ => clippedIntervalIntegral f θ a b t) (Icc lo hi) := by
  by_cases hb : lo ≤ b - t
  · have hfi : IntegrableOn f (uIcc lo (b - t)) volume := by
      rw [uIcc_of_le hb]
      exact (hf.mono (show Icc lo (b - t) ⊆ Ici lo from fun _ hx => hx.1)).integrableOn_Icc
    have hp := intervalIntegral.continuousOn_primitive_interval_left hfi
    have hc : Continuous (fun θ : ℝ => min (b - t) (max θ (a - t))) :=
      continuous_const.min (continuous_id.max continuous_const)
    have hm : MapsTo (fun θ : ℝ => min (b - t) (max θ (a - t))) (Icc lo hi)
        (uIcc lo (b - t)) := by
      intro θ hθ
      rw [uIcc_of_le hb]
      exact ⟨le_min hb (hθ.1.trans (le_max_left _ _)), min_le_left _ _⟩
    exact (hp.comp hc.continuousOn hm).congr
      (fun θ _ => clippedIntervalIntegral_eq_clamp f θ a b t)
  · apply (continuousOn_const (c := (0 : ℝ))).congr
    intro θ hθ
    unfold clippedIntervalIntegral
    have h : ¬max θ (a - t) ≤ b - t := by
      intro he
      exact hb (hθ.1.trans ((le_max_left _ _).trans he))
    exact ite_eq_right h

open Classical in
theorem scaledClippedProfile_intervalIntegrable (v : ℕ → ℝ) (z : ℝ) (H B : ℕ)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (a b t : ℝ) :
    IntervalIntegrable
      (fun θ => clippedIntervalIntegral (scaledRoughDensity v z H B) θ a b t)
      volume lo hi := by
  have hc : ContinuousOn (scaledRoughDensity v z H B) (Ici lo) := by
    intro s hs
    exact (hasDerivAt_scaledRoughDensity v z H B (hlo.trans_le hs)).continuousAt.continuousWithinAt
  exact (clippedIntervalIntegral_continuousOn _ hc a b t).intervalIntegrable_of_Icc hlohi

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ProfilePreservation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

namespace ResidueProfile

noncomputable def mean (W : ResidueProfile) : ℂ := residueMean (W.value 1)

noncomputable def correlation (W : ResidueProfile) (q : ℕ+) (f : ZMod (q : ℕ) → ℂ) : ℂ :=
  residueMean (fun a => W.value q a * f a)

theorem mean_eq (W : ResidueProfile) (q : ℕ+) : residueMean (W.value q) = W.mean := by
  have h := W.compatible 1 q (one_dvd _) (fun _ => 1)
  simpa only [residueLift, mul_one, mean] using h

theorem correlation_error (W : ResidueProfile) (d q : ℕ+) (f : ZMod (q : ℕ) → ℂ)
    (hcop : (d : ℕ).Coprime q) :
    W.correlation q f - W.mean * residueMean f =
      residueMean (fun a : ZMod ((d*q : ℕ+) : ℕ) =>
        (W.value (d*q) a - residueLift (W.value d) a) * residueLift f a) := by
  have hc := W.compatible q (d*q) (dvd_mul_left _ _) f
  have hi := residueMean_crt hcop (W.value d) f
  have he (a : ZMod ((d : ℕ) * (q : ℕ))) :
      (ZMod.chineseRemainder hcop) a = ((a.val : ZMod (d : ℕ)), (a.val : ZMod (q : ℕ))) := by
    calc
      _ = (ZMod.chineseRemainder hcop) (a.val : ZMod ((d : ℕ) * (q : ℕ))) :=
        congrArg _ (ZMod.natCast_zmod_val a).symm
      _ = _ := by simp only [map_natCast]; rfl
  simp only [he] at hi
  rw [W.mean_eq d] at hi
  change residueMean (fun a => W.value q a * f a) - W.mean * residueMean f = _
  rw [← hc, ← hi]
  simp only [residueMean, residueLift, sub_mul, sum_sub_distrib, sub_div, PNat.mul_coe]
  rfl

theorem preservation (W : ResidueProfile) (Q : ℕ → ℕ+)
    (f : (B : ℕ) → ZMod (Q B : ℕ) → ℂ)
    (hcop : ∀ d : ℕ+, ∀ᶠ B : ℕ in atTop, (d : ℕ).Coprime (Q B))
    (hmoment : ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, residueEnergy (f B) ≤ K) :
    Tendsto (fun B => W.correlation (Q B) (f B) - W.mean * residueMean (f B))
      atTop (nhds 0) := by
  obtain ⟨K,hK,hb⟩ := hmoment
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := W.exists_approximation (div_pos (sq_pos_of_pos hε) hK)
  filter_upwards [hcop d, hb] with B hcopB hB
  rw [dist_zero_right, W.correlation_error d (Q B) (f B) hcopB]
  have hcs := residueMean_mul_norm_sq
    (fun a : ZMod ((d*Q B : ℕ+) : ℕ) =>
      W.value (d*Q B) a - residueLift (W.value d) a)
    (residueLift (q := ((d*Q B : ℕ+) : ℕ)) (f B))
  have hel : residueEnergy (residueLift (q := ((d*Q B : ℕ+) : ℕ)) (f B)) =
      residueEnergy (f B) := residueEnergy_lift (d := (Q B : ℕ))
        (q := ((d*Q B : ℕ+) : ℕ)) (dvd_mul_left _ _) (f B)
  rw [hel] at hcs
  have he := hd (d*Q B) (dvd_mul_right _ _)
  have hm := mul_le_mul_of_nonneg_left hB
    (residueEnergy_nonneg (fun a => W.value (d*Q B) a - residueLift (W.value d) a))
  have hlt := mul_lt_mul_of_pos_right he hK
  rw [div_mul_cancel₀ _ (ne_of_gt hK)] at hlt
  nlinarith [norm_nonneg (residueMean (fun a : ZMod ((d*Q B : ℕ+) : ℕ) =>
    (W.value (d*Q B) a - residueLift (W.value d) a) * residueLift (f B) a))]

end ResidueProfile
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticProfilePreservation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def amplificationPeriod (B : ℕ) : ℕ+ :=
  ⟨auxiliarySquarePeriod B, auxiliarySquarePeriod_pos B⟩

noncomputable def smoothResidueAmplification (B L : ℕ) (τ C : ℝ) (T : ℕ) :
    ZMod (amplificationPeriod B : ℕ) → ℂ :=
  fun a => (residueAmplification B L τ C (amplificationSmoothWeight B T) a : ℂ)

theorem smoothResidueAmplification_energy (B L : ℕ) (τ C : ℝ) (T : ℕ) :
    residueEnergy (smoothResidueAmplification B L τ C T) =
      arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B T) 2 := by
  unfold residueEnergy smoothResidueAmplification arithmeticAmplificationMoment
    residueAmplification amplificationPeriod
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem smoothResidueAmplification_mean (B L : ℕ) (τ C : ℝ) (T : ℕ) :
    residueMean (smoothResidueAmplification B L τ C T) =
      (arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B T) 1 : ℂ) :=
  residueAmplification_mean B L τ C (amplificationSmoothWeight B T)


theorem smooth_arithmetic_profile_preservation
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (W : ResidueProfile) (L : ℕ) (τ C : ℝ) (T : ℕ → ℕ)
    (hT : ∀ᶠ B : ℕ in atTop, 0 < T B ∧ (T B : ℝ) ≤ Real.exp ((1/10 : ℝ)*B)) :
    Tendsto (fun B => W.correlation (amplificationPeriod B)
      (smoothResidueAmplification B L τ C (T B)) - W.mean *
        (arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B (T B)) 1 : ℂ))
      atTop (nhds 0) := by
  have hcop (d : ℕ+) : ∀ᶠ B : ℕ in atTop,
      (d : ℕ).Coprime (amplificationPeriod B) := by
    filter_upwards [auxiliarySquarePeriod_eventually_coprime d d.pos] with B hB
    exact hB.symm
  obtain ⟨K,hK,hb⟩ := smooth_arithmetic_second_bound hFord hM L τ C
  have hm : ∀ᶠ B : ℕ in atTop,
      residueEnergy (smoothResidueAmplification B L τ C (T B)) ≤ K := by
    filter_upwards [hb,hT] with B hB hTB
    rw [smoothResidueAmplification_energy]
    exact hB (T B) hTB.1 hTB.2
  simpa only [smoothResidueAmplification_mean] using
    W.preservation amplificationPeriod (fun B => smoothResidueAmplification B L τ C (T B))
      hcop ⟨K,hK,hm⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplifiedProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem amplification_norm_lower {β : ℂ} (hβ : β ≠ 0) {d : ℝ} (hd : 0 < d)
    (u : ℕ → ℂ) (m : ℕ → ℝ)
    (hm : ∀ᶠ B : ℕ in atTop, d ≤ m B)
    (he : Tendsto (fun B => u B - β * (m B : ℂ)) atTop (nhds 0)) :
    ∀ᶠ B : ℕ in atTop, d/2 * ‖β‖ ≤ ‖u B‖ := by
  have hpos : 0 < d/2 * ‖β‖ := mul_pos (half_pos hd) (norm_pos_iff.mpr hβ)
  have he' := (Metric.tendsto_nhds.mp he) (d/2 * ‖β‖) hpos
  filter_upwards [hm,he'] with B hB heB
  rw [dist_zero_right] at heB
  have hm0 : 0 ≤ m B := le_trans hd.le hB
  have ht := norm_sub_le (u B) (u B - β * (m B : ℂ))
  have hid : u B - (u B - β * (m B : ℂ)) = β * (m B : ℂ) := by ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0] at ht
  nlinarith [mul_le_mul_of_nonneg_right hB (norm_nonneg β)]


theorem smooth_amplified_profile_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (W : ResidueProfile) (hW : W.mean ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ T : ℕ → ℕ,
        (∀ᶠ B : ℕ in atTop, 0 < T B ∧ (T B : ℝ) ≤ Real.exp ((1/10 : ℝ)*B)) →
        ∀ᶠ B : ℕ in atTop, d * ‖W.mean‖ ≤
          ‖W.correlation (amplificationPeriod B) (smoothResidueAmplification B L τ C (T B))‖ := by
  obtain ⟨d,hd,hl⟩ := smooth_arithmetic_first_lower hFord hSD hM hMP
  refine ⟨d/2,half_pos hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩ := hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC T hT
  apply amplification_norm_lower hW hd
    (fun B => W.correlation (amplificationPeriod B) (smoothResidueAmplification B L τ C (T B)))
    (fun B => arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B (T B)) 1)
  · filter_upwards [hb,hT] with B hB hTB
    exact hB C (T B) hC hTB.1 hTB.2
  · exact smooth_arithmetic_profile_preservation hFord hM W L τ C T hT


theorem exists_arithmetic_amplification_profile (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ N n, ‖H N n‖ ≤ C) {β : ℂ}
    (hmean : Tendsto (fun N => (∑ n ∈ range N, H N n) / (N : ℂ)) atTop (nhds β)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ W : ResidueProfile, W.mean = β ∧
      ∀ (B L : ℕ) (τ C' : ℝ) (T : ℕ),
        Tendsto (fun N => (∑ n ∈ range (s N), H (s N) n *
          (arithmeticSubsetAmplification B L τ C' (amplificationSmoothWeight B T) n : ℂ)) / (s N : ℂ))
          atTop (nhds (W.correlation (amplificationPeriod B)
            (smoothResidueAmplification B L τ C' T))) := by
  obtain ⟨s,hs,W,_,hW⟩ := exists_residueProfile H hC hH
  have hm := hW 1 (fun _ => 1)
  simp only [empiricalResidueTest, mul_one] at hm
  have hβ : W.mean = β := tendsto_nhds_unique hm (hmean.comp hs.tendsto_atTop)
  refine ⟨s,hs,W,hβ,?_⟩
  intro B L τ C' T
  have h := hW (amplificationPeriod B) (smoothResidueAmplification B L τ C' T)
  have he (n : ℕ) : smoothResidueAmplification B L τ C' T (n : ZMod (amplificationPeriod B : ℕ)) =
      (arithmeticSubsetAmplification B L τ C' (amplificationSmoothWeight B T) n : ℂ) := by
    exact congrArg (fun r : ℝ => (r : ℂ))
      (residueAmplification_natCast B L n τ C' (amplificationSmoothWeight B T))
  simpa only [empiricalResidueTest, he, ResidueProfile.correlation] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsequenceAmplifiedProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem empiricalResidueCoefficient_subsequence_along (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ N n, ‖H N n‖ ≤ C) (r : ℕ → ℕ) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ V : (q : ℕ+) → ZMod (q : ℕ) → ℂ,
      ∀ q a, Tendsto (fun N => empiricalResidueCoefficient H (r (s N)) q a)
        atTop (nhds (V q a)) := by
  let K : Set ((q : ℕ+) → ZMod (q : ℕ) → ℂ) :=
    {V | ∀ (q : ℕ+) (a : ZMod (q : ℕ)), V q a ∈ Metric.closedBall 0 ((q : ℕ)*C)}
  have hK : IsCompact K := isCompact_pi_infinite fun (q : ℕ+) =>
    isCompact_pi_infinite fun (_ : ZMod (q : ℕ)) => isCompact_closedBall 0 ((q : ℕ)*C)
  have hx (N : ℕ) : empiricalResidueCoefficient H (r N) ∈ K := by
    intro q a
    rw [Metric.mem_closedBall,dist_zero_right]
    exact empiricalResidueCoefficient_norm_le H hC hH (r N) q a
  obtain ⟨V,_,s,hs,hlim⟩ := hK.tendsto_subseq hx
  exact ⟨s,hs,V,fun q a => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim q)) a⟩


theorem exists_arithmetic_amplification_profile_along (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ N n, ‖H N n‖ ≤ C) (r : ℕ → ℕ) (hr : StrictMono r)
    {β : ℂ} (hmean : Tendsto (fun N => (∑ n ∈ range (r N), H (r N) n)/(r N : ℂ))
      atTop (nhds β)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ W : ResidueProfile, W.mean = β ∧
      ∀ (B L : ℕ) (τ C' : ℝ) (T : ℕ),
        Tendsto (fun N => (∑ n ∈ range (r (s N)), H (r (s N)) n *
          (arithmeticSubsetAmplification B L τ C' (amplificationSmoothWeight B T) n : ℂ)) /
            (r (s N) : ℂ)) atTop
          (nhds (W.correlation (amplificationPeriod B) (smoothResidueAmplification B L τ C' T))) := by
  obtain ⟨s,hs,V,hV⟩ := empiricalResidueCoefficient_subsequence_along H hC hH r
  let t : ℕ → ℕ := r ∘ s
  have ht : StrictMono t := hr.comp hs
  have hbound (q : ℕ+) (a : ZMod (q : ℕ)) : ‖V q a‖ ≤ C :=
    residueCoefficient_limit_bound H hH ht (hV q a)
  have henergy (q : ℕ+) : residueEnergy (V q) ≤ C^2 := by
    unfold residueEnergy
    have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
    apply (div_le_iff₀ hq).mpr
    calc
      _ ≤ ∑ _a : ZMod (q : ℕ), C^2 := sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hbound q a) 2
      _ = _ := by simp [mul_comm]
  let W : ResidueProfile := {
    value := V
    compatible := residueCoefficient_limit_compatible H t V hV
    energy_bounded := ⟨C^2, by rintro _ ⟨q,rfl⟩; exact henergy q⟩ }
  have hW (q : ℕ+) (f : ZMod (q : ℕ) → ℂ) := residueCoefficient_test_limit H t V hV q f
  have hm := hW 1 (fun _ => 1)
  simp only [empiricalResidueTest,mul_one] at hm
  have hβ : W.mean = β := tendsto_nhds_unique hm (hmean.comp hs.tendsto_atTop)
  refine ⟨s,hs,W,hβ,?_⟩
  intro B L τ C' T
  have h := hW (amplificationPeriod B) (smoothResidueAmplification B L τ C' T)
  have he (n : ℕ) : smoothResidueAmplification B L τ C' T (n : ZMod (amplificationPeriod B : ℕ)) =
      (arithmeticSubsetAmplification B L τ C' (amplificationSmoothWeight B T) n : ℂ) := by
    exact congrArg (fun x : ℝ => (x : ℂ))
      (residueAmplification_natCast B L n τ C' (amplificationSmoothWeight B T))
  simpa only [empiricalResidueTest,he,ResidueProfile.correlation,t,Function.comp_def] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FirstFormDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def firstFormAtom (B L : ℕ) (τ C : ℝ) (v : ℕ → ℕ → ℝ)
    (J : ℕ → ℂ) (N : ℕ) (D : Finset ℕ) (m : ℕ) (A : Finset ℕ) : ℂ :=
  let a := ∏ p ∈ A, p
  let c := ∏ p ∈ D, p
  if a*m < N ∧ c ∣ a*m+1 then
    ((regularCoefficientWeight B L τ C a *
      arithmeticResidueWeight B L τ C ((a*m+1)/c) * v a c : ℝ) : ℂ) * J (a*m)
  else 0

noncomputable def firstFormDiagonal (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ i ∈ (auxiliaryPrimes B).powerset ×ˢ range N,
    firstFormWeight B L τ C u i.1 i.2 *
      ∑ A ∈ (auxiliaryPrimes B).powerset, ‖firstFormAtom B L τ C v J N i.1 i.2 A‖^2) / (N : ℝ)

noncomputable def firstFormMass (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (firstDivisorForm B L τ C u v (fun _ => 1) (fun n => (φ n : ℂ)) N).re

theorem firstFormAtom_diagonal_bound (B L : ℕ) (τ C : ℝ) (v : ℕ → ℕ → ℝ)
    (J : ℕ → ℂ) (φ : ℕ → ℝ) (N : ℕ) (Q : ℝ)
    (hv : ∀ a c, v a c ∈ Set.Icc (0 : ℝ) 1)
    (hJ : ∀ n, ‖J n‖^2 ≤ 4*φ n)
    (hcap : ∀ a m, regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C m ≤ Q)
    (D : Finset ℕ) (m : ℕ) (A : Finset ℕ) :
    ‖firstFormAtom B L τ C v J N D m A‖^2 ≤
      4*Q*(firstFormAtom B L τ C v (fun n => (φ n : ℂ)) N D m A).re := by
  classical
  unfold firstFormAtom
  dsimp only
  split_ifs with h
  · let a := ∏ p ∈ A, p
    let c := ∏ p ∈ D, p
    let x := regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C ((a*m+1)/c)
    have hx : 0 ≤ x := mul_nonneg (regularCoefficientWeight_nonneg B L τ C _)
      (regularResidueWeight_nonneg B L τ C _)
    have hv0 := (hv a c).1
    have hv1 := (hv a c).2
    have hcoef : x*v a c ≤ Q := (mul_le_of_le_one_right hx hv1).trans (hcap a ((a*m+1)/c))
    have hz : 0 ≤ x*v a c := mul_nonneg hx hv0
    have hsq : (x*v a c)^2 ≤ Q*(x*v a c) := by nlinarith
    have hh := mul_le_mul hsq (hJ (a*m)) (sq_nonneg _) (mul_nonneg (le_trans hz hcoef) hz)
    change ‖((x*v a c : ℝ) : ℂ) * J (a*m)‖^2 ≤
      4*Q*(((x*v a c : ℝ) : ℂ) * (φ (a*m) : ℂ)).re
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  · simp

theorem firstFormDiagonal_le (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (φ : ℕ → ℝ) (N : ℕ) (Q : ℝ)
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ a c, v a c ∈ Set.Icc (0 : ℝ) 1)
    (hJ : ∀ n, ‖J n‖^2 ≤ 4*φ n)
    (hcap : ∀ a m, regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C m ≤ Q) :
    firstFormDiagonal B L τ C u v J N ≤ 4*Q*firstFormMass B L τ C u v φ N := by
  classical
  have hp (D : Finset ℕ) (m : ℕ) :
      ∑ A ∈ (auxiliaryPrimes B).powerset, ‖firstFormAtom B L τ C v J N D m A‖^2 ≤
        4*Q*(firstFormInner B L τ C v (fun n => (φ n : ℂ)) N D m).re := by
    unfold firstFormInner
    rw [Complex.re_sum, mul_sum]
    exact sum_le_sum fun A _ => firstFormAtom_diagonal_bound B L τ C v J φ N Q hv hJ hcap D m A
  unfold firstFormDiagonal firstFormMass firstDivisorForm
  simp only [star_one, mul_one]
  simp only [Complex.div_natCast_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (hp i.1 i.2) (firstFormWeight_nonneg B L τ C u hu i.1 i.2)
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FirstFormMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem firstFormMass_reindex {B : ℕ} (hB : 0 < B) (L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (N : ℕ) :
    firstFormMass B L τ C u v φ N = (B : ℝ) *
      ((∑ n ∈ range N, φ n * arithmeticSubsetAmplification B L τ C (fun a c => u c * v a c) n) /
        (N : ℝ)) := by
  have he := arithmeticAmplification_reindex B L τ C (fun a c => u c * v a c)
    (fun n => (φ n : ℂ)) N
  have hf := amplification_first_form B L τ C u v (fun _ => 1) (fun n => (φ n : ℂ)) N
    (fun _ _ _ => rfl)
  simp only [star_one, one_mul] at hf
  have hz : (∑ n ∈ range N, (φ n : ℂ) *
      (arithmeticSubsetAmplification B L τ C (fun a c => u c * v a c) n : ℂ)) / (N : ℂ) =
      (1/(B : ℂ)) * firstDivisorForm B L τ C u v (fun _ => 1) (fun n => (φ n : ℂ)) N := by
    rw [he, mul_div_assoc, hf]
  have hr := congrArg Complex.re hz
  simp only [Complex.div_natCast_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.one_re, Complex.one_im, zero_div, Complex.div_natCast_im] at hr
  change _ = (1/(B : ℝ)) * firstFormMass B L τ C u v φ N at hr
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
  have hh := congrArg (fun x : ℝ => (B : ℝ)*x) hr
  have hc : (B : ℝ)*(1/(B : ℝ)*firstFormMass B L τ C u v φ N) =
      firstFormMass B L τ C u v φ N := by field_simp
  rw [hc] at hh
  exact hh.symm

theorem arithmeticMoment_first_sq_le_second (B L : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ) :
    (arithmeticAmplificationMoment B L τ C w 1)^2 ≤ arithmeticAmplificationMoment B L τ C w 2 := by
  have h := residueMean_mul_norm_sq
    (fun a => (residueAmplification B L τ C w a : ℂ)) (fun _ => 1)
  have hc : residueEnergy (fun _ : ZMod (auxiliarySquarePeriod B) => (1 : ℂ)) = 1 := by
    simp [residueEnergy, NeZero.ne (auxiliarySquarePeriod B)]
  have he : residueEnergy (fun a => (residueAmplification B L τ C w a : ℂ)) =
      arithmeticAmplificationMoment B L τ C w 2 := by
    unfold residueEnergy residueAmplification arithmeticAmplificationMoment
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [mul_one, hc, he, residueAmplification_mean, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] using h

theorem smooth_arithmetic_first_upper
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) (L : ℕ) (τ C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B T) 1 ≤ K := by
  obtain ⟨K,hK,hb⟩ := smooth_arithmetic_second_bound hFord hM L τ C
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [hb] with B hB
  intro T hT hTs
  have hsq := arithmeticMoment_first_sq_le_second B L τ C (amplificationSmoothWeight B T)
  have h := hB T hT hTs
  nlinarith [sq_nonneg K]

end JointDickman

end OAI

end
