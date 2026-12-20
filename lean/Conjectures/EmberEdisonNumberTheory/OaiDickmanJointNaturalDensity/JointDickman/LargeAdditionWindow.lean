import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BilinearEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicAverages
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstFormMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeLowNumericAddition

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientPartialSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def coefficientAdditivePartialSum (B Y : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 Y, (coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ)

theorem coefficientAdditivePartialSum_factor (B Y : ℕ) (θ : ℝ) :
    coefficientAdditivePartialSum B Y θ = (coefficientScale B : ℂ)*
      ∑ n ∈ Icc 1 Y,
        (roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1/2) n : ℂ)*
          additivePhase ((n : ℝ)*θ) := by
  simp only [coefficientAdditivePartialSum,coefficientWeight,Complex.ofReal_mul,mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem coefficient_additive_partial_sum_bound
    (hMV : PublishedInputs.MultiplicativeExponentialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B Y q : ℕ) (u : ℤ) (θ R : ℝ),
    2 ≤ Y → 0 < q → Nat.Coprime u.natAbs q →
    |θ-(u : ℝ)/q| ≤ 1/(q : ℝ)^2 →
    2 ≤ R → R ≤ q → (q : ℝ) ≤ Y/R →
    ‖coefficientAdditivePartialSum B Y θ‖ ≤
      C*coefficientScale B*((Y : ℝ)/Real.log Y + Y*(Real.log R)^(3/2 : ℝ)/Real.sqrt R) := by
  obtain ⟨C,hC,hbound⟩ := rough_exponential_partial_sum_bound hMV
  refine ⟨C,hC,?_⟩
  intro B Y q u θ R hY hq hcop happ hR hRq hqY
  rw [coefficientAdditivePartialSum_factor,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (coefficientScale_nonneg B)]
  exact (mul_le_mul_of_nonneg_left
    (hbound _ Y q u θ R hY hq hcop happ hR hRq hqY) (coefficientScale_nonneg B)).trans_eq
      (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientScalePower.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem coefficientScale_power {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, coefficientScale B ≤ (B : ℝ)^(1/2+ε) := by
  have hsmall : ∀ᶠ B : ℕ in atTop,
      (1000 : ℝ)^(1/2 : ℝ)*(Real.log B)^(1/2 : ℝ)/(B : ℝ)^ε ≤ 1 := by
    have hh := ((log_power_div_power_tendsto_zero (1/2) hε).const_mul
      ((1000 : ℝ)^(1/2 : ℝ))).comp tendsto_natCast_atTop_atTop
    have hz : (1000 : ℝ)^(1/2 : ℝ)*0 = 0 := mul_zero _
    rw [hz] at hh
    filter_upwards [hh.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hB
    simpa only [Function.comp_def,mul_div_assoc] using hB
  filter_upwards [hsmall,eventually_gt_atTop 1] with B hsmallB hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hl : 0 < Real.log (auxiliaryCutoff B) := by
    simp only [auxiliaryCutoff,Nat.cast_pow,Real.log_pow]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  have hr : auxiliaryRatio B = (B : ℝ)/Real.log (auxiliaryCutoff B) := by
    simp [auxiliaryRatio,auxiliaryCutoff,Nat.cast_pow,Real.log_pow]
  have hlog : Real.log (auxiliaryCutoff B)^(1/2 : ℝ) ≤ (B : ℝ)^ε := by
    simp only [auxiliaryCutoff,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) (Real.log_natCast_nonneg B)]
    exact (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp hsmallB
  have hid : coefficientScale B =
      (B : ℝ)^(1/2 : ℝ)*Real.log (auxiliaryCutoff B)^(1/2 : ℝ) := by
    unfold coefficientScale
    rw [hr,Real.div_rpow hB0.le hl.le]
    have he : Real.log (auxiliaryCutoff B)/Real.log (auxiliaryCutoff B)^(1/2 : ℝ) =
        Real.log (auxiliaryCutoff B)^(1/2 : ℝ) := by
      calc
        _ = Real.log (auxiliaryCutoff B)^(1 : ℝ)/Real.log (auxiliaryCutoff B)^(1/2 : ℝ) := by
          rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hl]; norm_num
    calc
      _ = (B : ℝ)^(1/2 : ℝ)*
          (Real.log (auxiliaryCutoff B)/Real.log (auxiliaryCutoff B)^(1/2 : ℝ)) := by ring
      _ = _ := by rw [he]
  rw [hid,Real.rpow_add hB0]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CyclicGeometricEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped ComplexConjugate

noncomputable def cyclicGeometricKernel {q : ℕ} [NeZero q] (N : ℕ) (x : ZMod q) : ℝ :=
  ‖∑ n ∈ range N, ZMod.stdAddChar (x*(n:ZMod q))‖^2

lemma cyclicGeometricKernel_nonneg {q : ℕ} [NeZero q] (N : ℕ) (x : ZMod q) :
    0 ≤ cyclicGeometricKernel N x := sq_nonneg _

lemma cyclic_geometric_pair {q : ℕ} [NeZero q] (n m : ℕ) :
    (∑ x : ZMod q, ZMod.stdAddChar (x*(n:ZMod q)) * conj (ZMod.stdAddChar (x*(m:ZMod q)))) =
      if (n:ZMod q) = m then (q:ℂ) else 0 := by
  have he (x : ZMod q) : ZMod.stdAddChar (x*(n:ZMod q)) * conj (ZMod.stdAddChar (x*(m:ZMod q))) =
      ZMod.stdAddChar (x*((n:ZMod q)-(m:ZMod q))) := by
    rw [stdAddChar_conj,←AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero,ZMod.card]
  split_ifs <;> simp

lemma cyclicGeometricKernel_complete {q : ℕ} [NeZero q] {N : ℕ} (hN : N ≤ q) :
    (∑ x : ZMod q, cyclicGeometricKernel N x) = (q:ℝ)*N := by
  have he := BilinearEnergy.energy_identity (univ : Finset (ZMod q)) (range N)
    (fun _ => (1:ℂ)) (fun x n => ZMod.stdAddChar (x*(n:ZMod q)))
  simp only [one_mul,map_one,mul_one] at he
  apply Complex.ofReal_injective
  change ((∑ x : ZMod q, ‖∑ n ∈ range N, ZMod.stdAddChar (x*(n:ZMod q))‖^2 : ℝ):ℂ) = _
  rw [he]
  simp_rw [cyclic_geometric_pair]
  have hi (n : ℕ) (hn : n ∈ range N) (m : ℕ) (hm : m ∈ range N) :
      ((n:ZMod q) = m) ↔ n = m := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt ((mem_range.mp hn).trans_le hN),
      Nat.mod_eq_of_lt ((mem_range.mp hm).trans_le hN)]
  have hs : (∑ n ∈ range N, ∑ m ∈ range N,
      if (n:ZMod q) = m then (q:ℂ) else 0) = (N:ℂ)*q := by
    calc
      _ = ∑ n ∈ range N, ∑ m ∈ range N, if n=m then (q:ℂ) else 0 := by
        apply sum_congr rfl
        intro n hn
        apply sum_congr rfl
        intro m hm
        simp only [hi n hn m hm]
      _ = ∑ _n ∈ range N, (q:ℂ) := by
        apply sum_congr rfl
        intro n hn
        simp [hn]
      _ = _ := by simp
  rw [hs]
  push_cast
  ring

lemma cyclicGeometricKernel_mod {q : ℕ} [NeZero q] (N : ℕ)
    (x : ZMod q) (hx : x ≠ 0) :
    cyclicGeometricKernel N x = cyclicGeometricKernel (N % q) x := by
  have hzero : (∑ n ∈ range q, ZMod.stdAddChar (x*(n:ZMod q))) = 0 := by
    rw [←residue_sum_eq_range (fun y => ZMod.stdAddChar (x*y))]
    simpa only [mul_comm x,ZMod.card,ite_eq_right hx,Nat.cast_zero] using
      AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)
  have he := periodic_sum_div_mod (fun y : ZMod q => ZMod.stdAddChar (x*y)) N
  rw [hzero,mul_zero,zero_add] at he
  exact congrArg (fun z : ℂ => ‖z‖^2) he


theorem cyclicGeometricKernel_nonzero_sum {q : ℕ} [NeZero q] (N : ℕ) :
    (∑ x ∈ (univ : Finset (ZMod q)).erase 0, cyclicGeometricKernel N x) ≤ (q:ℝ)*N := by
  calc
    _ = ∑ x ∈ (univ : Finset (ZMod q)).erase 0, cyclicGeometricKernel (N % q) x := by
      apply sum_congr rfl
      intro x hx
      exact cyclicGeometricKernel_mod N x (mem_erase.mp hx).1
    _ ≤ ∑ x : ZMod q, cyclicGeometricKernel (N % q) x :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun x _ _ => cyclicGeometricKernel_nonneg _ x)
    _ = (q:ℝ)*((N % q:ℕ):ℝ) := cyclicGeometricKernel_complete (Nat.mod_lt N (NeZero.pos q)).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mod_le N q) (Nat.cast_nonneg q)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PositiveFirstFormEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem firstFormEnergy_nonneg (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) (hu : ∀ c, 0 ≤ u c) :
    0 ≤ firstFormEnergy B L τ C u v J N := by
  apply div_nonneg _ (Nat.cast_nonneg N)
  exact sum_nonneg (fun i _ => mul_nonneg (firstFormWeight_nonneg B L τ C u hu i.1 i.2)
    (sq_nonneg _))

theorem normalized_energy_lower {B T δ E V r : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hr : B*δ ≤ r) (hr0 : 0 ≤ r)
    (hC : r^2 ≤ V*E) (hV : V ≤ 2*B/T) : δ^2/2 ≤ E/(B*T) := by
  have hs : (B*δ)^2 ≤ r^2 := (sq_le_sq₀ (mul_nonneg hB.le hδ) hr0).mpr hr
  have he := hs.trans (hC.trans (mul_le_mul_of_nonneg_right hV hE))
  have het := mul_le_mul_of_nonneg_right he hT.le
  have hid : (2*B/T*E)*T = B*(2*E) := by field_simp
  rw [hid] at het
  apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (mul_pos hB hT)).mpr
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [het]

theorem firstFormEnergy_lower {B T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (L : ℕ) (τ C : ℝ) (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (g J : ℕ → ℂ) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ c, 0 ≤ u c) (hg : ∀ m, ‖g m‖ ≤ 1)
    (hv : ∀ a c, v a c ≠ 0 → T*c ≤ a)
    (hfirst : (B : ℝ)*δ ≤ ‖firstDivisorForm B L τ C u v g J N‖)
    (hvol : activeFirstFormVolume B L τ C u T N ≤ 2*(B : ℝ)/(T : ℝ)) :
    δ^2/2 ≤ firstFormEnergy B L τ C u v J N / ((B : ℝ)*T) := by
  exact normalized_energy_lower (by exact_mod_cast hB) (by exact_mod_cast hT) hδ
    (firstFormEnergy_nonneg B L τ C u v J N hu) hfirst (norm_nonneg _)
    (firstDivisorForm_active_cauchy B L τ C u v g J T N hu hg hv) hvol


theorem norm_eventually_lower {f : ℕ → ℂ} {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hw : 2*δ ≤ ‖w‖) (hf : Tendsto f atTop (nhds w)) :
    ∀ᶠ n : ℕ in atTop, δ ≤ ‖f n‖ := by
  exact hf.norm.eventually (eventually_ge_nhds (by linarith))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BinLabelPositiveEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def movingBinLabel {ι : Type*} [Fintype ι]
    (J : ℕ) (k : ι → ℕ) (z : ι → ℂ) (N n : ℕ) : ℂ :=
  binLabel (fun i => primeBin (N : ℝ) J (k i)) z n

theorem binLabel_energy_of_amplified_limit {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (H : ℕ → ℕ → ℂ) (s : ℕ → ℕ) (hs : StrictMono s)
    {B T : ℕ} (hB : 1 < B) (hT : 0 < T) (L : ℕ) (τ C : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : 2*δ ≤ ‖w‖)
    (hl : Tendsto (fun N => (∑ n ∈ range (s N),
      (star (movingBinLabel J k z (s N) n) * H (s N) n) *
        (arithmeticSubsetAmplification B L τ C (amplificationSmoothWeight B T) n : ℂ)) /
        (s N : ℂ)) atTop (nhds w)) :
    ∀ᶠ N : ℕ in atTop, δ^2/2 ≤
      firstFormEnergy B L τ C (amplificationOuterWeight B)
        (amplificationInnerWeight T) (H (s N)) (s N) / ((B : ℝ)*T) := by
  have hv := activeFirstFormVolume_bound hB L τ C (amplificationOuterWeight B) hT
    (fun c => amplificationBump_bounds _)
  have hf := binLabel_amplification_first_form J hJ k hk z B L τ C
    (amplificationOuterWeight B) (amplificationInnerWeight T) H
  filter_upwards [norm_eventually_lower hδ hw hl, hs.tendsto_atTop.eventually hv,
    hs.tendsto_atTop.eventually hf] with N hlow hvol hform
  apply firstFormEnergy_lower (Nat.zero_lt_of_lt hB) hT L τ C
    (amplificationOuterWeight B) (amplificationInnerWeight T)
    (movingBinLabel J k z (s N)) (H (s N)) (s N) hδ.le
    (fun c => (amplificationBump_bounds _).1)
    (fun m => norm_binLabel_le_one _ z hz m)
    (fun a c h => amplificationBump_ratio_lower T a c h) _ hvol
  change δ ≤ ‖(∑ n ∈ range (s N),
    (star (binLabel (fun i => primeBin (s N : ℝ) J (k i)) z n) * H (s N) n) *
      (arithmeticSubsetAmplification B L τ C
        (fun a c => amplificationOuterWeight B c * amplificationInnerWeight T a c) n : ℂ)) /
        (s N : ℂ)‖ at hlow
  rw [hform, norm_mul, norm_div, norm_one, Complex.norm_natCast,
    one_div_mul_eq_div] at hlow
  have hBr : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hgfun : movingBinLabel J k z (s N) =
      (binLabel (fun i => primeBin (s N : ℝ) J (k i)) z : ℕ → ℂ) := by
    funext n
    rfl
  rw [hgfun]
  simpa only [mul_comm] using (le_div_iff₀ hBr).mp hlow


theorem nonzero_binLabel_correlation_forces_energy
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (H : ℕ → ℕ → ℂ) (hH : ∀ N n, ‖H N n‖ ≤ 2) {β : ℂ} (hβ : β ≠ 0)
    (hmean : Tendsto (fun N => (∑ n ∈ range N,
      star (movingBinLabel J k z N n) * H N n)/(N : ℂ)) atTop (nhds β)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ e : ℝ, 0 < e ∧
      ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ C : ℝ, C₀ ≤ C → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          e ≤ firstFormEnergy B L τ C (amplificationOuterWeight B)
            (amplificationInnerWeight (amplificationMultiplier B)) (H (s N)) (s N) /
              ((B : ℝ)*amplificationMultiplier B) := by
  let A : ℕ → ℕ → ℂ := fun N n => star (movingBinLabel J k z N n) * H N n
  have hA : ∀ N n, ‖A N n‖ ≤ 2 := by
    intro N n
    dsimp only [A]
    rw [norm_mul, norm_star]
    have hg := norm_binLabel_le_one (fun i => primeBin (N : ℝ) J (k i)) z hz n
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (by simpa using hH N n)
  obtain ⟨s,hs,W,hW,hl⟩ := exists_arithmetic_amplification_profile A (by norm_num) hA hmean
  obtain ⟨d,hd,hdB⟩ := smooth_amplified_profile_lower hFord hSD hM hMP W (by rwa [hW])
  let δ : ℝ := d * ‖β‖ / 2
  have hδ : 0 < δ := div_pos (mul_pos hd (norm_pos_iff.mpr hβ)) (by norm_num)
  refine ⟨s,hs,δ^2/2,div_pos (sq_pos_of_pos hδ) (by norm_num),?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hCb⟩ := hdB L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  filter_upwards [hCb C hC amplificationMultiplier amplificationMultiplier_valid,
    amplificationMultiplier_valid,eventually_gt_atTop 1] with B hBW hTB hB
  apply binLabel_energy_of_amplified_limit J hJ k hk z hz H s hs hB hTB.1 L τ C hδ
    (w := W.correlation (amplificationPeriod B)
      (smoothResidueAmplification B L τ C (amplificationMultiplier B)))
  · rw [hW] at hBW
    dsimp only [δ]
    linarith
  · exact hl B L τ C (amplificationMultiplier B)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/OffDiagonalEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem complex_norm_sq_eq_re_star_mul (z : ℂ) : ‖z‖^2 = (star z * z).re := by
  rw [Complex.sq_norm]
  change Complex.normSq z = ((starRingEnd ℂ) z * z).re
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem norm_sum_sq_eq_double {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ a ∈ s, f a‖^2 = ∑ a ∈ s, ∑ b ∈ s, (star (f a) * f b).re := by
  rw [complex_norm_sq_eq_re_star_mul, star_sum, sum_mul, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, Complex.re_sum]

theorem norm_sum_sq_split {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    ‖∑ a ∈ s, f a‖^2 = (∑ a ∈ s, ‖f a‖^2) +
      ∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else (star (f a) * f b).re := by
  rw [norm_sum_sq_eq_double, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [complex_norm_sq_eq_re_star_mul]
  have hdiag : (star (f a) * f a).re =
      ∑ b ∈ s, if a = b then (star (f a) * f b).re else 0 := by simp [ha]
  rw [hdiag, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp_all

open Classical in
noncomputable def firstFormOffDiagonal (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ i ∈ (auxiliaryPrimes B).powerset ×ˢ range N,
    firstFormWeight B L τ C u i.1 i.2 *
      ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        if A = D then 0 else
          (star (firstFormAtom B L τ C v J N i.1 i.2 A) *
            firstFormAtom B L τ C v J N i.1 i.2 D).re) / (N : ℝ)

theorem firstFormEnergy_eq_diagonal_add (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) :
    firstFormEnergy B L τ C u v J N = firstFormDiagonal B L τ C u v J N +
      firstFormOffDiagonal B L τ C u v J N := by
  classical
  unfold firstFormEnergy firstFormDiagonal firstFormOffDiagonal
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  exact norm_sum_sq_split (auxiliaryPrimes B).powerset
    (firstFormAtom B L τ C v J N i.1 i.2)

theorem positive_offDiagonal_of_energy
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau)
    (C : ℝ) (J : ℕ → ℕ → ℂ) (hJ : ∀ N n, ‖J N n‖ ≤ 2)
    (s : ℕ → ℕ) (hs : StrictMono s) {e : ℝ} (he : 0 < e)
    (henergy : ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      e ≤ firstFormEnergy B L τ C (amplificationOuterWeight B)
        (amplificationInnerWeight (amplificationMultiplier B)) (J (s N)) (s N) /
          ((B : ℝ)*amplificationMultiplier B)) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      e/2 ≤ firstFormOffDiagonal B L τ C (amplificationOuterWeight B)
        (amplificationInnerWeight (amplificationMultiplier B)) (J (s N)) (s N) /
          ((B : ℝ)*amplificationMultiplier B) := by
  have hd := smooth_diagonal_negligible hFord hM hL hτ hτsmall C J hJ (e/2) (half_pos he)
  filter_upwards [henergy,hd] with B hE hD
  filter_upwards [hE, hs.tendsto_atTop.eventually hD] with N hEN hDN
  rw [firstFormEnergy_eq_diagonal_add, add_div] at hEN
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/LargeAdditionWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem large_addition_window_lag {a : ℝ} (ha : 0 < a) :
    ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (W : ℝ), (j : ℝ) ≤ (B : ℝ)^2 →
      Real.exp ((B : ℝ)^a)/4 ≤ W → 2*(j : ℝ) ≤ W := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/a) 1 (by norm_num : (0 : ℝ) < 1)).comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have ht' : Tendsto (fun B : ℕ => 8*(B : ℝ)^2*Real.exp (-((B : ℝ)^a))) atTop (𝓝 0) := by
    have hh := ht.const_mul 8
    norm_num only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with B hB
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    dsimp
    rw [← Real.rpow_mul hB0.le,show a*(2/a) = 2 by field_simp]
    simp only [Real.rpow_two,neg_one_mul]
    ring
  filter_upwards [ht'.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hsmall
  intro j W hj hW
  have hh : 8*(B : ℝ)^2 ≤ Real.exp ((B : ℝ)^a) := by
    rw [Real.exp_neg,← div_eq_mul_inv] at hsmall
    exact (div_le_one (Real.exp_pos _)).mp hsmall
  linarith

end JointDickman

end OAI

end
