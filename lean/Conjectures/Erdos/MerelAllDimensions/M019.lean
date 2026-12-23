import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M018

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Complex.Plurisubharmonic.Average
section
open Filter Topology Set Metric MeasureTheory Real
open scoped ENNReal
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
variable {f : ℂ → ℂ} {z : ℂ} {p r : ℝ}
theorem SeveralVariables.norm_le_of_forall_mem_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {r : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {C : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ C) : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ C := fun _ hz ↦
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    ⟨hf.differentiableOn, by simpa using hf.continuousOn⟩ (by rwa [frontier_closedBall'])
    (subset_closure hz)
theorem AnalyticOnNhd.mul_log_norm_le_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {H : ℂ → F} (hH : AnalyticOnNhd ℂ H (closedBall 0 1)) (ne : H 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) {g : Circle → ℝ} (hg : Continuous g)
    (le : ∀ z : Circle, H z ≠ 0 → c * Real.log ‖H z‖ ≤ g z) :
    c * Real.log ‖H 0‖ ≤ ∫ z, g z := by
  let u (t) := ENNReal.log ‖H t‖ₑ
  have hu : PlurisubharmonicOn u (closedBall 0 1) :=
    fun t ht ↦ plurisubharmonicAt_log_enorm (hH t ht)
  have majorant (z : Circle) : u z ≤ (g z / c : ℝ) := by
    obtain zero | ne := eq_or_ne (H z) 0
    · simp [u, zero]
    · simpa [u, ENNReal.log_enorm_of_ne_zero ne, le_div_iff₀' hc] using le z ne
  simpa [u, ENNReal.log_enorm_of_ne_zero ne, integral_div, le_div_iff₀' hc] using
    hu.le_integral (hg.div_const c) majorant
theorem AnalyticOnNhd.norm_rpow_le_integral {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 1)) (hp : 0 < p) :
    ‖H 0‖ ^ p ≤ ∫ z : Circle, ‖H z‖ ^ p := by
  obtain zero | ne := eq_or_ne (H 0) 0
  · simpa [zero, hp.ne'] using integral_nonneg fun _ ↦ by positivity
  let s (z : Circle) := ‖H z / H 0‖ ^ p
  have hs : Continuous s := hH.div_const.continuous_circle.norm.rpow_const fun _ ↦ .inr hp.le
  have majorant (z : Circle) (ne : H z / H 0 ≠ 0) : p * Real.log ‖H z / H 0‖ ≤ s z - 1 := by
    grw [← log_le_sub_one_of_pos (by positivity), log_rpow (by positivity)]
  have jensen : p * Real.log ‖H 0 / H 0‖ ≤ ∫ z, (s z - 1) :=
    hH.div_const.mul_log_norm_le_integral (by simp [ne]) hp (by fun_prop) majorant
  have mean : 1 ≤ ∫ z, s z := by simpa [ne, integral_sub hs.integrable_circle] using jensen
  simpa [s, ne, le_div_iff₀, div_rpow, integral_div, rpow_pos_of_pos] using mean
theorem SeveralVariables.enorm_rpow_mul_measure_ball_le (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball z r)) :
    ‖f z‖ₑ ^ p * volume (ball z r) ≤ ∫⁻ y in ball z r, ‖f y‖ₑ ^ p := by
  classical
  let G := (ball z r).piecewise (‖f ·‖ₑ ^ p) 0
  have hG : Measurable G := (ENNReal.continuous_rpow_const.comp_continuousOn
    hf.continuousOn.eNorm).measurable_piecewise continuousOn_const measurableSet_ball
  have circle (v) (hv : v ∈ ball 0 r) : ‖f z‖ₑ ^ p ≤ ∫⁻ c : Circle, G (z + v * c) := by
    have scaled : AnalyticOnNhd ℂ (fun t ↦ f (z + v * t)) (closedBall 0 1) := fun t ht ↦
      (hf.analyticOnNhd isOpen_ball _ (by simpa using mul_mem_ball hv ht)).comp (by fun_prop)
    calc _ = .ofReal (‖f (z + v * 0)‖ ^ p) := by simp [← ENNReal.ofReal_rpow_of_nonneg, hp.le]
      _ ≤ ∫⁻ c : Circle, ‖‖f (z + v * c)‖ ^ p‖ₑ := by
          grw [scaled.norm_rpow_le_integral hp, ofReal_le_eNorm, eNorm_integral_le_lintegral_eNorm]
      _ = _ := by simp [G, eNorm_rpow_of_nonneg, hp.le, mem_ball_zero_iff.1 hv]
  have moved (c : Circle) : ∫⁻ w, G (z + w * c) = ∫⁻ y in ball z r, ‖f y‖ₑ ^ p := by
    simpa [G, mul_comm, measurableSet_ball] using
      ((measurePreserving_add_left volume z).comp (rotation c).measurePreserving).lintegral_comp hG
  calc _ = ∫⁻ _ in ball (0 : ℂ) r, ‖f z‖ₑ ^ p := by simp
    _ ≤ ∫⁻ w in ball 0 r, ∫⁻ c : Circle, G (z + w * c) :=
        setLIntegral_mono' measurableSet_ball circle
    _ ≤ ∫⁻ w, ∫⁻ c : Circle, G (z + w * c) := setLIntegral_le_lintegral ..
    _ = ∫⁻ c : Circle, ∫⁻ w, G (z + w * c) := lintegral_lintegral_swap (by fun_prop)
    _ = _ := by simp [moved]
theorem SeveralVariables.volume_norm_lt_le (hf : DifferentiableOn ℂ f (ball z r)) (le : ∀ w ∈ ball z r, ‖f w‖ ≤ 1)
    {ℓ n : ℝ} (ℓ_pos : 0 < ℓ) (n_pos : 0 < n) (centre : exp (-ℓ) ≤ ‖f z‖) :
    volume ({w | ‖f w‖ < exp (-(n * ℓ))} ∩ ball z r) ≤ .ofReal (2 / n) * volume (ball z r) := by
  set U := ball z r
  let G (w) := ‖f w‖ₑ ^ (n * ℓ)⁻¹
  have G_eq (w) : G w = .ofReal (‖f w‖ ^ (n * ℓ)⁻¹) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
  have le_one (w) (hw : w ∈ U) : G w ≤ 1 := by grw [G_eq, le w hw, one_rpow, ENNReal.ofReal_one]
  have le_half : {w | ‖f w‖ < exp (-(n * ℓ))} ⊆ {w | G w + 2⁻¹ ≤ 1} := fun w hw ↦ by
    grw [mem_ofPred, G_eq, hw.out, ← exp_mul, neg_mul, mul_inv_cancel₀ (by positivity), exp_neg,
      ← exp_one_gt_two]
    simp [ENNReal.inv_two_add_inv_two]
  have large : 1 ≤ G z + .ofReal n⁻¹ := by
    grw [G_eq, ← centre, ← exp_mul, ← add_one_le_exp, ← ENNReal.ofReal_add_le]
    simp [field]
  have mean : G z * volume U ≤ ∫⁻ w in U, G w := enorm_rpow_mul_measure_ball_le (by positivity) hf
  rw [div_eq_mul_inv, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, mul_assoc,
    ← ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.le_of_add_le_add_left (a := G z * volume U) (by finiteness) ?_
  calc _ ≤ (∫⁻ w in U, G w) + 2⁻¹ * volume.restrict U {w | G w + 2⁻¹ ≤ 1} := by
        grw [mean, le_half, Measure.restrict_apply' measurableSet_ball]
    _ ≤ ∫⁻ _ in U, 1 := lintegral_add_mul_meas_add_le_le_lintegral
        (ae_restrict_of_forall_mem measurableSet_ball le_one) aemeasurable_const _
    _ ≤ _ := by grw [setLIntegral_one, ← add_mul, ← large, one_mul]
end
end

-- Lib.Complex.RiemannDomain.Plurisubharmonic
section
open Filter Topology Set SeveralVariables
namespace RiemannDomain
variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {p : RiemannDomain X E} {w : X → EReal}
namespace Plurisubharmonic
variable (hw : p.Plurisubharmonic w)
include hw
theorem ne_top (x : X) : w x ≠ ⊤ := by
  simpa using (hw x).ne_top
theorem upperSemicontinuous : UpperSemicontinuous w :=
  fun x b lt ↦ p.eventually_nhds_iff_eventually_sheet.2 ((hw x).1 b (by simpa))
theorem plurisubharmonicAt_comp {β : F → X} {z : F} (hβ : p.IsHolomorphicAt β z) :
    PlurisubharmonicAt (w ∘ β) z :=
  ((hw _).comp (g := p ∘ β) hβ.analyticAt).congr
    ((p.eventuallyEq_sheet_comp hβ.continuousAt .rfl).fun_comp w).symm
theorem comp {Y : Type*} [TopologicalSpace Y] {q : RiemannDomain Y F} {β : Y → X}
    (hβ : Continuous β) (hβ' : q.Holomorphic (p ∘ β)) : q.Plurisubharmonic (w ∘ β) :=
  fun y ↦ hw.plurisubharmonicAt_comp ⟨hβ.continuousAt.comp (q.continuousAt_sheet y), hβ' y⟩
theorem const_mul {c : ℝ} (hc : 0 ≤ c) : p.Plurisubharmonic fun x ↦ c * w x :=
  fun x ↦ (hw x).const_mul hc
end Plurisubharmonic
end RiemannDomain
end

-- Lib.Complex.Holomorphic.VanishingConditions
section
open Asymptotics MvPolynomial
variable {ι : Type} [Fintype ι] {t : ℕ}
theorem MvPolynomial.IsHomogeneous.isBigO_eval {α κ : Type*} {l : Filter α} {z z' : α → κ → ℂ}
    {Q k i a b} (hQ : IsHomogeneous Q k) (hz : l.Tendsto (z · i) (nhds a))
    (hz' : l.Tendsto (z' · i) (nhds b)) (ne : b ≠ 0)
    (same : ∀ᶠ x in l, z' x i • z x = z x i • z' x) :
    (fun x ↦ eval (z x) Q) =O[l] fun x ↦ eval (z' x) Q := by
  have factor : (fun x ↦ eval (z x) Q) =ᶠ[l] fun x ↦ (z x i / z' x i) ^ k * eval (z' x) Q := by
    filter_upwards [hz'.eventually_ne ne, same] with x ne same
    rw [← hQ.eval_smul, div_eq_inv_mul, mul_smul, ← same, inv_smul_smul₀ ne]
  simpa using factor.trans_isBigO ((((hz.div hz' ne).pow k).isBigO_one ℂ).mul (isBigO_refl ..))
variable {V W σ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype σ]
  {N : Submodule ℂ V} {π : V →ₗ[ℂ] W} (g : ι → V →ₗ[ℂ] (σ → ℂ) → ℂ) {p : ι → σ → ℂ}
  (analytic : ∀ i, ∀ v ∈ N, AnalyticAt ℂ (g i v) (p i))
  (eq_zero : ∀ v ∈ N, (∀ i, VanishesToOrder (g i v) (p i) t) → π v = 0)
include analytic eq_zero
theorem rank_map_le_mul_choose_of_vanishesToOrder :
    Module.rank ℂ (N.map π) ≤
      (Fintype.card ι * (t + Fintype.card σ - 1).choose (Fintype.card σ) : ℕ) := by
  obtain _ | t := t
  · have zero : N.map π = ⊥ := LinearMap.le_ker_iff_map.1 fun v hv ↦
      eq_zero v hv fun i ↦ (analytic i v hv).vanishesToOrder_zero
    simp [Submodule.rank_eq_zero.2 zero]
  let O : Submodule ℂ (ι → (σ → ℂ) → ℂ) :=
    { carrier := {f | ∀ i, VanishesToOrder (f i) (p i) (t + 1)}, add_mem' hf hg i := (hf i).add (hg i)
      zero_mem' _ := isBigO_zero ..
      smul_mem' c _ h i := (h i).const_smul_left c }
  let J := O.mkQ ∘ₗ LinearMap.pi g
  let P := O.mkQ ∘ₗ ((evalₗ ℂ σ).domRestrict (restrictTotalDegree σ ℂ t)).compLeft ι
  have taylor : N.map J ≤ P.range := by
    rintro _ ⟨v, hv, rfl⟩
    choose Q degree order using fun i ↦ (analytic i v hv).exists_vanishesToOrder_sub_eval t
    exact ⟨fun i ↦ ⟨Q i, (mem_restrictTotalDegree ..).2 (degree i)⟩,
      ((Submodule.Quotient.eq O).2 order).symm⟩
  calc Module.rank ℂ (N.map π) ≤ Module.rank ℂ (N.map J) := Submodule.rank_map_le_of_ker
        fun v hv zero ↦ eq_zero v hv ((Submodule.Quotient.mk_eq_zero O).1 zero)
    _ ≤ Module.rank ℂ (ι → restrictTotalDegree σ ℂ t) :=
        (Submodule.rank_mono taylor).trans (rank_range_le P)
    _ = _ := by
        simp [← Module.finrank_eq_rank, Module.finrank_pi_fintype, finrank_restrictTotalDegree]
theorem rank_map_le_of_vanishesToOrder :
    Module.rank ℂ (N.map π) ≤ (Fintype.card ι * t ^ Fintype.card σ : ℕ) := by
  grw [rank_map_le_mul_choose_of_vanishesToOrder g analytic eq_zero,
    Nat.choose_eq_asc_factorial_div_factorial',
    Nat.div_le_of_le_mul (Nat.ascFactorial_le_factorial_mul_pow ..)]
end

-- Lib.Padic.Ring.Frobenius
section
alias reductionFrobenius := frobenius
noncomputable section
variable {p : ℕ} {A : Type} [CommRing A]
variable (p) in
def RingHom.IsFrobeniusLift (φ : A →+* A) : Prop := ∀ a, (p : A) ∣ φ a - a ^ p
open Ideal in
theorem pow_succ_dvd_pow_add_mul_sub {m : ℕ} {a a' c c' : A} (ha : (p : A) ^ (m + 1) ∣ a - a')
    (hc : (p : A) ^ (m + 1) ∣ c - c') : (p : A) ^ (m + 2) ∣ a ^ p + p * c - (a' ^ p + p * c') := by
  rw [add_sub_add_comm, ← mul_sub]
  refine dvd_add ?_ (pow_succ' (p : A) _ ▸ mul_dvd_mul_left _ hc)
  rw [← mem_span_singleton_pow, ← SModEq.sub_mem] at ha ⊢
  exact ha.pow_add_one (mem_span_singleton_self _) m.succ_ne_zero
namespace MvPowerSeries
variable {σ : Type}
def frobenius (p : ℕ) [Fact p.Prime] (φ : A →+* A) : MvPowerSeries σ A →+* MvPowerSeries σ A :=
  (expand p (Fact.out : p.Prime).ne_zero).toRingHom.comp (map φ)
variable [Fact p.Prime] {φ : A →+* A}
@[simp] theorem frobenius_C (a : A) : frobenius p φ (C a : MvPowerSeries σ A) = C (φ a) := by
  simpa [frobenius] using expand_C p (Fact.out : p.Prime).ne_zero (φ a)
theorem constantCoeff_frobenius (f : MvPowerSeries σ A) :
    constantCoeff (frobenius p φ f) = φ (constantCoeff f) := by
  simp [frobenius]
theorem constantCoeff_comp_frobenius :
    (constantCoeff (σ := σ)).comp (frobenius p φ) = φ.comp constantCoeff :=
  RingHom.ext constantCoeff_frobenius
theorem frobenius_comp_map {B : Type} [CommRing B] {ψ : B →+* B} {j : A →+* B}
    (comm : ψ.comp j = j.comp φ) :
    (frobenius p ψ).comp (map (σ := σ) j) = (map j).comp (frobenius p φ) := by
  ext1
  simp [frobenius, map_expand, map_map, comm]
theorem isFrobeniusLift_frobenius (hφ : φ.IsFrobeniusLift p) :
    (frobenius p φ : MvPowerSeries σ A →+* _).IsFrobeniusLift p := by
  intro F
  by_cases unit : IsUnit (p : A)
  · exact IsUnit.dvd (by simpa using unit.map (C (σ := σ)))
  have := CharP.quotient A p unit
  let π := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have comm : π.comp φ = (reductionFrobenius _ p).comp π :=
    RingHom.ext fun a ↦ (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hφ a))).trans
      (map_pow π a p)
  have reduced : map π (frobenius p φ F) = map π F ^ p :=
    calc map π (frobenius p φ F) = frobenius p (reductionFrobenius _ p) (map π F) :=
          (have eqStep1 := frobenius_comp_map comm.symm; congr(($eqStep1) F)).symm
      _ = map π F ^ p := (map_expand ..).symm.trans (map_frobenius_expand p (NeZero.ne p))
  rwa [← Ideal.mem_span_singleton, ← ker_map_eq_span Ideal.mk_ker, RingHom.sub_mem_ker_iff, map_pow]
end MvPowerSeries
end
end

-- Lib.Padic.Ring.WittVector
section
open IsLocalRing
noncomputable section
instance {p : ℕ} {k : Type} [Fact p.Prime] [CommRing k] [CharP k p] [PerfectRing k p] :
    IsPadicRing p (WittVector p k) :=
  .of_isRegular (isRightRegular_iff_isRegular.1
    (isRightRegular_iff_left_eq_zero_of_mul.2 WittVector.eq_zero_of_p_mul_eq_zero)) inferInstance
variable {p : ℕ} {k K A : Type} [Fact p.Prime] [Field k] [CharP k p] [CommRing A]
namespace WittVector
section Perfect
variable {k : Type} [CommRing k]
theorem frobenius_map [CommRing K] (ι : k →+* K) (w : WittVector p k) :
    frobenius (map ι w) = map ι (frobenius w) := ((frobenius_isPoly p).map ι w).symm
theorem frobenius_comp_map [CommRing K] (ι : k →+* K) :
    frobenius.comp (map ι) = (map (p := p) ι).comp frobenius := RingHom.ext (frobenius_map ι)
theorem mem_range_map_iff [CommRing K] {ι : k →+* K} {w : WittVector p K} :
    w ∈ (map ι).range ↔ ∀ n, w.coeff n ∈ ι.range := by
  refine ⟨fun ⟨a, eq⟩ n ↦ ⟨a.coeff n, congr(coeff $eq n)⟩, fun mem ↦ ?_⟩
  choose a ha using mem
  exact ⟨mk p a, ext ha⟩
variable [CharP k p] [PerfectRing k p]
theorem isFrobeniusLift_frobenius :
    (frobenius : WittVector p k →+* WittVector p k).IsFrobeniusLift p := fun a ↦
  natCast_dvd_sub_iff.2 ((coeff_frobenius_charP p a 0).trans (pow_coeff_zero a p).symm)
protected theorem ringHom_ext [IsHausdorff (.span {(p : A)}) A] {f g : WittVector p k →+* A}
    (eq : ∀ x, f (teichmuller p x) = g (teichmuller p x)) : f = g :=
  RingHom.ext_of_natCast_dvd_sub fun a ↦ ⟨_, eq (a.coeff 0), natCast_dvd_sub_iff.2 rfl⟩
instance [IsDomain k] : IsReduced (WittVector p k ⧸ Ideal.span {(p : WittVector p k)}) :=
  isReduced_of_injective _ (quotientPEquiv (p := p) (k := k)).injective
end Perfect
theorem frobenius_eq_self_iff {k : Type} [CommRing k] [IsDomain k] [CharP k p]
    {w : WittVector p k} : frobenius w = w ↔ w ∈ (ofPadicInt p k).range := by
  let ι : ZMod p →+* k := ZMod.castHom dvd_rfl k
  have fixed_iff (a : k) : a ^ p = a ↔ a ∈ ι.range := by
    simp_rw [RingHom.mem_range, ← (IsFractionRing.injective k (FractionRing k)).eq_iff,
      ZMod.intCast_surjective.exists]
    simp [← Subfield.mem_bot_iff_pow_eq_self, mem_bot_iff_intCast p]
  calc frobenius w = w ↔ ∀ n, w.coeff n ∈ ι.range := by
        simp only [WittVector.ext_iff, coeff_frobenius_charP, fixed_iff]
    _ ↔ w ∈ (map ι).range := mem_range_map_iff.symm
    _ ↔ w ∈ (ofPadicInt p k).range := (equiv p).symm.surjective.exists
variable [PerfectRing k p]
theorem associated_frobenius (e : WittVector p k) : Associated (frobenius e) e := by
  obtain rfl | ne := eq_or_ne e 0
  · simp
  obtain ⟨n, power⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne (irreducible p)
  exact .trans (by simpa using power.map frobenius) power.symm
instance isAlgClosed_residueField [IsAlgClosed k] : IsAlgClosed (ResidueField (WittVector p k)) :=
  .of_ringEquiv k _ <| quotientPEquiv.symm.trans
    (Ideal.quotEquivOfEq (irreducible p).maximalIdeal_eq.symm)
instance : CharZero (WittVector p k) :=
  have : HasUniqueDiv (WittVector p k) := IsAddTorsionFree.hasUniqueDiv
  .of_hasUniqueDiv _ (WittVector p k)
end WittVector
instance [IsPadicRing p A] : Subsingleton (ℤ_[p] →+* A) where
  allEq _ _ := RingHom.ext_of_natCast_dvd_sub fun z ↦
    ⟨z.appr 1, by simp, by simpa [Ideal.mem_span_singleton] using z.appr_spec 1⟩
end
end

-- Lib.Padic.Ring.Rationalization
section
open Matrix
open scoped nonZeroDivisors
noncomputable section
class IsRationalization (A : Type) [CommRing A] (F : outParam Type) [CommRing F] [Algebra A F]
  [Algebra ℚ F] : Prop extends IsLocalization (Algebra.algebraMapSubmonoid A ℤ⁰) F
abbrev Rationalization (A : Type) [CommRing A] : Type :=
  Localization (Algebra.algebraMapSubmonoid A ℤ⁰)
variable {n p : ℕ} [Fact p.Prime] {A F B E B' E' : Type} [CommRing A] [CommRing F] [Algebra A F]
  [Algebra ℚ F] [CommRing B] [CommRing E] [Algebra B E] [Algebra ℚ E] [CommRing B'] [CommRing E']
  [Algebra B' E'] [Algebra ℚ E']
instance : Algebra ℚ (Rationalization A) := localizationAlgebra ℤ⁰ A
instance (priority := low) : IsRationalization A (Rationalization A) := {}
instance : IsRationalization F F where
  __ := isLocalizedModule_iff_isLocalization.1 (isLocalizedModule_id ℤ⁰ F ℚ)
theorem algebraMapSubmonoid_int_le_nonZeroDivisors [IsAddTorsionFree A] :
    Algebra.algebraMapSubmonoid A ℤ⁰ ≤ A⁰ := by
  rintro _ ⟨m, hm, rfl⟩
  simp [mem_nonZeroDivisors_iff_left, ← zsmul_eq_mul, nonZeroDivisors.ne_zero hm]
variable (p) in
theorem ValuationRing.isRationalization [IsDomain A] [ValuationRing A] [IsPadicRing p A] {K : Type}
    [Field K] [Algebra A K] [Algebra ℚ K] [IsFractionRing A K] : IsRationalization A K := by
  have divides (b : A) (hb : b ∈ A⁰) : ∃ m ∈ Algebra.algebraMapSubmonoid A ℤ⁰, b ∣ m := by
    obtain ⟨k, dvd⟩ : ∃ k : ℕ, b ∣ p ^ k := by_contra fun none ↦
      nonZeroDivisors.ne_zero hb <| IsHausdorff.eq_zero_of_forall_pow_dvd fun k ↦
        (dvd_total b (p ^ k)).resolve_left (not_exists.1 none k)
    exact ⟨_, ⟨p ^ k, by simp [NeZero.ne p], by simp⟩, dvd⟩
  have localization : IsLocalization (Algebra.algebraMapSubmonoid A ℤ⁰) K ↔ IsFractionRing A K :=
    IsLocalization.iff_of_le_of_exists_dvd _ _ algebraMapSubmonoid_int_le_nonZeroDivisors divides
  exact { localization.2 inferInstance with }
instance : IsRationalization ℤ_[p] ℚ_[p] := ValuationRing.isRationalization p
instance {k : Type} [Field k] [CharP k p] [PerfectRing k p] :
    IsRationalization (WittVector p k) (FractionRing (WittVector p k)) :=
  ValuationRing.isRationalization p
abbrev Matrix.GeneralLinearGroup.rationalize [IsRationalization A F] :
    GL (Fin n) A →* GL (Fin n) F :=
  map (algebraMap A F)
variable [IsRationalization A F] [IsRationalization B E] [IsRationalization B' E']
section
namespace IsRationalization
end IsRationalization
open IsRationalization
variable (A) in
theorem IsRationalization.injective [IsAddTorsionFree A] : Function.Injective (algebraMap A F) :=
  IsLocalization.injective F algebraMapSubmonoid_int_le_nonZeroDivisors
variable (p A) in
theorem IsRationalization.eventually_pow_smul_mem_range [IsPadicRing p A] (x : F) :
    ∀ᶠ N : ℕ in .atTop, p ^ N • x ∈ (algebraMap A F).range := by
  obtain ⟨⟨a, _, m, hm, rfl⟩, clear : x * algebraMap A F m = algebraMap A F a⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid A ℤ⁰) x
  obtain ⟨k, dvd⟩ := IsAdicComplete.exists_intCast_dvd_pow p A (nonZeroDivisors.ne_zero hm)
  filter_upwards [Filter.eventually_ge_atTop k] with N le
  obtain ⟨u, hu⟩ : (m : A) ∣ p ^ N := dvd.trans (pow_dvd_pow _ le)
  refine ⟨a * u, ?_⟩
  rw [map_mul, ← clear, mul_assoc, ← map_mul, ← hu]
  simp [mul_comm]
variable (p A) in
theorem Matrix.GeneralLinearGroup.exists_isIntegralUpToPow [IsPadicRing p A]
    (g : GL (Fin n) F) :
    ∃ N : ℕ, g.IsIntegralUpToPow p N A :=
  have integral (M : Matrix _ _ F) : ∀ᶠ N : ℕ in .atTop,
      p ^ N • M ∈ (algebraMap A F).range.matrix :=
    Filter.eventually_all.2 fun _ ↦ Filter.eventually_all.2 fun _ ↦ eventually_pow_smul_mem_range ..
  ((integral _).and (integral _)).exists
end
open IsRationalization
def RingHom.rationalize (f : A →+* B) : F →+* E :=
  IsLocalization.map E f (Algebra.algebraMapSubmonoid_le_comap ℤ⁰ f.toIntAlgHom)
@[simp] theorem RingHom.rationalize_algebraMap (f : A →+* B) (a : A) :
    f.rationalize (algebraMap A F a) = algebraMap B E (f a) := IsLocalization.map_eq _ a
theorem RingHom.rationalize_eq_of_map_algebraMap {f : A →+* B} {g : F →+* E}
    (eq : ∀ a, g (algebraMap A F a) = algebraMap B E (f a)) : f.rationalize = g :=
  IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A ℤ⁰) (RingHom.ext (by simp [eq]))
theorem RingHom.rationalize_comp (g : B →+* B') (f : A →+* B) :
    (g.comp f).rationalize = g.rationalize.comp f.rationalize :=
  rationalize_eq_of_map_algebraMap (by simp)
@[simp] theorem RingHom.rationalize_id :
    (RingHom.id A).rationalize = .id F := rationalize_eq_of_map_algebraMap fun _ ↦ rfl
@[simp] theorem RingHom.rationalize_self (f : F →+* E) : f.rationalize = f :=
  rationalize_eq_of_map_algebraMap fun _ ↦ rfl
theorem RingHom.rationalize_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective f.rationalize :=
  IsLocalization.mapₐ_injective_of_injective ℤ⁰ ℚ F E f.toIntAlgHom hf
theorem RingHom.rationalize_eq_self_iff {f : A →+* B} {φ : B →+* B}
    (fixed : ∀ b, φ b = b ↔ b ∈ f.range) {x : E} :
    φ.rationalize x = x ↔ x ∈ (f.rationalize : F →+* E).range := by
  have exact : Function.Exact f.toIntAlgHom.toLinearMap
      (φ.toIntAlgHom.toLinearMap - .id : B →ₗ[ℤ] B) := fun b ↦ sub_eq_zero.trans (fixed b)
  let ι := (IsScalarTower.toAlgHom ℤ B E).toLinearMap
  have localized : Function.Exact (f.rationalize : F →+* E) fun x : E ↦ φ.rationalize x - x := by
    simpa [ι, IsLocalization.map_eq_toLinearMap_mapₐ ℤ⁰ ℚ] using!
      IsLocalizedModule.map_exact ℤ⁰ (IsScalarTower.toAlgHom ℤ A F).toLinearMap ι ι _ _ exact
  exact sub_eq_zero.symm.trans (localized x)
theorem RingHom.IsInjectiveMod.rationalize_mem_range_iff [IsPadicRing p A] [IsPadicRing p B]
    {f : A →+* B} (hf : f.IsInjectiveMod p) {x : F} :
    f.rationalize x ∈ (algebraMap B E).range ↔ x ∈ (algebraMap A F).range := by
  refine ⟨fun ⟨b, eq⟩ ↦ ?_, fun ⟨a, eq⟩ ↦ ⟨f a, by simp [← eq]⟩⟩
  obtain ⟨N, a, clear⟩ : ∃ (N : ℕ) (a : A), algebraMap A F a = p ^ N • x :=
    (eventually_pow_smul_mem_range p A x).exists
  have image : f a = p ^ N * b :=
    IsRationalization.injective B (by simpa [eq] using congr(f.rationalize $clear))
  obtain ⟨c, rfl⟩ : b ∈ f.range := hf.mem_range_of_pow_mul_mem ⟨a, image⟩
  exact ⟨c, f.rationalize_injective hf.injective (by simpa using eq)⟩
@[simp] theorem RingHom.rationalize_padicInt (f : ℤ_[p] →+* B) (z : ℤ_[p]) :
    (f.rationalize : ℚ_[p] →+* E) z = algebraMap B E (f z) := f.rationalize_algebraMap z
namespace WittVector
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
variable (p k) in
abbrev ofPadic : ℚ_[p] →+* FractionRing (WittVector p k) := (ofPadicInt p k).rationalize
theorem FractionRing.frobenius_eq_self_iff {b : FractionRing (WittVector p k)} :
    (WittVector.frobenius : WittVector p k →+* _).rationalize b = b ↔ b ∈ (ofPadic p k).range :=
  RingHom.rationalize_eq_self_iff fun _ ↦ WittVector.frobenius_eq_self_iff
end WittVector
namespace Matrix.GeneralLinearGroup
theorem map_injective {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective (map (n := Fin n) f) :=
  fun _ _ eq ↦ Units.ext (Matrix.map_injective injective congr(($eq).1))
theorem rationalize_injective [IsAddTorsionFree A] :
    Function.Injective (rationalize : GL (Fin n) A → GL (Fin n) F) :=
  map_injective (injective A)
@[simp] theorem map_rationalize_rationalize (f : A →+* B) (g : GL (Fin n) A) :
    g.rationalize.map f.rationalize = (g.map f).rationalize :=
  Units.ext (Matrix.ext fun _ _ ↦ f.rationalize_algebraMap _)
omit [Algebra A F] [IsRationalization A F] in
@[simp] theorem rationalize_self (g : GL (Fin n) F) : g.rationalize = g := rfl
@[simp] theorem map_rationalize_map_rationalize (f : A →+* B) (g : B →+* B') (b : GL (Fin n) F) :
    (b.map f.rationalize).map g.rationalize = b.map (g.comp f).rationalize := by
  rw [RingHom.rationalize_comp]
  rfl
end Matrix.GeneralLinearGroup
theorem Subgroup.inv_mul_mem_trans {G : Type} [Group G] {S : Subgroup G} {f g h : G}
    (hg : f⁻¹ * g ∈ S) (hh : g⁻¹ * h ∈ S) : f⁻¹ * h ∈ S := by
  simpa [mul_assoc] using mul_mem hg hh
def Subgroup.mapRat (S : Subgroup (GL (Fin n) A)) : Subgroup (GL (Fin n) F) :=
  S.map GeneralLinearGroup.rationalize
theorem Subgroup.map_mem_rationalize {S : Subgroup (GL (Fin n) A)} {S' : Subgroup (GL (Fin n) B)}
    {f : A →+* B} (maps : ∀ g ∈ S, g.map f ∈ S') {b : GL (Fin n) F} (hb : b ∈ S.mapRat) :
    b.map f.rationalize ∈ S'.mapRat := by
  obtain ⟨g, hg, rfl⟩ := hb
  exact ⟨_, maps g hg, (g.map_rationalize_rationalize f).symm⟩
theorem RingHom.rationalize_surjective {f : A →+* B} (onto : Function.Surjective f) :
    Function.Surjective (f.rationalize : F →+* E) :=
  IsLocalization.mapₐ_surjective_of_surjective ℤ⁰ ℚ F E f.toIntAlgHom onto
theorem RingHom.ker_rationalize (f : A →+* B) :
    ker (f.rationalize : F →+* E) = (ker f).map (algebraMap A F) :=
  IsLocalization.ker_map E f (Algebra.algebraMapSubmonoid_map_eq _ f.toIntAlgHom)
namespace Rationalization
variable {ι : Type} (A F : ι → Type) [∀ i, CommRing (A i)] [∀ i, CommRing (F i)]
  [∀ i, Algebra (A i) (F i)] [∀ i, Algebra ℚ (F i)] [∀ i, IsRationalization (A i) (F i)]
abbrev toPi : Rationalization (∀ i, A i) →+* ∀ i, F i :=
  .pi fun i ↦ (Pi.evalRingHom A i).rationalize
variable {A F} in
theorem toPi_injective [∀ i, IsAddTorsionFree (A i)] : Function.Injective (toPi A F) := by
  have embeds : Function.Injective (algebraMap (∀ i, A i) (∀ i, F i)) := fun a b eq ↦
    funext fun i ↦ IsRationalization.injective (A i) congr($eq i)
  have extension : (algebraMap _ (∀ i, F i)).rationalize = toPi A F :=
    RingHom.rationalize_eq_of_map_algebraMap fun _ ↦ funext fun _ ↦
      RingHom.rationalize_algebraMap ..
  exact extension ▸ RingHom.rationalize_injective embeds
end Rationalization
end
end

-- Lib.CommAlg.Submodule.HilbertFunction
section
open Module Submodule
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
theorem Submodule.exists_dvd_of_finrank_lt {S : ℕ → Submodule K A} [∀ r, Module.Finite K (S r)] {F}
    (mul_mem : ∀ r, ∀ G ∈ S r, F * G ∈ S (r + 1)) (regular : ∀ G, F * G = 0 → G = 0)
    [Module.Finite K V] {L : ℕ → V →ₗ[K] A} {ρ : ℕ}
    (hL : ∀ r < ρ, ∀ v, L r v ∈ S (r + 1)) (many : finrank K (S ρ) < ρ * finrank K V) :
    ∃ r < ρ, ∃ v ≠ 0, F ∣ L r v := by
  by_contra! free
  have step (r) (lt : r < ρ) : finrank K (V × S r) ≤ finrank K (S (r + 1)) := by
    let T := ((L r).coprod (-.mulLeft K F ∘ₗ (S r).subtype)).codRestrict (S (r + 1))
      fun (v, G) ↦ add_mem (hL r lt v) (neg_mem (mul_mem r G G.2))
    refine T.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero T).2 fun (v, G) zero ↦ ?_)
    have eq : L r v = F * G := add_neg_eq_zero.1 congr($zero)
    obtain rfl : v = 0 := by_contra (free r lt v · ⟨G, eq⟩)
    simpa using regular G (by simp [← eq])
  have grows (r) (le : r ≤ ρ) : r * finrank K V ≤ finrank K (S r) := by
    induction r with
    | zero => simp
    | succ r ih => grw [← step r le, finrank_prod, ← ih (by omega), add_one_mul, add_comm]
  exact many.not_ge (grows ρ le_rfl)
theorem MvPolynomial.homogeneousComponent_mem_of_mem_span {ι : Type} {F : Set (MvPolynomial ι K)}
    {W : Submodule K (MvPolynomial ι K)} {p e} (mem : p ∈ Ideal.span F)
    (multiples : ∀ f ∈ F, ∃ d, f.IsHomogeneous d ∧ ∀ u, u.degree + d = e → monomial u 1 * f ∈ W) :
    homogeneousComponent e p ∈ W := by
  refine restrictScalars_span_le (N := W.comap _) (fun u f hf ↦ ?_) mem
  obtain ⟨d, form, multiple⟩ := multiples f hf
  have product : (monomial u 1 * f).IsHomogeneous (u.degree + d) :=
    (isHomogeneous_monomial 1 rfl).mul form
  simp +contextual [homogeneousComponent_of_mem product, ite_mem, multiple]
variable {r d u : ℕ} (pos : 0 < u)
include pos
theorem Finsupp.exists_nsmul_le {α : Fin r →₀ ℕ} (eq : α.degree = (d + r) * u) :
    ∃ κ, κ.degree = d ∧ u • κ ≤ α := by
  have large := calc (d + r) * u
    _ = ∑ i, α i := by rw [← eq, degree_eq_sum]
    _ ≤ ∑ i, u * (α i / u + 1) := Finset.sum_le_sum fun i _ ↦ (Nat.lt_mul_div_succ _ pos).le
    _ = ((α ⌊/⌋ u).degree + r) * u := by
      simp [degree_eq_sum, ← Finset.mul_sum, Finset.sum_add_distrib, mul_comm]
  obtain ⟨κ, le, κ_eq⟩ := (α ⌊/⌋ u).exists_le_degree_eq d (by simpa [pos] using large)
  exact ⟨κ, κ_eq, (le_floorDiv_iff_smul_le pos).1 le⟩
namespace MvPolynomial
omit pos in
instance : Module.Finite K (homogeneousSubmodule (Fin r) K d) :=
  .of_fg (homogeneousSubmodule_fg ..)
omit pos in
theorem rank_map_homogeneousSubmodule (m : MonomialOrder (Fin r))
    (φ : MvPolynomial (Fin r) K →ₗ[K] V) : Module.rank K ((homogeneousSubmodule _ K d).map φ) =
      .mk ↥({κ | κ.degree = d} \ m.degree '' {g | g ≠ 0 ∧ g.IsHomogeneous d ∧ φ g = 0}) := by
  rw [(basisRestrictSupport K _).mk_eq_rank'']
  set B := {g | g ≠ 0 ∧ IsHomogeneous g d ∧ φ g = 0}
  set S := restrictSupport K (_ \ _)
  have form : S ≤ homogeneousSubmodule _ K d := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact restrictSupport_mono K Set.sdiff_subset
  have free : S ⊓ φ.ker = ⊥ := eq_bot_iff.2 fun g ⟨hg, zero⟩ ↦
    by_contra fun ne ↦ (hg (m.degree_mem_support ne)).2 ⟨g, ⟨ne, form hg, zero⟩, rfl⟩
  rw [← φ.rank_map_add_rank_inf_ker S, free, rank_bot, add_zero]
  refine le_antisymm (rank_mono (φ.map_le_map_iff.2 fun P hP ↦ ?_)) (rank_mono (map_mono form))
  obtain ⟨q, R, eq, -, reduced : ∀ κ ∈ R.support, ∀ g ∈ B, ¬m.degree g ≤ κ⟩ :=
    m.div_set (B := B) (by simp +contextual [B]) P
  have remainder : homogeneousComponent d R ∈ S := fun κ mem ↦ by
    obtain ⟨degree, mem⟩ : κ.degree = d ∧ κ ∈ R.support := by
      simpa [coeff_homogeneousComponent] using mem
    exact ⟨degree, fun ⟨g, hg, lead⟩ ↦ reduced κ mem g hg lead.le⟩
  have multiples : homogeneousComponent d (P - R) ∈ φ.ker :=
    homogeneousComponent_mem_of_mem_span
      ((Finsupp.mem_span_iff_linearCombination _ B _).2 ⟨q, eq_sub_of_add_eq eq.symm⟩)
      fun g ⟨_, hg, zero⟩ ↦ ⟨d, hg, by simp +contextual [Finsupp.degree_eq_zero_iff, zero]⟩
  simpa [homogeneousComponent_eq_self hP] using add_mem_sup remainder multiples
open MonomialOrder in
theorem finrank_map_homogeneousSubmodule_le {π : MvPolynomial (Fin r) K →ₐ[K] A}
    {φ : MvPolynomial (Fin r) K →ₗ[K] V}
    (nilpotent : ∀ g, IsHomogeneous g d → φ g = 0 → π g ^ u = 0) :
    finrank K ((homogeneousSubmodule _ K ((d + r) * u)).map π.toLinearMap) ≤
      finrank K ((homogeneousSubmodule _ K d).map φ) *
        finrank K ((homogeneousSubmodule _ K (r * u)).map π.toLinearMap) := by
  classical
  refine finrank_le_of_rank_le ?_
  simp only [Nat.cast_mul, finrank_eq_rank, rank_map_homogeneousSubmodule lex]
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (Cardinal.mk_image2_le (f := (u • · + ·)))
  rintro α ⟨degree, standard⟩
  obtain ⟨κ, κ_eq, le⟩ := Finsupp.exists_nsmul_le pos degree
  obtain ⟨β, rfl⟩ := exists_add_of_le le
  have β_eq : β.degree = r * u := by simpa [κ_eq, mul_comm u, add_mul] using degree
  rw [add_mul] at standard
  refine ⟨κ, ⟨κ_eq, ?_⟩, β, ⟨β_eq, ?_⟩, rfl⟩ <;> rintro ⟨g, ⟨ne, form, zero⟩, lead⟩
  ·
    exact standard ⟨g ^ u * monomial β 1, ⟨by simp [ne],
      (form.pow u).mul (isHomogeneous_monomial 1 β_eq), by simp [nilpotent g form zero]⟩,
      by simp [degree_mul, degree_pow, degree_monomial, ne, lead]⟩
  ·
    exact standard ⟨monomial κ 1 ^ u * g, ⟨by simp [ne],
      ((isHomogeneous_monomial 1 κ_eq).pow u).mul form, by simp_all⟩,
      by simp [degree_mul, degree_pow, degree_monomial, ne, lead]⟩
end MvPolynomial
end
