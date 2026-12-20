import Conjectures.BrownianBuriedPoints.Landing.Defs
import Conjectures.BrownianBuriedPoints.Landing.CauchyHomology
import Conjectures.BrownianBuriedPoints.Avoidance.HarmonicMVP
import Conjectures.BrownianBuriedPoints.Avoidance.ExitHarmonic
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus

open Complex Set Topology Filter Metric MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceHarmonicMVP
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingCauchyHomology
open scoped ENNReal NNReal Real

noncomputable section

lemma Y_shiftMap2 {z : ℂ} (t₀ : ℝ≥0) (f : Ω) {s : ℝ} (hs : 0 ≤ s) :
    Y (Y z f t₀) (shiftMap2 t₀ f) s = Y z f ((t₀ : ℝ) + s) := by
  dsimp only [Y]; rw [X_shiftMap2 t₀ f hs]; ring

private def toC (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
private def ofC (z : ℂ) : ℝ × ℝ := (z.re, z.im)
private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.re_add_im z
private lemma ofC_toC (p : ℝ × ℝ) : ofC (toC p) = p := by ext <;> simp [toC, ofC]
private lemma continuous_toC : Continuous toC := by unfold toC; fun_prop
private lemma continuous_ofC : Continuous ofC := by unfold ofC; fun_prop

/-! ### 1. Angular slice width `sliceAngle` -/

/-- Angular Lebesgue measure of `{θ ∈ [0, 2π) | E (x, θ) ∈ V}` for a planar set `V`. -/
def sliceAngle (V : Set ℂ) (x : ℝ) : ℝ :=
  (volume {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V}).toReal

lemma sliceAngle_nonneg (V : Set ℂ) (x : ℝ) : 0 ≤ sliceAngle V x :=
  ENNReal.toReal_nonneg

lemma sliceAngle_le_two_pi (V : Set ℂ) (x : ℝ) : sliceAngle V x ≤ 2 * Real.pi := by
  unfold sliceAngle
  have hsub : {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V} ⊆
      Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ h => h.1
  have hle : volume {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V} ≤
      ENNReal.ofReal (2 * Real.pi) := by
    calc volume {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V}
        ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

lemma measurable_sliceAngle {V : Set ℂ} (hV : IsOpen V) : Measurable (sliceAngle V) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E p ∈ V}
  have hS : MeasurableSet S :=
    (measurableSet_Ico.preimage measurable_snd).inter (hV.measurableSet.preimage continuous_E.measurable)
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS
  have heq : sliceAngle V = fun x : ℝ => (volume (Prod.mk x ⁻¹' S)).toReal := rfl
  rw [heq]
  exact hm.ennreal_toReal

lemma sliceAngle_mono {V₁ V₂ : Set ℂ} (hsub : V₁ ⊆ V₂) (x : ℝ) :
    sliceAngle V₁ x ≤ sliceAngle V₂ x := by
  unfold sliceAngle
  have hlt : volume {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V₂} < ⊤ := by
    calc volume {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V₂}
        ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := measure_mono (fun _ h => h.1)
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ENNReal.toReal_mono hlt.ne (measure_mono fun θ ⟨h1, h2⟩ => ⟨h1, hsub h2⟩)

lemma sliceAngle_disjoint_add {V₁ V₂ : Set ℂ} (_hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hdisj : Disjoint V₁ V₂) (x : ℝ) :
    sliceAngle V₁ x + sliceAngle V₂ x ≤ 2 * Real.pi := by
  let A₁ : Set ℝ := {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V₁}
  let A₂ : Set ℝ := {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V₂}
  have hdisjA : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun θ h1 h2 =>
    Set.disjoint_left.mp hdisj h1.2 h2.2
  have hmA₂ : MeasurableSet A₂ :=
    measurableSet_Ico.inter (hV₂.measurableSet.preimage (continuous_E.comp (continuous_const.prodMk continuous_id)).measurable)
  have hfin : ∀ A : Set ℝ, A ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → volume A ≠ ⊤ := fun A hA => by
    have hlt : volume A < ⊤ := (measure_mono hA).trans_lt (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top)
    exact hlt.ne
  have hunion : volume (A₁ ∪ A₂) ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc volume (A₁ ∪ A₂) ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
          measure_mono (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]
  change (volume A₁).toReal + (volume A₂).toReal ≤ 2 * Real.pi
  rw [← ENNReal.toReal_add (hfin A₁ (fun _ h => h.1)) (hfin A₂ (fun _ h => h.1)),
    ← measure_union hdisjA hmA₂]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hunion

/-- If `E` is injective on an open strip domain `Wt` and `E '' Wt ⊆ V`, then every vertical slice
of `Wt` has Lebesgue measure at most `sliceAngle V x`. -/
lemma slice_measure_le_sliceAngle {Wt : Set (ℝ × ℝ)} {V : Set ℂ}
    (hWt_open : IsOpen Wt) (hinj : Set.InjOn E Wt) (hmap : ∀ p ∈ Wt, E p ∈ V) (x : ℝ) :
    volume {y : ℝ | (x, y) ∈ Wt} ≤ ENNReal.ofReal (sliceAngle V x) := by
  let A : Set ℝ := {y : ℝ | (x, y) ∈ Wt}
  let B : Set ℝ := {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ E (x, θ) ∈ V}
  have hA_open : IsOpen A := hWt_open.preimage (continuous_const.prodMk continuous_id)
  let Ak : ℤ → Set ℝ := fun k =>
    A ∩ Set.Ico ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))
  let Bk : ℤ → Set ℝ := fun k => (fun θ : ℝ => θ + (k : ℝ) * (2 * Real.pi)) ⁻¹' Ak k
  have hAk_m : ∀ k : ℤ, MeasurableSet (Ak k) := fun k => hA_open.measurableSet.inter measurableSet_Ico
  have hBk_m : ∀ k : ℤ, MeasurableSet (Bk k) := fun k => (hAk_m k).preimage (measurable_id.add_const _)
  have hAk_cov : A = ⋃ k : ℤ, Ak k := by
    ext y
    simp only [Set.mem_iUnion, Ak, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro hy
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      set k : ℤ := ⌊y / (2 * Real.pi)⌋
      refine ⟨k, hy, ?_, ?_⟩
      · exact (le_div_iff₀ h2pi).mp (Int.floor_le (y / (2 * Real.pi)))
      · push_cast
        exact (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))
    · rintro ⟨_, hy, _⟩; exact hy
  have hAk_disj : Pairwise fun k m : ℤ => Disjoint (Ak k) (Ak m) := fun k m hkm => by
    dsimp only; rw [Set.disjoint_left]
    intro y hyk hym
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have h1 : ((k + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have h2 : ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 h2pi.le
      linarith [hyk.2.2, hym.2.1]
    · have h1 : ((m + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have h2 : ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 h2pi.le
      linarith [hym.2.2, hyk.2.1]
  have hBk_sub : ∀ k : ℤ, Bk k ⊆ B := fun k θ hθ => by
    have h1 : (x, θ + (k : ℝ) * (2 * Real.pi)) ∈ Wt := hθ.1
    have h2 : (k : ℝ) * (2 * Real.pi) ≤ θ + (k : ℝ) * (2 * Real.pi) := hθ.2.1
    have h3 : θ + (k : ℝ) * (2 * Real.pi) < ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := hθ.2.2
    push_cast at h3
    have hEeq : E (x, θ) = E (x, θ + (k : ℝ) * (2 * Real.pi)) := by
      rw [E_eq_iff]; exact ⟨rfl, -k, by push_cast; ring⟩
    exact ⟨⟨by linarith, by linarith⟩, hEeq ▸ hmap _ h1⟩
  have hBk_disj : Pairwise fun k m : ℤ => Disjoint (Bk k) (Bk m) := fun k m hkm => by
    dsimp only; rw [Set.disjoint_left]
    intro θ hθk hθm
    have hk_mem : (x, θ + (k : ℝ) * (2 * Real.pi)) ∈ Wt := hθk.1
    have hm_mem : (x, θ + (m : ℝ) * (2 * Real.pi)) ∈ Wt := hθm.1
    have hEeq : E (x, θ + (k : ℝ) * (2 * Real.pi)) = E (x, θ + (m : ℝ) * (2 * Real.pi)) := by
      rw [E_eq_iff]; exact ⟨rfl, k - m, by push_cast; ring⟩
    have hpeq := hinj hk_mem hm_mem hEeq
    have hy : θ + (k : ℝ) * (2 * Real.pi) = θ + (m : ℝ) * (2 * Real.pi) := congrArg Prod.snd hpeq
    have hkm_real : (k : ℝ) = (m : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact mul_right_cancel₀ h2pi (by linarith)
    exact hkm (Int.cast_injective hkm_real)
  have hvol_eq : ∀ k : ℤ, volume (Ak k) = volume (Bk k) := fun k => by
    dsimp only [Bk]
    exact (MeasureTheory.measure_preimage_add_right volume ((k : ℝ) * (2 * Real.pi)) (Ak k)).symm
  have hB_lt_top : volume B < ⊤ :=
    (measure_mono (show B ⊆ Set.Ico 0 (2 * Real.pi) from fun _ h => h.1)).trans_lt
      (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top)
  calc volume A = volume (⋃ k : ℤ, Ak k) := by rw [hAk_cov]
    _ = ∑' k : ℤ, volume (Ak k) := measure_iUnion hAk_disj hAk_m
    _ = ∑' k : ℤ, volume (Bk k) := tsum_congr hvol_eq
    _ = volume (⋃ k : ℤ, Bk k) := (measure_iUnion hBk_disj hBk_m).symm
    _ ≤ volume B := measure_mono (Set.iUnion_subset hBk_sub)
    _ = ENNReal.ofReal (sliceAngle V x) := (ENNReal.ofReal_toReal hB_lt_top.ne).symm

/-! ### 2. Injectivity of `E` on components avoiding a crossing continuum -/

/-- Midpoint subdivision of a polygonal chain. -/
private def bisectPoly : List ℂ → List ℂ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: ((a + b) / 2) :: bisectPoly (b :: rest)

private def maxEdgeLen : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => max ‖b - a‖ (maxEdgeLen (b :: rest))

private lemma maxEdgeLen_nonneg : ∀ γ : List ℂ, 0 ≤ maxEdgeLen γ
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: _rest => (norm_nonneg (b - a)).trans (le_max_left _ _)

private lemma bisectPoly_head? : ∀ γ : List ℂ, (bisectPoly γ).head? = γ.head?
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

private lemma bisectPoly_getLast? : ∀ γ : List ℂ, (bisectPoly γ).getLast? = γ.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      cases rest with
      | nil => rfl
      | cons c rest' =>
        simp only [bisectPoly, List.getLast?_cons_cons]
        exact bisectPoly_getLast? (b :: c :: rest')

private lemma polyTrace_bisectPoly_subset : ∀ γ : List ℂ, polyTrace (bisectPoly γ) ⊆ polyTrace γ
  | [] => Subset.rfl
  | [_] => Subset.rfl
  | a :: b :: rest => by
      have ih := polyTrace_bisectPoly_subset (b :: rest)
      have hmid1 : segTrace a ((a + b) / 2) ⊆ segTrace a b := by
        rintro z ⟨t, ht, rfl⟩
        refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        unfold segPath; push_cast; ring
      have hmid2 : segTrace ((a + b) / 2) b ⊆ segTrace a b := by
        rintro z ⟨t, ht, rfl⟩
        refine ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        unfold segPath; push_cast; ring
      have hhead : ∃ rest', bisectPoly (b :: rest) = b :: rest' := by
        cases rest with
        | nil => exact ⟨[], rfl⟩
        | cons c rest' => exact ⟨((b + c) / 2) :: bisectPoly (c :: rest'), rfl⟩
      rcases hhead with ⟨rest', hrest'⟩
      simp only [bisectPoly, hrest', polyTrace]
      intro z hz
      rcases hz with h1 | h2 | h3
      · exact Or.inl (hmid1 h1)
      · exact Or.inl (hmid2 h2)
      · exact Or.inr (ih (by rwa [hrest']))

private lemma maxEdgeLen_bisectPoly : ∀ γ : List ℂ, maxEdgeLen (bisectPoly γ) = maxEdgeLen γ / 2
  | [] => by simp [bisectPoly, maxEdgeLen]
  | [_] => by simp [bisectPoly, maxEdgeLen]
  | a :: b :: rest => by
      have ih := maxEdgeLen_bisectPoly (b :: rest)
      have h1 : ‖(a + b) / 2 - a‖ = ‖b - a‖ / 2 := by
        rw [show (a + b) / 2 - a = (b - a) / 2 by ring, norm_div, Complex.norm_ofNat]
      have h2 : ‖b - (a + b) / 2‖ = ‖b - a‖ / 2 := by
        rw [show b - (a + b) / 2 = (b - a) / 2 by ring, norm_div, Complex.norm_ofNat]
      have hhead : ∃ rest', bisectPoly (b :: rest) = b :: rest' := by
        cases rest with
        | nil => exact ⟨[], rfl⟩
        | cons c rest' => exact ⟨((b + c) / 2) :: bisectPoly (c :: rest'), rfl⟩
      rcases hhead with ⟨rest', hrest'⟩
      simp only [bisectPoly, hrest', maxEdgeLen, h1, h2]
      rw [← hrest', ih, ← max_assoc, max_self]
      rcases le_total ‖b - a‖ (maxEdgeLen (b :: rest)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2))]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2))]

private lemma segIntegral_inv_exp {a b : ℂ} (hab : ‖b - a‖ < 1 / 4) :
    segIntegral (fun z : ℂ => (z - 0)⁻¹) (Complex.exp a) (Complex.exp b) = b - a := by
  have hexp_ne : Complex.exp a ≠ 0 := Complex.exp_ne_zero a
  have hdiff_le : ‖Complex.exp (b - a) - 1‖ < 1 / 2 := by
    have h1 := Complex.norm_exp_sub_one_le (show ‖b - a‖ ≤ 1 by linarith)
    linarith
  let g : ℝ → ℂ := fun t => Complex.exp a + (t : ℂ) * (Complex.exp b - Complex.exp a)
  have hg_div : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t / Complex.exp a ∈ Complex.slitPlane := fun t ht => by
    have heq : g t / Complex.exp a - 1 = (t : ℂ) * (Complex.exp (b - a) - 1) := by
      dsimp only [g]
      rw [Complex.exp_sub]
      field_simp [hexp_ne]; ring
    have hnorm : ‖g t / Complex.exp a - 1‖ < 1 / 2 := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖Complex.exp (b - a) - 1‖ ≤ 1 * ‖Complex.exp (b - a) - 1‖ :=
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < 1 / 2 := by linarith
    have hre : 0 < (g t / Complex.exp a).re := by
      have h1 : |(g t / Complex.exp a - 1).re| ≤ ‖g t / Complex.exp a - 1‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re, Complex.one_re, abs_le] at h1; linarith
    exact Or.inl hre
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (g s / Complex.exp a))
        ((g t - 0)⁻¹ * (Complex.exp b - Complex.exp a)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hslit := hg_div t ht
    have hg_ne : g t ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hslit (by simp [h0])
    have hd_g : HasDerivAt g (Complex.exp b - Complex.exp a) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (Complex.exp b - Complex.exp a))
          (Complex.exp b - Complex.exp a) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const (Complex.exp b - Complex.exp a)
      simpa [g] using h1.const_add (Complex.exp a)
    have hd_div : HasDerivAt (fun s : ℝ => g s / Complex.exp a)
        ((Complex.exp b - Complex.exp a) / Complex.exp a) t := hd_g.div_const (Complex.exp a)
    have hd_comp : HasDerivAt (fun s : ℝ => Complex.log (g s / Complex.exp a))
        (((Complex.exp b - Complex.exp a) / Complex.exp a) / (g t / Complex.exp a)) t := by
      have h := (Complex.hasDerivAt_log hslit).scomp t hd_div
      simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    convert hd_comp using 1
    rw [sub_zero]; field_simp [hexp_ne, hg_ne]
  have hcont_ig : ContinuousOn (fun t : ℝ => (g t - 0)⁻¹ * (Complex.exp b - Complex.exp a)) (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.inv₀ ?_ fun t ht => ?_
    · have : Continuous (fun t : ℝ => g t - 0) := by unfold g; fun_prop
      exact this.continuousOn
    · rw [sub_zero]; exact fun h0 => Complex.slitPlane_ne_zero (hg_div t ht) (by simp [h0])
  have hint : IntervalIntegrable (fun t : ℝ => (g t - 0)⁻¹ * (Complex.exp b - Complex.exp a)) volume 0 1 :=
    hcont_ig.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg0 : g 0 / Complex.exp a = 1 := by simp [g, hexp_ne]
  have hg1 : g 1 / Complex.exp a = Complex.exp (b - a) := by
    simp only [g, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.exp_sub]
  have hlog : Complex.log (Complex.exp (b - a)) = b - a := by
    apply Complex.log_exp
    · have := (abs_le.mp ((Complex.abs_im_le_norm (b - a)).trans hab.le)).1
      linarith [Real.two_le_pi]
    · have := (abs_le.mp ((Complex.abs_im_le_norm (b - a)).trans hab.le)).2
      linarith [Real.two_le_pi]
  change (∫ t in (0 : ℝ)..1, (g t - 0)⁻¹ * (Complex.exp b - Complex.exp a)) = b - a
  rw [hftc, hg1, hg0, hlog, Complex.log_one, sub_zero]

private lemma polyIntegral_inv_map_exp : ∀ (γ : List ℂ) (u v : ℂ),
    γ.head? = some u → γ.getLast? = some v → maxEdgeLen γ < 1 / 4 →
    polyIntegral (fun z : ℂ => (z - 0)⁻¹) (γ.map Complex.exp) = v - u
  | [], _, _, hhead, _, _ => by simp at hhead
  | [a], u, v, hhead, hlast, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      simp [polyIntegral]
  | a :: b :: rest, u, v, hhead, hlast, hmax => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.getLast?_cons_cons] at hlast
      simp only [maxEdgeLen, max_lt_iff] at hmax
      have ih := polyIntegral_inv_map_exp (b :: rest) b v rfl hlast hmax.2
      simp only [List.map_cons, polyIntegral]
      rw [segIntegral_inv_exp hmax.1]
      change b - a + polyIntegral (fun z : ℂ => (z - 0)⁻¹) ((b :: rest).map Complex.exp) = v - a
      rw [ih]; ring

private lemma polyTrace_map_exp_subset {U : Set ℂ} {V : Set ℂ} {ρ l : ℝ} (hρ : 0 < ρ)
    (hball : ∀ w ∈ U, Metric.ball (Complex.exp w) ρ ⊆ V)
    (hre : ∀ w ∈ U, w.re ≤ l) :
    ∀ γ : List ℂ, polyTrace γ ⊆ U →
      maxEdgeLen γ < min (1 / 4) (ρ / (2 * Real.exp l)) →
      polyTrace (γ.map Complex.exp) ⊆ V
  | [], _, _ => by simp [polyTrace]
  | [_], _, _ => by simp [polyTrace]
  | a :: b :: rest, hsub, hmax => by
      simp only [maxEdgeLen, max_lt_iff] at hmax
      have ha_mem : a ∈ U := hsub (Or.inl (left_mem_segTrace a b))
      have hb_mem : b ∈ U := hsub (Or.inl (right_mem_segTrace a b))
      have hlt_quarter : ‖b - a‖ < 1 / 4 := hmax.1.trans_le (min_le_left _ _)
      have hlt_rho : ‖b - a‖ < ρ / (2 * Real.exp l) := hmax.1.trans_le (min_le_right _ _)
      have hdist_exp : ‖Complex.exp b - Complex.exp a‖ < ρ := by
        have hfac : Complex.exp b - Complex.exp a = Complex.exp a * (Complex.exp (b - a) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; ring
        have h1 : ‖Complex.exp (b - a) - 1‖ ≤ 2 * ‖b - a‖ :=
          Complex.norm_exp_sub_one_le (by linarith)
        have h2 : ‖Complex.exp a‖ ≤ Real.exp l := by
          rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (hre a ha_mem)
        calc ‖Complex.exp b - Complex.exp a‖
            = ‖Complex.exp a‖ * ‖Complex.exp (b - a) - 1‖ := by rw [hfac, norm_mul]
          _ ≤ Real.exp l * (2 * ‖b - a‖) := mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos l).le
          _ < Real.exp l * (2 * (ρ / (2 * Real.exp l))) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt_rho zero_lt_two) (Real.exp_pos l)
          _ = ρ := by field_simp [(Real.exp_pos l).ne']
      have hseg : segTrace (Complex.exp a) (Complex.exp b) ⊆ V := by
        refine Subset.trans ?_ (hball a ha_mem)
        rintro z ⟨t, ht, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm]
        unfold segPath
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖Complex.exp b - Complex.exp a‖ ≤ 1 * ‖Complex.exp b - Complex.exp a‖ :=
              mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ < ρ := by linarith
      have ih := polyTrace_map_exp_subset hρ hball hre (b :: rest)
        (Subset.trans Set.subset_union_right hsub) hmax.2
      simp only [List.map_cons, polyTrace]
      exact Set.union_subset hseg ih

private lemma isConnected_compl_ball_zero {R : ℝ} (hR : 0 < R) :
    IsConnected (Metric.ball (0 : ℂ) R)ᶜ := by
  have heq : (Metric.ball (0 : ℂ) R)ᶜ = E '' (Set.Ici (Real.log R) ×ˢ Set.univ) := by
    ext z
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, Set.mem_image,
      Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      have hpos : 0 < ‖z‖ := hR.trans_le hz
      refine ⟨Real.log ‖z‖, Complex.arg z, Real.log_le_log hR hz, ?_⟩
      unfold E
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos,
        Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨x, y, hx, rfl⟩
      rw [norm_E]
      calc R = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ ≤ Real.exp x := Real.exp_le_exp.mpr hx
  rw [heq]
  exact ((isConnected_Ici (a := Real.log R)).prod isConnected_univ).image E continuous_E.continuousOn

/-- **Single-valuedness of `E` on strip components avoiding a crossing continuum**:
if `S'` is connected and crosses `{1 < ‖z‖ < exp l}` from `{‖z‖ ≤ 1}` to `{‖z‖ ≥ exp l}`, and
`V ⊆ {1 < ‖z‖ < exp l} \ S'` is open, then `E` is injective on every connected component of
`{p : ℝ × ℝ | 0 < p.1 ∧ p.1 < l ∧ E p ∈ V}`. -/
theorem exp_injOn_component_avoiding_crossing {l : ℝ} (_hl : 0 < l) {S' V : Set ℂ}
    (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty)
    (hV_open : IsOpen V)
    (hV_sub : V ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ S')
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < l ∧ E p ∈ V}) :
    Set.InjOn E (connectedComponentIn {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < l ∧ E p ∈ V} p₀) := by
  let Vt : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < l ∧ E p ∈ V}
  have hVt_open : IsOpen Vt := by
    change IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < l} ∩ E ⁻¹' V))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (hV_open.preimage continuous_E))
  let Wt : Set (ℝ × ℝ) := connectedComponentIn Vt p₀
  have hWt_open : IsOpen Wt := hVt_open.connectedComponentIn
  have hWt_conn : IsConnected Wt := isConnected_connectedComponentIn_iff.mpr hp₀
  have hWt_sub : Wt ⊆ Vt := connectedComponentIn_subset Vt p₀
  intro p hp q hq hEpq
  have hiff := (E_eq_iff p q).mp hEpq
  rcases hiff with ⟨h1, k, h2⟩
  suffices hk0 : k = 0 by
    ext
    · exact h1
    · rw [h2, hk0]; simp
  -- Push `Wt` to an open connected set `U_C ⊆ ℂ` via `toC` (`E = exp ∘ toC`)
  let U_C : Set ℂ := ofC ⁻¹' Wt
  have hUC_open : IsOpen U_C := hWt_open.preimage continuous_ofC
  have hUC_conn : IsConnected U_C := by
    have heq : U_C = toC '' Wt := by
      ext z; simp only [U_C, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hz => ⟨ofC z, hz, toC_ofC z⟩, fun ⟨a, ha, hza⟩ => by rw [← hza, ofC_toC]; exact ha⟩
    rw [heq]; exact hWt_conn.image toC continuous_toC.continuousOn
  have hp_UC : toC p ∈ U_C := by simp only [U_C, Set.mem_preimage, ofC_toC]; exact hp
  have hq_UC : toC q ∈ U_C := by simp only [U_C, Set.mem_preimage, ofC_toC]; exact hq
  obtain ⟨η, hη_head, hη_last, hη_sub⟩ :=
    exists_poly_in_open_connected hUC_open hUC_conn hp_UC hq_UC
  -- Find uniform margin `ρ > 0` around compact `exp '' polyTrace η ⊆ V`
  have hcomp_trace : IsCompact (polyTrace η) := by
    have hcomp_rec : ∀ γ : List ℂ, IsCompact (polyTrace γ) := by
      intro γ; induction γ with
      | nil => exact isCompact_empty
      | cons a rest ih =>
        cases rest with
        | nil => exact isCompact_empty
        | cons b rest' =>
          simp only [polyTrace]
          have hseg : IsCompact (segTrace a b) := by
            have heq : segTrace a b = (fun t : ℝ => a + (t : ℂ) * (b - a)) '' Set.Icc 0 1 := rfl
            rw [heq]; exact isCompact_Icc.image (by fun_prop)
          exact hseg.union ih
    exact hcomp_rec η
  have hexp_sub_V : ∀ w ∈ polyTrace η, Complex.exp w ∈ V := fun w hw => by
    have hwW : ofC w ∈ Wt := hη_sub hw
    have hEw : E (ofC w) = Complex.exp w := by
      unfold E ofC; congr 1; exact Complex.re_add_im w
    rw [← hEw]; exact (hWt_sub hwW).2.2
  have hre_le : ∀ w ∈ polyTrace η, w.re ≤ l := fun w hw => ((hWt_sub (hη_sub hw)).2.1).le
  have hexp_comp : IsCompact (Complex.exp '' polyTrace η) := hcomp_trace.image Complex.continuous_exp
  have hexp_img_V : Complex.exp '' polyTrace η ⊆ V := by rintro _ ⟨w, hw, rfl⟩; exact hexp_sub_V w hw
  have hrho_ex : ∃ ρ > 0, ∀ w ∈ polyTrace η, Metric.ball (Complex.exp w) ρ ⊆ V := by
    by_cases hVc : Vᶜ.Nonempty
    · obtain ⟨ρ, hρ, hle⟩ := hexp_comp.exists_thickening_subset_open hV_open hexp_img_V
      refine ⟨ρ, hρ, fun w hw z hz => hle ?_⟩
      exact Metric.mem_thickening_iff.mpr ⟨Complex.exp w, ⟨w, hw, rfl⟩, hz⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
      exact ⟨1, zero_lt_one, fun _ _ => hVc.symm ▸ Set.subset_univ _⟩
  rcases hrho_ex with ⟨ρ, hρ, hball_ρ⟩
  set δ : ℝ := min (1 / 4) (ρ / (2 * Real.exp l))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (show 0 < maxEdgeLen η + 1 by linarith [maxEdgeLen_nonneg η]))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  set η' : List ℂ := bisectPoly^[N] η
  have hiter : ∀ n : ℕ, (bisectPoly^[n] η).head? = η.head? ∧
      (bisectPoly^[n] η).getLast? = η.getLast? ∧
      polyTrace (bisectPoly^[n] η) ⊆ polyTrace η ∧
      maxEdgeLen (bisectPoly^[n] η) = maxEdgeLen η * (2 : ℝ)⁻¹ ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(bisectPoly_head? _).trans ih.1, (bisectPoly_getLast? _).trans ih.2.1,
        (polyTrace_bisectPoly_subset _).trans ih.2.2.1, ?_⟩
      rw [maxEdgeLen_bisectPoly, ih.2.2.2, pow_succ]; ring
  have hη'_props := hiter N
  have hmax_lt : maxEdgeLen η' < δ := by
    rw [hη'_props.2.2.2]
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < maxEdgeLen η + 1 by linarith [maxEdgeLen_nonneg η])).mp hN
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ N := by positivity
    nlinarith [maxEdgeLen_nonneg η]
  let γ : List ℂ := η'.map Complex.exp
  have hγ_head : γ.head? = some (E p) := by
    dsimp only [γ]; rw [List.head?_map, hη'_props.1, hη_head]; rfl
  have hγ_last : γ.getLast? = some (E q) := by
    dsimp only [γ]; rw [List.getLast?_map, hη'_props.2.1, hη_last]; rfl
  have hγ_closed : IsClosedPoly γ := ⟨E p, hγ_head, hEpq ▸ hγ_last⟩
  have hγ_sub_V : polyTrace γ ⊆ V :=
    polyTrace_map_exp_subset hρ hball_ρ hre_le η' hη'_props.2.2.1 hmax_lt
  -- Compute `windNum γ 0 = -k` (since `p.2 = q.2 + k * 2π`, `toC q - toC p = -k * 2π * I`)
  have hpoly_val : polyIntegral (fun z : ℂ => (z - 0)⁻¹) γ = toC q - toC p :=
    polyIntegral_inv_map_exp η' (toC p) (toC q) (hη'_props.1.trans hη_head)
      (hη'_props.2.1.trans hη_last) (hmax_lt.trans_le (min_le_left _ _))
  have hwind_val : windNum γ 0 = -(k : ℂ) := by
    unfold windNum
    rw [hpoly_val]
    have hdiff : toC q - toC p = -((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      unfold toC; rw [h1, h2]; push_cast; ring
    rw [hdiff]
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    field_simp [hne]
  -- Now show `windNum γ 0 = 0` using `U₀ := {1 < ‖z‖ < exp l} \ S'` whose complement is connected & unbounded!
  let U₀ : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ S'
  have hU₀_compl : U₀ᶜ = (Metric.closedBall (0 : ℂ) 1 ∪ S') ∪ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ := by
    ext w
    simp only [U₀, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
    by_cases h1 : 1 < ‖w‖ <;> by_cases h2 : ‖w‖ < Real.exp l <;> by_cases h3 : w ∈ S' <;>
      simp [h1, h2, h3, not_lt.mp]
  have hU₀c_conn : IsConnected U₀ᶜ := by
    rw [hU₀_compl]
    have hcb : IsConnected (Metric.closedBall (0 : ℂ) 1) :=
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
    have h12 : IsConnected (Metric.closedBall (0 : ℂ) 1 ∪ S') :=
      ⟨⟨0, Or.inl (Metric.mem_closedBall_self zero_le_one)⟩,
        hcb.isPreconnected.union' (by rcases hS'_in with ⟨w, hwS, hwB⟩; exact ⟨w, hwB, hwS⟩) hS'_conn.isPreconnected⟩
    have h3 : IsConnected (Metric.ball (0 : ℂ) (Real.exp l))ᶜ := isConnected_compl_ball_zero (Real.exp_pos l)
    exact ⟨⟨0, Or.inl (Or.inl (Metric.mem_closedBall_self zero_le_one))⟩,
      h12.isPreconnected.union' (by rcases hS'_out with ⟨w, hwS, hwO⟩; exact ⟨w, Or.inr hwS, hwO⟩) h3.isPreconnected⟩
  have hU₀c_unb : ¬ Bornology.IsBounded U₀ᶜ := by
    intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)] at hbdd
    rcases hbdd with ⟨R, hR⟩
    set w : ℂ := ((max (Real.exp l) (R + 1) : ℝ) : ℂ)
    have hw_mem : w ∈ U₀ᶜ := by
      rw [hU₀_compl]; right
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, w, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (Real.exp_pos l) (le_max_left _ _))]
      exact le_max_left _ _
    have hw_le := hR hw_mem
    simp only [Metric.mem_closedBall, dist_zero_right, w, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le (Real.exp_pos l) (le_max_left _ _))] at hw_le
    linarith [le_max_right (Real.exp l) (R + 1)]
  have hunb_all : ∀ w ∈ U₀ᶜ, ¬ Bornology.IsBounded (connectedComponentIn U₀ᶜ w) := fun w hw => by
    have heq : connectedComponentIn U₀ᶜ w = U₀ᶜ :=
      Subset.antisymm (connectedComponentIn_subset U₀ᶜ w)
        (hU₀c_conn.isPreconnected.subset_connectedComponentIn hw Subset.rfl)
    rwa [heq]
  have h0_mem : (0 : ℂ) ∈ U₀ᶜ := by
    rw [hU₀_compl]; exact Or.inl (Or.inl (Metric.mem_closedBall_self zero_le_one))
  have hwind0 := windNum_eq_zero_of_unbounded_compl hunb_all hγ_closed (hγ_sub_V.trans hV_sub) 0 h0_mem
  rw [hwind_val] at hwind0
  have hkc : (k : ℂ) = 0 := neg_eq_zero.mp hwind0
  exact Int.cast_eq_zero.mp hkc

/-! ### 3. Continuous path lifting for `E` and `ReachOpenInOpen` -/

/-- Any continuous curve `γ : [0, T] → {‖z‖ ≥ 1}` starting at `E p₀` lifts continuously along `E`. -/
lemma exists_lift_E_Icc {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hnorm : ∀ s ∈ Set.Icc (0 : ℝ) T, 1 ≤ ‖γ s‖) {p₀ : ℝ × ℝ} (hp₀ : E p₀ = γ 0) :
    ∃ Z : ℝ → ℝ × ℝ, ContinuousOn Z (Set.Icc 0 T) ∧ Z 0 = p₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, E (Z s) = γ s := by
  have hunif : UniformContinuousOn γ (Set.Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  set step : ℝ := T / ((N + 1 : ℕ) : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg hT (by positivity)
  have hstep_lt : step < δ := by
    have h1 : T < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : T < ((N + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr (by linarith)
  -- Induct on `k ≤ N + 1` to build continuous lift on `[0, k * step]`
  have hind : ∀ k : ℕ, k ≤ N + 1 →
      ∃ Z : ℝ → ℝ × ℝ, ContinuousOn Z (Set.Icc 0 ((k : ℝ) * step)) ∧ Z 0 = p₀ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) * step), E (Z s) = γ s := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => p₀, continuousOn_const, rfl, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_mul, Set.Icc_self, Set.mem_singleton_iff] at hs
      rw [hs, hp₀]
    | succ k ih =>
      intro hk
      obtain ⟨Z, hZ_cont, hZ0, hZE⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := (k : ℝ) * step
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * step
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hstep_nn
      have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
      have hb_le_T : b ≤ T := by
        dsimp [b, step]
        have hkn : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * (T / ((N + 1 : ℕ) : ℝ))
            ≤ ((N + 1 : ℕ) : ℝ) * (T / ((N + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hkn hstep_nn
          _ = T := mul_div_cancel₀ T (by positivity)
      set pa : ℝ × ℝ := Z a
      have hEpa : E pa = γ a := hZE a ⟨ha_nn, le_rfl⟩
      have hexp_ge1 : 1 ≤ Real.exp pa.1 := by
        rw [← norm_E pa, hEpa]; exact hnorm a ⟨ha_nn, hab.trans hb_le_T⟩
      have hdist_ab : ∀ s ∈ Set.Icc a b, dist (γ s) (E pa) < Real.exp pa.1 / 2 := fun s hs => by
        rw [hEpa]
        have hst : dist s a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have hsub : b - a = step := by dsimp [a, b]; push_cast; ring
          linarith [hs.2]
        have hlt := hδ s ⟨ha_nn.trans hs.1, hs.2.trans hb_le_T⟩ a ⟨ha_nn, hab.trans hb_le_T⟩ hst
        linarith
      let Z' : ℝ → ℝ × ℝ := fun s => if s ≤ a then Z s else invE pa (γ s)
      have hZ'_left : Set.EqOn Z' Z (Set.Icc 0 a) := fun s hs => by simp [Z', hs.2]
      have hZ'_right : Set.EqOn Z' (fun s => invE pa (γ s)) (Set.Icc a b) := fun s hs => by
        dsimp only [Z']; split_ifs with hle
        · have hsa : s = a := le_antisymm hle hs.1
          rw [hsa, ← hEpa, invE_self]
        · rfl
      have hcont_left : ContinuousOn Z' (Set.Icc 0 a) := hZ_cont.congr hZ'_left
      have hcont_right : ContinuousOn Z' (Set.Icc a b) := by
        refine ((continuousOn_invE pa).comp (hγ.mono (fun s (hs : s ∈ Set.Icc a b) => ⟨ha_nn.trans hs.1, hs.2.trans hb_le_T⟩))
          (fun s hs => Metric.mem_ball.mpr (hdist_ab s hs))).congr hZ'_right
      have hcont_all : ContinuousOn Z' (Set.Icc 0 b) := by
        have hunion : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b := (Set.Icc_union_Icc_eq_Icc ha_nn hab).symm
        rw [hunion]
        exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
      refine ⟨Z', hcont_all, by simp [Z', ha_nn, hZ0], fun s hs => ?_⟩
      by_cases hsa : s ≤ a
      · rw [hZ'_left ⟨hs.1, hsa⟩]; exact hZE s ⟨hs.1, hsa⟩
      · push Not at hsa
        rw [hZ'_right ⟨hsa.le, hs.2⟩]
        exact E_invE (hdist_ab s ⟨hsa.le, hs.2⟩)
  obtain ⟨Z, hZ_cont, hZ0, hZE⟩ := hind (N + 1) le_rfl
  have hmul : ((N + 1 : ℕ) : ℝ) * step = T := mul_div_cancel₀ T (by positivity)
  rw [hmul] at hZ_cont hZE
  exact ⟨Z, hZ_cont, hZ0, hZE⟩

/-- Event that planar BM started at `z` reaches open `O` while staying inside open `D`. -/
def ReachOpenInOpen (D O : Set ℂ) (z : ℂ) : Set Ω :=
  {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y z f t ∈ O ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∈ D}

lemma reachOpenInOpen_mono {D₁ D₂ O₁ O₂ : Set ℂ} (hD : D₁ ⊆ D₂) (hO : O₁ ⊆ O₂) (z : ℂ) :
    ReachOpenInOpen D₁ O₁ z ⊆ ReachOpenInOpen D₂ O₂ z :=
  fun _ ⟨t, ht0, htO, htD⟩ => ⟨t, ht0, hO htO, fun s hs => hD (htD s hs)⟩

lemma measurableSet_reachOpenInOpen {D O : Set ℂ} (hD : IsOpen D) (hO : IsOpen O) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ ReachOpenInOpen D O p.1} := by
  -- Characterize via rational witness `q ≥ 0` and rational stay condition on `[0, q]`!
  have hstay_meas : ∀ q : ℚ, 0 ≤ (q : ℝ) →
      MeasurableSet {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 s ∈ D} := by
    intro q hq
    by_cases hDc : Dᶜ.Nonempty
    · have heq : {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 s ∈ D} =
          ⋃ k : ℕ, ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ)),
            {p : ℂ × Ω | 1 / ((k : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) Dᶜ} := by
        ext ⟨z, f⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
        have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) Dᶜ) :=
          (Metric.continuous_infDist_pt Dᶜ).comp (continuous_Y z f)
        constructor
        · intro hD_all
          have hcomp : IsCompact ((fun s : ℝ => Metric.infDist (Y z f s) Dᶜ) '' Set.Icc 0 (q : ℝ)) :=
            isCompact_Icc.image hcont
          have hne : ((fun s : ℝ => Metric.infDist (Y z f s) Dᶜ) '' Set.Icc 0 (q : ℝ)).Nonempty :=
            ⟨_, 0, ⟨le_rfl, hq⟩, rfl⟩
          obtain ⟨y, ⟨tₘ, htₘ, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
          have hpos : 0 < Metric.infDist (Y z f tₘ) Dᶜ :=
            (hD.isClosed_compl.notMem_iff_infDist_pos hDc).mp (by simpa using hD_all tₘ htₘ)
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
          exact ⟨k, fun r hr => hk.le.trans (hmin ⟨(r : ℝ), hr, rfl⟩)⟩
        · rintro ⟨k, hk⟩ s hs
          have hge : 1 / ((k : ℝ) + 1) ≤ Metric.infDist (Y z f s) Dᶜ := by
            rcases eq_or_lt_of_le hq with hq0 | hq_pos
            · have hs0 : s = 0 := le_antisymm (hs.2.trans_eq hq0.symm) hs.1
              simpa [hs0] using hk 0 ⟨le_rfl, hq⟩
            · have hneg := le_on_Icc_of_rat hcont.neg hq_pos
                (fun r hr1 hr2 => neg_le_neg (hk r ⟨hr1, hr2⟩)) s hs
              dsimp at hneg; linarith
          have hpos : 0 < Metric.infDist (Y z f s) Dᶜ := lt_of_lt_of_le (by positivity) hge
          have hnotDc := (hD.isClosed_compl.notMem_iff_infDist_pos hDc).mpr hpos
          simpa using hnotDc
      rw [heq]
      refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
      have hm : Measurable (fun p : ℂ × Ω => Metric.infDist (Y p.1 p.2 (r : ℝ)) Dᶜ) :=
        (Metric.continuous_infDist_pt Dᶜ).measurable.comp
          (measurable_fst.add ((measurable_X_eval (r : ℝ)).comp measurable_snd))
      exact measurableSet_le measurable_const hm
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hDc
      have : {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 s ∈ D} = Set.univ := by
        ext p; simp [hDc]
      rw [this]; exact MeasurableSet.univ
  have heq : {p : ℂ × Ω | p.2 ∈ ReachOpenInOpen D O p.1} =
      ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q : ℝ)),
        {p : ℂ × Ω | Y p.1 p.2 (q : ℝ) ∈ O} ∩
        {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), Y p.1 p.2 s ∈ D} := by
    ext ⟨z, f⟩
    simp only [ReachOpenInOpen, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, ht0, htO, htD⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · exact ⟨0, le_rfl, by simpa using htO, fun s hs => htD s (by simpa using hs)⟩
      · have hopen_pre : IsOpen ((Y z f) ⁻¹' O) := hO.preimage (continuous_Y z f)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen_pre t htO
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt ht_pos (sub_lt_self t hδ_pos))
        have hq0 : 0 ≤ (q : ℝ) := (le_max_left 0 (t - δ)).trans hq1.le
        have hq_dist : dist (q : ℝ) t < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
          linarith [(le_max_right 0 (t - δ)).trans_lt hq1]
        exact ⟨q, hq0, hδ hq_dist, fun s hs => htD s ⟨hs.1, hs.2.trans hq2.le⟩⟩
    · rintro ⟨q, hq0, hqO, hqD⟩
      exact ⟨(q : ℝ), hq0, hqO, hqD⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have hmO : MeasurableSet {p : ℂ × Ω | Y p.1 p.2 (q : ℝ) ∈ O} :=
    hO.measurableSet.preimage (measurable_fst.add ((measurable_X_eval (q : ℝ)).comp measurable_snd))
  exact hmO.inter (hstay_meas q hq)

lemma reachOpenInOpen_local {D O : Set ℂ} {z : ℂ} {r : ℝ}
    (hball : Metric.ball z r ⊆ D \ O) (t₀ : ℝ≥0) (f : Ω)
    (hstay : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y z f s ∈ Metric.ball z r) :
    f ∈ ReachOpenInOpen D O z ↔ shiftMap2 t₀ f ∈ ReachOpenInOpen D O (Y z f t₀) := by
  constructor
  · rintro ⟨t, ht0, htO, htD⟩
    have ht_gt : (t₀ : ℝ) < t := by
      by_contra hle; push Not at hle
      exact (hball (hstay t ⟨ht0, hle⟩)).2 htO
    refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr ht_gt.le, ?_, fun s hs => ?_⟩
    · rw [Y_shiftMap2 t₀ f (sub_nonneg.mpr ht_gt.le), add_sub_cancel]; exact htO
    · rw [Y_shiftMap2 t₀ f hs.1]
      exact htD ((t₀ : ℝ) + s) ⟨by linarith [t₀.coe_nonneg, hs.1], by linarith [hs.2]⟩
  · rintro ⟨u, hu0, huO, huD⟩
    refine ⟨(t₀ : ℝ) + u, by linarith [t₀.coe_nonneg, hu0], ?_, fun s hs => ?_⟩
    · rw [← Y_shiftMap2 t₀ f hu0]; exact huO
    · by_cases hs0 : s ≤ (t₀ : ℝ)
      · exact (hball (hstay s ⟨hs.1, hs0⟩)).1
      · push Not at hs0
        have heq : s = (t₀ : ℝ) + (s - (t₀ : ℝ)) := by ring
        rw [heq, ← Y_shiftMap2 t₀ f (sub_nonneg.mpr hs0.le)]
        exact huD (s - (t₀ : ℝ)) ⟨sub_nonneg.mpr hs0.le, by linarith [hs.2]⟩

/-! ### 4. Grid exhaustion, uniform boundary vanishing, and single-crossing Carleman bounds -/

def gridCell (h : ℝ) (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((c.1 : ℝ) * h) (((c.1 + 1 : ℤ) : ℝ) * h) ×ˢ
  Set.Icc ((c.2 : ℝ) * h) (((c.2 + 1 : ℤ) : ℝ) * h)

def gridCellOpen (h : ℝ) (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ioo ((c.1 : ℝ) * h) (((c.1 + 1 : ℤ) : ℝ) * h) ×ˢ
  Set.Ioo ((c.2 : ℝ) * h) (((c.2 + 1 : ℤ) : ℝ) * h)

lemma isCompact_gridCell (h : ℝ) (c : ℤ × ℤ) : IsCompact (gridCell h c) :=
  isCompact_Icc.prod isCompact_Icc

lemma isOpen_image_E {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen (E '' U) := by
  rw [Metric.isOpen_iff]
  rintro w ⟨p, hpU, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p hpU
  set ρ : ℝ := min (Real.exp p.1 / 2) (Real.exp p.1 * r / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ_pos, fun z hz => ?_⟩
  have hz_half : dist z (E p) < Real.exp p.1 / 2 := (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
  have hinv_dist : dist (invE p z) p < r := by
    have h1 := dist_invE_le hz_half.le
    have h2 : dist z (E p) < Real.exp p.1 * r / 2 := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    have hexp : 0 < Real.exp p.1 := Real.exp_pos p.1
    calc dist (invE p z) p ≤ (3 / 2) * dist z (E p) / Real.exp p.1 := h1
      _ < (3 / 2) * (Real.exp p.1 * r / 2) / Real.exp p.1 := by
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 (by norm_num)) hexp
      _ = (3 / 4) * r := by field_simp [hexp.ne']; ring
      _ < r := by linarith
  exact ⟨invE p z, hr_sub (Metric.mem_ball.mpr hinv_dist), E_invE hz_half⟩

/-- Every boundary point of `U = interior (⋃ c ∈ G, gridCell h c)` belongs to a closed grid cell
`gridCell h c` with `c ∉ G`, whose open interior `gridCellOpen h c` is disjoint from `U`. -/
private lemma frontier_gridUnion_exists_compl_cell {h : ℝ} (hh : 0 < h) (G : Finset (ℤ × ℤ))
    {q' : ℝ × ℝ} (hq' : q' ∈ frontier (interior (⋃ c ∈ G, gridCell h c))) :
    ∃ c : ℤ × ℤ, c ∉ G ∧ q' ∈ gridCell h c ∧
      Disjoint (gridCellOpen h c) (interior (⋃ c' ∈ G, gridCell h c')) := by
  let K : Set (ℝ × ℝ) := ⋃ c ∈ G, gridCell h c
  let U : Set (ℝ × ℝ) := interior K
  have hq'_notU : q' ∉ U := fun hU => hq'.2 (by rwa [interior_interior])
  -- All cells near `q'` lie in the finite set `F_near` of indices within `±2` of `(⌊q'.1/h⌋, ⌊q'.2/h⌋)`
  set ix : ℤ := ⌊q'.1 / h⌋
  set iy : ℤ := ⌊q'.2 / h⌋
  let F_near : Finset (ℤ × ℤ) := Finset.Icc (ix - 2) (ix + 2) ×ˢ Finset.Icc (iy - 2) (iy + 2)
  have hcover_ball : Metric.ball q' h ⊆ ⋃ c ∈ F_near, gridCell h c := by
    intro p hp
    have hdx : |p.1 - q'.1| < h := by
      have := Metric.mem_ball.mp hp
      rw [Prod.dist_eq, Real.dist_eq] at this
      exact (le_max_left _ _).trans_lt this
    have hdy : |p.2 - q'.2| < h := by
      have := Metric.mem_ball.mp hp
      rw [Prod.dist_eq, Real.dist_eq] at this
      exact (le_max_right _ _).trans_lt this
    set cx : ℤ := ⌊p.1 / h⌋
    set cy : ℤ := ⌊p.2 / h⌋
    have hcx_mem : cx ∈ Finset.Icc (ix - 2) (ix + 2) := by
      rw [Finset.mem_Icc]
      have h1 : (ix : ℝ) ≤ q'.1 / h := Int.floor_le _
      have h2 : q'.1 / h < (ix : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (cx : ℝ) ≤ p.1 / h := Int.floor_le _
      have h4 : p.1 / h < (cx : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiv : |p.1 / h - q'.1 / h| < 1 := by
        rw [← sub_div, abs_div, abs_of_pos hh]; exact (div_lt_one hh).mpr hdx
      have hlo : ((ix - 2 : ℤ) : ℝ) < (cx : ℝ) + 1 := by push_cast; linarith [(abs_lt.mp hdiv).1]
      have hhi : (cx : ℝ) < ((ix + 2 : ℤ) : ℝ) + 1 := by push_cast; linarith [(abs_lt.mp hdiv).2]
      constructor
      · have : ix - 2 < cx + 1 := by exact_mod_cast hlo
        omega
      · have : cx < ix + 2 + 1 := by exact_mod_cast hhi
        omega
    have hcy_mem : cy ∈ Finset.Icc (iy - 2) (iy + 2) := by
      rw [Finset.mem_Icc]
      have h1 : (iy : ℝ) ≤ q'.2 / h := Int.floor_le _
      have h2 : q'.2 / h < (iy : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (cy : ℝ) ≤ p.2 / h := Int.floor_le _
      have h4 : p.2 / h < (cy : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiv : |p.2 / h - q'.2 / h| < 1 := by
        rw [← sub_div, abs_div, abs_of_pos hh]; exact (div_lt_one hh).mpr hdy
      have hlo : ((iy - 2 : ℤ) : ℝ) < (cy : ℝ) + 1 := by push_cast; linarith [(abs_lt.mp hdiv).1]
      have hhi : (cy : ℝ) < ((iy + 2 : ℤ) : ℝ) + 1 := by push_cast; linarith [(abs_lt.mp hdiv).2]
      constructor
      · have : iy - 2 < cy + 1 := by exact_mod_cast hlo
        omega
      · have : cy < iy + 2 + 1 := by exact_mod_cast hhi
        omega
    refine Set.mem_iUnion₂.mpr ⟨(cx, cy), Finset.mem_product.mpr ⟨hcx_mem, hcy_mem⟩, ?_, ?_⟩
    · refine ⟨(le_div_iff₀ hh).mp (Int.floor_le _), ?_⟩
      push_cast; exact ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)).le
    · refine ⟨(le_div_iff₀ hh).mp (Int.floor_le _), ?_⟩
      push_cast; exact ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)).le
  -- If every `c ∈ F_near \ G` failed to contain `q'`, then `q'` would have a ball inside `K`, contradicting `q' ∉ U`!
  have hex_c : ∃ c ∈ F_near, c ∉ G ∧ q' ∈ gridCell h c := by
    by_contra hall; push Not at hall
    let B_bad : Set (ℝ × ℝ) := ⋃ c ∈ F_near.filter (fun c => c ∉ G), gridCell h c
    have hB_closed : IsClosed B_bad :=
      isClosed_biUnion_finset fun c _ => (isCompact_gridCell h c).isClosed
    have hq'_notB : q' ∉ B_bad := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨c, hcF, hqc⟩
      rw [Finset.mem_filter] at hcF
      exact hall c hcF.1 hcF.2 hqc
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl q' hq'_notB
    have hball_K : Metric.ball q' (min r h) ⊆ K := by
      intro p hp
      have hp1 : p ∈ Metric.ball q' r := Metric.ball_subset_ball (min_le_left r h) hp
      have hp2 : p ∈ Metric.ball q' h := Metric.ball_subset_ball (min_le_right r h) hp
      rcases Set.mem_iUnion₂.mp (hcover_ball hp2) with ⟨c, hcF, hpc⟩
      by_cases hcG : c ∈ G
      · exact Set.mem_iUnion₂.mpr ⟨c, hcG, hpc⟩
      · exfalso
        exact hr_sub hp1 (Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hcG⟩, hpc⟩)
    have hq'_inU : q' ∈ U := mem_interior.mpr ⟨Metric.ball q' (min r h), hball_K, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hr_pos hh)⟩
    exact hq'_notU hq'_inU
  rcases hex_c with ⟨c, _, hc_notG, hq'_c⟩
  refine ⟨c, hc_notG, hq'_c, ?_⟩
  rw [Set.disjoint_left]
  intro p hp_open hpU
  have hpK : p ∈ K := interior_subset hpU
  rcases Set.mem_iUnion₂.mp hpK with ⟨c', hc'G, hpc'⟩
  have h1 : c'.1 = c.1 := by
    have hlo : (c.1 : ℝ) * h < ((c'.1 + 1 : ℤ) : ℝ) * h := hp_open.1.1.trans_le hpc'.1.2
    have hhi : (c'.1 : ℝ) * h < ((c.1 + 1 : ℤ) : ℝ) * h := hpc'.1.1.trans_lt hp_open.1.2
    have hlo' : (c.1 : ℤ) < c'.1 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlo hh.le
    have hhi' : (c'.1 : ℤ) < c.1 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hhi hh.le
    omega
  have h2 : c'.2 = c.2 := by
    have hlo : (c.2 : ℝ) * h < ((c'.2 + 1 : ℤ) : ℝ) * h := hp_open.2.1.trans_le hpc'.2.2
    have hhi : (c'.2 : ℝ) * h < ((c.2 + 1 : ℤ) : ℝ) * h := hpc'.2.1.trans_lt hp_open.2.2
    have hlo' : (c.2 : ℤ) < c'.2 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlo hh.le
    have hhi' : (c'.2 : ℤ) < c.2 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hhi hh.le
    omega
  have hceq : c' = c := Prod.ext h1 h2
  exact hc_notG (hceq ▸ hc'G)

set_option maxHeartbeats 4000000 in
/-- Uniform boundary vanishing of `u(p) = μ.real (ReachOpenInOpen (E '' U_G) O_G (E p))` on
any finite grid interior `U_G ⊆ Wt` away from `O_G` (using `exitProb_scale_decay`). -/
lemma grid_exitProb_vanish {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l h : ℝ} (hh : 0 < h)
    {Wt : Set (ℝ × ℝ)} (hWt_open : IsOpen Wt)
    (hWt_sub : Wt ⊆ Set.Ioo (0 : ℝ) l ×ˢ Set.univ) (hinj : Set.InjOn E Wt)
    (G : Finset (ℤ × ℤ)) (hG_sub : ∀ c ∈ G, gridCell h c ⊆ Wt)
    {O_G : Set ℂ} (hO_open : IsOpen O_G)
    {S_p S_q : Set (ℝ × ℝ)} {margin : ℝ} (hmargin : 0 < margin)
    (hO_disj : ∀ q' ∈ frontier (interior (⋃ c ∈ G, gridCell h c)),
      q' ∈ S_q → Disjoint (Metric.ball (E q') margin) O_G)
    (hSafe_thick : ∀ p ∈ interior (⋃ c ∈ G, gridCell h c), ∀ q' ∈ frontier (interior (⋃ c ∈ G, gridCell h c)),
      dist p q' < 1 / 4 → p ∈ S_p → q' ∈ S_q) :
    let U_G := interior (⋃ c ∈ G, gridCell h c)
    let D_G := E '' U_G
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∀ p ∈ U_G, p ∈ S_p → Metric.infDist p U_Gᶜ < η →
        (P.prod P).real (ReachOpenInOpen D_G O_G (E p)) ≤ δ := by
  intro U_G D_G δ hδ
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hscale⟩ := exitProb_scale_decay hB
  let K_G : Set (ℝ × ℝ) := ⋃ c ∈ G, gridCell h c
  have hK_comp : IsCompact K_G := G.finite_toSet.isCompact_biUnion fun c _ => isCompact_gridCell h c
  have hK_sub : K_G ⊆ Wt := Set.iUnion₂_subset hG_sub
  have hU_open : IsOpen U_G := isOpen_interior
  have hU_sub_K : U_G ⊆ K_G := interior_subset
  have hclU_sub : closure U_G ⊆ K_G := hK_comp.isClosed.closure_subset_iff.mpr hU_sub_K
  have hD_open : IsOpen D_G := isOpen_image_E hU_open
  -- Uniform distance `ρ₀ > 0` from compact `K_G` to `Wtᶜ`
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ : ∃ ρ₀ > 0, ∀ q ∈ K_G, Metric.ball q ρ₀ ⊆ Wt := by
    by_cases hWc : Wtᶜ.Nonempty
    · obtain ⟨ρ₀, hρ₀, hth⟩ := hK_comp.exists_thickening_subset_open hWt_open hK_sub
      exact ⟨ρ₀, hρ₀, fun q hq p hp => hth (Metric.mem_thickening_iff.mpr ⟨q, hq, hp⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, fun _ _ => hWc.symm ▸ Set.subset_univ _⟩
  -- Pick `M` with `(1 - c₀)^M < δ`
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (show 1 - c₀ < 1 by linarith)
  -- Pick `r₀ > 0` small enough for all `M` scales
  have h8M_pos : (0 : ℝ) < (8 : ℝ) ^ M := by positivity
  set r_cap : ℝ := min (min (1 / 4) (ρ₀ / 2)) (min (h / 2) margin)
  have hr_cap_pos : 0 < r_cap := lt_min (lt_min (by norm_num) (half_pos hρ₀_pos)) (lt_min (half_pos hh) hmargin)
  set r₀ : ℝ := r_cap / (2 * (8 : ℝ) ^ M)
  have hr₀_pos : 0 < r₀ := by positivity
  have h8Mr₀_lt : (8 : ℝ) ^ M * r₀ < r_cap := by
    dsimp only [r₀]; field_simp [h8M_pos.ne']; linarith
  set η : ℝ := min (1 / 8) (r₀ / (4 * Real.exp l))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η, hη_pos, (min_le_left _ _).trans_lt (by norm_num), fun p hpU hpSafe hinf => ?_⟩
  have hUc_ne : U_Gᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have h0 : (0, (0 : ℝ)) ∈ Wt := hK_sub (hU_sub_K (hemp.symm ▸ Set.mem_univ _))
    linarith [(hWt_sub h0).1.1]
  obtain ⟨q, hq_notU, hdist_pq⟩ := (Metric.infDist_lt_iff hUc_ne).mp hinf
  -- Find `q' ∈ frontier U_G` along segment `[p, q]` with `dist p q' ≤ dist p q < η`!
  let seg : ℝ → ℝ × ℝ := fun t => ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
  have hseg_cont : Continuous seg := by unfold seg; fun_prop
  set S_exit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∉ U_G}
  have hSe_ne : S_exit.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [seg] using hq_notU⟩
  have hSe_closed : IsClosed S_exit := isClosed_Icc.inter (hU_open.isClosed_compl.preimage hseg_cont)
  set t₀ : ℝ := sInf S_exit
  have ht₀_mem : t₀ ∈ S_exit := hSe_closed.csInf_mem hSe_ne ⟨0, fun _ (h : _ ∈ S_exit) => h.1.1⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 => by
    have h1 := ht₀_mem.2; rw [← h0] at h1; simp [seg] at h1; exact h1 hpU
  set q' : ℝ × ℝ := seg t₀
  have hq'_cl : q' ∈ closure U_G := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hseg_cont.continuousAt ε hε
    set t₁ : ℝ := max 0 (t₀ - δ' / 2)
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
    have ht₁_in : seg t₁ ∈ U_G := by
      by_contra hnot
      exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ S_exit) => h.1.1⟩ ⟨⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.1.2⟩, hnot⟩) ht₁_lt
    have hdt : dist t₁ t₀ < δ' := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
      linarith [le_max_right (0 : ℝ) (t₀ - δ' / 2)]
    exact ⟨seg t₁, ht₁_in, by rw [dist_comm]; exact hδ' hdt⟩
  have hq'_front : q' ∈ frontier U_G := ⟨hq'_cl, by rw [hU_open.interior_eq]; exact ht₀_mem.2⟩
  have hdist_pq' : dist p q' < η := by
    have hle : dist p q' ≤ dist p q := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : p.1 - q'.1 = t₀ * (p.1 - q.1) := by dsimp [q', seg]; ring
      have h2 : p.2 - q'.2 = t₀ * (p.2 - q.2) := by dsimp [q', seg]; ring
      rw [h1, h2, abs_mul, abs_mul, abs_of_pos ht₀_pos]
      refine max_le ?_ ?_
      · exact (mul_le_of_le_one_left (abs_nonneg _) ht₀_mem.1.2).trans (le_max_left _ _)
      · exact (mul_le_of_le_one_left (abs_nonneg _) ht₀_mem.1.2).trans (le_max_right _ _)
    exact hle.trans_lt hdist_pq
  have hq'_K : q' ∈ K_G := hclU_sub hq'_cl
  have hq'_W : q' ∈ Wt := hK_sub hq'_K
  have hq'_x : 0 < q'.1 ∧ q'.1 < l := (hWt_sub hq'_W).1
  have hp_x : 0 < p.1 ∧ p.1 < l := (hWt_sub (hK_sub (hU_sub_K hpU))).1
  have hq'_Safe : q' ∈ S_q :=
    hSafe_thick p hpU q' hq'_front (hdist_pq'.trans ((min_le_left _ _).trans_lt (by norm_num))) hpSafe
  have hdisj_OG : Disjoint (Metric.ball (E q') margin) O_G := hO_disj q' hq'_front hq'_Safe
  obtain ⟨c, hc_notG, hq'_c, hdisj_open⟩ := frontier_gridUnion_exists_compl_cell hh G hq'_front
  -- Build exterior target centers `w k = E (p_{t_k})` inside `gridCellOpen h c ∩ Wt`
  let m : ℝ × ℝ := (((c.1 : ℝ) + 1 / 2) * h, ((c.2 : ℝ) + 1 / 2) * h)
  let tk : ℕ → ℝ := fun k => 2 * ((8 : ℝ) ^ k * r₀) / (Real.exp q'.1 * h)
  let pt : ℕ → ℝ × ℝ := fun k => ((1 - tk k) * q'.1 + tk k * m.1, (1 - tk k) * q'.2 + tk k * m.2)
  let w : ℕ → ℂ := fun k => E (pt k)
  have hexp_q'_ge1 : 1 ≤ Real.exp q'.1 := Real.one_le_exp hq'_x.1.le
  have htk_bounds : ∀ k < M, 0 < tk k ∧ tk k < 1 ∧ tk k * h < min (1 / 2) ρ₀ := by
    intro k hk
    have hRk_le : (8 : ℝ) ^ k * r₀ ≤ (8 : ℝ) ^ M * r₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hr₀_pos.le
    have hRk_lt : (8 : ℝ) ^ k * r₀ < r_cap := hRk_le.trans_lt h8Mr₀_lt
    have htk_pos : 0 < tk k := by dsimp [tk]; positivity
    have htk_h : tk k * h = 2 * ((8 : ℝ) ^ k * r₀) / Real.exp q'.1 := by
      dsimp only [tk]; field_simp [hh.ne', (Real.exp_pos q'.1).ne']
    have htk_h_le : tk k * h ≤ 2 * ((8 : ℝ) ^ k * r₀) := by
      rw [htk_h]; exact div_le_self (by positivity) hexp_q'_ge1
    have hlt_min : tk k * h < min (1 / 2) ρ₀ := by
      refine lt_min ?_ ?_
      · have : (8 : ℝ) ^ k * r₀ < 1 / 4 := hRk_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        linarith
      · have : (8 : ℝ) ^ k * r₀ < ρ₀ / 2 := hRk_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        linarith
    have htk_lt1 : tk k < 1 := by
      have : (8 : ℝ) ^ k * r₀ < h / 2 := hRk_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have : tk k * h < h := by linarith
      exact (mul_lt_iff_lt_one_left hh).mp (by linarith)
    exact ⟨htk_pos, htk_lt1, hlt_min⟩
  have hdist_pt_q' : ∀ k < M, dist (pt k) q' ≤ tk k * (h / 2) := fun k hk => by
    have htk_nn : 0 ≤ tk k := (htk_bounds k hk).1.le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : (pt k).1 - q'.1 = tk k * (m.1 - q'.1) := by dsimp [pt]; ring
    have h2 : (pt k).2 - q'.2 = tk k * (m.2 - q'.2) := by dsimp [pt]; ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg htk_nn]
    have hm1 : |m.1 - q'.1| ≤ h / 2 := by
      rw [abs_le]; dsimp [m]; have := hq'_c.1; push_cast at this; constructor <;> linarith [this.1, this.2]
    have hm2 : |m.2 - q'.2| ≤ h / 2 := by
      rw [abs_le]; dsimp [m]; have := hq'_c.2; push_cast at this; constructor <;> linarith [this.1, this.2]
    exact max_le (mul_le_mul_of_nonneg_left hm1 htk_nn) (mul_le_mul_of_nonneg_left hm2 htk_nn)
  have hw_dist : ∀ k < M, dist (w k) (E q') ≤ 3 * ((8 : ℝ) ^ k * r₀) := fun k hk => by
    have hdp := hdist_pt_q' k hk
    have hdp_half : dist (pt k) q' ≤ 1 / 2 := by
      have := (htk_bounds k hk).2.2.trans_le (min_le_left _ _); linarith
    have hE := norm_E_sub_le hdp_half
    rw [← dist_eq_norm] at hE
    have hmul : 3 * Real.exp q'.1 * (tk k * (h / 2)) = 3 * ((8 : ℝ) ^ k * r₀) := by
      dsimp only [tk]; field_simp [hh.ne', (Real.exp_pos q'.1).ne']
    calc dist (w k) (E q') ≤ 3 * Real.exp q'.1 * dist (pt k) q' := hE
      _ ≤ 3 * Real.exp q'.1 * (tk k * (h / 2)) := mul_le_mul_of_nonneg_left hdp (by positivity)
      _ = 3 * ((8 : ℝ) ^ k * r₀) := hmul
  have hw_ball_disj : ∀ k < M, Disjoint (Metric.ball (w k) ((8 : ℝ) ^ k * r₀ / 4)) D_G := by
    intro k hk
    rw [Set.disjoint_left]
    rintro z hz ⟨a, haU, rfl⟩
    have htk := htk_bounds k hk
    have hdp := hdist_pt_q' k hk
    have hpt1_ge : q'.1 - 1 / 4 ≤ (pt k).1 := by
      have h1 : |(pt k).1 - q'.1| ≤ dist (pt k) q' := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have h2 : tk k * h < 1 / 2 := htk.2.2.trans_le (min_le_left _ _)
      linarith [(abs_le.mp h1).1]
    have hexp_pt : (1 / 2) * Real.exp q'.1 ≤ Real.exp (pt k).1 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 4) := by
        have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
      calc (1 / 2) * Real.exp q'.1 ≤ Real.exp (-1 / 4) * Real.exp q'.1 :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos q'.1).le
        _ = Real.exp (q'.1 - 1 / 4) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (pt k).1 := Real.exp_le_exp.mpr hpt1_ge
    have hz_lt : dist (E a) (E (pt k)) < (8 : ℝ) ^ k * r₀ / 4 := Metric.mem_ball.mp hz
    have hRk_lt : (8 : ℝ) ^ k * r₀ < 1 / 4 :=
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hr₀_pos.le).trans_lt h8Mr₀_lt).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
    have hz_half : dist (E a) (E (pt k)) < Real.exp (pt k).1 / 2 := by nlinarith
    set b : ℝ × ℝ := invE (pt k) (E a)
    have hEb : E b = E a := E_invE hz_half
    have hb_dist : dist b (pt k) < tk k * (h / 2) := by
      have h1 := dist_invE_le hz_half.le
      have htk_eq : tk k * (h / 2) = (8 : ℝ) ^ k * r₀ / Real.exp q'.1 := by
        dsimp only [tk]; field_simp [hh.ne', (Real.exp_pos q'.1).ne']
      rw [htk_eq]
      calc dist b (pt k) ≤ (3 / 2) * dist (E a) (E (pt k)) / Real.exp (pt k).1 := h1
        _ < (3 / 2) * ((8 : ℝ) ^ k * r₀ / 4) / Real.exp (pt k).1 :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hz_lt (by norm_num)) (Real.exp_pos _)
        _ ≤ (3 / 2) * ((8 : ℝ) ^ k * r₀ / 4) / ((1 / 2) * Real.exp q'.1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_pt
        _ = (3 / 4) * ((8 : ℝ) ^ k * r₀ / Real.exp q'.1) := by field_simp [(Real.exp_pos q'.1).ne']
        _ < (8 : ℝ) ^ k * r₀ / Real.exp q'.1 := by
            have : 0 < (8 : ℝ) ^ k * r₀ / Real.exp q'.1 := by positivity
            linarith
    have hb_W : b ∈ Wt := by
      apply hρ₀_sub q' hq'_K
      rw [Metric.mem_ball]
      calc dist b q' ≤ dist b (pt k) + dist (pt k) q' := dist_triangle b (pt k) q'
        _ < tk k * (h / 2) + tk k * (h / 2) := add_lt_add_of_lt_of_le hb_dist hdp
        _ = tk k * h := by ring
        _ < ρ₀ := htk.2.2.trans_le (min_le_right _ _)
    have hb_open : b ∈ gridCellOpen h c := by
      have hb1 : |b.1 - (pt k).1| < tk k * (h / 2) := by
        have := hb_dist; rw [Prod.dist_eq, Real.dist_eq] at this; exact (le_max_left _ _).trans_lt this
      have hb2 : |b.2 - (pt k).2| < tk k * (h / 2) := by
        have := hb_dist; rw [Prod.dist_eq, Real.dist_eq] at this; exact (le_max_right _ _).trans_lt this
      have h1mt : 0 ≤ 1 - tk k := by linarith [htk.2.1]
      have hc1 := hq'_c.1; have hc2 := hq'_c.2
      push_cast at hc1 hc2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hlo : (c.1 : ℝ) * h + tk k * (h / 2) ≤ (pt k).1 := by
          dsimp [pt, m]; nlinarith [hc1.1, h1mt]
        linarith [(abs_lt.mp hb1).1]
      · push_cast
        have hhi : (pt k).1 ≤ ((c.1 : ℝ) + 1) * h - tk k * (h / 2) := by
          dsimp [pt, m]; nlinarith [hc1.2, h1mt]
        linarith [(abs_lt.mp hb1).2]
      · have hlo : (c.2 : ℝ) * h + tk k * (h / 2) ≤ (pt k).2 := by
          dsimp [pt, m]; nlinarith [hc2.1, h1mt]
        linarith [(abs_lt.mp hb2).1]
      · push_cast
        have hhi : (pt k).2 ≤ ((c.2 : ℝ) + 1) * h - tk k * (h / 2) := by
          dsimp [pt, m]; nlinarith [hc2.2, h1mt]
        linarith [(abs_lt.mp hb2).2]
    have ha_W : a ∈ Wt := hK_sub (hU_sub_K haU)
    have hba : b = a := hinj hb_W ha_W hEb
    exact Set.disjoint_left.mp hdisj_open hb_open (hba ▸ haU)
  -- Apply `exitProb_scale_decay` at `E q'`!
  have hEp_ball : E p ∈ Metric.ball (E q') r₀ := by
    rw [Metric.mem_ball]
    have hdp_half : dist p q' ≤ 1 / 2 := (hdist_pq'.le).trans ((min_le_left _ _).trans (by norm_num))
    have hE := norm_E_sub_le hdp_half
    rw [← dist_eq_norm] at hE
    have hη_r0 : η ≤ r₀ / (4 * Real.exp l) := min_le_right _ _
    have hexp_le : Real.exp q'.1 ≤ Real.exp l := Real.exp_le_exp.mpr hq'_x.2.le
    calc dist (E p) (E q') ≤ 3 * Real.exp q'.1 * dist p q' := hE
      _ < 3 * Real.exp l * η := by
          calc 3 * Real.exp q'.1 * dist p q' ≤ 3 * Real.exp l * dist p q' :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) dist_nonneg
            _ < 3 * Real.exp l * η := mul_lt_mul_of_pos_left hdist_pq' (by positivity)
      _ ≤ 3 * Real.exp l * (r₀ / (4 * Real.exp l)) := mul_le_mul_of_nonneg_left hη_r0 (by positivity)
      _ = (3 / 4) * r₀ := by field_simp [(Real.exp_pos l).ne']
      _ < r₀ := by linarith
  have hball_disj_O : Disjoint (Metric.ball (E q') ((8 : ℝ) ^ M * r₀)) O_G :=
    hdisj_OG.mono_left (Metric.ball_subset_ball (h8Mr₀_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hdec := hscale M (E q') r₀ hr₀_pos w hw_dist (ReachOpenInOpen D_G O_G)
    ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hD_open hO_open))
    (fun k hk z _ f hhit hstay hfEv => by
      rcases hfEv with ⟨t, ht0, htO, htD⟩
      have h7_le : 7 * ((8 : ℝ) ^ k * r₀) ≤ (8 : ℝ) ^ M * r₀ := by
        have h1 : (8 : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)
        rw [pow_succ] at h1; nlinarith
      have ht_gt : ((8 : ℝ) ^ k * r₀) ^ 2 < t := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hball_disj_O (Metric.mem_ball.mpr ((hstay t ⟨ht0, hle⟩).trans_le h7_le)) htO
      have hmemD : Y z f (((8 : ℝ) ^ k * r₀) ^ 2) ∈ D_G := htD _ ⟨sq_nonneg _, ht_gt.le⟩
      have hmemB : Y z f (((8 : ℝ) ^ k * r₀) ^ 2) ∈ Metric.ball (w k) ((8 : ℝ) ^ k * r₀ / 4) := by
        simpa [Y, Metric.mem_ball, dist_eq_norm] using hhit
      exact Set.disjoint_left.mp (hw_ball_disj k hk) hmemB hmemD)
    (fun z _ t₀ f hstay hfEv => by
      rcases hfEv with ⟨t, ht0, htO, htD⟩
      have ht_gt : (t₀ : ℝ) < t := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hball_disj_O (Metric.mem_ball.mpr (hstay t ⟨ht0, hle⟩)) htO
      refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr ht_gt.le, ?_, fun s hs => ?_⟩
      · have hsh := Y_shiftMap2 (z := z) t₀ f (sub_nonneg.mpr ht_gt.le)
        dsimp only [Y] at hsh ⊢; rw [hsh, add_sub_cancel]; exact htO
      · have hsh := Y_shiftMap2 (z := z) t₀ f hs.1
        dsimp only [Y] at hsh ⊢; rw [hsh]; exact htD _ ⟨by linarith [t₀.coe_nonneg, hs.1], by linarith [hs.2]⟩)
    (E p) hEp_ball
  exact hdec.trans hM.le

/-- Nested monotone dyadic grid exhaustion of any open strip component `Wt`. -/
def gridExhaust (Wt : Set (ℝ × ℝ)) (N : ℕ) : Finset (ℤ × ℤ) :=
  let h : ℝ := (2 : ℝ)⁻¹ ^ N
  let M : ℤ := (N : ℤ) * (2 : ℤ) ^ N
  haveI : DecidablePred (fun c : ℤ × ℤ => gridCell h c ⊆ Wt) := Classical.decPred _
  (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).filter (fun c => gridCell h c ⊆ Wt)

lemma gridExhaust_mono {Wt : Set (ℝ × ℝ)} :
    Monotone (fun N : ℕ => interior (⋃ c ∈ gridExhaust Wt N, gridCell ((2 : ℝ)⁻¹ ^ N) c)) := by
  classical
  refine monotone_nat_of_le_succ fun N => interior_mono ?_
  intro p hp
  rcases Set.mem_iUnion₂.mp hp with ⟨c, hc, hpc⟩
  rw [gridExhaust, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
  set hN : ℝ := (2 : ℝ)⁻¹ ^ N
  set hN1 : ℝ := (2 : ℝ)⁻¹ ^ (N + 1)
  have hh_eq : hN = 2 * hN1 := by dsimp [hN, hN1]; rw [pow_succ]; ring
  have hhalf_x : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧
      ((2 * c.1 + a : ℤ) : ℝ) * hN1 ≤ p.1 ∧ p.1 ≤ ((2 * c.1 + a + 1 : ℤ) : ℝ) * hN1 := by
    rcases le_or_gt p.1 (((2 * c.1 + 1 : ℤ) : ℝ) * hN1) with hle | hgt
    · refine ⟨0, Or.inl rfl, ?_, by simpa using hle⟩
      have := hpc.1.1; rw [hh_eq] at this; push_cast at this ⊢; linarith
    · refine ⟨1, Or.inr rfl, hgt.le, ?_⟩
      have := hpc.1.2; rw [hh_eq] at this; push_cast at this ⊢; linarith
  have hhalf_y : ∃ b : ℤ, (b = 0 ∨ b = 1) ∧
      ((2 * c.2 + b : ℤ) : ℝ) * hN1 ≤ p.2 ∧ p.2 ≤ ((2 * c.2 + b + 1 : ℤ) : ℝ) * hN1 := by
    rcases le_or_gt p.2 (((2 * c.2 + 1 : ℤ) : ℝ) * hN1) with hle | hgt
    · refine ⟨0, Or.inl rfl, ?_, by simpa using hle⟩
      have := hpc.2.1; rw [hh_eq] at this; push_cast at this ⊢; linarith
    · refine ⟨1, Or.inr rfl, hgt.le, ?_⟩
      have := hpc.2.2; rw [hh_eq] at this; push_cast at this ⊢; linarith
  rcases hhalf_x with ⟨a, ha, hax1, hax2⟩
  rcases hhalf_y with ⟨b, hb, hby1, hby2⟩
  set c' : ℤ × ℤ := (2 * c.1 + a, 2 * c.2 + b)
  have hsub_cell : gridCell hN1 c' ⊆ gridCell hN c := by
    rintro q ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩
    dsimp only [c'] at hqx1 hqx2 hqy1 hqy2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [hh_eq] <;> push_cast at hqx1 hqx2 hqy1 hqy2 ⊢ <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> push_cast at hqx1 hqx2 hqy1 hqy2 <;> linarith
  have hc'_mem : c' ∈ gridExhaust Wt (N + 1) := by
    rw [gridExhaust, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hpow_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ N := one_le_pow₀ (by norm_num)
    have hM_eq : ((N + 1 : ℕ) : ℤ) * (2 : ℤ) ^ (N + 1) = 2 * ((N : ℤ) * (2 : ℤ) ^ N) + 2 * (2 : ℤ) ^ N := by
      push_cast; rw [pow_succ]; ring
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsub_cell.trans hc.2⟩ <;> dsimp only [c'] <;> rw [hM_eq] <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith [hc.1.1.1, hc.1.1.2, hc.1.2.1, hc.1.2.2]
  exact Set.mem_iUnion₂.mpr ⟨c', hc'_mem, ⟨hax1, hax2⟩, ⟨hby1, hby2⟩⟩

lemma compact_subset_gridExhaust {Wt : Set (ℝ × ℝ)} (hWt_open : IsOpen Wt)
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_sub : K ⊆ Wt) :
    ∃ N : ℕ, K ⊆ interior (⋃ c ∈ gridExhaust Wt N, gridCell ((2 : ℝ)⁻¹ ^ N) c) := by
  classical
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r > 0, ∀ p ∈ K, Metric.ball p r ⊆ Wt := by
    by_cases hWc : Wtᶜ.Nonempty
    · obtain ⟨r, hr, hth⟩ := hK_comp.exists_thickening_subset_open hWt_open hK_sub
      exact ⟨r, hr, fun p hp q hq => hth (Metric.mem_thickening_iff.mpr ⟨p, hp, hq⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, fun _ _ => hWc.symm ▸ Set.subset_univ _⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ))).mp hK_comp.isBounded
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (div_pos hr_pos (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max R 0 + 3)
  set N : ℕ := max N₁ N₂
  set h : ℝ := (2 : ℝ)⁻¹ ^ N
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have h2h_lt : 2 * h < r := by
    have h1 : h ≤ (2 : ℝ)⁻¹ ^ N₁ := pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (h1.trans_lt hN₁)]
  have hh_le1 : h ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  refine ⟨N, fun p hpK => mem_interior.mpr ⟨Metric.ball p (h / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hh_pos)⟩⟩
  intro q hq
  set cx : ℤ := ⌊q.1 / h⌋
  set cy : ℤ := ⌊q.2 / h⌋
  have hq_cell : q ∈ gridCell h (cx, cy) := by
    refine ⟨⟨(le_div_iff₀ hh_pos).mp (Int.floor_le _), ?_⟩, ⟨(le_div_iff₀ hh_pos).mp (Int.floor_le _), ?_⟩⟩
    · push_cast; exact ((div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)).le
    · push_cast; exact ((div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)).le
  have hcell_sub : gridCell h (cx, cy) ⊆ Wt := fun w hw => by
    apply hr_sub p hpK
    rw [Metric.mem_ball]
    have hdwq : dist w q ≤ h := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [abs_le]; have h1 := hw.1; have h2 := hq_cell.1; dsimp only at h1 h2; push_cast at h1 h2; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [abs_le]; have h1 := hw.2; have h2 := hq_cell.2; dsimp only at h1 h2; push_cast at h1 h2; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hdqp : dist q p < h / 2 := Metric.mem_ball.mp hq
    calc dist w p ≤ dist w q + dist q p := dist_triangle w q p
      _ < h + h / 2 := add_lt_add_of_le_of_lt hdwq hdqp
      _ < r := by linarith
  have hp_norm : |p.1| ≤ R ∧ |p.2| ≤ R := by
    have := Metric.mem_closedBall.mp (hR hpK)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at this
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  have hq_bd : |q.1| ≤ max R 0 + 1 ∧ |q.2| ≤ max R 0 + 1 := by
    have hd := Metric.mem_ball.mp hq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have h1 := (le_max_left _ _).trans_lt hd
    have h2 := (le_max_right _ _).trans_lt hd
    constructor
    · rw [abs_le]; constructor <;> linarith [(abs_le.mp hp_norm.1).1, (abs_le.mp hp_norm.1).2,
        (abs_lt.mp h1).1, (abs_lt.mp h1).2, le_max_left R 0]
    · rw [abs_le]; constructor <;> linarith [(abs_le.mp hp_norm.2).1, (abs_le.mp hp_norm.2).2,
        (abs_lt.mp h2).1, (abs_lt.mp h2).2, le_max_left R 0]
  have hM_ge : (max R 0 + 2) / h ≤ ((N : ℤ) * (2 : ℤ) ^ N : ℝ) := by
    have hN_ge : max R 0 + 3 < (N : ℝ) := hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)
    have hinv : (h)⁻¹ = (2 : ℝ) ^ N := by dsimp [h]; rw [inv_pow, inv_inv]
    rw [div_eq_mul_inv, hinv]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc_mem : (cx, cy) ∈ gridExhaust Wt N := by
    rw [gridExhaust, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hcx_le : (cx : ℝ) ≤ ((N : ℤ) * (2 : ℤ) ^ N : ℝ) := by
      calc (cx : ℝ) ≤ q.1 / h := Int.floor_le _
        _ ≤ (max R 0 + 1) / h := div_le_div_of_nonneg_right (abs_le.mp hq_bd.1).2 hh_pos.le
        _ ≤ (max R 0 + 2) / h := div_le_div_of_nonneg_right (by linarith) hh_pos.le
        _ ≤ _ := hM_ge
    have hcx_ge : -((N : ℤ) * (2 : ℤ) ^ N : ℝ) ≤ (cx : ℝ) := by
      have h1 : -((max R 0 + 1) / h) - 1 < (cx : ℝ) := by
        have := Int.lt_floor_add_one (q.1 / h)
        have h2 : -(max R 0 + 1) / h ≤ q.1 / h := div_le_div_of_nonneg_right (abs_le.mp hq_bd.1).1 hh_pos.le
        linarith [show -(max R 0 + 1) / h = -((max R 0 + 1) / h) by ring]
      have h2 : (1 : ℝ) ≤ 1 / h := (one_le_div hh_pos).mpr hh_le1
      have h3 : (max R 0 + 1) / h + 1 ≤ (max R 0 + 2) / h := by
        rw [show (max R 0 + 2) / h = (max R 0 + 1) / h + 1 / h by ring]; linarith
      calc -((N : ℤ) * (2 : ℤ) ^ N : ℝ) ≤ -((max R 0 + 2) / h) := neg_le_neg hM_ge
        _ ≤ -((max R 0 + 1) / h + 1) := neg_le_neg h3
        _ ≤ (cx : ℝ) := by linarith
    have hcy_le : (cy : ℝ) ≤ ((N : ℤ) * (2 : ℤ) ^ N : ℝ) := by
      calc (cy : ℝ) ≤ q.2 / h := Int.floor_le _
        _ ≤ (max R 0 + 1) / h := div_le_div_of_nonneg_right (abs_le.mp hq_bd.2).2 hh_pos.le
        _ ≤ (max R 0 + 2) / h := div_le_div_of_nonneg_right (by linarith) hh_pos.le
        _ ≤ _ := hM_ge
    have hcy_ge : -((N : ℤ) * (2 : ℤ) ^ N : ℝ) ≤ (cy : ℝ) := by
      have h1 : -((max R 0 + 1) / h) - 1 < (cy : ℝ) := by
        have := Int.lt_floor_add_one (q.2 / h)
        have h2 : -(max R 0 + 1) / h ≤ q.2 / h := div_le_div_of_nonneg_right (abs_le.mp hq_bd.2).1 hh_pos.le
        linarith [show -(max R 0 + 1) / h = -((max R 0 + 1) / h) by ring]
      have h2 : (1 : ℝ) ≤ 1 / h := (one_le_div hh_pos).mpr hh_le1
      have h3 : (max R 0 + 1) / h + 1 ≤ (max R 0 + 2) / h := by
        rw [show (max R 0 + 2) / h = (max R 0 + 1) / h + 1 / h by ring]; linarith
      calc -((N : ℤ) * (2 : ℤ) ^ N : ℝ) ≤ -((max R 0 + 2) / h) := neg_le_neg hM_ge
        _ ≤ -((max R 0 + 1) / h + 1) := neg_le_neg h3
        _ ≤ (cy : ℝ) := by linarith
    refine ⟨⟨⟨by exact_mod_cast hcx_ge, by exact_mod_cast hcx_le⟩,
      ⟨by exact_mod_cast hcy_ge, by exact_mod_cast hcy_le⟩⟩, hcell_sub⟩
  exact Set.mem_iUnion₂.mpr ⟨(cx, cy), hc_mem, hq_cell⟩


end

end Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus
