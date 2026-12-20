import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace Hpt18mVariationKeyAux

open Polynomial

private lemma poly_continuous (P : ℝ[X]) : Continuous (fun z : ℝ => P.eval z) :=
  continuous_iff_continuousAt.mpr fun z => (Polynomial.hasDerivAt P z).continuousAt

private noncomputable def aR (P : ℝ[X]) (x : ℝ) (i : ℕ) : ℝ :=
  (derivative^[i] P).eval x

private noncomputable def VR (P : ℝ[X]) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.range P.natDegree).filter (fun i =>
    ∃ j : ℕ, i < j ∧ j ≤ P.natDegree ∧ aR P x i * aR P x j < 0 ∧
      ∀ k : ℕ, i < k → k < j → aR P x k = 0)).card

private noncomputable def HR (P : ℝ[X]) (x : ℝ) : ℕ := by
  classical
  exact 2 * VR P x + if P.eval x = 0 then 1 else 0

private lemma derivative_ne_zero_and_natDegree {P : ℝ[X]} {k : ℕ} (hdeg : P.natDegree = k + 1) :
    derivative P ≠ 0 ∧ (derivative P).natDegree = k := by
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hcoeff : (derivative P).coeff k ≠ 0 := by
    rw [coeff_derivative, ← hdeg]
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hnat : ((k : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero hlc hnat
  have hne : derivative P ≠ 0 := fun h0 => hcoeff (by rw [h0, coeff_zero])
  have hle : (derivative P).natDegree ≤ k := by
    have := natDegree_derivative_le P
    omega
  have hge : k ≤ (derivative P).natDegree := le_natDegree_of_ne_zero hcoeff
  exact ⟨hne, le_antisymm hle hge⟩

private lemma aR_top_ne_zero : ∀ (d : ℕ) (P : ℝ[X]), P ≠ 0 → P.natDegree = d → ∀ x : ℝ, aR P x d ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro P hP0 hdeg x
    have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hC, h, map_zero])
    have hev : aR P x 0 = P.coeff 0 := by
      simp only [aR, Function.iterate_zero, id_eq]
      conv_lhs => rw [hC]
      exact eval_C
    rw [hev]
    exact hc0
  | succ k ih =>
    intro P _ hdeg x
    rcases derivative_ne_zero_and_natDegree hdeg with ⟨hdne, hddeg⟩
    have hrec : aR P x (k + 1) = aR (derivative P) x k := by
      simp [aR, Function.iterate_succ_apply]
    rw [hrec]
    exact ih (derivative P) hdne hddeg x

private noncomputable def firstNZIdx (P : ℝ[X]) (hP : P ≠ 0) (x : ℝ) : ℕ := by
  classical
  exact Nat.find (⟨P.natDegree, le_rfl, aR_top_ne_zero P.natDegree P hP rfl x⟩ :
    ∃ m, m ≤ P.natDegree ∧ aR P x m ≠ 0)

private noncomputable def firstNZVal (P : ℝ[X]) (hP : P ≠ 0) (x : ℝ) : ℝ :=
  aR P x (firstNZIdx P hP x)

private lemma firstNZ_spec {P : ℝ[X]} (hP : P ≠ 0) (x : ℝ) :
    firstNZIdx P hP x ≤ P.natDegree ∧
    firstNZVal P hP x ≠ 0 ∧
    ∀ m < firstNZIdx P hP x, aR P x m = 0 := by
  classical
  have hex : ∃ m, m ≤ P.natDegree ∧ aR P x m ≠ 0 :=
    ⟨P.natDegree, le_rfl, aR_top_ne_zero P.natDegree P hP rfl x⟩
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, fun m hm => ?_⟩
  by_contra hne
  exact Nat.find_min hex hm ⟨le_trans (le_of_lt hm) hspec.1, hne⟩

private lemma firstNZVal_of_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) {x : ℝ} (hx : P.eval x ≠ 0) :
    firstNZVal P hP x = P.eval x := by
  have h0 : firstNZIdx P hP x = 0 := by
    by_contra hne
    have hpos : 0 < firstNZIdx P hP x := Nat.pos_of_ne_zero hne
    have := (firstNZ_spec hP x).2.2 0 hpos
    simp [aR] at this
    exact hx this
  simp [firstNZVal, h0, aR]

private lemma firstNZVal_of_eval_eq_zero {P : ℝ[X]} {k : ℕ} (hP : P ≠ 0) (hdeg : P.natDegree = k + 1)
    {x : ℝ} (hx : P.eval x = 0) :
    firstNZVal P hP x = firstNZVal (derivative P) (derivative_ne_zero_and_natDegree hdeg).1 x := by
  have hd := derivative_ne_zero_and_natDegree hdeg
  have hPspec := firstNZ_spec hP x
  have hDspec := firstNZ_spec hd.1 x
  have hpos : 0 < firstNZIdx P hP x := by
    by_contra h0
    have hz : firstNZIdx P hP x = 0 := by omega
    have := hPspec.2.1
    simp [firstNZVal, hz, aR, hx] at this
  have hidx_eq : firstNZIdx P hP x = firstNZIdx (derivative P) hd.1 x + 1 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have h0 := hPspec.2.2 (firstNZIdx (derivative P) hd.1 x + 1) hgt
      simp only [aR, Function.iterate_succ_apply] at h0
      exact hDspec.2.1 h0
    · by_contra hlt
      push Not at hlt
      have h0 := hDspec.2.2 (firstNZIdx P hP x - 1) (by omega)
      have hrec : aR (derivative P) x (firstNZIdx P hP x - 1) = aR P x (firstNZIdx P hP x) := by
        have : firstNZIdx P hP x - 1 + 1 = firstNZIdx P hP x := by omega
        rw [← this]
        simp [aR, Function.iterate_succ_apply]
      rw [hrec] at h0
      exact hPspec.2.1 h0
  simp only [firstNZVal, hidx_eq, aR, Function.iterate_succ_apply]

private lemma VR_succ_eq {P : ℝ[X]} {k : ℕ} (hdeg : P.natDegree = k + 1) (x : ℝ) :
    VR P x = VR (derivative P) x +
      if P.eval x * firstNZVal (derivative P) (derivative_ne_zero_and_natDegree hdeg).1 x < 0 then 1 else 0 := by
  classical
  have hd := derivative_ne_zero_and_natDegree hdeg
  let predP : ℕ → Prop := fun i =>
    ∃ j : ℕ, i < j ∧ j ≤ k + 1 ∧ aR P x i * aR P x j < 0 ∧ ∀ m : ℕ, i < m → m < j → aR P x m = 0
  let predD : ℕ → Prop := fun i =>
    ∃ j : ℕ, i < j ∧ j ≤ k ∧ aR (derivative P) x i * aR (derivative P) x j < 0 ∧
      ∀ m : ℕ, i < m → m < j → aR (derivative P) x m = 0
  have hVP : VR P x = ((Finset.range (k + 1)).filter predP).card := by
    simp [VR, hdeg, predP]
  have hVD : VR (derivative P) x = ((Finset.range k).filter predD).card := by
    simp [VR, hd.2, predD]
  have hrec : ∀ m, aR P x (m + 1) = aR (derivative P) x m := fun m => by
    simp [aR, Function.iterate_succ_apply]
  have hshift : ∀ i, predP (i + 1) ↔ predD i := by
    intro i
    constructor
    · rintro ⟨j, hij, hjk, hneg, hzero⟩
      refine ⟨j - 1, by omega, by omega, ?_, ?_⟩
      · have hj1 : j - 1 + 1 = j := by omega
        rw [← hrec i, ← hrec (j - 1), hj1]
        exact hneg
      · intro m him hmj
        rw [← hrec m]
        exact hzero (m + 1) (by omega) (by omega)
    · rintro ⟨j, hij, hjk, hneg, hzero⟩
      refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
      · rw [hrec i, hrec j]; exact hneg
      · intro m him hmj
        have hm1 : m - 1 + 1 = m := by omega
        rw [← hm1, hrec (m - 1)]
        exact hzero (m - 1) (by omega) (by omega)
  have hzero_iff : predP 0 ↔ P.eval x * firstNZVal (derivative P) hd.1 x < 0 := by
    have hDspec := firstNZ_spec hd.1 x
    let m₀ := firstNZIdx (derivative P) hd.1 x
    constructor
    · rintro ⟨j, hj0, hjk, hneg, hzero⟩
      have hj_eq : j = m₀ + 1 := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have h0 := hzero (m₀ + 1) (by omega) hgt
          rw [hrec m₀] at h0
          exact hDspec.2.1 h0
        · by_contra hlt
          push Not at hlt
          have h0 := hDspec.2.2 (j - 1) (by omega)
          have hj1 : j - 1 + 1 = j := by omega
          rw [← hrec (j - 1), hj1] at h0
          rw [h0, mul_zero] at hneg
          exact lt_irrefl 0 hneg
      rw [hj_eq, hrec m₀] at hneg
      simpa [aR, firstNZVal, m₀] using hneg
    · intro hneg
      refine ⟨m₀ + 1, by omega, by omega, ?_, ?_⟩
      · rw [hrec m₀]; simpa [aR, firstNZVal, m₀] using hneg
      · intro m hm0 hmm
        have hm1 : m - 1 + 1 = m := by omega
        rw [← hm1, hrec (m - 1)]
        exact hDspec.2.2 (m - 1) (by omega)
  -- Split Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1))
  have hrange : Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hn
      cases n with
      | zero => left; rfl
      | succ n' => right; exact ⟨n', by omega, rfl⟩
    · rintro (rfl | ⟨n', hn', rfl⟩) <;> omega
  have hnot0 : 0 ∉ ((Finset.range k).image (· + 1)).filter predP := by simp
  have himg_filt : (((Finset.range k).image (· + 1)).filter predP).card =
      ((Finset.range k).filter predD).card := by
    have heq : ((Finset.range k).image (· + 1)).filter predP =
        ((Finset.range k).filter predD).image (· + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hP'⟩
        exact ⟨i, ⟨hi, (hshift i).mp hP'⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hD'⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, (hshift i).mpr hD'⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
  rw [hVP, hVD, hrange, Finset.filter_insert]
  by_cases h0 : predP 0
  · have h0' : P.eval x * firstNZVal (derivative P) hd.1 x < 0 := hzero_iff.mp h0
    simp only [h0, h0', ↓reduceIte]
    rw [Finset.card_insert_of_notMem hnot0, himg_filt]
  · have h0' : ¬ (P.eval x * firstNZVal (derivative P) hd.1 x < 0) := fun h => h0 (hzero_iff.mpr h)
    simp only [h0, h0', ↓reduceIte, add_zero]
    exact himg_filt

private lemma local_variation_props : ∀ (d : ℕ) (P : ℝ[X]) (hP : P ≠ 0), P.natDegree = d →
    ∀ r : ℝ, ∃ δ > 0,
      (∀ x, r - δ < x → x < r → P.eval x ≠ 0 ∧ VR P r ≤ VR P x ∧ (P.eval r = 0 → VR P r + 1 ≤ VR P x)) ∧
      (∀ y, r < y → y < r + δ → P.eval y * firstNZVal P hP r > 0 ∧ VR P y = VR P r) := by
  intro d
  induction d with
  | zero =>
    intro P hP hdeg r
    have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hC, h, map_zero])
    have hev : ∀ z : ℝ, P.eval z = P.coeff 0 := fun z => by
      conv_lhs => rw [hC]
      exact eval_C
    refine ⟨1, by positivity, ?_, ?_⟩
    · intro x _ _
      refine ⟨by rw [hev]; exact hc0, by simp [VR, hdeg], fun h => ?_⟩
      rw [hev] at h
      exact False.elim (hc0 h)
    · intro y _ _
      have hfnz : firstNZVal P hP r = P.coeff 0 := by
        rw [firstNZVal_of_eval_ne_zero hP (by rw [hev]; exact hc0), hev]
      refine ⟨?_, by simp [VR, hdeg]⟩
      rw [hev, hfnz]
      exact mul_self_pos.mpr hc0
  | succ k ih =>
    intro P hP hdeg r
    have hd := derivative_ne_zero_and_natDegree hdeg
    rcases ih (derivative P) hd.1 hd.2 r with ⟨δ₁, hδ₁_pos, hDleft, hDright⟩
    -- Obtain continuity radius δ₂ > 0 when P.eval r ≠ 0
    have hcont : ∃ δ₂ > 0, P.eval r ≠ 0 → ∀ z, |z - r| < δ₂ → P.eval z * P.eval r > 0 := by
      by_cases hr0 : P.eval r = 0
      · exact ⟨1, by positivity, fun h => False.elim (h hr0)⟩
      · have hpos : 0 < P.eval r * P.eval r := mul_self_pos.mpr hr0
        have hcont_f : Continuous (fun z => P.eval z * P.eval r) := (poly_continuous P).mul continuous_const
        have hnhds : ∀ᶠ z in nhds r, 0 < P.eval z * P.eval r :=
          hcont_f.continuousAt.eventually (Ioi_mem_nhds hpos)
        rw [Metric.eventually_nhds_iff] at hnhds
        rcases hnhds with ⟨δ₂, hδ₂_pos, hδ₂⟩
        refine ⟨δ₂, hδ₂_pos, fun _ z hz => hδ₂ (by simpa [Real.dist_eq] using hz)⟩
    rcases hcont with ⟨δ₂, hδ₂_pos, hPcont⟩
    -- Obtain continuity radius δ₃ > 0 for P' when (derivative P).eval r ≠ 0
    have hcontD : ∃ δ₃ > 0, (derivative P).eval r ≠ 0 → ∀ z, |z - r| < δ₃ →
        (derivative P).eval z * (derivative P).eval r > 0 := by
      by_cases hdr0 : (derivative P).eval r = 0
      · exact ⟨1, by positivity, fun h => False.elim (h hdr0)⟩
      · have hpos : 0 < (derivative P).eval r * (derivative P).eval r := mul_self_pos.mpr hdr0
        have hcont_f : Continuous (fun z => (derivative P).eval z * (derivative P).eval r) :=
          (poly_continuous (derivative P)).mul continuous_const
        have hnhds : ∀ᶠ z in nhds r, 0 < (derivative P).eval z * (derivative P).eval r :=
          hcont_f.continuousAt.eventually (Ioi_mem_nhds hpos)
        rw [Metric.eventually_nhds_iff] at hnhds
        rcases hnhds with ⟨δ₃, hδ₃_pos, hδ₃⟩
        refine ⟨δ₃, hδ₃_pos, fun _ z hz => hδ₃ (by simpa [Real.dist_eq] using hz)⟩
    rcases hcontD with ⟨δ₃, hδ₃_pos, hDcont⟩
    let δ := min δ₁ (min δ₂ δ₃)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
    have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
    have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le3 : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    -- Helper: P' has constant sign on (r - δ, r)
    have hD_same_sign_left : ∀ x₁ x₂, r - δ < x₁ → x₁ < r → r - δ < x₂ → x₂ < r →
        (derivative P).eval x₁ * (derivative P).eval x₂ > 0 := by
      intro x₁ x₂ hx1l hx1r hx2l hx2r
      have hne : ∀ z ∈ Set.Icc (min x₁ x₂) (max x₁ x₂), (derivative P).eval z ≠ 0 := by
        intro z hz
        have hzl : r - δ₁ < z := by linarith [hz.1, lt_min hx1l hx2l]
        have hzr : z < r := lt_of_le_of_lt hz.2 (max_lt hx1r hx2r)
        exact (hDleft z hzl hzr).1
      by_contra hle
      push Not at hle
      have h1ne : (derivative P).eval x₁ ≠ 0 := (hDleft x₁ (by linarith) hx1r).1
      have h2ne : (derivative P).eval x₂ ≠ 0 := (hDleft x₂ (by linarith) hx2r).1
      have hlt0 : (derivative P).eval x₁ * (derivative P).eval x₂ < 0 :=
        lt_of_le_of_ne hle (mul_ne_zero h1ne h2ne)
      have h0mem : (0 : ℝ) ∈ Set.Icc (min ((derivative P).eval x₁) ((derivative P).eval x₂))
          (max ((derivative P).eval x₁) ((derivative P).eval x₂)) := by
        rcases lt_or_gt_of_ne h1ne with h1 | h1 <;> rcases lt_or_gt_of_ne h2ne with h2 | h2
        · nlinarith
        · exact ⟨le_trans (min_le_left _ _) (le_of_lt h1), le_trans (le_of_lt h2) (le_max_right _ _)⟩
        · exact ⟨le_trans (min_le_right _ _) (le_of_lt h2), le_trans (le_of_lt h1) (le_max_left _ _)⟩
        · nlinarith
      have hcontI : ContinuousOn (fun z => (derivative P).eval z) (Set.Icc (min x₁ x₂) (max x₁ x₂)) :=
        (poly_continuous (derivative P)).continuousOn
      rcases le_total x₁ x₂ with h12 | h21
      · rw [min_eq_left h12, max_eq_right h12] at hcontI hne
        rcases le_total ((derivative P).eval x₁) ((derivative P).eval x₂) with hy | hy
        · rw [min_eq_left hy, max_eq_right hy] at h0mem
          rcases intermediate_value_Icc h12 hcontI h0mem with ⟨z, hz, hz0⟩
          exact hne z hz hz0
        · rw [min_eq_right hy, max_eq_left hy] at h0mem
          rcases intermediate_value_Icc' h12 hcontI h0mem with ⟨z, hz, hz0⟩
          exact hne z hz hz0
      · rw [min_eq_right h21, max_eq_left h21] at hcontI hne
        rcases le_total ((derivative P).eval x₂) ((derivative P).eval x₁) with hy | hy
        · rw [min_eq_right hy, max_eq_left hy] at h0mem
          rcases intermediate_value_Icc h21 hcontI h0mem with ⟨z, hz, hz0⟩
          exact hne z hz hz0
        · rw [min_eq_left hy, max_eq_right hy] at h0mem
          rcases intermediate_value_Icc' h21 hcontI h0mem with ⟨z, hz, hz0⟩
          exact hne z hz hz0
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · -- Left side: x ∈ (r - δ, r)
      intro x hxl hxr
      have hDx := hDleft x (by linarith) hxr
      have hDx_ne : (derivative P).eval x ≠ 0 := hDx.1
      have hVR_x : VR P x = VR (derivative P) x + if P.eval x * (derivative P).eval x < 0 then 1 else 0 := by
        rw [VR_succ_eq hdeg x, firstNZVal_of_eval_ne_zero hd.1 hDx_ne]
      by_cases hr0 : P.eval r = 0
      · -- Case 1: P.eval r = 0 => by MVT on [x, r], P.eval x * P'.eval x < 0!
        have hmvt : ∃ c ∈ Set.Ioo x r, (derivative P).eval c = (P.eval r - P.eval x) / (r - x) :=
          exists_hasDerivAt_eq_slope (fun z => P.eval z) (fun z => (derivative P).eval z) hxr
            (poly_continuous P).continuousOn (fun z _ => Polynomial.hasDerivAt P z)
        rcases hmvt with ⟨c, ⟨hxc, hcr⟩, hslope⟩
        rw [hr0, zero_sub] at hslope
        have hPx_eq : P.eval x = -(r - x) * (derivative P).eval c := by
          have hrx : r - x ≠ 0 := by linarith
          field_simp [hrx] at hslope
          linarith
        have hsame : (derivative P).eval c * (derivative P).eval x > 0 :=
          hD_same_sign_left c x (by linarith) hcr hxl hxr
        have hneg : P.eval x * (derivative P).eval x < 0 := by
          rw [hPx_eq]
          have hrx_pos : 0 < r - x := by linarith
          nlinarith
        have hPx_ne : P.eval x ≠ 0 := fun h => by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
        have hVR_r : VR P r = VR (derivative P) r := by
          rw [VR_succ_eq hdeg r, hr0, zero_mul]
          simp
        rw [hVR_x, hVR_r]
        simp only [hneg, ↓reduceIte]
        exact ⟨hPx_ne, by omega, fun _ => by omega⟩
      · -- P.eval r ≠ 0 => P.eval x has same sign as P.eval r
        have hPx_same : P.eval x * P.eval r > 0 := hPcont hr0 x (by rw [abs_lt]; constructor <;> linarith)
        have hPx_ne : P.eval x ≠ 0 := fun h => by rw [h, zero_mul] at hPx_same; exact lt_irrefl 0 hPx_same
        refine ⟨hPx_ne, ?_, fun h => False.elim (hr0 h)⟩
        by_cases hdr0 : (derivative P).eval r = 0
        · -- Case 2: P.eval r ≠ 0, P'.eval r = 0 => V_{P'}(x) ≥ V_{P'}(r) + 1
          have hD_inc : VR (derivative P) r + 1 ≤ VR (derivative P) x := hDx.2.2 hdr0
          rw [hVR_x, VR_succ_eq hdeg r]
          split_ifs <;> omega
        · -- Case 3: P.eval r ≠ 0, P'.eval r ≠ 0 => same sign at x and r
          have hDx_same : (derivative P).eval x * (derivative P).eval r > 0 :=
            hDcont hdr0 x (by rw [abs_lt]; constructor <;> linarith)
          have hiff : (P.eval x * (derivative P).eval x < 0) ↔ (P.eval r * (derivative P).eval r < 0) := by
            have hprod : (P.eval x * (derivative P).eval x) * (P.eval r * (derivative P).eval r) > 0 := by
              have : (P.eval x * (derivative P).eval x) * (P.eval r * (derivative P).eval r) =
                  (P.eval x * P.eval r) * ((derivative P).eval x * (derivative P).eval r) := by ring
              rw [this]
              exact mul_pos hPx_same hDx_same
            constructor <;> intro h <;> nlinarith
          rw [hVR_x, VR_succ_eq hdeg r, firstNZVal_of_eval_ne_zero hd.1 hdr0]
          by_cases hneg : P.eval r * (derivative P).eval r < 0
          · have hneg' : P.eval x * (derivative P).eval x < 0 := hiff.mpr hneg
            simp only [hneg, hneg', ↓reduceIte]
            omega
          · have hneg' : ¬ (P.eval x * (derivative P).eval x < 0) := fun h => hneg (hiff.mp h)
            simp only [hneg, hneg', ↓reduceIte, add_zero]
            exact hDx.2.1
    · -- Right side: y ∈ (r, r + δ)
      intro y hrl hry
      have hDy := hDright y hrl (by linarith)
      have hDy_pos : (derivative P).eval y * firstNZVal (derivative P) hd.1 r > 0 := hDy.1
      have hDy_ne : (derivative P).eval y ≠ 0 := fun h => by
        rw [h, zero_mul] at hDy_pos; exact lt_irrefl 0 hDy_pos
      have hVR_y : VR P y = VR (derivative P) y + if P.eval y * (derivative P).eval y < 0 then 1 else 0 := by
        rw [VR_succ_eq hdeg y, firstNZVal_of_eval_ne_zero hd.1 hDy_ne]
      by_cases hr0 : P.eval r = 0
      · -- P.eval r = 0 => by MVT on [r, y], P.eval y has same sign as firstNZVal (derivative P) r
        have hmvt : ∃ c ∈ Set.Ioo r y, (derivative P).eval c = (P.eval y - P.eval r) / (y - r) :=
          exists_hasDerivAt_eq_slope (fun z => P.eval z) (fun z => (derivative P).eval z) hrl
            (poly_continuous P).continuousOn (fun z _ => Polynomial.hasDerivAt P z)
        rcases hmvt with ⟨c, ⟨hrc, hcy⟩, hslope⟩
        rw [hr0, sub_zero] at hslope
        have hPy_eq : P.eval y = (y - r) * (derivative P).eval c := by
          have hyr : y - r ≠ 0 := by linarith
          field_simp [hyr] at hslope
          linarith
        have hDc_pos : (derivative P).eval c * firstNZVal (derivative P) hd.1 r > 0 :=
          (hDright c hrc (by linarith)).1
        have hPy_fnz : P.eval y * firstNZVal (derivative P) hd.1 r > 0 := by
          rw [hPy_eq]
          have hyr_pos : 0 < y - r := by linarith
          nlinarith
        have hPy_Dy : P.eval y * (derivative P).eval y > 0 := by
          have hfnz_ne : firstNZVal (derivative P) hd.1 r ≠ 0 := (firstNZ_spec hd.1 r).2.1
          have hsq : 0 < (firstNZVal (derivative P) hd.1 r) ^ 2 := sq_pos_of_ne_zero hfnz_ne
          have hmul : (P.eval y * (derivative P).eval y) * (firstNZVal (derivative P) hd.1 r) ^ 2 =
              (P.eval y * firstNZVal (derivative P) hd.1 r) * ((derivative P).eval y * firstNZVal (derivative P) hd.1 r) := by
            ring
          have hprod_pos : 0 < (P.eval y * (derivative P).eval y) * (firstNZVal (derivative P) hd.1 r) ^ 2 := by
            rw [hmul]; exact mul_pos hPy_fnz hDy_pos
          nlinarith
        have hnot_neg : ¬ (P.eval y * (derivative P).eval y < 0) := by linarith
        refine ⟨?_, ?_⟩
        · rw [firstNZVal_of_eval_eq_zero hP hdeg hr0]; exact hPy_fnz
        · rw [hVR_y, VR_succ_eq hdeg r, hr0, zero_mul, hDy.2]
          simp [hnot_neg]
      · -- P.eval r ≠ 0 => P.eval y has same sign as P.eval r, and P'.eval y has same sign as firstNZVal P' r
        have hPy_same : P.eval y * P.eval r > 0 := hPcont hr0 y (by rw [abs_lt]; constructor <;> linarith)
        have hiff : (P.eval y * (derivative P).eval y < 0) ↔
            (P.eval r * firstNZVal (derivative P) hd.1 r < 0) := by
          have hprod : (P.eval y * (derivative P).eval y) * (P.eval r * firstNZVal (derivative P) hd.1 r) > 0 := by
            have : (P.eval y * (derivative P).eval y) * (P.eval r * firstNZVal (derivative P) hd.1 r) =
                (P.eval y * P.eval r) * ((derivative P).eval y * firstNZVal (derivative P) hd.1 r) := by ring
            rw [this]
            exact mul_pos hPy_same hDy_pos
          constructor <;> intro h <;> nlinarith
        refine ⟨?_, ?_⟩
        · rw [firstNZVal_of_eval_ne_zero hP hr0]; exact hPy_same
        · rw [hVR_y, VR_succ_eq hdeg r, hDy.2]
          by_cases hneg : P.eval r * firstNZVal (derivative P) hd.1 r < 0
          · have hneg' : P.eval y * (derivative P).eval y < 0 := hiff.mpr hneg
            simp only [hneg, hneg', ↓reduceIte]
          · have hneg' : ¬ (P.eval y * (derivative P).eval y < 0) := fun h => hneg (hiff.mp h)
            simp only [hneg, hneg', ↓reduceIte]

private lemma local_HR_props {P : ℝ[X]} (hP : P ≠ 0) (r : ℝ) :
    ∃ δ > 0,
      (∀ x, r - δ < x → x < r → HR P r ≤ HR P x ∧ (P.eval r = 0 → HR P r < HR P x)) ∧
      (∀ y, r < y → y < r + δ → HR P y ≤ HR P r ∧ (P.eval r = 0 → HR P y < HR P r)) := by
  rcases local_variation_props P.natDegree P hP rfl r with ⟨δ, hδ_pos, hleft, hright⟩
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro x hxl hxr
    rcases hleft x hxl hxr with ⟨hPx_ne, hVle, hVinc⟩
    dsimp only [HR]
    simp only [hPx_ne, ↓reduceIte, add_zero]
    by_cases hr0 : P.eval r = 0
    · have h1 := hVinc hr0
      simp only [hr0, ↓reduceIte]
      exact ⟨by omega, fun _ => by omega⟩
    · simp only [hr0, ↓reduceIte, add_zero]
      exact ⟨by omega, False.elim⟩
  · intro y hrl hry
    rcases hright y hrl hry with ⟨hPy_pos, hVeq⟩
    have hPy_ne : P.eval y ≠ 0 := fun h => by rw [h, zero_mul] at hPy_pos; exact lt_irrefl 0 hPy_pos
    dsimp only [HR]
    simp only [hPy_ne, hVeq, ↓reduceIte, add_zero]
    by_cases hr0 : P.eval r = 0
    · simp only [hr0, ↓reduceIte]
      exact ⟨by omega, fun _ => by omega⟩
    · simp only [hr0, ↓reduceIte, add_zero]
      exact ⟨le_rfl, False.elim⟩

private lemma HR_antitone {P : ℝ[X]} (hP : P ≠ 0) : Antitone (HR P) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  let S : Set ℝ := {t ∈ Set.Icc a b | HR P t ≤ HR P a}
  have haS : a ∈ S := ⟨⟨le_rfl, le_of_lt hlt⟩, le_rfl⟩
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  let c := sSup S
  have ha_le_c : a ≤ c := le_csSup hS_bdd haS
  have hc_le_b : c ≤ b := csSup_le hS_ne fun _ ht => ht.1.2
  rcases local_HR_props hP c with ⟨δ, hδ_pos, hleft, hright⟩
  have hHc_le : HR P c ≤ HR P a := by
    rcases eq_or_lt_of_le ha_le_c with heq | hac
    · rw [← heq]
    · have hlt_c : max a (c - δ) < c := max_lt hac (by linarith)
      rcases exists_lt_of_lt_csSup hS_ne hlt_c with ⟨t, htS, ht_gt⟩
      have ht_le_c : t ≤ c := le_csSup hS_bdd htS
      rcases eq_or_lt_of_le ht_le_c with rfl | htc
      · exact htS.2
      · have htl : c - δ < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
        exact le_trans (hleft t htl htc).1 htS.2
  have hc_eq_b : c = b := by
    by_contra hne
    have hcb : c < b := lt_of_le_of_ne hc_le_b hne
    let y := min b (c + δ / 2)
    have hcy : c < y := lt_min hcb (by linarith)
    have hyb : y ≤ b := min_le_left _ _
    have hyr : y < c + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hHy_le : HR P y ≤ HR P a := le_trans (hright y hcy hyr).1 hHc_le
    have hyS : y ∈ S := ⟨⟨le_trans ha_le_c (le_of_lt hcy), hyb⟩, hHy_le⟩
    have hy_le_c : y ≤ c := le_csSup hS_bdd hyS
    linarith
  rw [← hc_eq_b]
  exact hHc_le

private lemma HR_le_two_mul_deg {P : ℝ[X]} (hP : P ≠ 0) (x : ℝ) : HR P x ≤ 2 * P.natDegree := by
  classical
  dsimp only [HR, VR]
  by_cases h0 : P.eval x = 0
  · simp only [h0, ↓reduceIte]
    by_cases hd0 : P.natDegree = 0
    · have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hC, h, map_zero])
      rw [hC, eval_C] at h0
      exact False.elim (hc0 h0)
    · have hsub :
          (Finset.range P.natDegree).filter (fun i =>
            ∃ j : ℕ, i < j ∧ j ≤ P.natDegree ∧ aR P x i * aR P x j < 0 ∧
              ∀ k : ℕ, i < k → k < j → aR P x k = 0) ⊆
          (Finset.range P.natDegree).erase 0 := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiR, j, _, _, hneg, _⟩
        refine Finset.mem_erase.mpr ⟨?_, hiR⟩
        intro hi0
        subst hi0
        simp [aR, h0] at hneg
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hcard
      omega
  · simp only [h0, ↓reduceIte, add_zero]
    have hcard :
        ((Finset.range P.natDegree).filter (fun i =>
          ∃ j : ℕ, i < j ∧ j ≤ P.natDegree ∧ aR P x i * aR P x j < 0 ∧
            ∀ k : ℕ, i < k → k < j → aR P x k = 0)).card ≤
        (Finset.range P.natDegree).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_range] at hcard
    omega

private lemma HR_eq_imp_pos_iff {P : ℝ[X]} (hP : P ≠ 0) {x y : ℝ} (heq : HR P x = HR P y) :
    (0 < P.eval x) ↔ (0 < P.eval y) := by
  have hordered : ∀ a b : ℝ, a < b → HR P a = HR P b → ((0 < P.eval a) ↔ (0 < P.eval b)) := by
    intro a b hab hHab
    have hno_root : ∀ r ∈ Set.Icc a b, P.eval r ≠ 0 := by
      intro r hr hr0
      rcases local_HR_props hP r with ⟨δ, hδ_pos, hleft, hright⟩
      by_cases hrb : r < b
      · let z := min b (r + δ / 2)
        have hrz : r < z := lt_min hrb (by linarith)
        have hzb : z ≤ b := min_le_left _ _
        have hzr : z < r + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have h1 : HR P z < HR P r := (hright z hrz hzr).2 hr0
        have h2 : HR P b ≤ HR P z := HR_antitone hP hzb
        have h3 : HR P r ≤ HR P a := HR_antitone hP hr.1
        omega
      · have hreq : r = b := le_antisymm hr.2 (not_lt.mp hrb)
        subst hreq
        let z := max a (r - δ / 2)
        have haz : a ≤ z := le_max_left _ _
        have hzr : z < r := max_lt hab (by linarith)
        have hzl : r - δ < z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have h1 : HR P r < HR P z := (hleft z hzl hzr).2 hr0
        have h2 : HR P z ≤ HR P a := HR_antitone hP haz
        omega
    constructor
    · intro hpa
      by_contra hpb
      push Not at hpb
      have h0mem : (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) := ⟨hpb, le_of_lt hpa⟩
      rcases intermediate_value_Icc' (le_of_lt hab) (poly_continuous P).continuousOn h0mem with ⟨r, hr, hr0⟩
      exact hno_root r hr hr0
    · intro hpb
      by_contra hpa
      push Not at hpa
      have h0mem : (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) := ⟨hpa, le_of_lt hpb⟩
      rcases intermediate_value_Icc (le_of_lt hab) (poly_continuous P).continuousOn h0mem with ⟨r, hr, hr0⟩
      exact hno_root r hr hr0
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hordered x y hlt heq
  · exact Iff.rfl
  · exact (hordered y x hgt heq.symm).symm

private lemma variation_key_proof : (by
    classical
    exact
      ∀ P : Polynomial ℚ, P ≠ 0 →
        let d := P.natDegree
        let a := fun (x : ℚ) (i : ℕ) => (((Polynomial.derivative : Polynomial ℚ → Polynomial ℚ)^[i]) P).eval x
        let V := fun x : ℚ => ((Finset.range d).filter (fun i =>
          ∃ j : ℕ, i < j ∧ j ≤ d ∧ a x i * a x j < 0 ∧
            ∀ k : ℕ, i < k → k < j → a x k = 0)).card
        let H := fun x : ℚ => 2 * V x + (if P.eval x = 0 then 1 else 0)
        Antitone H ∧ (∀ x, H x ≤ 2*d) ∧
          ∀ x y, H x = H y → ((0 < P.eval x) ↔ (0 < P.eval y))) := by
  classical
  intro P hP d a V H
  let PR : ℝ[X] := P.map (Rat.castHom ℝ)
  have hinj : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  have hPR_ne : PR ≠ 0 := by
    intro h0
    exact hP ((Polynomial.map_eq_zero_iff hinj).mp h0)
  have hPR_deg : PR.natDegree = d := natDegree_map_eq_of_injective hinj P
  have hderiv_map : ∀ i : ℕ, derivative^[i] PR = (derivative^[i] P).map (Rat.castHom ℝ) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_map]
  have ha_cast : ∀ (x : ℚ) (i : ℕ), aR PR (x : ℝ) i = ((a x i : ℚ) : ℝ) := by
    intro x i
    dsimp only [aR, a]
    rw [hderiv_map i]
    simpa using eval_map_apply (Rat.castHom ℝ) x
  have hH_eq : ∀ x : ℚ, H x = HR PR (x : ℝ) := by
    intro x
    dsimp only [H, HR, V, VR]
    have hV_eq :
        ((Finset.range d).filter (fun i =>
          ∃ j : ℕ, i < j ∧ j ≤ d ∧ a x i * a x j < 0 ∧
            ∀ k : ℕ, i < k → k < j → a x k = 0)).card =
        ((Finset.range PR.natDegree).filter (fun i =>
          ∃ j : ℕ, i < j ∧ j ≤ PR.natDegree ∧ aR PR (x : ℝ) i * aR PR (x : ℝ) j < 0 ∧
            ∀ k : ℕ, i < k → k < j → aR PR (x : ℝ) k = 0)).card := by
      rw [hPR_deg]
      congr 1
      ext i
      simp only [Finset.mem_filter, ha_cast, ← Rat.cast_mul, Rat.cast_lt_zero, Rat.cast_eq_zero]
    have heval0 : (P.eval x = 0) ↔ (PR.eval (x : ℝ) = 0) := by
      have h0 := ha_cast x 0
      dsimp only [aR, a] at h0
      simp only [Function.iterate_zero, id_eq] at h0
      rw [h0, Rat.cast_eq_zero]
    rw [hV_eq]
    by_cases hx0 : P.eval x = 0
    · have hx0' : PR.eval (x : ℝ) = 0 := heval0.mp hx0
      simp only [hx0, hx0', ↓reduceIte]
    · have hx0' : PR.eval (x : ℝ) ≠ 0 := fun h => hx0 (heval0.mpr h)
      simp only [hx0, hx0', ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [hH_eq x, hH_eq y]
    exact HR_antitone hPR_ne (Rat.cast_le.mpr hxy)
  · intro x
    rw [hH_eq x, ← hPR_deg]
    exact HR_le_two_mul_deg hPR_ne (x : ℝ)
  · intro x y heq
    rw [hH_eq x, hH_eq y] at heq
    have hiff := HR_eq_imp_pos_iff hPR_ne heq
    have hpx : PR.eval (x : ℝ) = ((P.eval x : ℚ) : ℝ) := by
      have h0 := ha_cast x 0
      simpa [aR, a] using h0
    have hpy : PR.eval (y : ℝ) = ((P.eval y : ℚ) : ℝ) := by
      have h0 := ha_cast y 0
      simpa [aR, a] using h0
    rw [hpx, hpy, Rat.cast_pos, Rat.cast_pos] at hiff
    exact hiff

end Hpt18mVariationKeyAux

theorem Conjectures.Goldbach.Hpt18mVariationKey : (by
  classical
  exact
    ∀ P : Polynomial ℚ, P ≠ 0 →
      let d := P.natDegree
      let a := fun (x : ℚ) (i : ℕ) => (((Polynomial.derivative : Polynomial ℚ → Polynomial ℚ)^[i]) P).eval x
      let V := fun x : ℚ => ((Finset.range d).filter (fun i =>
        ∃ j : ℕ, i < j ∧ j ≤ d ∧ a x i * a x j < 0 ∧
          ∀ k : ℕ, i < k → k < j → a x k = 0)).card
      let H := fun x : ℚ => 2 * V x + (if P.eval x = 0 then 1 else 0)
      Antitone H ∧ (∀ x, H x ≤ 2*d) ∧
        ∀ x y, H x = H y → ((0 < P.eval x) ↔ (0 < P.eval y))) :=
  Hpt18mVariationKeyAux.variation_key_proof
