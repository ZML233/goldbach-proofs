import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.PerronFormula
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronTailDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronLeftDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerron.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Complex MeasureTheory

noncomputable def squarefreeRieszSum (z x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ))

theorem squarefree_perron_term (z : ℝ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0)
    (s : ℂ) :
    LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s =
      (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s := by
  rw [←squarefreeDirichletSummand_term,squarefreeDirichletSummand]
  calc
    _ = (squarefreeWeight z n:ℂ)*(Perron.f x s*(n:ℂ)^(-s)) := by ring
    _ = _ := congrArg ((squarefreeWeight z n:ℂ) * ·) (by
      simpa only [Complex.ofReal_natCast] using
        (Perron.f_mul_eq_f hx (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn) s))

theorem squarefree_perron_term_integrable (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun n => (squarefreeWeight z n:ℂ))
      ((σ:ℂ)+(t:ℂ)*I) n * Perron.f x ((σ:ℂ)+(t:ℂ)*I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [squarefree_perron_term z hx hn]
    exact (Perron.isIntegrable (div_pos hx (by exact_mod_cast Nat.pos_of_ne_zero hn))
      (by linarith : σ ≠ 0) (by linarith : σ ≠ -1)).const_mul _

theorem squarefree_perron_interchange {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      ∑' n : ℕ, VerticalIntegral' (fun s =>
        LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ := by
  let weight : ℕ → ℂ := fun n => (squarefreeWeight z n : ℂ)
  let point : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * I
  let kernel : ℝ → ℂ := fun t => Perron.f x (point t)
  let terms : ℕ → ℝ → ℂ := fun n t => LSeries.term weight (point t) n * kernel t
  have ha : LSeriesSummable weight (σ : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by
        simpa only [weight, Complex.norm_real, Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n)
      (by simpa only [Complex.ofReal_re] using hσ)
  have hnorm (n : ℕ) (t : ℝ) :
      ‖terms n t‖ = ‖LSeries.term weight (σ : ℂ) n‖ * ‖kernel t‖ := by
    have hre : (point t).re = σ := by simp [point, Complex.add_re, Complex.mul_re]
    have hterm : ‖LSeries.term weight (point t) n‖ = ‖LSeries.term weight (σ : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, hre, Complex.ofReal_re]
    change ‖LSeries.term weight (point t) n * kernel t‖ = _
    rw [norm_mul, hterm]
  have hfactor : (fun n : ℕ => ∫ t : ℝ, ‖terms n t‖) =
      fun n => ‖LSeries.term weight (σ : ℂ) n‖ * ∫ t : ℝ, ‖kernel t‖ := by
    funext n
    calc
      _ = ∫ t : ℝ, ‖LSeries.term weight (σ : ℂ) n‖ * ‖kernel t‖ :=
        integral_congr_ae (Filter.Eventually.of_forall (hnorm n))
      _ = _ := integral_const_mul _ _
  have hn : Summable (fun n : ℕ => ∫ t : ℝ, ‖terms n t‖) := by
    rw [hfactor]
    exact ha.norm.mul_right (∫ t : ℝ, ‖kernel t‖)
  have hterm_integrable (n : ℕ) : Integrable (terms n) :=
    squarefree_perron_term_integrable z hx hσ n
  have he := integral_tsum_of_summable_integral_norm hterm_integrable hn
  let scalar : ℂ := 1 / (2 * (Real.pi : ℂ) * I)
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  change scalar * (I * ∫ t : ℝ, LSeries weight (point t) * kernel t) =
    ∑' n : ℕ, scalar * (I * ∫ t : ℝ, terms n t)
  rw [tsum_mul_left, tsum_mul_left, he]
  apply congrArg (fun v : ℂ => scalar * (I * v))
  apply integral_congr_ae
  filter_upwards [] with t
  change (∑' n : ℕ, LSeries.term weight (point t) n) * kernel t =
    ∑' n : ℕ, LSeries.term weight (point t) n * kernel t
  exact tsum_mul_right.symm

theorem squarefree_perron_term_value (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) (hxn : x ≠ (n:ℝ)) :
    VerticalIntegral' (fun s =>
      LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ =
      if (n:ℝ) < x then (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [VerticalIntegral',VerticalIntegral]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : (fun s => LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) =
      (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) :=
    funext (squarefree_perron_term z hx hn)
  rw [he]
  have hc : VerticalIntegral' (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (squarefreeWeight z n:ℂ)*VerticalIntegral' (Perron.f (x/(n:ℝ))) σ := by
    simp only [VerticalIntegral',VerticalIntegral,integral_const_mul,smul_eq_mul]
    ring
  rw [hc]
  by_cases hnx : (n:ℝ) < x
  · rw [ite_eq_left hnx,Perron.formulaGtOne ((one_lt_div hn0).mpr hnx) (by linarith : 0 < σ)]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hnx]
    have hlt : x < (n:ℝ) := lt_of_le_of_ne (le_of_not_gt hnx) hxn
    have hv := Perron.formulaLtOne (div_pos hx hn0) ((div_lt_one hn0).mpr hlt)
      (by linarith : 0 < σ)
    simp only [VerticalIntegral',hv,smul_zero,mul_zero]

theorem squarefree_perron_riesz {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) (hxnat : ∀ n : ℕ, x ≠ (n:ℝ)) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      squarefreeRieszSum z x := by
  rw [squarefree_perron_interchange hz hz1 hx hσ]
  simp_rw [squarefree_perron_term_value z hx hσ _ (hxnat _)]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnle : n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnle
    rw [ite_eq_left (lt_of_le_of_ne hnreal (hxnat n).symm)]
  · intro n hn
    have hnle : ¬ n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : ¬ (n:ℝ) ≤ x := by simpa only [Nat.le_floor_iff hx.le] using hnle
    exact ite_eq_right (not_lt_of_ge (le_of_lt (lt_of_not_ge hnreal)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerronNormalization.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory

theorem squarefreeNormalizedPerron_eq (z L : ℝ) (w : ℂ) :
    (Real.exp L:ℂ)*squarefreeNormalizedPerron z L w =
      LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+w) * Perron.f (Real.exp L) (1+w) := by
  have he : ((Real.exp L:ℝ):ℂ)^(1+w) = (Real.exp L:ℂ)*exp ((L:ℂ)*w) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'),
      ←Complex.ofReal_log (Real.exp_pos L).le,Real.log_exp,mul_add,mul_one,Complex.exp_add,
      ←Complex.ofReal_exp]
  rw [squarefreeNormalizedPerron,Perron.f,he]
  have hden : (1:ℂ)+w+1 = 2+w := by ring
  rw [hden]
  ring

theorem squarefreeNormalizedPerron_riesz {z L c : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : 0 < c) (hxnat : ∀ n : ℕ, Real.exp L ≠ (n:ℝ)) :
    (Real.exp L:ℂ)*VerticalIntegral' (squarefreeNormalizedPerron z L) c =
      squarefreeRieszSum z (Real.exp L) := by
  have hp := squarefree_perron_riesz hz hz1 (Real.exp_pos L)
    (show 1 < 1+c by linarith) hxnat
  rw [←hp]
  simp only [VerticalIntegral',VerticalIntegral,smul_eq_mul]
  have heq : (fun t : ℝ => (Real.exp L:ℂ)*squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) =
      (fun t : ℝ => LSeries (fun n => (squarefreeWeight z n:ℂ)) (((1+c:ℝ):ℂ)+(t:ℂ)*I) *
        Perron.f (Real.exp L) (((1+c:ℝ):ℂ)+(t:ℂ)*I)) := by
    funext t
    rw [squarefreeNormalizedPerron_eq]
    congr 2 <;> push_cast <;> ring
  rw [←heq,integral_const_mul]
  ring

theorem squarefreeNormalizedPerron_eq_continuation {z L δ T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : 0 < δ) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T)) (hf1 : f 1 = 0)
    (he : ∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s)
    {w : ℂ} (hw : 1+w ∈ zetaOpenRectangle 0 T) :
    squarefreeNormalizedPerron z L w =
      fractionalContourIntegrand z (squarefreeRieszKernel z L f) w := by
  rw [squarefreeRieszKernel_factorization,
    squarefreeContourSeries_eq_LSeries_on_right hz hz1 hδ hT hf hf1 he (1+w) hw]
  rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszContourShift.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set MeasureTheory

theorem squarefreeRiesz_finite_contour_shift {z L δ c T : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hδ : 0 < δ) (hδ4 : δ ≤ 1/4)
    (hc : 0 < c) (hcδ : c ≤ δ/4) (hT : 1 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T))) (hf1 : f 1 = 0)
    (he : ∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = zetaPoleFactor s) :
    (1/(2*(Real.pi:ℂ)*I))*VIntegral (squarefreeNormalizedPerron z L) c (-T) T =
      (1/(2*(Real.pi:ℂ)*I)) *
        (VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) (-T) T +
         HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c T -
         HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c (-T)) +
      (Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 (δ/4), (t^(-z):ℝ) • squarefreeRieszKernel z L f (-(t:ℂ))) := by
  obtain ⟨hrect,hlocal⟩ := squarefreeRieszKernel_contour_regular (L := L)
    hz hz1.le hδ hδ4 hc hcδ hT hf
  have hshift := fractionalContourShift hz hz1 (by linarith : 0 < δ/4) hc hcδ
    (by linarith : 0 < T) (by linarith : 2*(δ/4) < 3*δ/4) hrect hlocal
  have hright : VIntegral (squarefreeNormalizedPerron z L) c (-T) T =
      VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) c (-T) T := by
    unfold VIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have htt : -T ≤ t ∧ t ≤ T := by
      simpa only [uIcc_of_le (by linarith : -T ≤ T),mem_Icc] using ht
    apply squarefreeNormalizedPerron_eq_continuation hz hz1.le hδ (by linarith : 0 < 2*T) hf hf1 he
    change (1-0 < (1+((c:ℂ)+(t:ℂ)*I)).re ∧ (1+((c:ℂ)+(t:ℂ)*I)).re < 2) ∧
      (-(2*T) < (1+((c:ℂ)+(t:ℂ)*I)).im ∧ (1+((c:ℂ)+(t:ℂ)*I)).im < 2*T)
    simp only [sub_zero,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im,mul_re,mul_im,
      I_re,I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
    constructor <;> constructor <;> linarith [htt.1,htt.2]
  rw [←hright] at hshift
  simpa only [neg_div] using hshift

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszContourError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory Set

theorem re_contour_error_le {P V J U D K a : ℂ} (he : V = a*(J+U-D)+K) :
    |P.re-K.re| ≤ ‖P-V‖ + ‖a‖*(‖J‖+‖U‖+‖D‖) := by
  have hid : P-K = (P-V)+a*(J+U-D) := by rw [he]; ring
  have hsum : ‖J+U-D‖ ≤ ‖J‖+‖U‖+‖D‖ := by
    linarith [norm_sub_le (J+U) D,norm_add_le J U]
  calc
    _ ≤ ‖P-K‖ := by simpa only [sub_re] using abs_re_le_norm (P-K)
    _ = ‖(P-V)+a*(J+U-D)‖ := by rw [hid]
    _ ≤ ‖P-V‖+‖a*(J+U-D)‖ := norm_add_le _ _
    _ ≤ ‖P-V‖+‖a‖*(‖J‖+‖U‖+‖D‖) := by
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (norm_nonneg a))

theorem squarefreeRiesz_contour_error_le : ∃ r : ℝ, 0 < r ∧
    ∀ {z L δ c T : ℝ}, 0 ≤ z → z < 1 → 0 < δ → δ ≤ 1/4 → δ/4 < r →
      0 < c → c ≤ δ/4 → 1 < T →
      ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T)) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = zetaPoleFactor s) →
      |(VerticalIntegral' (squarefreeNormalizedPerron z L) c).re -
        squarefreeRieszLocalHankel z (δ/4) L| ≤
      ‖VerticalIntegral' (squarefreeNormalizedPerron z L) c -
        (1/(2*(Real.pi:ℂ)*I))*VIntegral (squarefreeNormalizedPerron z L) c (-T) T‖ +
      (1/(2*Real.pi)) *
        (‖VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) (-T) T‖ +
         ‖HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c T‖ +
         ‖HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c (-T)‖) := by
  obtain ⟨r,hr,hcut⟩ := squarefreeRiesz_cut_identification
  refine ⟨r,hr,?_⟩
  intro z L δ c T hz hz1 hδ hδ4 hδr hc hcδ hT f hf hf1 he
  have hs := squarefreeRiesz_finite_contour_shift (L := L) hz hz1 hδ hδ4 hc hcδ hT hf hf1 he
  have hb := re_contour_error_le (P := VerticalIntegral' (squarefreeNormalizedPerron z L) c) hs
  rw [hcut hδ (by linarith : 0 < 2*T) hδr hf hf1 he z L,perron_normalization_norm] at hb
  exact hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszScaleError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Set
open scoped Topology

theorem squarefreeRiesz_scale_error {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃ A C D : ℝ, 0 < A ∧ 0 < C ∧ 0 < D ∧
      ∀ᶠ q : ℝ in atTop,
        |(VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) (1/q^10)).re -
          squarefreeRieszLocalHankel z (perronScaleWidth A q) (q^10)| ≤
        C*((D/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) +
          (Real.exp q/2)^(-1/2:ℝ)) := by
  obtain ⟨A₀,hA₀,hA₀4,hlog⟩ := zeta_rectangle_log_below
  obtain ⟨A₁,D,G,hA₁,hD,hG,hleft⟩ := squarefreeRiesz_left_bound hz hz1.le
  obtain ⟨A₂,E,hA₂,hE,hhor⟩ := squarefreeRiesz_horizontal_bound hz hz1.le
  obtain ⟨F,hF,htail⟩ := squarefreeNormalizedPerron_truncation_bound hz hz1.le
  obtain ⟨r,hr,herror⟩ := squarefreeRiesz_contour_error_le
  let A := min A₀ (min A₁ A₂)
  have hA : 0 < A := lt_min hA₀ (lt_min hA₁.1 hA₂.1)
  have hAA₀ : A ≤ A₀ := min_le_left _ _
  have hAA₁ : A ≤ A₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hAA₂ : A ≤ A₂ := (min_le_right _ _).trans (min_le_right _ _)
  let C := F*Real.exp 1 + (1/(2*Real.pi))*(5*G*Real.pi+2*E*Real.exp 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨A,C,D,hA,hC,hD,?_⟩
  filter_upwards [eventually_ge_atTop (max 8 (2048/A)),
    (perronScaleWidth_tendsto_zero hA).eventually (gt_mem_nhds hr)] with q hq hqr
  have hq8 : 8 ≤ q := (le_max_left _ _).trans hq
  have hqA : 2048/A ≤ q := (le_max_right _ _).trans hq
  have hq0 : 0 < q := by linarith
  let η := perronScaleWidth A q
  let c : ℝ := 1/q^10
  let T := Real.exp q/2
  have hη : 0 < η := perronScaleWidth_pos hA
  have hη4 : 4*η ≤ 1/4 := (perronScaleWidth_four_le hA (by linarith)).trans (hAA₀.trans hA₀4)
  have hη1 : η ≤ 1/4 := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hcη : c ≤ η := perronScale_right_le_width hA (by linarith) hqA
  have hc1 : c ≤ 1 := by linarith
  have hT : 3 < T := perronScale_height_gt_three hq8
  have hT4 : 4 ≤ T := by dsimp [T]; linarith [Real.add_one_le_exp q]
  have hL : 0 ≤ q^10 := pow_nonneg hq0.le _
  have hLc : q^10*c = 1 := by dsimp [c]; field_simp
  have hηlog := perronScaleWidth_le_log_height hA hq8
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hηA₁ : η ≤ A₁/Real.log T := hηlog.trans (div_le_div_of_nonneg_right hAA₁ hlogT.le)
  have hηA₂ : η ≤ A₂/Real.log T := hηlog.trans (div_le_div_of_nonneg_right hAA₂ hlogT.le)
  obtain ⟨f,hf,hf1,he⟩ := hlog A hA hAA₀ (Real.exp q) (Real.exp_pos q)
  have hrect : zetaOpenRectangle (4*η) (2*T) =
      zetaOpenRectangle (zetaContourWidth A (Real.exp q)) (Real.exp q) := by
    dsimp [η,T,perronScaleWidth]
    congr 1 <;> ring
  rw [←hrect] at hf he
  have hbranch (u t : ℝ) (hu : u ∈ Icc (-η) c) (ht : |t| ≤ T) :
      exp (f (1+((u:ℂ)+(t:ℂ)*I))) = zetaPoleFactor (1+((u:ℂ)+(t:ℂ)*I)) := by
    apply he
    apply perron_inner_contour_mem hη hη1 hcη (by linarith : 0 < T)
    · simpa using hu
    · simpa using ht
  have hl := hleft η T (q^10) f hη hη1 hT4 hηA₁
    (fun t ht => hbranch (-η) t ⟨le_rfl,by linarith⟩ (abs_le.mpr ht))
  have hhor' (ε : ℝ) (hε : |ε| = 1) :=
    hhor η c T (q^10) ε f hη.le hη1 hc.le hc1 hT hL hηA₂ hε
      (fun u hu => hbranch u (ε*T) hu (by rw [abs_mul,hε,abs_of_pos (by linarith : 0 < T),one_mul]))
  have hhPos := hhor' 1 (by norm_num)
  have hhNeg := hhor' (-1) (by norm_num)
  simp only [one_mul,neg_one_mul] at hhPos hhNeg
  have ht := htail (q^10) c T hc hc1 hT
  have he' := herror (L := q^10) hz hz1 (by linarith : 0 < 4*η) hη4
    (by simpa using hqr) hc (by simpa using hcη) (by linarith : 1 < T) hf hf1 he
  simp only [show 4*η/4 = η by ring,show -(4*η)/4 = -η by ring] at he'
  change |(VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) c).re -
    squarefreeRieszLocalHankel z η (q^10)| ≤ _
  have hhalf : T^(-3/2:ℝ) ≤ T^(-1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlen : η+c ≤ 1 := by linarith
  have hhorbound : E*Real.exp (q^10*c)*T^(-3/2:ℝ)*(η+c) ≤
      E*Real.exp 1*T^(-1/2:ℝ) := by
    rw [hLc]
    calc
      _ ≤ E*Real.exp 1*T^(-3/2:ℝ)*1 :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ E*Real.exp 1)
  rw [hLc] at ht
  calc
    _ ≤ F*Real.exp 1*T^(-1/2:ℝ) + (1/(2*Real.pi)) *
        ((5*G*(D/η)^z*Real.exp (-(q^10*η)))*Real.pi +
          E*Real.exp 1*T^(-1/2:ℝ)+E*Real.exp 1*T^(-1/2:ℝ)) := by
      exact he'.trans (add_le_add ht (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hl (hhPos.trans hhorbound)) (hhNeg.trans hhorbound)) (by positivity)))
    _ ≤ C*((D/η)^z*Real.exp (-(q^10*η)) + T^(-1/2:ℝ)) := by
      dsimp [C]
      have hp : 0 ≤ (D/η)^z*Real.exp (-(q^10*η)) := by positivity
      have htpos : 0 ≤ T^(-1/2:ℝ) := by positivity
      have hcross₁ : 0 ≤ F*Real.exp 1*((D/η)^z*Real.exp (-(q^10*η))) := by positivity
      have hcross₂ : 0 ≤ (1/(2*Real.pi))*(5*G*Real.pi)*T^(-1/2:ℝ) := by positivity
      have hcross₃ : 0 ≤ (1/(2*Real.pi))*(2*E*Real.exp 1)*((D/η)^z*Real.exp (-(q^10*η))) := by positivity
      nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszGlobalDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Asymptotics
open scoped Topology

theorem squarefreeRiesz_scale_decay {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℝ,
      (fun q : ℝ => (VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) (1/q^10)).re -
        squarefreeRieszLocalHankel z (perronScaleWidth A q) (q^10)) =o[atTop]
      (fun q => q^b) := by
  obtain ⟨A,C,D,hA,_,hD,hbound⟩ := squarefreeRiesz_scale_error hz hz1
  refine ⟨A,hA,fun b => ?_⟩
  have hg : (fun q : ℝ => (VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) (1/q^10)).re -
      squarefreeRieszLocalHankel z (perronScaleWidth A q) (q^10)) =O[atTop]
      (fun q => (D/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) +
        (Real.exp q/2)^(-1/2:ℝ)) := by
    apply IsBigO.of_bound C
    filter_upwards [hbound] with q hq
    have hη := perronScaleWidth_pos hA (q := q)
    have hp : 0 ≤ (D/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) +
        (Real.exp q/2)^(-1/2:ℝ) := by positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp]
    exact hq
  exact hg.trans_isLittleO
    ((perronScale_left_scalar_decay hz hz1.le hD.le hA b).add (perronScale_tail_scalar_decay b))

theorem squarefreeRiesz_global_decay {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℝ,
      (fun L : ℝ => (VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re -
        squarefreeRieszLocalHankel z (perronLogScaleWidth A L) L) =o[atTop]
      (fun L => L^b) := by
  obtain ⟨A,hA,hdecay⟩ := squarefreeRiesz_scale_decay hz hz1
  refine ⟨A,hA,fun b => ?_⟩
  have h := (hdecay (10*b)).comp_tendsto
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10))
  apply h.congr'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    have he : (L^(1/10:ℝ))^10 = L := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hL]
      norm_num
    simp only [Function.comp_apply]
    rw [he]
    rfl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    simp only [Function.comp_apply]
    rw [←Real.rpow_mul hL]
    congr 1
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszPerronExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Asymptotics Finset
open scoped Topology

theorem squarefreeRiesz_perron_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z/2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun L : ℝ =>
        (VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨A,hA,hglobal⟩ := squarefreeRiesz_global_decay hz.le hz1
  obtain ⟨c,hc,hc0,hlocal⟩ := squarefreeRiesz_perron_local_expansion hz hz1 hA
  refine ⟨c,hc,hc0,fun H => ?_⟩
  have h := ((hglobal (z-2-H)).isBigO).add (hlocal H)
  apply h.congr_left
  intro L
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PerronAtOne.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter MeasureTheory Set
open scoped Topology

theorem perron_integral_continuousAt_one {σ : ℝ} (hσ : 1 < σ) :
    ContinuousAt (fun x : ℝ => VerticalIntegral' (Perron.f x) σ) 1 := by
  let B : ℝ → ℝ := fun t => 5*(2:ℝ)^σ/(1+t^2)
  have hi : Integrable B := by
    simpa only [B,div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*(2:ℝ)^σ)
  have hnear : Ioo (0:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun x : ℝ => ∫ t : ℝ, Perron.f x ((σ:ℂ)+(t:ℂ)*I)) 1 := by
    apply continuousAt_of_dominated
    · filter_upwards [hnear] with x hx
      exact (Perron.isIntegrable hx.1 (by linarith) (by linarith)).aestronglyMeasurable
    · filter_upwards [hnear] with x hx
      filter_upwards with t
      have hs : 1/2 ≤ ((σ:ℂ)+(t:ℂ)*I).re := by simp; linarith
      have hd := rieszDenominator_inv_bound hs
      have hb : x^σ ≤ (2:ℝ)^σ := Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
      change ‖(x:ℂ)^((σ:ℂ)+(t:ℂ)*I) /
        (((σ:ℂ)+(t:ℂ)*I)*((σ:ℂ)+(t:ℂ)*I+1))‖ ≤ _
      rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero] at *
      have hd' : 1/(‖(σ:ℂ)+(t:ℂ)*I‖*‖(σ:ℂ)+(t:ℂ)*I+1‖) ≤ 5/(1+t^2) := by
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          zero_add,add_zero] using hd
      calc
        _ = x^σ*(1/(‖(σ:ℂ)+(t:ℂ)*I‖*‖(σ:ℂ)+(t:ℂ)*I+1‖)) := by ring
        _ ≤ (2:ℝ)^σ*(5/(1+t^2)) :=
          mul_le_mul hb hd' (by positivity) (by positivity)
        _ = B t := by dsimp [B]; ring
    · exact hi
    · filter_upwards with t
      unfold Perron.f
      apply ContinuousAt.div_const
      exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (by simpa only [ofReal_one] using one_mem_slitPlane)
  simpa only [VerticalIntegral',VerticalIntegral,smul_eq_mul,mul_assoc] using
    hc.const_mul ((1/(2*(Real.pi:ℂ)*I))*I)

theorem perron_formula_one {σ : ℝ} (hσ : 1 < σ) :
    VerticalIntegral' (Perron.f 1) σ = 0 := by
  have hcont := (perron_integral_continuousAt_one hσ).continuousWithinAt (s := Ioi (1:ℝ))
  have hright : (fun x : ℝ => VerticalIntegral' (Perron.f x) σ) =ᶠ[𝓝[>] 1]
      (fun x => 1-1/(x:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Perron.formulaGtOne hx (by linarith)
  have hlim : Tendsto (fun x : ℝ => (1:ℂ)-1/(x:ℂ)) (𝓝[>] 1) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => (1:ℂ)-1/(x:ℂ)) 1 := by
      apply ContinuousAt.sub continuousAt_const
      exact continuousAt_const.div Complex.continuous_ofReal.continuousAt (by norm_num)
    simpa only [ofReal_one,div_one,sub_self] using h.continuousWithinAt.tendsto (s := Ioi (1:ℝ))
  exact tendsto_nhds_unique hcont (hlim.congr' hright.symm)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerronAll.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory

theorem squarefree_perron_term_value_all (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) :
    VerticalIntegral' (fun s =>
      LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ =
      if (n:ℝ) < x then (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0 := by
  by_cases hxn : x ≠ (n:ℝ)
  · exact squarefree_perron_term_value z hx hσ n hxn
  have hxn : x = (n:ℝ) := not_ne_iff.mp hxn
  have hn : n ≠ 0 := by intro hn; simp [hn] at hxn; linarith
  have he : (fun s => LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) =
      (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) :=
    funext (squarefree_perron_term z hx hn)
  have hc : VerticalIntegral' (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (squarefreeWeight z n:ℂ)*VerticalIntegral' (Perron.f (x/(n:ℝ))) σ := by
    simp only [VerticalIntegral',VerticalIntegral,integral_const_mul,smul_eq_mul]
    ring
  rw [he,hc,show x/(n:ℝ) = 1 by rw [←hxn]; exact div_self hx.ne',perron_formula_one hσ]
  simp only [mul_zero,hxn,lt_self_iff_false,ite_false]

theorem squarefree_perron_riesz_all {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      squarefreeRieszSum z x := by
  rw [squarefree_perron_interchange hz hz1 hx hσ]
  simp_rw [squarefree_perron_term_value_all z hx hσ]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnle : n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnle
    rcases hnreal.lt_or_eq with hlt | heq
    · exact ite_eq_left hlt
    · rw [heq,ite_eq_right (lt_irrefl x)]
      have heqc : (n:ℂ) = (x:ℂ) := by exact_mod_cast heq
      rw [heqc,div_self (by exact_mod_cast hx.ne'),sub_self,mul_zero]
  · intro n hn
    have hnle : ¬ n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : ¬ (n:ℝ) ≤ x := by simpa only [Nat.le_floor_iff hx.le] using hnle
    exact ite_eq_right (not_lt_of_ge (le_of_lt (lt_of_not_ge hnreal)))

theorem squarefreeNormalizedPerron_riesz_all {z L c : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : 0 < c) :
    (Real.exp L:ℂ)*VerticalIntegral' (squarefreeNormalizedPerron z L) c =
      squarefreeRieszSum z (Real.exp L) := by
  have hp := squarefree_perron_riesz_all hz hz1 (Real.exp_pos L)
    (show 1 < 1+c by linarith)
  rw [←hp]
  simp only [VerticalIntegral',VerticalIntegral,smul_eq_mul]
  have heq : (fun t : ℝ => (Real.exp L:ℂ)*squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) =
      (fun t : ℝ => LSeries (fun n => (squarefreeWeight z n:ℂ)) (((1+c:ℝ):ℂ)+(t:ℂ)*I) *
        Perron.f (Real.exp L) (((1+c:ℝ):ℂ)+(t:ℂ)*I)) := by
    funext t
    rw [squarefreeNormalizedPerron_eq]
    congr 2 <;> push_cast <;> ring
  rw [←heq,integral_const_mul]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Asymptotics Finset
open scoped Topology

theorem squarefreeRieszSum_normalized_perron {z L : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hL : 0 < L) :
    (squarefreeRieszSum z (Real.exp L)).re / Real.exp L =
      (VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re := by
  have h := congrArg Complex.re (squarefreeNormalizedPerron_riesz_all (L := L) hz hz1 (one_div_pos.mpr hL))
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  exact (div_eq_iff (Real.exp_pos L).ne').mpr (by nlinarith)

theorem squarefreeRieszSum_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z/2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun x : ℝ => (squarefreeRieszSum z x).re -
        x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)) =O[atTop]
        (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨c,hc,hc0,hperron⟩ := squarefreeRiesz_perron_expansion hz hz1
  refine ⟨c,hc,hc0,fun H => ?_⟩
  have h := (isBigO_refl (fun L : ℝ => Real.exp L) atTop).mul (hperron H)
  have hexp : (fun L : ℝ => (squarefreeRieszSum z (Real.exp L)).re -
      Real.exp L*∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop]
      (fun L => Real.exp L*L^(z-2-H)) := by
    apply h.congr'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      have he := squarefreeRieszSum_normalized_perron hz.le hz1.le hL
      change Real.exp L*((VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) = _
      rw [←he]
      field_simp
    · rfl
  have hlog := hexp.comp_tendsto Real.tendsto_log_atTop
  apply hlog.congr'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,Real.exp_log hx]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,Real.exp_log hx]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszPrimitive.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset

noncomputable def squarefreeRieszPrimitive (z x : ℝ) : ℝ :=
  x*(squarefreeRieszSum z x).re

theorem squarefreeRieszSum_re (z x : ℝ) :
    (squarefreeRieszSum z x).re =
      ∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n*(1-(n:ℝ)/x) := by
  have h : squarefreeRieszSum z x =
      ((∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n*(1-(n:ℝ)/x) : ℝ):ℂ) := by
    unfold squarefreeRieszSum
    push_cast
    rfl
  rw [h,ofReal_re]

theorem squarefreeRieszPrimitive_eq_sum {x : ℝ} (z : ℝ) (hx : 0 < x) :
    squarefreeRieszPrimitive z x =
      ∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n*max (x-(n:ℝ)) 0 := by
  rw [squarefreeRieszPrimitive,squarefreeRieszSum_re,mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnle : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (by
    simpa only [mem_range,Nat.lt_succ_iff] using hn)
  rw [max_eq_left (sub_nonneg.mpr hnle)]
  field_simp

theorem squarefreeRieszPrimitive_eq_sum_to {x : ℝ} {N : ℕ} (z : ℝ) (hx : 0 < x)
    (hN : ⌊x⌋₊+1 ≤ N) :
    squarefreeRieszPrimitive z x =
      ∑ n ∈ range N, squarefreeWeight z n*max (x-(n:ℝ)) 0 := by
  rw [squarefreeRieszPrimitive_eq_sum z hx]
  apply sum_subset (range_mono hN)
  intro n _ hn
  have hnot : ¬ (n:ℝ) ≤ x := by
    intro h
    apply hn
    simpa only [mem_range,Nat.lt_succ_iff] using (Nat.le_floor_iff hx.le).mpr h
  rw [max_eq_right (by linarith : x-(n:ℝ) ≤ 0),mul_zero]

theorem squarefreeSummatory_eq_sum_range (z x : ℝ) :
    squarefreeSummatory z x = ∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n := by
  rw [Nat.range_succ_eq_Icc_zero,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊)]
  simp [squarefreeSummatory]

theorem squarefreeSummatory_eq_sum_to {x : ℝ} {N : ℕ} (z : ℝ) (hx : 0 ≤ x)
    (hN : ⌊x⌋₊+1 ≤ N) :
    squarefreeSummatory z x =
      ∑ n ∈ range N, if (n:ℝ) ≤ x then squarefreeWeight z n else 0 := by
  rw [squarefreeSummatory_eq_sum_range]
  calc
    _ = ∑ n ∈ range (⌊x⌋₊+1), if (n:ℝ) ≤ x then squarefreeWeight z n else 0 := by
      apply sum_congr rfl
      intro n hn
      exact (ite_eq_left ((Nat.le_floor_iff hx).mp (by
        simpa only [mem_range,Nat.lt_succ_iff] using hn))).symm
    _ = _ := by
      apply sum_subset (range_mono hN)
      intro n _ hn
      apply ite_eq_right
      intro h
      apply hn
      simpa only [mem_range,Nat.lt_succ_iff] using (Nat.le_floor_iff hx).mpr h

theorem squarefreeRieszPrimitive_difference {z x y : ℝ} (hz : 0 ≤ z)
    (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)*squarefreeSummatory z x ≤ squarefreeRieszPrimitive z y-squarefreeRieszPrimitive z x ∧
    squarefreeRieszPrimitive z y-squarefreeRieszPrimitive z x ≤ (y-x)*squarefreeSummatory z y := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : ⌊x⌋₊+1 ≤ ⌊y⌋₊+1 := Nat.add_le_add_right (Nat.floor_mono hxy) _
  rw [squarefreeRieszPrimitive_eq_sum_to z hx hN,
    squarefreeRieszPrimitive_eq_sum_to z hy le_rfl,
    squarefreeSummatory_eq_sum_to z hx.le hN,
    squarefreeSummatory_eq_sum_to z hy.le le_rfl]
  apply finite_riesz_difference_bounds (hxy := hxy)
  intro n _
  simp only [squarefreeWeight,ArithmeticFunction.coe_mk]
  split_ifs <;> positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszPrimitiveExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics Finset
open scoped Topology

theorem rieszLogPolynomial_eq (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) :
    rieszLogPolynomial b z K x = x^2*∑ j ∈ range (K+1), b j*(Real.log x)^(z-1-j) := by
  rw [rieszLogPolynomial,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold logRieszMonomial
  ring

theorem squarefreeRieszPrimitive_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ b : ℕ → ℝ, b 0 = squarefreeLeadingConstant z/2 ∧ 0 < b 0 ∧
      ∀ K : ℕ, (fun x : ℝ => squarefreeRieszPrimitive z x-rieszLogPolynomial b z K x)
        =O[atTop] (fun x => x^2*(Real.log x)^(z-2-K)) := by
  obtain ⟨b,hb,hb0,h⟩ := squarefreeRieszSum_expansion hz hz1
  refine ⟨b,hb,hb0,fun K => ?_⟩
  have hk := (isBigO_refl (fun x : ℝ => x) atTop).mul (h K)
  apply hk.congr
  · intro x
    rw [squarefreeRieszPrimitive,rieszLogPolynomial_eq]
    ring
  · intro x
    ring

end JointDickman

end OAI

end
