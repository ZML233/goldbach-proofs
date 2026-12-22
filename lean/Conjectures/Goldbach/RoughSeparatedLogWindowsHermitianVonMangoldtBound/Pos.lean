import Main
import Conjectures.Goldbach.GmDirichletZeroCount
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- The positivity argument below is adapted from the approved
   AlpogeRoutePostGrhAnchoredLogDerivative, revision 71a0ef18a.
   The even-entire zero-sum and growth estimates are from zcbbpo, commit d65d0c2d3,
   Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19. The zero-free half-plane
   is the Alpöge–Claude Dirichlet GRH as packaged in Main. -/

noncomputable section

namespace LWin.Pos

open Complex Set Filter Metric
open scoped Topology BigOperators ComplexConjugate
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity

section
open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
/-! ### Part 1: Even-entire Hadamard zero-sum inequality -/

private lemma remove_prescribed_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hR := hr.trans hrR
  have hcenter : c ∈ closedBall c R := by simpa using hR
  have hfinite := (hf.exists_analyticOrderAt_ne_top_iff_forall (isConnected_closedBall hR)).mp
    ⟨⟨c, hcenter⟩, by rw [(hf c hcenter).analyticOrderAt_eq_zero.mpr hc]; simp⟩
  let m (z : ℂ) := analyticOrderNatAt f z
  let P (w : ℂ) := ∏ z ∈ Z, (w - z) ^ m z
  let Q (z w : ℂ) := ∏ a ∈ Z.erase z, (w - a) ^ m a
  have hsplit {z : ℂ} (hz : z ∈ Z) (w : ℂ) : P w = (w - z) ^ m z * Q z w :=
    (Z.mul_prod_erase (fun a => (w - a) ^ m a) hz).symm
  have hprod {F : Finset ℂ} {w : ℂ} (hw : w ∉ F) :
      (∏ a ∈ F, (w - a) ^ m a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hw (he ▸ ha)))
  have hprodAn (F : Finset ℂ) (w : ℂ) : AnalyticAt ℂ (fun b => ∏ a ∈ F, (b - a) ^ m a) w := by
    fun_prop
  have hlocal (z : ℂ) (hz : z ∈ Z) :
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, f w = (w - z) ^ m z * u w := by
    have hzR := closedBall_subset_closedBall hrR ((hZ z).mp hz).1
    exact (hf z hzR).analyticOrderAt_ne_top.mp (hfinite ⟨z, hzR⟩)
  choose u hu hune hfac using hlocal
  let g (w : ℂ) := if hw : w ∈ Z then u w hw w / Q w w else f w / P w
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hzR
    by_cases hz : z ∈ Z
    · have hQ : Q z z ≠ 0 := hprod (Finset.notMem_erase _ _)
      apply ((hu z hz).div (hprodAn (Z.erase z) z) hQ).congr
      have havoid : ∀ᶠ w in 𝓝 z, w ∉ Z.erase z :=
        (Z.erase z).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _)
      filter_upwards [havoid, hfac z hz] with w hw hfw
      change u z hz w / Q z w = g w
      by_cases hwz : w = z
      · subst w
        simp [g, hz]
      · have hwZ : w ∉ Z := fun h => hw (Finset.mem_erase.mpr ⟨hwz, h⟩)
        have hpow := pow_ne_zero (m z) (sub_ne_zero.mpr hwz)
        simp only [g, dite_eq_right hwZ, hfw, hsplit hz w]
        field_simp
    · apply ((hf z hzR).div (hprodAn Z z) (hprod hz)).congr
      filter_upwards [Z.isClosed.isOpen_compl.mem_nhds (show z ∉ Z from hz)] with w hw
      change w ∉ Z at hw
      simp [g, hw, P]
  · intro z hzr
    by_cases hz : z ∈ Z
    · simp only [g, dite_eq_left hz]
      exact div_ne_zero (hune z hz) (hprod (Finset.notMem_erase _ _))
    · simp only [g, dite_eq_right hz]
      exact div_ne_zero (fun he => hz ((hZ z).mpr ⟨hzr, he⟩)) (hprod hz)
  · intro w
    change f w = P w * g w
    by_cases hw : w ∈ Z
    · have h := (hfac w hw).self_of_nhds
      rw [h, hsplit hw w]
      simp only [g, dite_eq_left hw]
      have hQ : Q w w ≠ 0 := hprod (Finset.notMem_erase _ _)
      field_simp
    · simp only [g, dite_eq_right hw]
      have hP : P w ≠ 0 := hprod hw
      field_simp

private lemma remove_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ), (∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hrAn : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR)
  have hd := hrAn.preimage_zero_mem_codiscreteWithin hc (mem_closedBall_self hr)
    (isConnected_closedBall hr)
  have hfinite : {z ∈ closedBall c r | f z = 0}.Finite :=
    ((isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hd).subset
      (fun z hz => ⟨hz.1, by simp [hz.2]⟩)
  let Z := hfinite.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0 := hfinite.mem_toFinset
  obtain ⟨g, han, hnz, hfac⟩ := remove_prescribed_disk_zeros f c r R hr hrR hf hc Z hZ
  exact ⟨Z, g, hZ, han, hnz, hfac⟩

private lemma logDeriv_oscillation_on_disk {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ w ∈ ball (0 : ℂ) R, g w ≠ 0)
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ ‖g 0‖ * Real.exp M) {z : ℂ} (hz : ‖z‖ < R / 2) :
    ‖logDeriv g z - logDeriv g 0‖ ≤ 96 * ‖z‖ * (M / R ^ 2) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hh : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := (hd.deriv isOpen_ball).div hd hn
  obtain ⟨u, hu0, hu⟩ := hh.isExactOn_ball.with_val_at (0 : ℂ) 0
  have hud : DifferentiableOn ℂ u (ball 0 R) := fun w hw =>
    (hu w hw).differentiableAt.differentiableWithinAt
  have heud : DifferentiableOn ℂ (fun w => Complex.exp (u w)) (ball 0 R) := fun w hw =>
    (hu w hw).cexp.differentiableAt.differentiableWithinAt
  obtain ⟨k, _, heq⟩ := (logDeriv_eqOn_iff hd heud isOpen_ball (convex_ball _ _).isPreconnected
    (fun w _ => Complex.exp_ne_zero _) hn).mp (by
      intro w hw
      rw [logDeriv_apply (fun w => Complex.exp (u w)), (hu w hw).cexp.deriv]
      field_simp)
  have hk : g 0 = k := by simpa [hu0] using heq h0
  have hre (w : ℂ) (hw : w ∈ ball 0 R) : (u w).re ≤ M := by
    apply Real.exp_le_exp.mp
    have h := hb w hw
    rw [show g w = g 0 * Complex.exp (u w) by simpa [hk] using heq hw,
      norm_mul, Complex.norm_exp] at h
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn 0 h0))).mp h
  have hder (w : ℂ) (hw : w ∈ ball (0 : ℂ) (R / 2)) : ‖logDeriv g w‖ ≤ 24 * M / R := by
    have hw' := mem_ball_zero_iff.mp hw
    have geo (v : ℂ) (hv : v ∈ closedBall w (R / 4)) : ‖v‖ ≤ 3 * R / 4 := by
      have hh : ‖v - w‖ ≤ R / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hv
      linarith [norm_le_norm_sub_add v w]
    have inc : closedBall w (R / 4) ⊆ ball (0 : ℂ) R :=
      fun v hv => mem_ball_zero_iff.mpr (by linarith [geo v hv])
    have hC (v : ℂ) (hv : v ∈ sphere w (R / 4)) : ‖u v‖ ≤ 6 * M := by
      have hv' := sphere_subset_closedBall hv
      have hvr := geo v hv'
      apply (Complex.borelCaratheodory_zero hM hud (fun v hv => hre v hv) hR (inc hv') hu0).trans
      apply (div_le_iff₀ (by linarith)).2
      nlinarith only [mul_le_mul_of_nonneg_left hvr hM.le]
    rw [← (hu w (mem_ball_zero_iff.mpr (by linarith))).deriv]
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4)
      (hud.diffContOnCl_ball inc) hC).trans_eq
    ring
  have hmap : MapsTo (logDeriv g) (ball 0 (R / 2)) (closedBall (logDeriv g 0) (48 * M / R)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ ≤ ‖logDeriv g w‖ + ‖logDeriv g 0‖ := norm_sub_le ..
      _ ≤ 24 * M / R + 24 * M / R := add_le_add (hder w hw) (hder 0 (mem_ball_self (by positivity)))
      _ = _ := by ring
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hh.mono (ball_subset_ball (by linarith : R / 2 ≤ R))) hmap (mem_ball_zero_iff.mpr hz)
  rw [dist_eq_norm, dist_zero_right] at hs
  exact hs.trans_eq (by ring)

private lemma quotient_relative_growth {f g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (Z : Finset ℂ) (m : ℂ → ℕ) (hZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ R)
    (hfac : ∀ w, f w = (∏ ρ ∈ Z, (w - ρ) ^ (m ρ)) * g w)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 (2 * R)))
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 * R), ‖f w‖ ≤ ‖f 0‖ * Real.exp M) :
    ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ ‖g 0‖ * Real.exp M := by
  let P (w : ℂ) := ∏ ρ ∈ Z, (w - ρ) ^ (m ρ)
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (2 * R)) : ‖g w‖ ≤ ‖g 0‖ * Real.exp M := by
    have hnw : ‖w‖ = 2 * R := by simpa only [mem_sphere, dist_zero_right] using hw
    have hcmp : ‖P 0‖ ≤ ‖P w‖ := by
      simp only [P, norm_prod, norm_pow, zero_sub, norm_neg]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro ρ hr
      apply pow_le_pow_left₀ (norm_nonneg _)
      linarith [norm_le_norm_sub_add w ρ, hZ ρ hr]
    have hpos : 0 < ‖P w‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (sub_ne_zero.mpr (fun he => by have hh := hZ ρ hρ; rw [← he] at hh; linarith)))
    have h := hb w hw
    rw [hfac w, hfac 0, norm_mul, norm_mul] at h
    change ‖P w‖ * ‖g w‖ ≤ ‖P 0‖ * ‖g 0‖ * Real.exp M at h
    apply (mul_le_mul_iff_right₀ hpos).mp
    exact h.trans (by rw [← mul_assoc]; gcongr)
  intro w hw
  have hd : DiffContOnCl ℂ g (ball 0 (2 * R)) :=
    hg.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (fun v hv => hboundary v (by rwa [frontier_ball (0 : ℂ) (by positivity : 2 * R ≠ 0)] at hv))
  exact subset_closure (ball_subset_ball (by linarith : R ≤ 2 * R) hw)

private lemma logDeriv_finite_factorization {f g : ℂ → ℂ} (Z : Finset ℂ) (m : ℂ → ℕ)
    (hfac : ∀ w, f w = (∏ ρ ∈ Z, (w - ρ) ^ (m ρ)) * g w)
    {w : ℂ} (hw : w ∉ Z) (hgd : DifferentiableAt ℂ g w) (hgn : g w ≠ 0) :
    logDeriv f w = (∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)) + logDeriv g w := by
  let P (w : ℂ) := ∏ ρ ∈ Z, (w - ρ) ^ (m ρ)
  have hn (ρ : ℂ) (hr : ρ ∈ Z) : w - ρ ≠ 0 := sub_ne_zero.mpr (fun he => hw (he ▸ hr))
  have hz : P w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hn ρ hρ)
  have hd : DifferentiableAt ℂ P w := by dsimp [P]; fun_prop
  have heq : f = fun w => P w * g w := funext hfac
  rw [heq, logDeriv_fun_mul w hz hgn hd hgd]
  congr 1
  rw [show logDeriv P w = _ from logDeriv_fun_prod (f := fun ρ (v : ℂ) => (v - ρ) ^ (m ρ))
    (fun ρ hρ => pow_ne_zero _ (hn ρ hρ)) (fun _ _ => by fun_prop)]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [logDeriv_fun_pow (f := fun v : ℂ => v - ρ) (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

private lemma imaginary_axis_zeros_logDeriv_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₀ : f 0 ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 * R), ‖f w‖ ≤ ‖f 0‖ * Real.exp M)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ‖ρ‖ ≤ R ∧ f ρ = 0)
    {z : ℂ} (hz : 0 < z.re) (hzR : ‖z‖ < R / 2) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤
      (logDeriv f z).re + 96 * ‖z‖ * (M / R ^ 2) := by
  obtain ⟨Z, g, hZ, hg, hgn, hfac⟩ := remove_disk_zeros f 0 R (2 * R) hR.le (by linarith)
    (fun w _ => hf.analyticAt w) h₀
  let m := analyticOrderNatAt f
  have hroot (ρ : ℂ) (hρ : ρ ∈ Z) := (hZ ρ).1 hρ
  have hax (ρ : ℂ) (hρ : ρ ∈ Z) := haxis ρ (hroot ρ hρ).2
  have hle (ρ : ℂ) (hρ : ρ ∈ Z) := mem_closedBall_zero_iff.mp (hroot ρ hρ).1
  have hzr : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  have hzr' := ball_subset_closedBall hzr
  have hinc : closedBall (0 : ℂ) R ⊆ closedBall 0 (2 * R) := closedBall_subset_closedBall (by linarith)
  have hzZ : z ∉ Z := fun h => hz.ne' (hax z h)
  have h0Z : (0 : ℂ) ∉ Z := fun h => h₀ (hroot 0 h).2
  have hsum := logDeriv_finite_factorization Z m hfac hzZ
    (hg z (hinc hzr')).differentiableAt (hgn z hzr')
  have hsum₀ := logDeriv_finite_factorization Z m hfac h0Z
    (hg 0 (mem_closedBall_self (by linarith))).differentiableAt (hgn 0 (mem_closedBall_self hR.le))
  have hld : logDeriv f 0 = 0 := by
    have hf' := deriv_comp_neg f (0 : ℂ)
    rw [show (fun w => f (-w)) = f from funext heven, neg_zero] at hf'
    simp only [logDeriv_apply]
    have h : deriv f 0 = 0 := by linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hf'
    rw [h, zero_div]
  have hc : (logDeriv g 0).re = 0 := by
    have H := congrArg Complex.re hsum₀
    rw [hld, zero_re, add_re, Complex.re_sum] at H
    have hh : (∑ ρ ∈ Z, ((m ρ : ℂ) / (0 - ρ)).re) = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [Complex.div_re, hax ρ hρ]
    linarith
  have hosc := logDeriv_oscillation_on_disk hR hM
    (hg.differentiableOn.mono (Set.Subset.trans ball_subset_closedBall hinc))
    (fun w hw => hgn w (ball_subset_closedBall hw))
    (quotient_relative_growth hR Z m hle hfac hg hb) hzR
  have hreal := (Complex.abs_re_le_norm (logDeriv g z - logDeriv g 0)).trans hosc
  rw [sub_re, hc, sub_zero] at hreal
  have hsub : S ⊆ Z := fun ρ hρ => (hZ ρ).2 ⟨mem_closedBall_zero_iff.mpr (hS ρ hρ).1, (hS ρ hρ).2⟩
  have hnonnegative (ρ : ℂ) (hρ : ρ ∈ Z) : 0 ≤ ((m ρ : ℂ) / (z - ρ)).re := by
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero,
      sub_re, hax ρ hρ, sub_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le) (Complex.normSq_nonneg _)
  have hcmp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => ((m ρ : ℂ) / (z - ρ)).re)
    hsub (fun ρ hρ _ => hnonnegative ρ hρ)
  have hrealSum := congrArg Complex.re hsum
  rw [add_re, Complex.re_sum] at hrealSum
  change (∑ ρ ∈ S, ((m ρ : ℂ) / (z - ρ)).re) ≤ _
  linarith only [hcmp, (abs_le.mp hreal).1, hrealSum]

private lemma even_entire_zero_sum_le_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf₀ : f 0 ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    (L : ℝ → ℝ) (hbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ Real.exp (L R))
    (hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, f ρ = 0) {z : ℂ} (hz : 0 < z.re) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤ (logDeriv f z).re := by
  let c := Real.log ‖f 0‖
  let M (R : ℝ) := L R - c + 1
  have hpos := norm_pos_iff.mpr hf₀
  have ec : Real.exp c = ‖f 0‖ := Real.exp_log hpos
  have hSbound : ∀ᶠ R : ℝ in atTop, ∀ ρ ∈ S, 2 * ‖ρ‖ ≤ R :=
    S.eventually_all.mpr (fun ρ _ => eventually_ge_atTop _)
  have hrem : Tendsto (fun R : ℝ => 96 * ‖z‖ * (M R / (R / 2) ^ 2)) atTop (𝓝 0) := by
    have hdec : Tendsto (fun R : ℝ => (1 - c) * (R⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (1 - c)
    have H := (hsmall.add hdec).const_mul (384 * ‖z‖)
    apply Tendsto.congr' _ (by simpa only [zero_add, mul_zero] using H)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [M]
    field_simp [hR.ne']
    ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [add_zero] using hrem.const_add (logDeriv f z).re)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (4 * ‖z‖), hSbound] with R hR hzR hSR
  have hRp : 0 < R := by linarith
  have hc : c ≤ L R := by
    apply Real.exp_le_exp.mp
    rw [ec]
    exact hbound R hR 0 (by simpa using hRp.le)
  apply imaginary_axis_zeros_logDeriv_disk hf hf₀ heven haxis (R := R / 2) (M := M R)
    (by linarith) (by dsimp [M]; linarith) _ S (fun ρ hρ => ⟨by linarith [hSR ρ hρ], hS ρ hρ⟩) hz
    (by linarith)
  intro w hw
  have hn : ‖w‖ = R := by simpa [mem_sphere, show 2 * (R / 2) = R by ring] using hw
  apply (hbound R hR w hn.le).trans
  rw [← ec, ← Real.exp_add, Real.exp_le_exp]
  dsimp only [M]
  linarith

private lemma even_entire_zero_sum_le_logDeriv_any {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ z₀, f z₀ ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    (L : ℝ → ℝ) (hbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ Real.exp (L R))
    (hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, f ρ = 0) {z : ℂ} (hz : 0 < z.re) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤ (logDeriv f z).re := by
  classical
  have hfan : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin : analyticOrderAt f 0 ≠ ⊤ := by
    have h := (hfan.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
      ⟨⟨z₀, mem_univ _⟩, by rw [(hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hz₀]; simp⟩
    exact h ⟨0, mem_univ _⟩
  let k := analyticOrderNatAt f 0
  obtain ⟨u, hu, hu0, hfac0⟩ := (hf.analyticAt 0).analyticOrderAt_ne_top.mp hfin
  have hfac0' : ∀ᶠ w in 𝓝 (0 : ℂ), f w = w ^ k * u w :=
    hfac0.mono fun w hw => by simpa only [sub_zero, smul_eq_mul, k] using hw
  let g (w : ℂ) : ℂ := if w = 0 then u 0 else f w / w ^ k
  have hgf : ∀ w : ℂ, f w = w ^ k * g w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have h0 := hfac0'.self_of_nhds
      simp [g, h0]
    · simp only [g, ite_eq_right hw]
      exact (mul_div_cancel₀ _ (pow_ne_zero k hw)).symm
  have hgu : ∀ᶠ w in 𝓝 (0 : ℂ), g w = u w := by
    filter_upwards [hfac0'] with w hw
    by_cases h0 : w = 0
    · subst h0; simp [g]
    · simp only [g, ite_eq_right h0, hw, mul_div_cancel_left₀ _ (pow_ne_zero k h0)]
  have hgd : Differentiable ℂ g := by
    intro w
    by_cases hw : w = 0
    · subst hw
      exact (hu.congr (hgu.mono fun _ h => h.symm)).differentiableAt
    · have hne_nhds : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw
      have hloc : g =ᶠ[𝓝 w] fun v => f v / v ^ k := by
        filter_upwards [hne_nhds] with v hv; simp [g, hv]
      exact (((hf w).div ((differentiableAt_id).pow k) (pow_ne_zero k hw)).congr_of_eventuallyEq hloc)
  have hg0 : g 0 ≠ 0 := by simpa [g] using hu0
  have hneg_pow : ((-1 : ℂ) ^ k) = 1 := by
    have hcont : ContinuousAt u 0 := hu.continuousAt
    have hneg_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), f (-w) = (-w) ^ k * u (-w) :=
      (continuous_neg.continuousAt (x := (0 : ℂ))).eventually (by simpa only [neg_zero] using hfac0')
    have hconst : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ((-1 : ℂ) ^ k) * u (-w) = u w := by
      filter_upwards [nhdsWithin_le_nhds hfac0', nhdsWithin_le_nhds hneg_nhds,
        self_mem_nhdsWithin] with w h1 h2 hne0
      have h3 : (-w) ^ k * u (-w) = w ^ k * u w := by rw [← h2, heven, h1]
      have h4 : (-w) ^ k = (-1 : ℂ) ^ k * w ^ k := by rw [← mul_pow]; ring_nf
      rw [h4, mul_assoc] at h3
      have h5 : w ^ k * ((-1 : ℂ) ^ k * u (-w)) = w ^ k * u w := by linear_combination h3
      exact mul_left_cancel₀ (pow_ne_zero k hne0) h5
    have ht1 : Tendsto (fun w : ℂ => ((-1 : ℂ) ^ k) * u (-w)) (𝓝[≠] (0 : ℂ)) (𝓝 (((-1 : ℂ) ^ k) * u 0)) := by
      have hcn : Tendsto (fun w : ℂ => u (-w)) (𝓝[≠] (0 : ℂ)) (𝓝 (u 0)) :=
        (hcont.tendsto.comp (by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto)).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul hcn
    have ht2 : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (u 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : ((-1 : ℂ) ^ k) * u 0 = u 0 := tendsto_nhds_unique (ht1.congr' hconst) ht2
    have heq' : ((-1 : ℂ) ^ k) * u 0 = 1 * u 0 := by simpa using heq
    exact mul_right_cancel₀ hu0 heq'
  have hgeven : ∀ w : ℂ, g (-w) = g w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [g]
    · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
      simp only [g, ite_eq_right hnw, ite_eq_right hw, heven]
      have hpow : (-w) ^ k = w ^ k := by
        calc (-w) ^ k = ((-1 : ℂ) * w) ^ k := by ring_nf
          _ = (-1 : ℂ) ^ k * w ^ k := mul_pow _ _ _
          _ = w ^ k := by rw [hneg_pow, one_mul]
      rw [hpow]
  have hgaxis : ∀ w : ℂ, g w = 0 → w.re = 0 := by
    intro w hw
    exact haxis w (by rw [hgf w, hw, mul_zero])
  have hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedBall (0 : ℂ) 1, ‖g w‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgd.continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩
  obtain ⟨Cg, hCg0, hCg⟩ := hcomp
  let Lg (R : ℝ) : ℝ := max (L R) (Real.log (Cg + 1))
  have hgbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖g w‖ ≤ Real.exp (Lg R) := by
    intro R hR w hw
    by_cases hw1 : ‖w‖ ≤ 1
    · have h1 : ‖g w‖ ≤ Cg := hCg w (mem_closedBall_zero_iff.mpr hw1)
      have h2 : Cg ≤ Cg + 1 := by linarith
      have h3 : Cg + 1 = Real.exp (Real.log (Cg + 1)) := (Real.exp_log (by linarith)).symm
      exact (h1.trans h2).trans (h3.le.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
    · have hw1' : 1 < ‖w‖ := lt_of_not_ge hw1
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw1'; linarith
      have hpow1 : (1 : ℝ) ≤ ‖w‖ ^ k := one_le_pow₀ hw1'.le
      have hgw : ‖g w‖ ≤ ‖f w‖ := by
        simp only [g, ite_eq_right hw0, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) hpow1
      exact hgw.trans ((hbound R hR w hw).trans (Real.exp_le_exp.mpr (le_max_left _ _)))
  have hgsmall : Tendsto (fun R : ℝ => Lg R / R ^ 2) atTop (𝓝 0) := by
    have hconst : Tendsto (fun R : ℝ => Real.log (Cg + 1) / R ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul (Real.log (Cg + 1))
    have hmax : Tendsto (fun R : ℝ => max (L R / R ^ 2) (Real.log (Cg + 1) / R ^ 2)) atTop (𝓝 (max 0 0)) :=
      hsmall.max hconst
    rw [max_self] at hmax
    refine hmax.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [Lg]
    rcases le_total (L R) (Real.log (Cg + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (sq_nonneg R))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (sq_nonneg R))]
  let S' := S.erase 0
  have hS' : ∀ ρ ∈ S', g ρ = 0 := by
    intro ρ hρ
    have hne0 : ρ ≠ 0 := (Finset.mem_erase.mp hρ).1
    have hf0 : f ρ = 0 := hS ρ (Finset.mem_erase.mp hρ).2
    simp [g, hne0, hf0]
  have hmain := even_entire_zero_sum_le_logDeriv hgd hg0 hgeven hgaxis Lg hgbound hgsmall S' hS' hz
  have hord_eq : ∀ ρ ∈ S', analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := by
    intro ρ hρ
    have hne0 : ρ ≠ 0 := (Finset.mem_erase.mp hρ).1
    have hpow_ne : ρ ^ k ≠ 0 := pow_ne_zero k hne0
    have hpow_an : AnalyticAt ℂ (fun w : ℂ => w ^ k) ρ := (analyticAt_id).pow k
    have hpow_ord : analyticOrderAt (fun w : ℂ => w ^ k) ρ = 0 :=
      hpow_an.analyticOrderAt_eq_zero.mpr hpow_ne
    have hmul := analyticOrderAt_mul hpow_an (hgd.analyticAt ρ)
    have hfeq : (fun w : ℂ => w ^ k) * g = f := funext (fun w => (hgf w).symm)
    rw [hfeq, hpow_ord, zero_add] at hmul
    simp only [analyticOrderNatAt, hmul]
  have hsum_S' : (∑ ρ ∈ S', ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) =
      (∑ ρ ∈ S', ((analyticOrderNatAt g ρ : ℂ) / (z - ρ)).re) :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hord_eq ρ hρ]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hfz : f z ≠ 0 := fun h => hz.ne' (haxis z h)
  have hgz : g z ≠ 0 := fun h => hfz (by rw [hgf z, h, mul_zero])
  have hld : logDeriv f z = (k : ℂ) / z + logDeriv g z := by
    have hfeq : f = fun w => w ^ k * g w := funext hgf
    rw [hfeq, logDeriv_fun_mul (f := fun w : ℂ => w ^ k) (g := g) z (pow_ne_zero k hz0) hgz
      ((differentiableAt_id).pow k) (hgd z),
      logDeriv_fun_pow (f := fun w : ℂ => w) differentiableAt_id]
    simp [logDeriv_apply, div_eq_mul_inv]
  have hld_re : (logDeriv f z).re = ((k : ℂ) / z).re + (logDeriv g z).re := by
    rw [hld, Complex.add_re]
  have hk_nn : 0 ≤ ((k : ℂ) / z).re := by
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le) (Complex.normSq_nonneg _)
  by_cases h0S : (0 : ℂ) ∈ S
  · have hsplit := Finset.add_sum_erase S (fun ρ => ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) h0S
    rw [← hsplit, sub_zero]
    change ((k : ℂ) / z).re + ∑ ρ ∈ S', ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re ≤ (logDeriv f z).re
    linarith only [hmain, hsum_S', hld_re]
  · have hS'_eq : S' = S := Finset.erase_eq_of_notMem h0S
    rw [← hS'_eq]
    linarith only [hmain, hsum_S', hld_re, hk_nn]

/-! ### Part 2: Gamma growth and Hadamard bounds for primitive L-functions and zeta -/

private lemma norm_Gamma_le_exp_RlogR {w : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hw_re : 1 ≤ w.re) (hw_n : ‖w‖ ≤ R) :
    ‖Complex.Gamma w‖ ≤ Real.exp (R * Real.log (R + 1)) := by
  have hw0 : 0 < w.re := by linarith
  have hnorm : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
    rw [Complex.Gamma_eq_integral hw0]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    rw [Real.Gamma_eq_integral hw0]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  let n : ℕ := ⌊R⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor hR
  have hre_le_R : w.re ≤ R := (Complex.re_le_norm w).trans hw_n
  have hre_le_n1 : w.re ≤ (n : ℝ) + 1 := hre_le_R.trans (Nat.lt_floor_add_one R).le
  have hconv : Real.Gamma w.re ≤ max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by
    let t : ℝ := (w.re - 1) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hn_pos.le
    have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    let a₁ : ℝ := 1 - t
    have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; linarith
    have hpt : a₁ • (1 : ℝ) + t • ((n : ℝ) + 1) = w.re := by
      simp only [smul_eq_mul, a₁, t]; field_simp [hn_pos.ne']; ring
    have hc := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show ((n : ℝ) + 1) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
      ha₁ ht0 (show a₁ + t = 1 by dsimp [a₁]; ring)
    rw [hpt] at hc
    simp only [smul_eq_mul, a₁] at hc
    calc Real.Gamma w.re
        ≤ (1 - t) * Real.Gamma 1 + t * Real.Gamma ((n : ℝ) + 1) := hc
      _ ≤ (1 - t) * max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) +
            t * max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by ring
  have hgn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hfac_ge1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmax : max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) = (n.factorial : ℝ) := by
    rw [Real.Gamma_one, hgn]; exact max_eq_right hfac_ge1
  have hfac_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hn_le_R : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hpow_le : (n : ℝ) ^ n ≤ Real.exp (R * Real.log (R + 1)) := by
    have h1 : (n : ℝ) ^ n ≤ (R + 1) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n
    have h2 : (R + 1) ^ n = Real.exp ((n : ℝ) * Real.log (R + 1)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    have h3 : (n : ℝ) * Real.log (R + 1) ≤ R * Real.log (R + 1) :=
      mul_le_mul_of_nonneg_right hn_le_R (Real.log_nonneg (by linarith))
    exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr h3))
  exact hnorm.trans (hconv.trans (hmax.le.trans (hfac_pow.trans hpow_le)))

private lemma tendsto_log_div_sq (C A B : ℝ) :
    Tendsto (fun R : ℝ => (C + A * R * Real.log (R + B)) / R ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul C
  have h2 : Tendsto (fun R : ℝ => A * (Real.log (R + B) / R)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun R : ℝ => R + B) atTop atTop :=
      tendsto_atTop_add_const_right _ B tendsto_id
    have hlogB : Tendsto (fun R : ℝ => Real.log (R + B) / (R + B)) atTop (𝓝 0) :=
      hlog.comp hshift
    have hratio : Tendsto (fun R : ℝ => (R + B) / R) atTop (𝓝 1) := by
      have hB : Tendsto (fun R : ℝ => B / R) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul B).congr fun R => (div_eq_mul_inv B R).symm
      have h0 : Tendsto (fun R : ℝ => 1 + B / R) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hB
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    have hmul := (hlogB.mul hratio).const_mul A
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-B))] with R hR
    have hRB : R + B ≠ 0 := by linarith [le_max_right (0 : ℝ) (-B)]
    have hR0 : R ≠ 0 := by linarith [le_max_left (0 : ℝ) (-B)]
    field_simp [hRB, hR0]
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  field_simp [hR.ne']

private lemma norm_zeta_real_le_two {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta (2 : ℂ)‖ := by
  have h1 : 1 < ((σ : ℂ)).re := by simp; linarith
  have h2 : 1 < ((2 : ℂ)).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow h1, zeta_eq_tsum_one_div_nat_cpow h2]
  have hpos2 : ∀ n : ℕ, 0 ≤ (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
    intro n; split_ifs <;> positivity
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsum_σ : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ))
    refine h.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      simp [hσc, Real.zero_rpow (by linarith : σ ≠ 0)]
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_div, norm_one, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, one_div]
  have hsum_2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hval2 : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (2 : ℂ)) =
      ((∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [one_div, h2c, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le, ← Complex.ofReal_inv]
  rw [hval2, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
  refine (norm_tsum_le_tsum_norm hsum_σ).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_σ hsum_2
  by_cases hn : n = 0
  · subst hn
    simp [hσc]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [norm_div, norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn0 2) (Real.rpow_le_rpow_of_exponent_le hn1 hσ)

private lemma norm_completedLFunction_right_half_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ1 : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ R →
      ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤
        Real.exp (C + 2 * R * Real.log (R + 3)) := by
  obtain ⟨Cs, hCs⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaRatioAllT.norm_completedLFunction_strip_bounded
    χ (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  have hcomp : IsCompact (closedBall (0 : ℂ) 3) := isCompact_closedBall 0 3
  have hcont : Continuous (fun z : ℂ => DirichletCharacter.completedLFunction χ (1 / 2 + z)) :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp (continuous_const.add continuous_id)
  obtain ⟨Cc, hCc⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) + 1
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMpos : 0 < M := by linarith
  refine ⟨Real.log M, Real.log_nonneg hM1, fun R hR z hzre hzR => ?_⟩
  by_cases hre2 : z.re ≤ 3 / 2
  · by_cases him1 : |z.im| ≤ 1
    · have hball : z ∈ closedBall (0 : ℂ) 3 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 : z.re * z.re ≤ (3 / 2) ^ 2 := by nlinarith
          have h2 : z.im * z.im ≤ 1 := by
            have := sq_le_sq.mpr (show |z.im| ≤ |1| by simpa using him1)
            nlinarith
          nlinarith
        nlinarith [norm_nonneg z]
      have hb : ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤ Cc := hCc z hball
      have hCcM : Cc ≤ M := by
        have : Cc ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hexp : M ≤ Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by
        rw [Real.exp_add, Real.exp_log hMpos]
        exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact hb.trans (hCcM.trans hexp)
    · have him1' : 1 ≤ |(1 / 2 + z).im| := by
        have : (1 / 2 + z).im = z.im := by simp
        rw [this]; linarith
      have hs1 : (1 / 2 : ℝ) ≤ (1 / 2 + z).re := by simp; linarith
      have hs2 : (1 / 2 + z).re ≤ 2 := by simp; linarith
      have hb : ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤ Cs := hCs (1 / 2 + z) hs1 hs2 him1'
      have hCsM : Cs ≤ M := by
        have : Cs ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hexp : M ≤ Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by
        rw [Real.exp_add, Real.exp_log hMpos]
        exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact hb.trans (hCsM.trans hexp)
  · set s : ℂ := 1 / 2 + z
    have hs_re : 2 ≤ s.re := by simp [s]; linarith
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
    have hγne : χ.gammaFactor s ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hfac : DirichletCharacter.completedLFunction χ s = χ.LFunction s * χ.gammaFactor s :=
      ((eq_div_iff hγne).mp (χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0))).symm
    rw [hfac, norm_mul]
    have hL : ‖χ.LFunction s‖ ≤ ‖riemannZeta (2 : ℂ)‖ :=
      (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.norm_LFunction_le_zeta χ (by linarith)).trans
        (norm_zeta_real_le_two hs_re)
    have hLM : ‖χ.LFunction s‖ ≤ M := by
      have : ‖riemannZeta (2 : ℂ)‖ ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hG : ‖χ.gammaFactor s‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hG_gen : ∀ u : ℂ, 2 ≤ u.re → ‖u‖ ≤ R + 2 →
          ‖Complex.Gammaℝ u‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
        intro u hu_re hu_n
        rw [Complex.Gammaℝ_def, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi_le : Real.pi ^ ((-u / 2).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hpi1 (by simp; linarith)
        have hu2_re : 1 ≤ (u / 2).re := by simp; linarith
        have hu2_n' : ‖u / 2‖ ≤ (R + 2) / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
        have h1 : ‖Complex.Gamma (u / 2)‖ ≤ Real.exp (((R + 2) / 2) * Real.log ((R + 2) / 2 + 1)) :=
          norm_Gamma_le_exp_RlogR (R := (R + 2) / 2) (by linarith) hu2_re hu2_n'
        have hlog_le : Real.log ((R + 2) / 2 + 1) ≤ Real.log (R + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul : ((R + 2) / 2) * Real.log ((R + 2) / 2 + 1) ≤ 2 * R * Real.log (R + 3) :=
          mul_le_mul (by linarith) hlog_le (Real.log_nonneg (by linarith)) (by linarith)
        exact (mul_le_of_le_one_left (norm_nonneg _) hpi_le).trans (h1.trans (Real.exp_le_exp.mpr hmul))
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · refine hG_gen s hs_re ?_
        calc ‖s‖ = ‖(1 / 2 : ℂ) + z‖ := rfl
          _ ≤ ‖(1 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 / 2 + R := by norm_num; linarith
          _ ≤ R + 2 := by linarith
      · refine hG_gen (s + 1) (by simp; linarith) ?_
        calc ‖s + 1‖ = ‖(3 / 2 : ℂ) + z‖ := by congr 1; dsimp [s]; ring
          _ ≤ ‖(3 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 3 / 2 + R := by norm_num; linarith
          _ ≤ R + 2 := by linarith
    calc ‖χ.LFunction s‖ * ‖χ.gammaFactor s‖
        ≤ M * Real.exp (2 * R * Real.log (R + 3)) := mul_le_mul hLM hG (norm_nonneg _) hMpos.le
      _ = Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by rw [Real.exp_add, Real.exp_log hMpos]

end

private theorem completed_nonzero_or_on_line {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    {z : ℂ} (hz : χ.completedLFunction z = 0) : z.re = 1 / 2 := by
  have h0 : 0 < z.re := by
    by_contra! h
    exact completedLFunction_ne_zero_of_re_le_zero hp hχ h hz
  have h1 : z.re < 1 := by
    by_contra! h
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ) h hz
  have hz0 : z ≠ 0 := fun he => by simp [he] at h0
  apply LFunction_eq_zero_re q χ z h0 h1
  rw [χ.LFunction_eq_completed_div_gammaFactor z (.inl hz0), hz, zero_div]

def H {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  (Real.log q : ℂ) / 2 + logDeriv χ.completedLFunction (1 / 2 + w)

set_option maxHeartbeats 2000000 in
theorem re_H_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x t : ℝ) (hx : 0 < x) : 0 ≤ (H χ ((x : ℂ) + t * I)).re := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let T : ℂ := (t : ℂ) * I
  let F₁ (w : ℂ) := χ.completedLFunction (1 / 2 + (w + T))
  let F₂ (w : ℂ) := χ⁻¹.completedLFunction (1 / 2 + (w - T))
  let F (w : ℂ) := (q : ℂ) ^ w * F₁ w * F₂ w
  have hF₁d : Differentiable ℂ F₁ :=
    (DirichletCharacter.differentiable_completedLFunction hχ).comp
      ((differentiable_id.add_const T).const_add _)
  have hF₂d : Differentiable ℂ F₂ :=
    (DirichletCharacter.differentiable_completedLFunction hχ').comp
      ((differentiable_id.sub_const T).const_add _)
  have hPd : Differentiable ℂ (fun w : ℂ => (q : ℂ) ^ w) :=
    differentiable_id.const_cpow (.inl hq0)
  have hFd : Differentiable ℂ F := (hPd.mul hF₁d).mul hF₂d
  have hT : T.re = 0 := by simp [T]
  have hAxis : ∀ w, F w = 0 → w.re = 0 := by
    intro w hw
    have hpow : (q : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    rcases mul_eq_zero.mp hw with h | h
    · have h₁ : F₁ w = 0 := (mul_eq_zero.mp h).resolve_left hpow
      have hre := completed_nonzero_or_on_line χ hp hχ h₁
      simp only [add_re, div_ofNat_re, one_re, hT, add_zero] at hre
      linarith
    · have hre := completed_nonzero_or_on_line χ⁻¹ hp.inv hχ' h
      simp only [add_re, sub_re, div_ofNat_re, one_re, hT, sub_zero] at hre
      linarith
  have hFne : ∀ w : ℂ, 0 < w.re → F w ≠ 0 := fun w hw h => hw.ne' (hAxis w h)
  have hfe (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (w : ℂ) :
      ψ.completedLFunction (1 / 2 - w) =
        (q : ℂ) ^ w * DirichletCharacter.rootNumber ψ * ψ⁻¹.completedLFunction (1 / 2 + w) := by
    have he := hψ.completedLFunction_one_sub ((1 / 2 : ℂ) + w)
    rwa [show (1 : ℂ) - (1 / 2 + w) = 1 / 2 - w by ring,
      show (1 / 2 : ℂ) + w - 1 / 2 = w by ring] at he
  have hroot : DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ = 1 := by
    have h₁ := hfe χ hp (-2)
    have h₂ := hfe χ⁻¹ hp.inv 2
    rw [inv_inv] at h₂
    rw [show (1 / 2 : ℂ) - (-2) = 1 / 2 + 2 by ring,
      show (1 / 2 : ℂ) + (-2) = 1 / 2 - 2 by ring, h₂] at h₁
    have hprod : (q : ℂ) ^ (-2 : ℂ) * (q : ℂ) ^ (2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]
    have hn := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (s := (1 / 2 : ℂ) + 2) (by norm_num)
    apply mul_right_cancel₀ hn
    linear_combination (norm := ring_nf) -h₁ -
      (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ *
        χ.completedLFunction (1 / 2 + 2)) * hprod
  have heven : ∀ w, F (-w) = F w := by
    intro w
    have h₁ := hfe χ hp (w - T)
    have h₂ := hfe χ⁻¹ hp.inv (w + T)
    rw [inv_inv] at h₂
    change (q : ℂ) ^ (-w) * χ.completedLFunction (1 / 2 + (-w + T)) *
          χ⁻¹.completedLFunction (1 / 2 + (-w - T)) = (q : ℂ) ^ w * F₁ w * F₂ w
    rw [show (1 / 2 : ℂ) + (-w + T) = 1 / 2 - (w - T) by ring,
      show (1 / 2 : ℂ) + (-w - T) = 1 / 2 - (w + T) by ring, h₁, h₂]
    have hpowers : (q : ℂ) ^ (-w) * (q : ℂ) ^ (w - T) * (q : ℂ) ^ (w + T) =
        (q : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      congr 1; ring
    change _ = (q : ℂ) ^ w * F₁ w * F₂ w
    calc
      _ = ((q : ℂ) ^ (-w) * (q : ℂ) ^ (w - T) * (q : ℂ) ^ (w + T)) *
          (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * F₁ w * F₂ w := by
            dsimp [F₁, F₂]
            ring
      _ = _ := by rw [hpowers, hroot, mul_one]
  obtain ⟨C₁, _, hC₁⟩ := norm_completedLFunction_right_half_le χ hχ
  obtain ⟨C₂, _, hC₂⟩ := norm_completedLFunction_right_half_le χ⁻¹ hχ'
  let D : ℝ := ‖T‖
  let L (R : ℝ) := C₁ + C₂ + (4 * (1 + D) + Real.log q) * R * Real.log (R + D + 3)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  have hBoundPos (R : ℝ) (hR : 1 ≤ R) (w : ℂ) (hw : 0 ≤ w.re) (hwn : ‖w‖ ≤ R) :
      ‖F w‖ ≤ Real.exp (L R) := by
    have hRD₁ : 1 ≤ R + D := by dsimp [D]; linarith [norm_nonneg T]
    have h₁ := hC₁ (R + D) hRD₁ (w + T)
      (by simpa [hT] using hw) ((norm_add_le w T).trans (by dsimp [D]; linarith))
    have h₂ := hC₂ (R + D) hRD₁ (w - T)
      (by simpa [hT] using hw) ((norm_sub_le w T).trans (by dsimp [D]; linarith))
    have hlog : 1 ≤ Real.log (R + D + 3) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9, norm_nonneg T])
    have hpow : (q : ℝ) ^ w.re ≤ Real.exp (Real.log q * R * Real.log (R + D + 3)) := by
      rw [Real.rpow_def_of_pos hqR]
      apply Real.exp_le_exp.mpr
      calc Real.log q * w.re ≤ Real.log q * R := by
            exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm w).trans hwn) hlogq
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
    have hRD : R + D ≤ (1 + D) * R := by nlinarith [mul_nonneg (norm_nonneg T) (show 0 ≤ R - 1 by linarith)]
    have hBase : 0 ≤ Real.log (R + D + 3) := by linarith
    dsimp only [F]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqR]
    refine (mul_le_mul (mul_le_mul hpow h₁ (norm_nonneg _) (Real.exp_pos _).le)
      h₂ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp only [L]
    have hmul := mul_le_mul_of_nonneg_right hRD hBase
    linarith only [hmul]
  have hBound (R : ℝ) (hR : 1 ≤ R) (w : ℂ) (hw : ‖w‖ ≤ R) : ‖F w‖ ≤ Real.exp (L R) := by
    by_cases h : 0 ≤ w.re
    · exact hBoundPos R hR w h hw
    · rw [← heven w]
      exact hBoundPos R hR (-w) (by simp; linarith) (by simpa using hw)
  have hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0) := by
    convert tendsto_log_div_sq (C₁ + C₂) (4 * (1 + D) + Real.log q) (D + 3) using 1
    funext R; simp [L, add_assoc]
  have hFlog := even_entire_zero_sum_le_logDeriv_any hFd ⟨1, hFne 1 (by simp)⟩ heven
    hAxis L hBound hsmall ∅ (by simp) (z := (x : ℂ)) (by simpa)
  simp only [Finset.sum_empty] at hFlog
  have hne₁ : F₁ x ≠ 0 := fun h => hFne x (by simpa) (by simp [F, h])
  have hne₂ : F₂ x ≠ 0 := fun h => hFne x (by simpa) (by simp [F, h])
  have hpne : (q : ℂ) ^ (x : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
  have hPlog : logDeriv (fun w : ℂ => (q : ℂ) ^ w) (x : ℂ) = (Real.log q : ℂ) := by
    have hd := (hasDerivAt_id (x : ℂ)).const_cpow (.inl hq0)
    simp only [id_eq, mul_one] at hd
    rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hpne]
    exact (Complex.ofReal_log hqR.le).symm
  have hlogF₁ : logDeriv F₁ (x : ℂ) = logDeriv χ.completedLFunction (1 / 2 + ((x : ℂ) + T)) := by
    have hd := ((DirichletCharacter.differentiable_completedLFunction hχ)
      (1 / 2 + ((x : ℂ) + T))).hasDerivAt.comp (x : ℂ)
      (((hasDerivAt_id (x : ℂ)).add_const T).const_add (1 / 2))
    have hd' : HasDerivAt F₁ (deriv χ.completedLFunction (1 / 2 + ((x : ℂ) + T))) (x : ℂ) := by
      simpa only [F₁, Function.comp_def, id_eq, mul_one] using hd
    rw [logDeriv_apply, hd'.deriv, logDeriv_apply]
  have hlogF₂ : logDeriv F₂ (x : ℂ) = logDeriv χ⁻¹.completedLFunction (1 / 2 + ((x : ℂ) - T)) := by
    have hd := ((DirichletCharacter.differentiable_completedLFunction hχ')
      (1 / 2 + ((x : ℂ) - T))).hasDerivAt.comp (x : ℂ)
      (((hasDerivAt_id (x : ℂ)).sub_const T).const_add (1 / 2))
    have hd' : HasDerivAt F₂ (deriv χ⁻¹.completedLFunction (1 / 2 + ((x : ℂ) - T))) (x : ℂ) := by
      simpa only [F₂, Function.comp_def, id_eq, mul_one] using hd
    rw [logDeriv_apply, hd'.deriv, logDeriv_apply]
  have hmirror : 1 / 2 + ((x : ℂ) - T) = conj (1 / 2 + ((x : ℂ) + T)) := by
    apply Complex.ext <;> simp [T]
  change 0 ≤ (logDeriv (fun w => (q : ℂ) ^ w * F₁ w * F₂ w) (x : ℂ)).re at hFlog
  rw [logDeriv_fun_mul (f := fun w => (q : ℂ) ^ w * F₁ w) (g := F₂) (x : ℂ)
      (mul_ne_zero hpne hne₁) hne₂ ((hPd.mul hF₁d) _) (hF₂d _),
    logDeriv_fun_mul (f := fun w => (q : ℂ) ^ w) (g := F₁) (x : ℂ) hpne hne₁ (hPd _) (hF₁d _),
    hPlog, hlogF₁, hlogF₂, hmirror,
    logDeriv_completedLFunction_conj χ⁻¹ hχ', inv_inv] at hFlog
  simp only [add_re, ofReal_re, conj_re] at hFlog
  dsimp [H, T]; simp only [div_ofNat_re, ofReal_re]; linarith

end LWin.Pos
