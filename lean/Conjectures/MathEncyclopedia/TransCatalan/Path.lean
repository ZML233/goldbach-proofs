import Conjectures.MathEncyclopedia.TransCatalan.Dilog
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words

-- SPDX-License-Identifier: Apache-2.0
/-!
Evaluate the word [0,1] between the two primitive fourth roots of unity.
The path stays in the left half-plane and in the open disk except at its
endpoints. All the integrals here are ordinary path integrals.
-/

noncomputable section
namespace CatalanProof
open Complex Set Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves

def ell := log (1 + I)

private def arc (t : ℝ) : ℂ := 2 * t * (t - 1 : ℂ) + (2 * t - 1 : ℂ) * I

@[simp] private lemma arc_zero : arc 0 = -I := by simp [arc]
@[simp] private lemma arc_one : arc 1 = I := by norm_num [arc]

private lemma arc_re (t : ℝ) : (arc t).re = 2*t*(t-1) := by simp [arc]
private lemma arc_im (t : ℝ) : (arc t).im = 2*t-1 := by simp [arc]

private lemma arc_norm (t : ℝ) : ‖arc t‖ = 2*t*(t-1)+1 := by
  have h : ‖arc t‖ ^ 2 = (2*t*(t-1)+1)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, arc_re, arc_im]
    ring
  nlinarith [norm_nonneg (arc t), sq_nonneg (2*t-1)]

private lemma arc_ne (t : ℝ) : arc t ≠ 0 := by
  intro h
  have := arc_norm t
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg (2*t-1)]

private lemma arc_re_nonpos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (arc t).re ≤ 0 := by
  rw [arc_re]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht.1) (sub_nonpos.mpr ht.2)

private lemma arc_norm_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ‖arc t‖ < 1 := by
  rw [arc_norm]
  have := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ) < 2) ht.1) (sub_neg.mpr ht.2)
  linarith

private lemma arc_cont : Continuous arc := by unfold arc; fun_prop
private lemma arc_diff (t : ℝ) : DifferentiableAt ℝ arc t := by unfold arc; fun_prop

private lemma slit_neg {z : ℂ} (hz : z ≠ 0) (hr : z.re ≤ 0) : -z ∈ slitPlane := by
  rcases hr.lt_or_eq with h|h
  · exact Or.inl (by simpa using h)
  · right
    simp only [neg_im, neg_ne_zero]
    exact fun e => hz (Complex.ext h e)

private lemma slit_sub {z : ℂ} (hr : z.re ≤ 0) : 1 - z ∈ slitPlane :=
  Or.inl (by simp only [sub_re, one_re]; linarith)

variable {p : Bool ↪ ℂ} {x y : poleDomain p}

private lemma inner_log (hp : p true = 1)
    (γ : Path x y) (hγ : ∀ t, (γ t : ℂ).re ≤ 0) :
    iteratedIntegral (.mk γ) [poleForm p true] =
      log (1 - (γ 1 : ℂ)) - log (1 - (γ 0 : ℂ)) := by
  refine single_pole_log p _ γ (fun t => log (1 - (γ t : ℂ))) ?_ ?_
  · exact (continuous_const.sub (continuous_subtype_val.comp γ.continuous)).clog
      (fun t => slit_sub (hγ t))
  intro t
  rw [exp_sub, exp_log (slitPlane_ne_zero (slit_sub (hγ t))),
    exp_log (slitPlane_ne_zero (slit_sub (hγ 0))), hp, ← neg_sub (γ t : ℂ),
    ← neg_sub (γ 0 : ℂ), neg_div_neg_eq]

private lemma pole_derivative (γ : Path x y) (hg : ∀ t, (γ t : ℂ) = arc t)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (a : Bool) (w : List (OneForm (poleDomain p))) :
    HasDerivAt (fun s => iteratedIntegral (segmentTo γ s) (poleForm p a :: w))
      (deriv arc t / (arc t - p a) * iteratedIntegral (segmentTo γ t) w) t := by
  classical
  let f (z : ℂ) : poleDomain p := if hz : z ∈ poleDomain p then ⟨z, hz⟩ else x
  have hv {z : ℂ} (hz : z ∈ poleDomain p) : (f z : ℂ) = z := by simp [f, hz]
  have hz : arc t ∈ poleDomain p := by
    rw [← hg ⟨t, Ioo_subset_Icc_self ht⟩]
    exact (γ _).property
  have he : (fun z => (f z : ℂ)) =ᶠ[𝓝 (arc t)] id :=
    ((poleDomain_open p).eventually_mem hz).mono fun _ h => hv h
  have hf : HolAt f (arc t) := regAt_subtype.mpr (regAt_id.congr he.symm)
  have eq : γ.extend =ᶠ[𝓝 t] f ∘ arc := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [γ.extend_apply (Ioo_subset_Icc_self hs), Function.comp_apply]
    apply Subtype.ext
    rw [hg]
    exact (hv (by rw [← hg ⟨s, Ioo_subset_Icc_self hs⟩]; exact (γ _).property)).symm
  have hd := (iteratedIntegral_deriv_cons (segmentTo γ t) (poleForm p a) w).branch_real
    (branchAt_segmentTo γ t) hf (arc_diff t).hasDerivAt eq
  rw [poleForm_eval _ _ hf, he.deriv_eq, deriv_id, hv hz] at hd
  convert hd using 1
  ring

private lemma eval_arc (h0 : p false = 0) (h1 : p true = 1)
    (γ : Path x y) (hg : ∀ t, (γ t : ℂ) = arc t) :
    iteratedIntegral (.mk γ) [poleForm p false] = -tatePeriod / 2 ∧
    iteratedIntegral (.mk γ) [poleForm p false, poleForm p true] -
      tatePeriod / 2 * ell = -2 * I * value := by
  have hr (s : unitInterval) : (γ s : ℂ).re ≤ 0 := by rw [hg]; exact arc_re_nonpos s.property
  have hn (s : unitInterval) : (γ s : ℂ) ≠ 0 := by rw [hg]; exact arc_ne _
  have hw : iteratedIntegral (.mk γ) [poleForm p false] = -tatePeriod / 2 := by
    rw [single_pole_log p _ γ (fun t => log (-(γ t : ℂ))) (by
      exact (continuous_subtype_val.comp γ.continuous).neg.clog (fun s => slit_neg (hn s) (hr s)))]
    · rw [hg, hg]; simp [Complex.log_neg_I, Complex.log_I, tatePeriod]; ring
    intro t
    rw [exp_sub, exp_log (neg_ne_zero.mpr (hn _)), exp_log (neg_ne_zero.mpr (hn _)), h0]
    simp
  refine ⟨hw, ?_⟩
  let w := poleForm p false
  let v := poleForm p true
  let F (l : List (OneForm (poleDomain p))) (s : ℝ) := iteratedIntegral (segmentTo γ s) l
  have hc (l) : Continuous (F l) := continuous_iff_continuousAt.mpr fun t =>
    iteratedIntegral_continuousAt (branchAt_segmentTo γ t) l
  let H (s : ℝ) := F [w,v] s + F [w] s * ell + li (arc s)
  have hC : ContinuousOn H (Icc 0 1) := by
    refine ((hc _).add ((hc _).mul continuous_const)).continuousOn.add
      (continuous_li.comp arc_cont.continuousOn ?_)
    intro s hs
    change ‖arc s‖ ≤ 1
    rw [arc_norm, ← arc_re]
    linarith [arc_re_nonpos hs]
  have hD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt H 0 t := by
    have hin : F [v] t = log (1 - arc t) - ell := by
      let u : unitInterval := ⟨t, Ioo_subset_Icc_self ht⟩
      change iteratedIntegral (segmentTo γ u) [poleForm p true] = _
      rw [iteratedIntegral_segmentTo, inner_log h1 (γ.subpath 0 u) (fun _ => hr _)]
      rw [(γ.subpath 0 u).target, (γ.subpath 0 u).source, hg, hg]
      simp [ell, u]
    have hA := pole_derivative γ hg ht false [v]
    have hB := pole_derivative γ hg ht false []
    have hL := (deriv_li (arc_norm_lt ht) (arc_ne t)).comp t (arc_diff t).hasDerivAt
    change iteratedIntegral (segmentTo γ t) [v] = _ at hin
    rw [h0, hin, sub_zero] at hA
    rw [h0, iteratedIntegral_nil, sub_zero] at hB
    convert (hA.add (hB.mul_const ell)).add hL using 1
    · rfl
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hC
    (f' := fun _ => 0) hD (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero, H, F, iteratedIntegral_segmentTo_zero,
    iteratedIntegral_segmentTo_one, iteratedIntegral_refl_cons, arc_one, arc_zero, w, v, hw] at h
  linear_combination -h - li_diff

theorem path_values (h0 : p false = 0) (h1 : p true = 1)
    (hx : (x : ℂ) = -I) (hy : (y : ℂ) = I) :
    ∃ γ : πpath x y,
      iteratedIntegral γ [poleForm p false] = -tatePeriod / 2 ∧
      iteratedIntegral γ [poleForm p false, poleForm p true] -
        tatePeriod / 2 * ell = -2 * I * value := by
  have hmem (t : unitInterval) : arc t ∈ poleDomain p := by
    rw [mem_poleDomain]
    rintro (_|_)
    · rw [h0]; exact arc_ne _
    · rw [h1]; intro he
      have := arc_re_nonpos t.property
      rw [he, one_re] at this
      norm_num at this
  let γ : Path x y := ⟨⟨_, (arc_cont.comp continuous_subtype_val).subtype_mk hmem⟩,
    Subtype.ext (arc_zero.trans hx.symm), Subtype.ext (arc_one.trans hy.symm)⟩
  exact ⟨.mk γ, eval_arc h0 h1 γ (fun _ => rfl)⟩
end CatalanProof
