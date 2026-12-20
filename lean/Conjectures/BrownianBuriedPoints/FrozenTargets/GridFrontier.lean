import Conjectures.BrownianBuriedPoints.FrozenTargets.Defs
import Conjectures.BrownianBuriedPoints.Splice.LocalAccessMain

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.GridAccess
open Conjectures.BrownianBuriedPoints.LocalAccess

noncomputable section

/-! ### Part 1: Elementary planar topology helpers -/

lemma frontier_nonempty_of_ne_empty_univ {W : Set ℂ}
    (hW : W.Nonempty) (hWc : Wᶜ.Nonempty) : (frontier W).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl_sub : closure W ⊆ interior W := by
    intro z hz
    by_contra hni
    have : z ∈ (∅ : Set ℂ) := hempty ▸ ⟨hz, hni⟩
    exact this
  have hW_eq_int : W = interior W := Set.Subset.antisymm (subset_closure.trans hcl_sub) interior_subset
  have hW_eq_cl : W = closure W := Set.Subset.antisymm subset_closure (hcl_sub.trans interior_subset)
  have hW_open : IsOpen W := hW_eq_int ▸ isOpen_interior
  have hW_closed : IsClosed W := hW_eq_cl ▸ isClosed_closure
  have hmem := isPreconnected_univ W Wᶜ hW_open hW_closed.isOpen_compl
    (fun z _ => by by_cases hz : z ∈ W <;> simp)
    (by rcases hW with ⟨w, hw⟩; exact ⟨w, trivial, hw⟩)
    (by rcases hWc with ⟨w, hw⟩; exact ⟨w, trivial, hw⟩)
  rcases hmem with ⟨w, _, hw, hwc⟩
  exact hwc hw

lemma frontier_connectedComponentIn_compl_subset {S : Set ℂ} (hS : IsClosed S) (y : ℂ) :
    frontier (connectedComponentIn Sᶜ y) ⊆ S := by
  set G := connectedComponentIn Sᶜ y
  have hG_open : IsOpen G :=
    Conjectures.BrownianBuriedPoints.LocalAccessMain.isOpen_connectedComponentIn_complex
      hS.isOpen_compl y
  intro p hp
  by_contra hpS
  have hp_notG : p ∉ G := by
    intro h
    exact hp.2 (hG_open.interior_eq.symm ▸ h)
  set H := connectedComponentIn Sᶜ p
  have hH_open : IsOpen H :=
    Conjectures.BrownianBuriedPoints.LocalAccessMain.isOpen_connectedComponentIn_complex
      hS.isOpen_compl p
  have hpH : p ∈ H := mem_connectedComponentIn hpS
  obtain ⟨q, hqH, hqG⟩ := mem_closure_iff.mp hp.1 H hH_open hpH
  have hG_eq : G = connectedComponentIn Sᶜ q := connectedComponentIn_eq hqG
  have hH_eq : H = connectedComponentIn Sᶜ q := connectedComponentIn_eq hqH
  exact hp_notG (hG_eq.trans hH_eq.symm ▸ hpH)

private lemma connected_meets_frontier {Γ W : Set ℂ} (hΓ : IsConnected Γ) (hW : IsOpen W)
    (h1 : (Γ ∩ W).Nonempty) (h2 : (Γ ∩ Wᶜ).Nonempty) : (Γ ∩ frontier W).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcov : Γ ⊆ W ∪ (closure W)ᶜ := by
    intro z hz
    by_cases hzW : z ∈ W
    · exact Or.inl hzW
    · refine Or.inr fun hzcl => ?_
      have hzfr : z ∈ frontier W := ⟨hzcl, fun hzi => hzW (interior_subset hzi)⟩
      have : z ∈ (∅ : Set ℂ) := hempty ▸ ⟨hz, hzfr⟩
      exact this
  have h2' : (Γ ∩ (closure W)ᶜ).Nonempty := by
    rcases h2 with ⟨z, hzΓ, hzW⟩
    refine ⟨z, hzΓ, fun hzcl => ?_⟩
    have hzfr : z ∈ frontier W := ⟨hzcl, fun hzi => hzW (interior_subset hzi)⟩
    have : z ∈ (∅ : Set ℂ) := hempty ▸ ⟨hzΓ, hzfr⟩
    exact this
  have hmem := hΓ.isPreconnected W (closure W)ᶜ hW isClosed_closure.isOpen_compl hcov h1 h2'
  rcases hmem with ⟨z, _, hzW, hznc⟩
  exact hznc (subset_closure hzW)

private lemma homeomorph_image_connectedComponentIn (φ : ℂ ≃ₜ ℂ) (U : Set ℂ) (u : ℂ) :
    φ '' connectedComponentIn U u = connectedComponentIn (φ '' U) (φ u) := by
  apply Set.Subset.antisymm
  · by_cases hu : u ∈ U
    · have hconn := (isConnected_connectedComponentIn_iff.mpr hu).image φ φ.continuous.continuousOn
      exact hconn.isPreconnected.subset_connectedComponentIn ⟨u, mem_connectedComponentIn hu, rfl⟩
        (Set.image_mono (connectedComponentIn_subset U u))
    · have hE : connectedComponentIn U u = ∅ := by simp [connectedComponentIn, hu]
      rw [hE, Set.image_empty]
      exact Set.empty_subset _
  · intro w hw
    have hφu : φ u ∈ φ '' U := by
      by_contra h
      have hE : connectedComponentIn (φ '' U) (φ u) = ∅ := by simp [connectedComponentIn, h]
      rw [hE] at hw
      exact hw
    have hu : u ∈ U := by
      rcases hφu with ⟨u', hu', heq⟩
      rwa [← φ.injective heq]
    have hconn := (isConnected_connectedComponentIn_iff.mpr hφu).image φ.symm
      φ.symm.continuous.continuousOn
    have hsub : φ.symm '' connectedComponentIn (φ '' U) (φ u) ⊆ connectedComponentIn U u := by
      refine hconn.isPreconnected.subset_connectedComponentIn
        ⟨φ u, mem_connectedComponentIn hφu, φ.symm_apply_apply u⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      rcases connectedComponentIn_subset _ _ hv with ⟨v', hv', rfl⟩
      simpa [φ.symm_apply_apply] using hv'
    exact ⟨φ.symm w, hsub ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩

lemma isConnected_compl_closedBall (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {w : ℂ | R < dist w x} := by
  set E := {w : ℂ | R < dist w x}
  set H1 := {w : ℂ | x.re + R < w.re}
  set H2 := {w : ℂ | x.im + R < w.im}
  set H3 := {w : ℂ | w.re < x.re - R}
  set H4 := {w : ℂ | w.im < x.im - R}
  have hH1_sub : H1 ⊆ E := by
    intro w hw
    have h1 : R < (w - x).re := by simp only [Complex.sub_re]; linarith [show x.re + R < w.re from hw]
    have h2 : |(w - x).re| ≤ dist w x := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm (w - x)
    exact h1.trans_le ((le_abs_self _).trans h2)
  have hH2_sub : H2 ⊆ E := by
    intro w hw
    have h1 : R < (w - x).im := by simp only [Complex.sub_im]; linarith [show x.im + R < w.im from hw]
    have h2 : |(w - x).im| ≤ dist w x := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm (w - x)
    exact h1.trans_le ((le_abs_self _).trans h2)
  have hH3_sub : H3 ⊆ E := by
    intro w hw
    have h1 : R < -(w - x).re := by simp only [Complex.sub_re]; linarith [show w.re < x.re - R from hw]
    have h2 : |(w - x).re| ≤ dist w x := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm (w - x)
    exact h1.trans_le ((neg_le_abs _).trans h2)
  have hH4_sub : H4 ⊆ E := by
    intro w hw
    have h1 : R < -(w - x).im := by simp only [Complex.sub_im]; linarith [show w.im < x.im - R from hw]
    have h2 : |(w - x).im| ≤ dist w x := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm (w - x)
    exact h1.trans_le ((neg_le_abs _).trans h2)
  have hconv_gt : ∀ (c a b x1 x2 : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → c < x1 → c < x2 →
      c < a * x1 + b * x2 := by
    intro c a b x1 x2 ha hb hab h1 h2
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; simp [h2]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1' : a * c < a * x1 := mul_lt_mul_of_pos_left h1 ha'
      have h2' : b * c ≤ b * x2 := mul_le_mul_of_nonneg_left h2.le hb
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  have hconv1 : Convex ℝ H1 := by
    intro u hu v hv a b ha hb hab
    change x.re + R < (a • u + b • v).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact hconv_gt (x.re + R) a b u.re v.re ha hb hab hu hv
  have hconv2 : Convex ℝ H2 := by
    intro u hu v hv a b ha hb hab
    change x.im + R < (a • u + b • v).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact hconv_gt (x.im + R) a b u.im v.im ha hb hab hu hv
  have hconv3 : Convex ℝ H3 := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v).re < x.re - R
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h := hconv_gt (-(x.re - R)) a b (-u.re) (-v.re) ha hb hab
      (by linarith [show u.re < x.re - R from hu]) (by linarith [show v.re < x.re - R from hv])
    linarith
  have hconv4 : Convex ℝ H4 := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v).im < x.im - R
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have h := hconv_gt (-(x.im - R)) a b (-u.im) (-v.im) ha hb hab
      (by linarith [show u.im < x.im - R from hu]) (by linarith [show v.im < x.im - R from hv])
    linarith
  let p12 : ℂ := x + ((R + 1 : ℝ) : ℂ) + ((R + 1 : ℝ) : ℂ) * Complex.I
  let p23 : ℂ := x - ((R + 1 : ℝ) : ℂ) + ((R + 1 : ℝ) : ℂ) * Complex.I
  let p34 : ℂ := x - ((R + 1 : ℝ) : ℂ) - ((R + 1 : ℝ) : ℂ) * Complex.I
  have hp12_1 : p12 ∈ H1 := by
    change x.re + R < p12.re
    simp only [p12, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    linarith
  have hp12_2 : p12 ∈ H2 := by
    change x.im + R < p12.im
    simp only [p12, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
    linarith
  have hp23_2 : p23 ∈ H2 := by
    change x.im + R < p23.im
    simp only [p23, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, sub_zero, add_zero]
    linarith
  have hp23_3 : p23 ∈ H3 := by
    change p23.re < x.re - R
    simp only [p23, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    linarith
  have hp34_3 : p34 ∈ H3 := by
    change p34.re < x.re - R
    simp only [p34, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    linarith
  have hp34_4 : p34 ∈ H4 := by
    change p34.im < x.im - R
    simp only [p34, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, sub_zero, add_zero]
    linarith
  set H := ((H1 ∪ H2) ∪ H3) ∪ H4
  have hH_conn : IsConnected H :=
    (((hconv1.isConnected ⟨p12, hp12_1⟩).union ⟨p12, hp12_1, hp12_2⟩
      (hconv2.isConnected ⟨p12, hp12_2⟩)).union ⟨p23, Or.inr hp23_2, hp23_3⟩
      (hconv3.isConnected ⟨p23, hp23_3⟩)).union ⟨p34, Or.inr hp34_3, hp34_4⟩
      (hconv4.isConnected ⟨p34, hp34_4⟩)
  have hH_sub : H ⊆ E :=
    Set.union_subset (Set.union_subset (Set.union_subset hH1_sub hH2_sub) hH3_sub) hH4_sub
  have hp12_H : p12 ∈ H := Or.inl (Or.inl (Or.inl hp12_1))
  have hp12_E : p12 ∈ E := hH_sub hp12_H
  have hH_comp : H ⊆ connectedComponentIn E p12 :=
    hH_conn.isPreconnected.subset_connectedComponentIn hp12_H hH_sub
  have hE_eq : E = connectedComponentIn E p12 := by
    apply Set.Subset.antisymm _ (connectedComponentIn_subset E p12)
    intro z hzE
    let ray : Set ℂ := (fun t : ℝ => x + (t : ℂ) * (z - x)) '' Set.Ici (1 : ℝ)
    have hray_conn : IsConnected ray :=
      isConnected_Ici.image _ (by fun_prop)
    have hray_sub : ray ⊆ E := by
      rintro _ ⟨t, ht, rfl⟩
      change R < dist (x + (t : ℂ) * (z - x)) x
      have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      have hz' : R < ‖z - x‖ := by rw [← dist_eq_norm]; exact hzE
      nlinarith
    have hz_ray : z ∈ ray := ⟨1, Set.mem_Ici.mpr le_rfl, by simp⟩
    let q : ℂ := x + ((2 : ℝ) : ℂ) * (z - x)
    have hq_ray : q ∈ ray := ⟨2, by norm_num, rfl⟩
    have hq_H : q ∈ H := by
      by_contra hqnot
      simp only [H, H1, H2, H3, H4, Set.mem_union, Set.mem_ofPred_eq, not_or] at hqnot
      rcases hqnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hqre : q.re = x.re + 2 * (z - x).re := by
        simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hqim : q.im = x.im + 2 * (z - x).im := by
        simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
      have ha1 : |2 * (z - x).re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
      have ha2 : |2 * (z - x).im| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq1 : (2 * (z - x).re) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (2 * (z - x).re)]
      have hsq2 : (2 * (z - x).im) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (2 * (z - x).im)]
      have hnorm_sq : ‖z - x‖ ^ 2 = (z - x).re ^ 2 + (z - x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hz' : R < ‖z - x‖ := by rw [← dist_eq_norm]; exact hzE
      nlinarith
    have hq_comp : q ∈ connectedComponentIn E p12 := hH_comp hq_H
    rw [connectedComponentIn_eq hq_comp]
    exact hray_conn.isPreconnected.subset_connectedComponentIn hq_ray hray_sub hz_ray
  rw [hE_eq]
  exact isConnected_connectedComponentIn_iff.mpr hp12_E

lemma isConnected_punctured_ball (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball z r \ {z}) := by
  set B1 := {w ∈ Metric.ball z r | z.re < w.re}
  set B2 := {w ∈ Metric.ball z r | z.im < w.im}
  set B3 := {w ∈ Metric.ball z r | w.re < z.re}
  set B4 := {w ∈ Metric.ball z r | w.im < z.im}
  have hconv_gt : ∀ (c a b x1 x2 : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → c < x1 → c < x2 →
      c < a * x1 + b * x2 := by
    intro c a b x1 x2 ha hb hab h1 h2
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; simp [h2]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1' : a * c < a * x1 := mul_lt_mul_of_pos_left h1 ha'
      have h2' : b * c ≤ b * x2 := mul_le_mul_of_nonneg_left h2.le hb
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  have hconv1 : Convex ℝ B1 := by
    intro u hu v hv a b ha hb hab
    refine ⟨convex_ball z r hu.1 hv.1 ha hb hab, ?_⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact hconv_gt z.re a b u.re v.re ha hb hab hu.2 hv.2
  have hconv2 : Convex ℝ B2 := by
    intro u hu v hv a b ha hb hab
    refine ⟨convex_ball z r hu.1 hv.1 ha hb hab, ?_⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact hconv_gt z.im a b u.im v.im ha hb hab hu.2 hv.2
  have hconv3 : Convex ℝ B3 := by
    intro u hu v hv a b ha hb hab
    refine ⟨convex_ball z r hu.1 hv.1 ha hb hab, ?_⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h := hconv_gt (-z.re) a b (-u.re) (-v.re) ha hb hab
      (by linarith [hu.2]) (by linarith [hv.2])
    linarith
  have hconv4 : Convex ℝ B4 := by
    intro u hu v hv a b ha hb hab
    refine ⟨convex_ball z r hu.1 hv.1 ha hb hab, ?_⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have h := hconv_gt (-z.im) a b (-u.im) (-v.im) ha hb hab
      (by linarith [hu.2]) (by linarith [hv.2])
    linarith
  let q12 : ℂ := z + ((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I
  let q23 : ℂ := z - ((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I
  let q34 : ℂ := z - ((r / 4 : ℝ) : ℂ) - ((r / 4 : ℝ) : ℂ) * Complex.I
  have hball_pt : ∀ s1 s2 : ℝ, |s1| = r / 4 → |s2| = r / 4 →
      z + (s1 : ℂ) + (s2 : ℂ) * Complex.I ∈ Metric.ball z r := by
    intro s1 s2 hs1 hs2
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z + (s1 : ℂ) + (s2 : ℂ) * Complex.I - z = (s1 : ℂ) + (s2 : ℂ) * Complex.I := by ring
    rw [hdiff]
    have hsq : ‖(s1 : ℂ) + (s2 : ℂ) * Complex.I‖ ^ 2 < r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      have h1 : s1 ^ 2 = (r / 4) ^ 2 := by rw [← sq_abs, hs1]
      have h2 : s2 ^ 2 = (r / 4) ^ 2 := by rw [← sq_abs, hs2]
      nlinarith
    nlinarith [norm_nonneg ((s1 : ℂ) + (s2 : ℂ) * Complex.I)]
  have hq12_b : q12 ∈ Metric.ball z r :=
    hball_pt (r / 4) (r / 4) (abs_of_pos (by linarith)) (abs_of_pos (by linarith))
  have hq23_b : q23 ∈ Metric.ball z r := by
    have heq : q23 = z + ((-(r / 4) : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I := by
      simp [q23, sub_eq_add_neg]
    rw [heq]
    exact hball_pt (-(r / 4)) (r / 4) (by rw [abs_neg, abs_of_pos (by linarith)]) (abs_of_pos (by linarith))
  have hq34_b : q34 ∈ Metric.ball z r := by
    have heq : q34 = z + ((-(r / 4) : ℝ) : ℂ) + ((-(r / 4) : ℝ) : ℂ) * Complex.I := by
      simp [q34, sub_eq_add_neg]
    rw [heq]
    exact hball_pt (-(r / 4)) (-(r / 4))
      (by rw [abs_neg, abs_of_pos (by linarith)]) (by rw [abs_neg, abs_of_pos (by linarith)])
  have hq12_1 : q12 ∈ B1 := ⟨hq12_b, by
    simp only [q12, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]; linarith⟩
  have hq12_2 : q12 ∈ B2 := ⟨hq12_b, by
    simp only [q12, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]; linarith⟩
  have hq23_2 : q23 ∈ B2 := ⟨hq23_b, by
    simp only [q23, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, sub_zero, add_zero]; linarith⟩
  have hq23_3 : q23 ∈ B3 := ⟨hq23_b, by
    simp only [q23, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]; linarith⟩
  have hq34_3 : q34 ∈ B3 := ⟨hq34_b, by
    simp only [q34, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]; linarith⟩
  have hq34_4 : q34 ∈ B4 := ⟨hq34_b, by
    simp only [q34, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, sub_zero, add_zero]; linarith⟩
  have heq : Metric.ball z r \ {z} = ((B1 ∪ B2) ∪ B3) ∪ B4 := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, B1, B2, B3, B4, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwb, hwne⟩
      by_cases hre : w.re = z.re
      · have him : w.im ≠ z.im := fun h => hwne (Complex.ext hre h)
        rcases lt_or_gt_of_ne him with h | h
        · exact Or.inr ⟨hwb, h⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hwb, h⟩))
      · rcases lt_or_gt_of_ne hre with h | h
        · exact Or.inl (Or.inr ⟨hwb, h⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hwb, h⟩))
    · rintro (((⟨hwb, h⟩ | ⟨hwb, h⟩) | ⟨hwb, h⟩) | ⟨hwb, h⟩)
      · exact ⟨hwb, fun he => by subst he; linarith⟩
      · exact ⟨hwb, fun he => by subst he; linarith⟩
      · exact ⟨hwb, fun he => by subst he; linarith⟩
      · exact ⟨hwb, fun he => by subst he; linarith⟩
  rw [heq]
  exact (((hconv1.isConnected ⟨q12, hq12_1⟩).union ⟨q12, hq12_1, hq12_2⟩
    (hconv2.isConnected ⟨q12, hq12_2⟩)).union ⟨q23, Or.inr hq23_2, hq23_3⟩
    (hconv3.isConnected ⟨q23, hq23_3⟩)).union ⟨q34, Or.inr hq34_3, hq34_4⟩
    (hconv4.isConnected ⟨q34, hq34_4⟩)

/-! ### Part 2: Connectedness of `frontier (connectedComponentIn Sᶜ y)` via Grid Parity -/

private def GridReach (C : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun p q => GridAdj p q ∧ p ∈ C ∧ q ∈ C) a b

private lemma gridAdj_symm {p q : ℤ × ℤ} (h : GridAdj p q) : GridAdj q p := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (by ext <;> simp))
  · exact Or.inl (by ext <;> simp)
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp)))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))

private lemma gridReach_symm {C : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (h : GridReach C a b) :
    GridReach C b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨gridAdj_symm hstep.1, hstep.2.2, hstep.2.1⟩ ih

private lemma gridReach_mem_right {C : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (ha : a ∈ C) (h : GridReach C a b) : b ∈ C := by
  induction h with
  | refl => exact ha
  | tail _ hstep _ => exact hstep.2.2

private lemma gridReach_mono_comp {C : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (_ha : a ∈ C) (h : GridReach C a b) :
    GridReach {w | w ∈ C ∧ GridReach C a w} a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hprev hstep ih =>
    refine Relation.ReflTransGen.tail ih ⟨hstep.1, ⟨hstep.2.1, hprev⟩,
      ⟨hstep.2.2, Relation.ReflTransGen.tail hprev hstep⟩⟩

private lemma gridReach_mono {C₁ C₂ : Set (ℤ × ℤ)} (hsub : C₁ ⊆ C₂) {a b : ℤ × ℤ}
    (h : GridReach C₁ a b) : GridReach C₂ a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih ⟨hs.1, hsub hs.2.1, hsub hs.2.2⟩

private lemma gridReach_const {C : Set (ℤ × ℤ)} {f : ℤ × ℤ → ZMod 2}
    (hstep : ∀ p q, GridAdj p q → p ∈ C → q ∈ C → f p = f q)
    {a b : ℤ × ℤ} (h : GridReach C a b) : f a = f b := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (hstep _ _ hs.1 hs.2.1 hs.2.2)

private lemma gridReach_block3 {C : Set (ℤ × ℤ)} {c0 c : ℤ × ℤ}
    (hblk : ∀ dx dy : ℤ, |dx| ≤ 1 → |dy| ≤ 1 → (c0.1 + dx, c0.2 + dy) ∈ C)
    (hx : |c.1 - c0.1| ≤ 1) (hy : |c.2 - c0.2| ≤ 1) :
    GridReach C c0 c := by
  have hc0 : c0 ∈ C := by simpa using hblk 0 0 (by simp) (by simp)
  have hmid_mem : (c.1, c0.2) ∈ C := by
    have h := hblk (c.1 - c0.1) 0 hx (by simp)
    simpa [add_sub_cancel] using h
  have hc_mem : c ∈ C := by
    have h := hblk (c.1 - c0.1) (c.2 - c0.2) hx hy
    simpa [add_sub_cancel] using h
  have h1 : GridReach C c0 (c.1, c0.2) := by
    have hdx := abs_le.mp hx
    rcases (show c.1 = c0.1 ∨ c.1 = c0.1 + 1 ∨ c.1 = c0.1 - 1 by omega) with h | h | h
    · rw [h]; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Or.inl (Prod.ext h rfl), hc0, hmid_mem⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inl (Prod.ext h rfl)), hc0, hmid_mem⟩
  have h2 : GridReach C (c.1, c0.2) c := by
    have hdy := abs_le.mp hy
    rcases (show c.2 = c0.2 ∨ c.2 = c0.2 + 1 ∨ c.2 = c0.2 - 1 by omega) with h | h | h
    · rw [show c = (c.1, c0.2) from Prod.ext rfl h]; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inr (Or.inl (Prod.ext rfl h))), hmid_mem, hc_mem⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inr (Or.inr (Prod.ext rfl h))), hmid_mem, hc_mem⟩
  exact h1.trans h2

private lemma gridReach_vert {C : Set (ℤ × ℤ)} (x : ℤ)
    (hline : ∀ y : ℤ, (x, y) ∈ C) (y : ℤ) :
    GridReach C (x, 0) (x, y) := by
  by_cases hy : 0 ≤ y
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hy
    subst hn; clear hy
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine Relation.ReflTransGen.tail ih ⟨Or.inr (Or.inr (Or.inl ?_)), hline _, hline _⟩
      ext <;> simp [Nat.cast_add, Nat.cast_one]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -y by omega)
    have hy' : y = -(n : ℤ) := by omega
    subst hy'; clear hy hn
    induction n with
    | zero =>
      change GridReach C (x, 0) (x, -((0 : ℕ) : ℤ))
      simp only [Nat.cast_zero, neg_zero]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine Relation.ReflTransGen.tail ih ⟨Or.inr (Or.inr (Or.inr ?_)), hline _, hline _⟩
      ext <;> simp [Nat.cast_add, Nat.cast_one]; omega

private lemma parity_eq_of_gridAdj {h v : ℤ × ℤ → ZMod 2} {B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    {p q : ℤ × ℤ} (hadj : GridAdj p q)
    (hH0 : ∀ e, ((p = e ∧ q = (e.1, e.2 - 1)) ∨ (q = e ∧ p = (e.1, e.2 - 1))) → h e = 0)
    (hV0 : ∀ e, ((p = e ∧ q = (e.1 - 1, e.2)) ∨ (q = e ∧ p = (e.1 - 1, e.2))) → v e = 0) :
    parity v B p = parity v B q := by
  rcases hadj with rfl | rfl | rfl | rfl
  · have hst := parity_step_right v B p (fun k hk => hsuppV k p.2 hk)
    have hv : v (p.1 + 1, p.2) = 0 := hV0 (p.1 + 1, p.2) (Or.inr ⟨rfl, by ext <;> simp⟩)
    rw [hv] at hst; exact zmod2_eq_of_add_eq_zero hst
  · have hst := parity_step_right v B (p.1 - 1, p.2) (fun k hk => hsuppV k p.2 hk)
    have hp1 : ((p.1 - 1, p.2).1 + 1, (p.1 - 1, p.2).2) = p := by ext <;> simp
    rw [hp1] at hst
    have hv : v p = 0 := hV0 p (Or.inl ⟨rfl, rfl⟩)
    rw [hv] at hst; exact (zmod2_eq_of_add_eq_zero hst).symm
  · have hst := parity_step_up h v B p hbd (fun k hk => hsuppH k (p.2 + 1) hk)
    have hh : h (p.1, p.2 + 1) = 0 := hH0 (p.1, p.2 + 1) (Or.inr ⟨rfl, by ext <;> simp⟩)
    rw [hh] at hst; exact zmod2_eq_of_add_eq_zero hst
  · have hst := parity_step_up h v B (p.1, p.2 - 1) hbd (fun k hk => hsuppH k ((p.2 - 1) + 1) hk)
    have hp1 : ((p.1, p.2 - 1).1, (p.1, p.2 - 1).2 + 1) = p := by ext <;> simp
    rw [hp1] at hst
    have hh : h p = 0 := hH0 p (Or.inl ⟨rfl, rfl⟩)
    rw [hh] at hst; exact (zmod2_eq_of_add_eq_zero hst).symm

private lemma isPreconnected_gridBdry
    {A_cells : Finset (ℤ × ℤ)} {E_cells : Set (ℤ × ℤ)} {c_a c_b : ℤ × ℤ} {B_big : ℤ}
    {H_E V_E : Finset (ℤ × ℤ)} {h_E v_E : ℤ × ℤ → ZMod 2}
    (hcb_not_A : c_b ∉ A_cells)
    (hA_reach : ∀ c ∈ A_cells, GridReach (A_cells : Set (ℤ × ℤ)) c_a c)
    (hE_eq : E_cells = {c | GridReach (A_cells : Set (ℤ × ℤ))ᶜ c_b c})
    (hE_not_A : ∀ c ∈ E_cells, c ∉ A_cells)
    (hE_same_H : ∀ e, (e ∈ E_cells ↔ (e.1, e.2 - 1) ∈ E_cells) → h_E e = 0)
    (hE_same_V : ∀ e, (e ∈ E_cells ↔ (e.1 - 1, e.2) ∈ E_cells) → v_E e = 0)
    (hE_bdry : ∀ p : ℤ × ℤ, bdry h_E v_E p = 0)
    (hE_H_sides : ∀ e, h_E e ≠ 0 →
      (e ∈ E_cells ∧ (e.1, e.2 - 1) ∈ A_cells) ∨ ((e.1, e.2 - 1) ∈ E_cells ∧ e ∈ A_cells))
    (hE_V_sides : ∀ e, v_E e ≠ 0 →
      (e ∈ E_cells ∧ (e.1 - 1, e.2) ∈ A_cells) ∨ ((e.1 - 1, e.2) ∈ E_cells ∧ e ∈ A_cells))
    (hE_suppH : ∀ k y : ℤ, B_big ≤ k → h_E (k, y) = 0)
    (hE_suppV : ∀ k y : ℤ, B_big < k → v_E (k, y) = 0)
    (hH_E_iff : ∀ e, e ∈ H_E ↔ h_E e ≠ 0)
    (hV_E_iff : ∀ e, e ∈ V_E ↔ v_E e ≠ 0) :
    IsPreconnected ((⋃ e ∈ H_E, hSeg e) ∪ (⋃ e ∈ V_E, vSeg e)) := by
  classical
  set Γ : Set ℂ := (⋃ e ∈ H_E, hSeg e) ∪ (⋃ e ∈ V_E, vSeg e)
  by_contra hnotpre
  unfold IsPreconnected at hnotpre
  push Not at hnotpre
  rcases hnotpre with ⟨U1, U2, hU1, hU2, hcov, hne1, hne2, hdisj12⟩
  have hno12 : ∀ z ∈ Γ, ¬ (z ∈ U1 ∧ z ∈ U2) := fun z hz ⟨hz1, hz2⟩ => by
    have : z ∈ (∅ : Set ℂ) := hdisj12 ▸ ⟨hz, hz1, hz2⟩
    exact this
  have hseg_dich : ∀ {seg : Set ℂ}, IsConnected seg → seg ⊆ Γ →
      (seg ⊆ U1 ∧ Disjoint seg U2) ∨ (seg ⊆ U2 ∧ Disjoint seg U1) := by
    intro seg hsc hsub
    by_cases h1 : (seg ∩ U1).Nonempty
    · left
      have hd : Disjoint seg U2 := by
        rw [Set.disjoint_left]
        intro z hz hz2
        have hmem := hsc.isPreconnected U1 U2 hU1 hU2 (hsub.trans hcov) h1 ⟨z, hz, hz2⟩
        rcases hmem with ⟨w, hw, hw1, hw2⟩
        exact hno12 w (hsub hw) ⟨hw1, hw2⟩
      refine ⟨fun z hz => (hcov (hsub hz)).resolve_right (Set.disjoint_left.mp hd hz), hd⟩
    · right
      have hd : Disjoint seg U1 := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp h1)
      refine ⟨fun z hz => (hcov (hsub hz)).resolve_left (Set.disjoint_left.mp hd hz), hd⟩
  have hhSeg_conn : ∀ e : ℤ × ℤ, IsConnected (hSeg e) := fun e => by
    rw [← stepSeg_eq_hSeg_right e]
    exact (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩
  have hvSeg_conn : ∀ e : ℤ × ℤ, IsConnected (vSeg e) := fun e => by
    rw [← stepSeg_eq_vSeg_up e]
    exact (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩
  let h1 (e : ℤ × ℤ) : ZMod 2 := if h_E e ≠ 0 ∧ hSeg e ⊆ U1 then 1 else 0
  let v1 (e : ℤ × ℤ) : ZMod 2 := if v_E e ≠ 0 ∧ vSeg e ⊆ U1 then 1 else 0
  have hgridPt_hL : ∀ p : ℤ × ℤ, gridPt p ∈ hSeg p := fun p => by
    simp only [hSeg, gridPt, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    exact ⟨le_rfl, by linarith, trivial⟩
  have hgridPt_hR : ∀ p : ℤ × ℤ, gridPt p ∈ hSeg (p.1 - 1, p.2) := fun p => by
    simp only [hSeg, gridPt, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    push_cast; exact ⟨by linarith, by linarith, trivial⟩
  have hgridPt_vB : ∀ p : ℤ × ℤ, gridPt p ∈ vSeg p := fun p => by
    simp only [vSeg, gridPt, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    exact ⟨trivial, le_rfl, by linarith⟩
  have hgridPt_vT : ∀ p : ℤ × ℤ, gridPt p ∈ vSeg (p.1, p.2 - 1) := fun p => by
    simp only [vSeg, gridPt, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    push_cast; exact ⟨trivial, by linarith, by linarith⟩
  have h1_bdry : ∀ p : ℤ × ℤ, bdry h1 v1 p = 0 := by
    intro p
    by_cases hp : gridPt p ∈ U1
    · have hH_eq : ∀ e : ℤ × ℤ, gridPt p ∈ hSeg e → h1 e = h_E e := by
        intro e hpe
        by_cases hhe : h_E e = 0
        · simp [h1, hhe]
        · have hhe1 : h_E e = 1 := (zmod2_eq_zero_or_one _).resolve_left hhe
          have hsub : hSeg e ⊆ Γ := fun z hz => Or.inl (Set.mem_biUnion ((hH_E_iff e).mpr hhe) hz)
          rcases hseg_dich (hhSeg_conn e) hsub with ⟨hs1, _⟩ | ⟨_, hd1⟩
          · simp [h1, hs1, hhe1]
          · exact absurd hp (Set.disjoint_left.mp hd1 hpe)
      have hV_eq : ∀ e : ℤ × ℤ, gridPt p ∈ vSeg e → v1 e = v_E e := by
        intro e hpe
        by_cases hve : v_E e = 0
        · simp [v1, hve]
        · have hve1 : v_E e = 1 := (zmod2_eq_zero_or_one _).resolve_left hve
          have hsub : vSeg e ⊆ Γ := fun z hz => Or.inr (Set.mem_biUnion ((hV_E_iff e).mpr hve) hz)
          rcases hseg_dich (hvSeg_conn e) hsub with ⟨hs1, _⟩ | ⟨_, hd1⟩
          · simp [v1, hs1, hve1]
          · exact absurd hp (Set.disjoint_left.mp hd1 hpe)
      unfold bdry
      rw [hH_eq p (hgridPt_hL p), hH_eq (p.1 - 1, p.2) (hgridPt_hR p),
        hV_eq p (hgridPt_vB p), hV_eq (p.1, p.2 - 1) (hgridPt_vT p)]
      exact hE_bdry p
    · have hH_z : ∀ e : ℤ × ℤ, gridPt p ∈ hSeg e → h1 e = 0 := fun e hpe =>
        ite_eq_right (fun ⟨_, hsub⟩ => hp (hsub hpe))
      have hV_z : ∀ e : ℤ × ℤ, gridPt p ∈ vSeg e → v1 e = 0 := fun e hpe =>
        ite_eq_right (fun ⟨_, hsub⟩ => hp (hsub hpe))
      unfold bdry
      rw [hH_z p (hgridPt_hL p), hH_z (p.1 - 1, p.2) (hgridPt_hR p),
        hV_z p (hgridPt_vB p), hV_z (p.1, p.2 - 1) (hgridPt_vT p)]
      simp
  have h1_suppH : ∀ k y : ℤ, B_big ≤ k → h1 (k, y) = 0 := fun k y hk =>
    ite_eq_right (fun ⟨h, _⟩ => h (hE_suppH k y hk))
  have h1_suppV : ∀ k y : ℤ, B_big < k → v1 (k, y) = 0 := fun k y hk =>
    ite_eq_right (fun ⟨h, _⟩ => h (hE_suppV k y hk))
  have hP1_const_A : ∀ c ∈ A_cells, parity v1 B_big c = parity v1 B_big c_a := by
    intro c hc
    refine (gridReach_const (C := (A_cells : Set (ℤ × ℤ))) (f := parity v1 B_big)
      (fun p q hadj hpA hqA => parity_eq_of_gridAdj h1_bdry h1_suppH h1_suppV hadj
        (fun e he => by
          have h0 : h_E e = 0 := by
            apply hE_same_H e
            rcases he with ⟨rfl, hq⟩ | ⟨rfl, hp⟩
            · have hp' : p ∉ E_cells := fun h => hE_not_A p h hpA
              have hq' : (p.1, p.2 - 1) ∉ E_cells := fun h => hE_not_A _ h (hq ▸ hqA)
              exact iff_of_false hp' hq'
            · have hq' : q ∉ E_cells := fun h => hE_not_A q h hqA
              have hp' : (q.1, q.2 - 1) ∉ E_cells := fun h => hE_not_A _ h (hp ▸ hpA)
              exact iff_of_false hq' hp'
          exact ite_eq_right (fun ⟨h, _⟩ => h h0))
        (fun e he => by
          have h0 : v_E e = 0 := by
            apply hE_same_V e
            rcases he with ⟨rfl, hq⟩ | ⟨rfl, hp⟩
            · have hp' : p ∉ E_cells := fun h => hE_not_A p h hpA
              have hq' : (p.1 - 1, p.2) ∉ E_cells := fun h => hE_not_A _ h (hq ▸ hqA)
              exact iff_of_false hp' hq'
            · have hq' : q ∉ E_cells := fun h => hE_not_A q h hqA
              have hp' : (q.1 - 1, q.2) ∉ E_cells := fun h => hE_not_A _ h (hp ▸ hpA)
              exact iff_of_false hq' hp'
          exact ite_eq_right (fun ⟨h, _⟩ => h h0)))
      (hA_reach c hc)).symm
  have hP1_const_E : ∀ c ∈ E_cells, parity v1 B_big c = parity v1 B_big c_b := by
    intro c hc
    have hc' : GridReach (A_cells : Set (ℤ × ℤ))ᶜ c_b c := by rw [hE_eq] at hc; exact hc
    have hreach : GridReach E_cells c_b c := by
      have hsub : {w : ℤ × ℤ | w ∈ (A_cells : Set (ℤ × ℤ))ᶜ ∧
          GridReach (A_cells : Set (ℤ × ℤ))ᶜ c_b w} ⊆ E_cells := fun _ hw => by
        rw [hE_eq]; exact hw.2
      have hm := gridReach_mono_comp (show c_b ∈ (A_cells : Set (ℤ × ℤ))ᶜ from hcb_not_A) hc'
      exact gridReach_mono hsub hm
    refine (gridReach_const (C := E_cells) (f := parity v1 B_big)
      (fun p q hadj hpE hqE => parity_eq_of_gridAdj h1_bdry h1_suppH h1_suppV hadj
        (fun e he => by
          have h0 : h_E e = 0 := by
            apply hE_same_H e
            rcases he with ⟨rfl, hq⟩ | ⟨rfl, hp⟩
            · exact iff_of_true hpE (hq ▸ hqE)
            · exact iff_of_true hqE (hp ▸ hpE)
          exact ite_eq_right (fun ⟨h, _⟩ => h h0))
        (fun e he => by
          have h0 : v_E e = 0 := by
            apply hE_same_V e
            rcases he with ⟨rfl, hq⟩ | ⟨rfl, hp⟩
            · exact iff_of_true hpE (hq ▸ hqE)
            · exact iff_of_true hqE (hp ▸ hpE)
          exact ite_eq_right (fun ⟨h, _⟩ => h h0)))
      hreach).symm
  have hsum1 : parity v1 B_big c_a + parity v1 B_big c_b = 1 := by
    rcases hne1 with ⟨z, hzΓ, hz1⟩
    rcases hzΓ with hzH | hzV
    · simp only [Set.mem_iUnion] at hzH
      rcases hzH with ⟨e, he, hze⟩
      have hhe : h_E e ≠ 0 := (hH_E_iff e).mp he
      have hsub : hSeg e ⊆ Γ := fun w hw => Or.inl (Set.mem_biUnion he hw)
      have hseg1 : hSeg e ⊆ U1 := by
        rcases hseg_dich (hhSeg_conn e) hsub with ⟨hs1, _⟩ | ⟨_, hd1⟩
        · exact hs1
        · exact absurd hz1 (Set.disjoint_left.mp hd1 hze)
      have hh1_val : h1 e = 1 := ite_eq_left ⟨hhe, hseg1⟩
      have hst := parity_step_up h1 v1 B_big (e.1, e.2 - 1) h1_bdry (fun k hk => h1_suppH k _ hk)
      have heq_e : ((e.1, e.2 - 1).1, (e.1, e.2 - 1).2 + 1) = e := by ext <;> simp
      rw [heq_e, hh1_val] at hst
      rcases hE_H_sides e hhe with ⟨hE, hA⟩ | ⟨hE, hA⟩
      · rw [hP1_const_A _ hA, hP1_const_E _ hE] at hst; exact hst
      · rw [hP1_const_E _ hE, hP1_const_A _ hA, add_comm] at hst; exact hst
    · simp only [Set.mem_iUnion] at hzV
      rcases hzV with ⟨e, he, hze⟩
      have hve : v_E e ≠ 0 := (hV_E_iff e).mp he
      have hsub : vSeg e ⊆ Γ := fun w hw => Or.inr (Set.mem_biUnion he hw)
      have hseg1 : vSeg e ⊆ U1 := by
        rcases hseg_dich (hvSeg_conn e) hsub with ⟨hs1, _⟩ | ⟨_, hd1⟩
        · exact hs1
        · exact absurd hz1 (Set.disjoint_left.mp hd1 hze)
      have hv1_val : v1 e = 1 := ite_eq_left ⟨hve, hseg1⟩
      have hst := parity_step_right v1 B_big (e.1 - 1, e.2) (fun k hk => h1_suppV k _ hk)
      have heq_e : ((e.1 - 1, e.2).1 + 1, (e.1 - 1, e.2).2) = e := by ext <;> simp
      rw [heq_e, hv1_val] at hst
      rcases hE_V_sides e hve with ⟨hE, hA⟩ | ⟨hE, hA⟩
      · rw [hP1_const_A _ hA, hP1_const_E _ hE] at hst; exact hst
      · rw [hP1_const_E _ hE, hP1_const_A _ hA, add_comm] at hst; exact hst
  have hsum0 : parity v1 B_big c_a + parity v1 B_big c_b = 0 := by
    rcases hne2 with ⟨z, hzΓ, hz2⟩
    rcases hzΓ with hzH | hzV
    · simp only [Set.mem_iUnion] at hzH
      rcases hzH with ⟨e, he, hze⟩
      have hhe : h_E e ≠ 0 := (hH_E_iff e).mp he
      have hh1_val : h1 e = 0 := ite_eq_right (fun ⟨_, hs1⟩ => hno12 z (Or.inl (Set.mem_biUnion he hze)) ⟨hs1 hze, hz2⟩)
      have hst := parity_step_up h1 v1 B_big (e.1, e.2 - 1) h1_bdry (fun k hk => h1_suppH k _ hk)
      have heq_e : ((e.1, e.2 - 1).1, (e.1, e.2 - 1).2 + 1) = e := by ext <;> simp
      rw [heq_e, hh1_val] at hst
      rcases hE_H_sides e hhe with ⟨hE, hA⟩ | ⟨hE, hA⟩
      · rw [hP1_const_A _ hA, hP1_const_E _ hE] at hst; exact hst
      · rw [hP1_const_E _ hE, hP1_const_A _ hA, add_comm] at hst; exact hst
    · simp only [Set.mem_iUnion] at hzV
      rcases hzV with ⟨e, he, hze⟩
      have hve : v_E e ≠ 0 := (hV_E_iff e).mp he
      have hv1_val : v1 e = 0 := ite_eq_right (fun ⟨_, hs1⟩ => hno12 z (Or.inr (Set.mem_biUnion he hze)) ⟨hs1 hze, hz2⟩)
      have hst := parity_step_right v1 B_big (e.1 - 1, e.2) (fun k hk => h1_suppV k _ hk)
      have heq_e : ((e.1 - 1, e.2).1 + 1, (e.1 - 1, e.2).2) = e := by ext <;> simp
      rw [heq_e, hv1_val] at hst
      rcases hE_V_sides e hve with ⟨hE, hA⟩ | ⟨hE, hA⟩
      · rw [hP1_const_A _ hA, hP1_const_E _ hE] at hst; exact hst
      · rw [hP1_const_E _ hE, hP1_const_A _ hA, add_comm] at hst; exact hst
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

private lemma isConnected_frontier_component_compl_unit
    {S K₁ K₂ : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {y : ℂ} (hy : y ∉ S)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (hK_cov : frontier (connectedComponentIn Sᶜ y) = K₁ ∪ K₂)
    (hK_sep : ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₂, (20 : ℝ) ≤ dist z₁ z₂) :
    False := by
  classical
  set W := connectedComponentIn Sᶜ y
  have hS_closed : IsClosed S := hS_comp.isClosed
  have hW_open : IsOpen W :=
    Conjectures.BrownianBuriedPoints.LocalAccessMain.isOpen_connectedComponentIn_complex
      hS_closed.isOpen_compl y
  have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hy
  have hfr_sub : frontier W ⊆ S := frontier_connectedComponentIn_compl_subset hS_closed y
  have hK₁_sub : K₁ ⊆ S := fun z hz => hfr_sub (hK_cov ▸ Or.inl hz)
  have hK₂_sub : K₂ ⊆ S := fun z hz => hfr_sub (hK_cov ▸ Or.inr hz)
  obtain ⟨a, ha⟩ := hK₁_ne
  obtain ⟨b, hb⟩ := hK₂_ne
  -- Box containing S with large margin
  obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : ℂ)
  set B : ℤ := max 20 (⌈R⌉ + 20)
  have hB20 : (20 : ℤ) ≤ B := le_max_left _ _
  have hS_box : ∀ z ∈ S, |z.re| + 15 < (B : ℝ) ∧ |z.im| + 15 < (B : ℝ) := by
    intro z hz
    have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have hBR : R + 20 ≤ (B : ℝ) := by
      have h1 : (⌈R⌉ + 20 : ℤ) ≤ B := le_max_right _ _
      have h2 : (⌈R⌉ : ℝ) + 20 ≤ (B : ℝ) := by exact_mod_cast h1
      linarith [Int.le_ceil R]
    exact ⟨by linarith [Complex.abs_re_le_norm z], by linarith [Complex.abs_im_le_norm z]⟩
  set box : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  set Q_cells : Finset (ℤ × ℤ) := box.filter (fun c => ∃ z ∈ K₁, dist z (cellCenter c) ≤ 3)
  have hdist_block3 : ∀ (z : ℂ) (c : ℤ × ℤ),
      |c.1 - ⌊z.re⌋| ≤ 1 → |c.2 - ⌊z.im⌋| ≤ 1 → dist z (cellCenter c) ≤ 3 := by
    intro z c hx hy
    have hfx1 := Int.floor_le z.re
    have hfx2 := Int.lt_floor_add_one z.re
    have hfy1 := Int.floor_le z.im
    have hfy2 := Int.lt_floor_add_one z.im
    have hdx := abs_le.mp hx
    have hdy := abs_le.mp hy
    have hdx1 : (⌊z.re⌋ : ℝ) - 1 ≤ (c.1 : ℝ) := by exact_mod_cast (show ⌊z.re⌋ - 1 ≤ c.1 by omega)
    have hdx2 : (c.1 : ℝ) ≤ (⌊z.re⌋ : ℝ) + 1 := by exact_mod_cast (show c.1 ≤ ⌊z.re⌋ + 1 by omega)
    have hdy1 : (⌊z.im⌋ : ℝ) - 1 ≤ (c.2 : ℝ) := by exact_mod_cast (show ⌊z.im⌋ - 1 ≤ c.2 by omega)
    have hdy2 : (c.2 : ℝ) ≤ (⌊z.im⌋ : ℝ) + 1 := by exact_mod_cast (show c.2 ≤ ⌊z.im⌋ + 1 by omega)
    have hre : |(z - cellCenter c).re| ≤ 3 / 2 := by
      simp only [Complex.sub_re, cellCenter, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |(z - cellCenter c).im| ≤ 3 / 2 := by
      simp only [Complex.sub_im, cellCenter, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    have hsq : ‖z - cellCenter c‖ ^ 2 ≤ 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (z - cellCenter c).re ^ 2 ≤ (3 / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z - cellCenter c).re]
      have h2 : (z - cellCenter c).im ^ 2 ≤ (3 / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z - cellCenter c).im]
      nlinarith
    nlinarith [norm_nonneg (z - cellCenter c)]
  have hcell_center_dist : ∀ (c : ℤ × ℤ) (w : ℂ), w ∈ cellSq c → dist w (cellCenter c) ≤ 1 := by
    intro c w ⟨h1, h2, h3, h4⟩
    have hre : |(w - cellCenter c).re| ≤ 1 / 2 := by
      simp only [Complex.sub_re, cellCenter, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |(w - cellCenter c).im| ≤ 1 / 2 := by
      simp only [Complex.sub_im, cellCenter, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    have hsq : ‖w - cellCenter c‖ ^ 2 ≤ 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have ha1 : (w - cellCenter c).re ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (w - cellCenter c).re]
      have ha2 : (w - cellCenter c).im ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (w - cellCenter c).im]
      nlinarith
    nlinarith [norm_nonneg (w - cellCenter c)]
  have hS_block_in_box : ∀ z ∈ S, ∀ c : ℤ × ℤ,
      |c.1 - ⌊z.re⌋| ≤ 1 → |c.2 - ⌊z.im⌋| ≤ 1 → c ∈ box := by
    intro z hz c hx hy
    have hzb := hS_box z hz
    have hfx1 := Int.floor_le z.re
    have hfx2 := Int.lt_floor_add_one z.re
    have hfy1 := Int.floor_le z.im
    have hfy2 := Int.lt_floor_add_one z.im
    have hdx := abs_le.mp hx
    have hdy := abs_le.mp hy
    have hrx := abs_lt.mp (show |z.re| < (B : ℝ) - 15 by linarith)
    have hry := abs_lt.mp (show |z.im| < (B : ℝ) - 15 by linarith)
    have hflx1 : (-B + 5 : ℤ) ≤ ⌊z.re⌋ := by
      have h1 : (-B + 5 : ℤ) < ⌊z.re⌋ + 1 := by
        exact_mod_cast (show ((-B + 5 : ℤ) : ℝ) < (⌊z.re⌋ : ℝ) + 1 by push_cast; linarith)
      omega
    have hflx2 : ⌊z.re⌋ ≤ B - 5 := by
      exact_mod_cast (show (⌊z.re⌋ : ℝ) ≤ ((B - 5 : ℤ) : ℝ) by push_cast; linarith)
    have hfly1 : (-B + 5 : ℤ) ≤ ⌊z.im⌋ := by
      have h1 : (-B + 5 : ℤ) < ⌊z.im⌋ + 1 := by
        exact_mod_cast (show ((-B + 5 : ℤ) : ℝ) < (⌊z.im⌋ : ℝ) + 1 by push_cast; linarith)
      omega
    have hfly2 : ⌊z.im⌋ ≤ B - 5 := by
      exact_mod_cast (show (⌊z.im⌋ : ℝ) ≤ ((B - 5 : ℤ) : ℝ) by push_cast; linarith)
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    omega
  have hK1_block_in_Q : ∀ z ∈ K₁, ∀ c : ℤ × ℤ,
      |c.1 - ⌊z.re⌋| ≤ 1 → |c.2 - ⌊z.im⌋| ≤ 1 → c ∈ Q_cells := by
    intro z hz c hx hy
    exact Finset.mem_filter.mpr ⟨hS_block_in_box z (hK₁_sub hz) c hx hy, z, hz, hdist_block3 z c hx hy⟩
  set c_a : ℤ × ℤ := (⌊a.re⌋, ⌊a.im⌋)
  set c_b : ℤ × ℤ := (⌊b.re⌋, ⌊b.im⌋)
  have hca_Q : c_a ∈ Q_cells := hK1_block_in_Q a ha c_a (by simp [c_a]) (by simp [c_a])
  set A_cells : Finset (ℤ × ℤ) := Q_cells.filter (fun c => GridReach (Q_cells : Set (ℤ × ℤ)) c_a c)
  have hca_A : c_a ∈ A_cells := Finset.mem_filter.mpr ⟨hca_Q, Relation.ReflTransGen.refl⟩
  have hA_sub_Q : ∀ c ∈ A_cells, c ∈ Q_cells := fun c hc => (Finset.mem_filter.mp hc).1
  have hA_sub_box : ∀ c ∈ A_cells, c ∈ box := fun c hc => (Finset.mem_filter.mp (hA_sub_Q c hc)).1
  have hA_reach : ∀ c ∈ A_cells, GridReach (A_cells : Set (ℤ × ℤ)) c_a c := by
    intro c hc
    have hreach := (Finset.mem_filter.mp hc).2
    have hsub : {w : ℤ × ℤ | w ∈ (Q_cells : Set (ℤ × ℤ)) ∧ GridReach (Q_cells : Set (ℤ × ℤ)) c_a w} =
        (A_cells : Set (ℤ × ℤ)) := by
      ext w; simp [A_cells]
    rw [← hsub]
    exact gridReach_mono_comp hca_Q hreach
  have hQ_far_K2 : ∀ c ∈ Q_cells, ∀ w ∈ cellSq c, ∀ z₂ ∈ K₂, (10 : ℝ) < dist w z₂ := by
    intro c hc w hw z₂ hz₂
    obtain ⟨z₁, hz₁, hzc⟩ := (Finset.mem_filter.mp hc).2
    have hwc := hcell_center_dist c w hw
    have hsep := hK_sep z₁ hz₁ z₂ hz₂
    have h1 : dist z₁ w ≤ 4 := (dist_triangle z₁ (cellCenter c) w).trans
      (by rw [dist_comm (cellCenter c) w]; linarith)
    have h2 := dist_triangle z₁ w z₂
    linarith
  have hcb_block_not_Q : ∀ c : ℤ × ℤ, |c.1 - c_b.1| ≤ 1 → |c.2 - c_b.2| ≤ 1 → c ∉ Q_cells := by
    intro c hx hy hcQ
    obtain ⟨z₁, hz₁, hz₁c⟩ := (Finset.mem_filter.mp hcQ).2
    have hbc := hdist_block3 b c hx hy
    have hsep := hK_sep z₁ hz₁ b hb
    have htri := dist_triangle z₁ (cellCenter c) b
    rw [dist_comm (cellCenter c) b] at htri
    linarith
  have hcb_not_A : c_b ∉ A_cells := fun h =>
    hcb_block_not_Q c_b (by simp) (by simp) (hA_sub_Q c_b h)
  -- Define U_A and prove a ∈ interior U_A and Disjoint (frontier U_A) (frontier W)
  set U_A : Set ℂ := ⋃ c ∈ A_cells, cellSq c
  have hUA_closed : IsClosed U_A :=
    (Finset.finite_toSet A_cells).isClosed_biUnion fun c _ => isClosed_cellSq c
  have hopenRect_mem : ∀ (c0 : ℤ × ℤ) (Cset : Set (ℤ × ℤ)) (z : ℂ),
      (∀ c : ℤ × ℤ, |c.1 - c0.1| ≤ 1 → |c.2 - c0.2| ≤ 1 → c ∈ Cset) →
      (c0.1 : ℝ) ≤ z.re → z.re < (c0.1 : ℝ) + 1 →
      (c0.2 : ℝ) ≤ z.im → z.im < (c0.2 : ℝ) + 1 →
      z ∈ interior (⋃ c ∈ Cset, cellSq c) := by
    intro c0 Cset z hblk hx1 hx2 hy1 hy2
    let R_open : Set ℂ :=
      {w : ℂ | (c0.1 : ℝ) - 1 < w.re} ∩ ({w : ℂ | w.re < (c0.1 : ℝ) + 2} ∩
        ({w : ℂ | (c0.2 : ℝ) - 1 < w.im} ∩ {w : ℂ | w.im < (c0.2 : ℝ) + 2}))
    have hR_open : IsOpen R_open :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hzR : z ∈ R_open :=
      ⟨show (c0.1 : ℝ) - 1 < z.re by linarith, show z.re < (c0.1 : ℝ) + 2 by linarith,
        show (c0.2 : ℝ) - 1 < z.im by linarith, show z.im < (c0.2 : ℝ) + 2 by linarith⟩
    have hR_sub : R_open ⊆ ⋃ c ∈ Cset, cellSq c := by
      intro w ⟨hw1, hw2, hw3, hw4⟩
      change (c0.1 : ℝ) - 1 < w.re at hw1
      change w.re < (c0.1 : ℝ) + 2 at hw2
      change (c0.2 : ℝ) - 1 < w.im at hw3
      change w.im < (c0.2 : ℝ) + 2 at hw4
      let cw : ℤ × ℤ := (⌊w.re⌋, ⌊w.im⌋)
      have hcw_x1 : c0.1 - 1 ≤ cw.1 :=
        Int.le_floor.mpr (show ((c0.1 - 1 : ℤ) : ℝ) ≤ w.re by push_cast; linarith)
      have hcw_x2 : cw.1 ≤ c0.1 + 1 := by
        have h := Int.floor_lt.mpr (show w.re < ((c0.1 + 2 : ℤ) : ℝ) by push_cast; linarith)
        dsimp only [cw]; omega
      have hcw_y1 : c0.2 - 1 ≤ cw.2 :=
        Int.le_floor.mpr (show ((c0.2 - 1 : ℤ) : ℝ) ≤ w.im by push_cast; linarith)
      have hcw_y2 : cw.2 ≤ c0.2 + 1 := by
        have h := Int.floor_lt.mpr (show w.im < ((c0.2 + 2 : ℤ) : ℝ) by push_cast; linarith)
        dsimp only [cw]; omega
      have hcw_C : cw ∈ Cset := hblk cw (abs_le.mpr ⟨by omega, by omega⟩)
        (abs_le.mpr ⟨by omega, by omega⟩)
      exact Set.mem_biUnion hcw_C ⟨Int.floor_le w.re, (Int.lt_floor_add_one w.re).le,
        Int.floor_le w.im, (Int.lt_floor_add_one w.im).le⟩
    exact mem_interior.mpr ⟨R_open, hR_sub, hR_open, hzR⟩
  have ha_int_UA : a ∈ interior U_A := by
    have hUeq : U_A = ⋃ c ∈ (A_cells : Set (ℤ × ℤ)), cellSq c := by ext w; simp [U_A]
    rw [hUeq]
    refine hopenRect_mem c_a (A_cells : Set (ℤ × ℤ)) a (fun c hx hy => ?_)
      (Int.floor_le a.re) (Int.lt_floor_add_one a.re)
      (Int.floor_le a.im) (Int.lt_floor_add_one a.im)
    have hcQ : c ∈ Q_cells := hK1_block_in_Q a ha c hx hy
    have hreach : GridReach (Q_cells : Set (ℤ × ℤ)) c_a c :=
      gridReach_block3 (fun dx dy hdx hdy => hK1_block_in_Q a ha _
        (by dsimp [c_a]; simpa using hdx) (by dsimp [c_a]; simpa using hdy)) hx hy
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcQ, hreach⟩)
  have hfrUA_disj_frW : Disjoint (frontier U_A) (frontier W) := by
    rw [Set.disjoint_left]
    intro z hzfrUA hzfrW
    have hzUA : z ∈ U_A := hUA_closed.closure_eq ▸ hzfrUA.1
    rw [hK_cov] at hzfrW
    rcases hzfrW with hzK1 | hzK2
    · simp only [U_A, Set.mem_iUnion] at hzUA
      rcases hzUA with ⟨c, hcA, hzc⟩
      set cz : ℤ × ℤ := (⌊z.re⌋, ⌊z.im⌋)
      have hcz_x : |c.1 - cz.1| ≤ 1 := by
        have h1 : (c.1 : ℝ) ≤ (cz.1 : ℝ) + 1 := hzc.1.trans (Int.lt_floor_add_one z.re).le
        have h2 : (cz.1 : ℝ) ≤ (c.1 : ℝ) + 1 := (Int.floor_le z.re).trans hzc.2.1
        have h1' : c.1 ≤ cz.1 + 1 := by exact_mod_cast h1
        have h2' : cz.1 ≤ c.1 + 1 := by exact_mod_cast h2
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hcz_y : |c.2 - cz.2| ≤ 1 := by
        have h1 : (c.2 : ℝ) ≤ (cz.2 : ℝ) + 1 := hzc.2.2.1.trans (Int.lt_floor_add_one z.im).le
        have h2 : (cz.2 : ℝ) ≤ (c.2 : ℝ) + 1 := (Int.floor_le z.im).trans hzc.2.2.2
        have h1' : c.2 ≤ cz.2 + 1 := by exact_mod_cast h1
        have h2' : cz.2 ≤ c.2 + 1 := by exact_mod_cast h2
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hreach_cz : GridReach (Q_cells : Set (ℤ × ℤ)) c_a cz :=
        (Finset.mem_filter.mp hcA).2.trans (gridReach_symm (gridReach_block3
          (fun dx dy hdx hdy => hK1_block_in_Q z hzK1 _
            (by dsimp [cz]; simpa using hdx) (by dsimp [cz]; simpa using hdy)) hcz_x hcz_y))
      have hz_int : z ∈ interior U_A := by
        have hUeq : U_A = ⋃ d ∈ (A_cells : Set (ℤ × ℤ)), cellSq d := by ext w; simp [U_A]
        rw [hUeq]
        refine hopenRect_mem cz (A_cells : Set (ℤ × ℤ)) z (fun d hdx hdy => ?_)
          (Int.floor_le z.re) (Int.lt_floor_add_one z.re)
          (Int.floor_le z.im) (Int.lt_floor_add_one z.im)
        have hdQ : d ∈ Q_cells := hK1_block_in_Q z hzK1 d hdx hdy
        have hreach_d : GridReach (Q_cells : Set (ℤ × ℤ)) cz d :=
          gridReach_block3 (fun dx dy hdx' hdy' => hK1_block_in_Q z hzK1 _
            (by dsimp [cz]; simpa using hdx') (by dsimp [cz]; simpa using hdy')) hdx hdy
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hdQ, hreach_cz.trans hreach_d⟩)
      exact hzfrUA.2 hz_int
    · simp only [U_A, Set.mem_iUnion] at hzUA
      rcases hzUA with ⟨c, hcA, hzc⟩
      have hgt := hQ_far_K2 c (hA_sub_Q c hcA) z hzc z hzK2
      simp at hgt
      linarith
  -- Define complementary 4-connected component E_cells of c_b in A_cellsᶜ
  set E_cells : Set (ℤ × ℤ) := {c | GridReach (A_cells : Set (ℤ × ℤ))ᶜ c_b c}
  have hcb_E : c_b ∈ E_cells := Relation.ReflTransGen.refl
  have hE_not_A : ∀ c ∈ E_cells, c ∉ A_cells := fun c hc =>
    gridReach_mem_right (show c_b ∈ (A_cells : Set (ℤ × ℤ))ᶜ from hcb_not_A) hc
  have hE_bdry_in_A : ∀ p q : ℤ × ℤ, GridAdj p q → p ∈ E_cells → q ∉ E_cells → q ∈ A_cells := by
    intro p q hadj hpE hqnotE
    by_contra hqnotA
    exact hqnotE (Relation.ReflTransGen.tail hpE ⟨hadj, hE_not_A p hpE, hqnotA⟩)
  have hcb_block_in_E : ∀ c : ℤ × ℤ, |c.1 - c_b.1| ≤ 1 → |c.2 - c_b.2| ≤ 1 → c ∈ E_cells := by
    intro c hx hy
    exact gridReach_block3 (fun dx dy hdx hdy => fun hmem =>
      hcb_block_not_Q _ (by dsimp; simpa using hdx) (by dsimp; simpa using hdy) (hA_sub_Q _ hmem))
      hx hy
  have hb_int_E : b ∈ interior (⋃ c ∈ E_cells, cellSq c) :=
    hopenRect_mem c_b E_cells b hcb_block_in_E
      (Int.floor_le b.re) (Int.lt_floor_add_one b.re)
      (Int.floor_le b.im) (Int.lt_floor_add_one b.im)
  -- Boundary 1-chain (h_E, v_E) of E_cells
  let chiE (c : ℤ × ℤ) : ZMod 2 := if c ∈ E_cells then 1 else 0
  let h_E (e : ℤ × ℤ) : ZMod 2 := chiE e + chiE (e.1, e.2 - 1)
  let v_E (e : ℤ × ℤ) : ZMod 2 := chiE e + chiE (e.1 - 1, e.2)
  have hE_bdry : ∀ p : ℤ × ℤ, bdry h_E v_E p = 0 := by
    intro p
    simp only [bdry, h_E, v_E]
    have hring : (chiE p + chiE (p.1, p.2 - 1)) +
        (chiE (p.1 - 1, p.2) + chiE (p.1 - 1, p.2 - 1)) +
        (chiE p + chiE (p.1 - 1, p.2)) +
        (chiE (p.1, p.2 - 1) + chiE (p.1 - 1, p.2 - 1)) =
        (chiE p + chiE p) + (chiE (p.1, p.2 - 1) + chiE (p.1, p.2 - 1)) +
        (chiE (p.1 - 1, p.2) + chiE (p.1 - 1, p.2)) +
        (chiE (p.1 - 1, p.2 - 1) + chiE (p.1 - 1, p.2 - 1)) := by ring
    rw [hring, zmod2_add_self (chiE p), zmod2_add_self (chiE (p.1, p.2 - 1)),
      zmod2_add_self (chiE (p.1 - 1, p.2)), zmod2_add_self (chiE (p.1 - 1, p.2 - 1))]
    simp
  have hE_H_sides : ∀ e : ℤ × ℤ, h_E e ≠ 0 →
      (e ∈ E_cells ∧ (e.1, e.2 - 1) ∈ A_cells) ∨ ((e.1, e.2 - 1) ∈ E_cells ∧ e ∈ A_cells) := by
    intro e he
    have hne : chiE e ≠ chiE (e.1, e.2 - 1) := by
      intro h; apply he; dsimp only [h_E]; rw [h, zmod2_add_self]
    by_cases h1 : e ∈ E_cells
    · have h2 : (e.1, e.2 - 1) ∉ E_cells := by
        intro h2; apply hne; simp [chiE, h1, h2]
      exact Or.inl ⟨h1, hE_bdry_in_A e (e.1, e.2 - 1) (Or.inr (Or.inr (Or.inr rfl))) h1 h2⟩
    · have h2 : (e.1, e.2 - 1) ∈ E_cells := by
        by_contra h2; apply hne; simp [chiE, h1, h2]
      exact Or.inr ⟨h2, hE_bdry_in_A (e.1, e.2 - 1) e
        (Or.inr (Or.inr (Or.inl (by ext <;> simp)))) h2 h1⟩
  have hE_V_sides : ∀ e : ℤ × ℤ, v_E e ≠ 0 →
      (e ∈ E_cells ∧ (e.1 - 1, e.2) ∈ A_cells) ∨ ((e.1 - 1, e.2) ∈ E_cells ∧ e ∈ A_cells) := by
    intro e he
    have hne : chiE e ≠ chiE (e.1 - 1, e.2) := by
      intro h; apply he; dsimp only [v_E]; rw [h, zmod2_add_self]
    by_cases h1 : e ∈ E_cells
    · have h2 : (e.1 - 1, e.2) ∉ E_cells := by
        intro h2; apply hne; simp [chiE, h1, h2]
      exact Or.inl ⟨h1, hE_bdry_in_A e (e.1 - 1, e.2) (Or.inr (Or.inl rfl)) h1 h2⟩
    · have h2 : (e.1 - 1, e.2) ∈ E_cells := by
        by_contra h2; apply hne; simp [chiE, h1, h2]
      exact Or.inr ⟨h2, hE_bdry_in_A (e.1 - 1, e.2) e (Or.inl (by ext <;> simp)) h2 h1⟩
  set B_big : ℤ := B + 5
  have hE_suppH_ge : ∀ B' : ℤ, B_big ≤ B' → ∀ k y : ℤ, B' ≤ k → h_E (k, y) = 0 := by
    intro B' hB' k y hk
    by_contra hne
    rcases hE_H_sides (k, y) hne with ⟨_, hA⟩ | ⟨_, hA⟩
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
  have hE_suppV_ge : ∀ B' : ℤ, B_big ≤ B' → ∀ k y : ℤ, B' < k → v_E (k, y) = 0 := by
    intro B' hB' k y hk
    by_contra hne
    rcases hE_V_sides (k, y) hne with ⟨_, hA⟩ | ⟨_, hA⟩
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
  have hE_parity : ∀ (B' : ℤ) (_hB' : B_big ≤ B') (c : ℤ × ℤ), c.1 ≤ B' →
      parity v_E B' c = chiE (B', 0) + chiE c := by
    intro B' hB' c hc
    have htele : parity v_E B' c = chiE (B', c.2) + chiE c := by
      unfold parity
      simpa [v_E] using sum_Ioc_telescope_zmod2 (fun k => chiE (k, c.2)) c.1 B' hc
    have hline : ∀ y : ℤ, (B', y) ∈ (A_cells : Set (ℤ × ℤ))ᶜ := by
      intro y hA
      have hb := hA_sub_box _ hA
      simp only [box, Finset.mem_product, Finset.mem_Icc] at hb
      omega
    have hreach_v : GridReach (A_cells : Set (ℤ × ℤ))ᶜ (B', 0) (B', c.2) :=
      gridReach_vert B' hline c.2
    have hiff : (B', c.2) ∈ E_cells ↔ (B', 0) ∈ E_cells :=
      ⟨fun h => h.trans (gridReach_symm hreach_v), fun h => h.trans hreach_v⟩
    have hchi : chiE (B', c.2) = chiE (B', 0) := by simp only [chiE, hiff]
    rw [htele, hchi]
  -- Define geometric boundary Γ
  set edgeBox : Finset (ℤ × ℤ) := Finset.Icc (-B - 2) (B + 2) ×ˢ Finset.Icc (-B - 2) (B + 2)
  set H_E : Finset (ℤ × ℤ) := edgeBox.filter (fun e => h_E e ≠ 0)
  set V_E : Finset (ℤ × ℤ) := edgeBox.filter (fun e => v_E e ≠ 0)
  have hH_E_iff : ∀ e : ℤ × ℤ, e ∈ H_E ↔ h_E e ≠ 0 := by
    intro e
    simp only [H_E, Finset.mem_filter, edgeBox, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases hE_H_sides e h with ⟨_, hA⟩ | ⟨_, hA⟩
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
  have hV_E_iff : ∀ e : ℤ × ℤ, e ∈ V_E ↔ v_E e ≠ 0 := by
    intro e
    simp only [V_E, Finset.mem_filter, edgeBox, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases hE_V_sides e h with ⟨_, hA⟩ | ⟨_, hA⟩
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    · have hb := hA_sub_box _ hA; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
  set Γ : Set ℂ := (⋃ e ∈ H_E, hSeg e) ∪ (⋃ e ∈ V_E, vSeg e)
  -- Show Γ ⊆ frontier U_A, hence Disjoint Γ (frontier W)
  have hnot_int_UA_of_cell_not_A : ∀ (c : ℤ × ℤ) (z : ℂ),
      c ∉ A_cells → z ∈ cellSq c → z ∉ interior U_A := by
    intro c z hcnotA hzc hzint
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
    set t : ℝ := min (1 / 2) (ρ / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : ℂ := (1 - t) • z + t • cellCenter c
    have hw_ball : w ∈ Metric.ball z ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w - z = (t : ℂ) * (cellCenter c - z) := by
        simp only [w, Complex.real_smul]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hd : ‖cellCenter c - z‖ ≤ 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using hcell_center_dist c z hzc
      have ht_le : t ≤ ρ / 2 := min_le_right _ _
      nlinarith
    have hw_UA : w ∈ U_A := interior_subset (hball hw_ball)
    simp only [U_A, Set.mem_iUnion] at hw_UA
    rcases hw_UA with ⟨d, hdA, hwd⟩
    -- w lies in the strict interior of cellSq c, so d = c!
    have hre1 : (c.1 : ℝ) < w.re := by
      simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, cellCenter, Complex.I_re, Complex.I_im,
        mul_one]
      have : (1 - t) * (c.1 : ℝ) + t * ((c.1 : ℝ) + 1 / 2) = (c.1 : ℝ) + t / 2 := by ring
      nlinarith [hzc.1]
    have hre2 : w.re < (c.1 : ℝ) + 1 := by
      simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, cellCenter, Complex.I_re, Complex.I_im,
        mul_one]
      have : (1 - t) * ((c.1 : ℝ) + 1) + t * ((c.1 : ℝ) + 1 / 2) = (c.1 : ℝ) + 1 - t / 2 := by ring
      nlinarith [hzc.2.1]
    have him1 : (c.2 : ℝ) < w.im := by
      simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, cellCenter, Complex.I_im, mul_one,
        Complex.I_re, zero_add]
      have : (1 - t) * (c.2 : ℝ) + t * ((c.2 : ℝ) + 1 / 2) = (c.2 : ℝ) + t / 2 := by ring
      nlinarith [hzc.2.2.1]
    have him2 : w.im < (c.2 : ℝ) + 1 := by
      simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, cellCenter, Complex.I_im, mul_one,
        Complex.I_re, zero_add]
      have : (1 - t) * ((c.2 : ℝ) + 1) + t * ((c.2 : ℝ) + 1 / 2) = (c.2 : ℝ) + 1 - t / 2 := by ring
      nlinarith [hzc.2.2.2]
    have hd1_le : d.1 ≤ c.1 := by
      have : (d.1 : ℝ) < (c.1 : ℝ) + 1 := hwd.1.trans_lt hre2
      have : d.1 < c.1 + 1 := by exact_mod_cast this
      omega
    have hc1_le : c.1 ≤ d.1 := by
      have : (c.1 : ℝ) < (d.1 : ℝ) + 1 := hre1.trans_le hwd.2.1
      have : c.1 < d.1 + 1 := by exact_mod_cast this
      omega
    have hd2_le : d.2 ≤ c.2 := by
      have : (d.2 : ℝ) < (c.2 : ℝ) + 1 := hwd.2.2.1.trans_lt him2
      have : d.2 < c.2 + 1 := by exact_mod_cast this
      omega
    have hc2_le : c.2 ≤ d.2 := by
      have : (c.2 : ℝ) < (d.2 : ℝ) + 1 := him1.trans_le hwd.2.2.2
      have : c.2 < d.2 + 1 := by exact_mod_cast this
      omega
    have hdc : d = c := Prod.ext (le_antisymm hd1_le hc1_le) (le_antisymm hd2_le hc2_le)
    exact hcnotA (hdc ▸ hdA)
  have hΓ_sub_frUA : Γ ⊆ frontier U_A := by
    intro z hz
    rcases hz with hzH | hzV
    · simp only [Set.mem_iUnion] at hzH
      rcases hzH with ⟨e, he, hze⟩
      have hhe : h_E e ≠ 0 := (hH_E_iff e).mp he
      have hze1 : z ∈ cellSq e := ⟨hze.1, hze.2.1, hze.2.2.symm.le, by linarith [hze.2.2]⟩
      have hze2 : z ∈ cellSq (e.1, e.2 - 1) :=
        ⟨hze.1, hze.2.1, by push_cast; linarith [hze.2.2], by push_cast; linarith [hze.2.2]⟩
      rcases hE_H_sides e hhe with ⟨hE, hA⟩ | ⟨hE, hA⟩
      · exact ⟨subset_closure (Set.mem_biUnion hA hze2),
          hnot_int_UA_of_cell_not_A e z (hE_not_A e hE) hze1⟩
      · exact ⟨subset_closure (Set.mem_biUnion hA hze1),
          hnot_int_UA_of_cell_not_A (e.1, e.2 - 1) z (hE_not_A _ hE) hze2⟩
    · simp only [Set.mem_iUnion] at hzV
      rcases hzV with ⟨e, he, hze⟩
      have hve : v_E e ≠ 0 := (hV_E_iff e).mp he
      have hze1 : z ∈ cellSq e := ⟨hze.1.symm.le, by linarith [hze.1], hze.2.1, hze.2.2⟩
      have hze2 : z ∈ cellSq (e.1 - 1, e.2) :=
        ⟨by push_cast; linarith [hze.1], by push_cast; linarith [hze.1], hze.2.1, hze.2.2⟩
      rcases hE_V_sides e hve with ⟨hE, hA⟩ | ⟨hE, hA⟩
      · exact ⟨subset_closure (Set.mem_biUnion hA hze2),
          hnot_int_UA_of_cell_not_A e z (hE_not_A e hE) hze1⟩
      · exact ⟨subset_closure (Set.mem_biUnion hA hze1),
          hnot_int_UA_of_cell_not_A (e.1 - 1, e.2) z (hE_not_A _ hE) hze2⟩
  have hΓ_disj_frW : Disjoint Γ (frontier W) := hfrUA_disj_frW.mono_left hΓ_sub_frUA
  -- Show (S ∩ Γ).Nonempty
  have hS_meets_Γ : (S ∩ Γ).Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hdisj : Disjoint S Γ := Set.disjoint_iff_inter_eq_empty.mpr hno
    have hca_le : c_a.1 ≤ B_big := by
      have hb := hA_sub_box c_a hca_A; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    have hcb_le : c_b.1 ≤ B_big := by
      have hb := hS_block_in_box b (hK₂_sub hb) c_b (by simp [c_b]) (by simp [c_b])
      simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    have ha_cell : a ∈ cellSq c_a :=
      ⟨Int.floor_le a.re, (Int.lt_floor_add_one a.re).le,
        Int.floor_le a.im, (Int.lt_floor_add_one a.im).le⟩
    have hb_cell : b ∈ cellSq c_b :=
      ⟨Int.floor_le b.re, (Int.lt_floor_add_one b.re).le,
        Int.floor_le b.im, (Int.lt_floor_add_one b.im).le⟩
    have hpeq := parity_const_on_connected (B := B_big) (c₁ := c_a) (c₂ := c_b) (by omega) hE_bdry
      (hE_suppH_ge B_big le_rfl) (hE_suppV_ge B_big le_rfl) hS_conn
      (fun z hz => by
        have hzb := hS_box z hz
        have h1 := abs_lt.mp (show |z.re| < (B_big : ℝ) by push_cast [B_big]; linarith)
        have h2 := abs_lt.mp (show |z.im| < (B_big : ℝ) by push_cast [B_big]; linarith)
        exact ⟨h1.1.le, h1.2.le, h2.1.le, h2.2.le⟩)
      (fun e he => hdisj.mono_right (fun z hz => Or.inl (Set.mem_biUnion ((hH_E_iff e).mpr he) hz)))
      (fun e he => hdisj.mono_right (fun z hz => Or.inr (Set.mem_biUnion ((hV_E_iff e).mpr he) hz)))
      (hK₁_sub ha) ha_cell (hK₂_sub hb) hb_cell
    rw [hE_parity B_big le_rfl c_a hca_le, hE_parity B_big le_rfl c_b hcb_le] at hpeq
    have hchi_a : chiE c_a = 0 := ite_eq_right (fun h => hE_not_A c_a h hca_A)
    have hchi_b : chiE c_b = 1 := ite_eq_left hcb_E
    rw [hchi_a, hchi_b, add_zero] at hpeq
    have h01 : (0 : ZMod 2) = 1 := by
      have := congrArg (fun t => chiE (B_big, 0) + t) hpeq
      simp only [← add_assoc, zmod2_add_self, zero_add] at this
      exact this
    exact absurd h01 (by decide)
  -- Show (W ∩ Γ).Nonempty
  have hW_meets_Γ : (W ∩ Γ).Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hdisj : Disjoint W Γ := Set.disjoint_iff_inter_eq_empty.mpr hno
    have ha_clW : a ∈ closure W := (hK_cov ▸ Or.inl ha : a ∈ frontier W).1
    have hb_clW : b ∈ closure W := (hK_cov ▸ Or.inr hb : b ∈ frontier W).1
    obtain ⟨w1, hw1_int, hw1W⟩ := mem_closure_iff.mp ha_clW (interior U_A) isOpen_interior ha_int_UA
    have hw1UA : w1 ∈ U_A := interior_subset hw1_int
    simp only [U_A, Set.mem_iUnion] at hw1UA
    rcases hw1UA with ⟨c1, hc1A, hw1c1⟩
    obtain ⟨w2, hw2_int, hw2W⟩ := mem_closure_iff.mp hb_clW
      (interior (⋃ c ∈ E_cells, cellSq c)) isOpen_interior hb_int_E
    have hw2E : w2 ∈ ⋃ c ∈ E_cells, cellSq c := interior_subset hw2_int
    simp only [Set.mem_iUnion] at hw2E
    rcases hw2E with ⟨c2, hc2E, hw2c2⟩
    have hpc := Conjectures.BrownianBuriedPoints.LocalAccessMain.isPathConnected_of_isOpen_isConnected_complex
      hW_open hW_conn
    obtain ⟨γ, hγW⟩ := hpc.joinedIn w1 hw1W w2 hw2W
    set Kpath : Set ℂ := γ '' Set.univ
    have hKp_comp : IsCompact Kpath := isCompact_univ.image γ.continuous
    have hKp_conn : IsConnected Kpath := isConnected_univ.image γ γ.continuous.continuousOn
    have hKp_sub_W : Kpath ⊆ W := by rintro _ ⟨t, _, rfl⟩; exact hγW t
    obtain ⟨Rp, hRp⟩ := hKp_comp.isBounded.subset_closedBall (0 : ℂ)
    set B_path : ℤ := max (max B_big (c2.1 + 5)) (⌈Rp⌉ + 5)
    have hBp_big : B_big ≤ B_path := (le_max_left _ _).trans (le_max_left _ _)
    have hc1_le : c1.1 ≤ B_path := by
      have hb := hA_sub_box c1 hc1A; simp only [box, Finset.mem_product, Finset.mem_Icc] at hb; omega
    have hc2_le : c2.1 ≤ B_path := by
      have h1 : c2.1 + 5 ≤ B_path := (le_max_right _ _).trans (le_max_left _ _)
      omega
    have hdisj_Kp : Disjoint Kpath Γ := hdisj.mono_left hKp_sub_W
    have hpeq := parity_const_on_connected (B := B_path) (c₁ := c1) (c₂ := c2) (by omega) hE_bdry
      (hE_suppH_ge B_path hBp_big) (hE_suppV_ge B_path hBp_big) hKp_conn
      (fun z hz => by
        have hzn : ‖z‖ ≤ Rp := by simpa [Metric.mem_closedBall, dist_zero_right] using hRp hz
        have hBRp : Rp ≤ (B_path : ℝ) := by
          have h1 : (⌈Rp⌉ + 5 : ℤ) ≤ B_path := le_max_right _ _
          have h2 : (⌈Rp⌉ : ℝ) + 5 ≤ (B_path : ℝ) := by exact_mod_cast h1
          linarith [Int.le_ceil Rp]
        have h1 := abs_le.mp ((Complex.abs_re_le_norm z).trans (hzn.trans hBRp))
        have h2 := abs_le.mp ((Complex.abs_im_le_norm z).trans (hzn.trans hBRp))
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩)
      (fun e he => hdisj_Kp.mono_right (fun z hz => Or.inl (Set.mem_biUnion ((hH_E_iff e).mpr he) hz)))
      (fun e he => hdisj_Kp.mono_right (fun z hz => Or.inr (Set.mem_biUnion ((hV_E_iff e).mpr he) hz)))
      ⟨0, trivial, γ.source⟩ hw1c1 ⟨1, trivial, γ.target⟩ hw2c2
    rw [hE_parity B_path hBp_big c1 hc1_le, hE_parity B_path hBp_big c2 hc2_le] at hpeq
    have hchi1 : chiE c1 = 0 := ite_eq_right (fun h => hE_not_A c1 h hc1A)
    have hchi2 : chiE c2 = 1 := ite_eq_left hc2E
    rw [hchi1, hchi2, add_zero] at hpeq
    have h01 : (0 : ZMod 2) = 1 := by
      have := congrArg (fun t => chiE (B_path, 0) + t) hpeq
      simp only [← add_assoc, zmod2_add_self, zero_add] at this
      exact this
    exact absurd h01 (by decide)
  -- Show IsConnected Γ via isPreconnected_gridBdry!
  have hΓ_conn : IsConnected Γ :=
    ⟨hS_meets_Γ.mono Set.inter_subset_right,
      isPreconnected_gridBdry hcb_not_A hA_reach rfl hE_not_A
        (fun e hiff => by
          dsimp only [h_E, chiE]
          by_cases h : e ∈ E_cells
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; exact zmod2_add_self 1
          · rw [ite_eq_right h, ite_eq_right (fun h2 => h (hiff.mpr h2))]; simp)
        (fun e hiff => by
          dsimp only [v_E, chiE]
          by_cases h : e ∈ E_cells
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; exact zmod2_add_self 1
          · rw [ite_eq_right h, ite_eq_right (fun h2 => h (hiff.mpr h2))]; simp)
        hE_bdry hE_H_sides hE_V_sides (hE_suppH_ge B_big le_rfl) (hE_suppV_ge B_big le_rfl)
        hH_E_iff hV_E_iff⟩
  -- Final contradiction: connected Γ meets both W and S ⊆ Wᶜ, hence meets frontier W!
  have hΓ_meets_W : (Γ ∩ W).Nonempty := by
    rcases hW_meets_Γ with ⟨z, hzW, hzΓ⟩; exact ⟨z, hzΓ, hzW⟩
  have hΓ_meets_Wc : (Γ ∩ Wᶜ).Nonempty := by
    rcases hS_meets_Γ with ⟨z, hzS, hzΓ⟩
    exact ⟨z, hzΓ, fun hzW => connectedComponentIn_subset Sᶜ y hzW hzS⟩
  rcases connected_meets_frontier hΓ_conn hW_open hΓ_meets_W hΓ_meets_Wc with ⟨z, hzΓ, hzfr⟩
  exact Set.disjoint_left.mp hΓ_disj_frW hzΓ hzfr

private def scaleHomeo (h : ℝ) (hh : 0 < h) : ℂ ≃ₜ ℂ where
  toFun z := z / (h : ℂ)
  invFun w := (h : ℂ) * w
  left_inv z := by
    have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp [hh0]
  right_inv w := by
    have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp [hh0]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma scaleHomeo_dist (h : ℝ) (hh : 0 < h) (u v : ℂ) :
    dist (scaleHomeo h hh u) (scaleHomeo h hh v) = dist u v / h := by
  change dist (u / (h : ℂ)) (v / (h : ℂ)) = dist u v / h
  rw [dist_eq_norm, dist_eq_norm, ← sub_div, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hh.le]

private lemma isConnected_frontier_component_compl_of_homeo
    {S K1 K2 : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {y : ℂ} (hy : y ∉ S)
    (hK1_ne : K1.Nonempty) (hK2_ne : K2.Nonempty)
    (hK_cov : frontier (connectedComponentIn Sᶜ y) = K1 ∪ K2)
    {d : ℝ} (hd_pos : 0 < d) (hsep : ∀ z1 ∈ K1, ∀ z2 ∈ K2, d ≤ dist z1 z2)
    (φ : ℂ ≃ₜ ℂ) (hφ_dist : ∀ u v : ℂ, dist (φ u) (φ v) = dist u v / (d / 20)) :
    False := by
  have hh_pos : 0 < d / 20 := by linarith
  have hφ_W : connectedComponentIn (φ '' S)ᶜ (φ y) = φ '' connectedComponentIn Sᶜ y := by
    rw [← Set.image_compl_eq φ.bijective, ← homeomorph_image_connectedComponentIn]
  have hφ_fr : frontier (connectedComponentIn (φ '' S)ᶜ (φ y)) = φ '' K1 ∪ φ '' K2 := by
    rw [hφ_W, ← φ.image_frontier, hK_cov, Set.image_union]
  exact isConnected_frontier_component_compl_unit
    (hS_comp.image φ.continuous)
    (hS_conn.image φ φ.continuous.continuousOn)
    (fun ⟨s, hs, heq⟩ => hy (φ.injective heq ▸ hs))
    (hK1_ne.image φ)
    (hK2_ne.image φ)
    hφ_fr
    (fun w1 ⟨z1, hz1, hw1⟩ w2 ⟨z2, hz2, hw2⟩ => by
      subst hw1; subst hw2
      rw [hφ_dist, le_div_iff₀ hh_pos]
      linarith [hsep z1 hz1 z2 hz2])

private lemma exists_pos_dist_of_isCompact_disjoint {K1 K2 : Set ℂ}
    (hK1 : IsCompact K1) (hK2 : IsCompact K2) (hK1_ne : K1.Nonempty)
    (hdisj : Disjoint K1 K2) :
    ∃ d : ℝ, 0 < d ∧ ∀ z1 ∈ K1, ∀ z2 ∈ K2, d ≤ dist z1 z2 := by
  classical
  have hball_ex : ∀ z ∈ K1, ∃ r > 0, Metric.ball z r ⊆ K2ᶜ := fun z hz =>
    Metric.isOpen_iff.mp hK2.isClosed.isOpen_compl z (Set.disjoint_left.mp hdisj hz)
  choose rad hrad_pos hrad_sub using hball_ex
  let radF (z : ℂ) : ℝ := if hz : z ∈ K1 then rad z hz / 2 else 1
  have hcov : K1 ⊆ ⋃ z ∈ K1, Metric.ball z (radF z) := by
    intro z hz
    refine Set.mem_biUnion hz ?_
    dsimp only [radF]
    rw [dite_eq_left hz]
    exact Metric.mem_ball_self (half_pos (hrad_pos z hz))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hK1.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcov
  have hF_ne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rcases hK1_ne with ⟨z0, hz0⟩
    have := hF_cov hz0
    simp [h] at this
  obtain ⟨z0, hz0m, hz0_min⟩ := hF_fin.toFinset.exists_min_image radF
    (hF_fin.toFinset_nonempty.mpr hF_ne)
  have hz0K1 : z0 ∈ K1 := hF_sub (hF_fin.mem_toFinset.mp hz0m)
  have hd_pos : 0 < radF z0 := by
    dsimp only [radF]; rw [dite_eq_left hz0K1]; exact half_pos (hrad_pos z0 hz0K1)
  refine ⟨radF z0, hd_pos, fun z1 hz1 z2 hz2 => ?_⟩
  have hm := hF_cov hz1
  simp only [Set.mem_iUnion] at hm
  rcases hm with ⟨z, hzF, hz1b⟩
  have hzK1 : z ∈ K1 := hF_sub hzF
  have hmin : radF z0 ≤ rad z hzK1 / 2 := by
    have h1 := hz0_min z (hF_fin.mem_toFinset.mpr hzF)
    dsimp only [radF] at h1; rwa [dite_eq_left hzK1] at h1
  have h1 : dist z1 z < rad z hzK1 / 2 := by
    dsimp only [radF] at hz1b; rwa [dite_eq_left hzK1, Metric.mem_ball] at hz1b
  have h2 : rad z hzK1 ≤ dist z2 z := by
    by_contra hlt
    push Not at hlt
    exact hrad_sub z hzK1 (Metric.mem_ball.mpr hlt) hz2
  have htri : dist z2 z ≤ dist z2 z1 + dist z1 z := dist_triangle z2 z1 z
  rw [dist_comm z2 z1] at htri
  linarith

/-- Every complementary component of a compact connected set `S ⊆ ℂ` has connected frontier. -/
lemma isConnected_frontier_component_compl {S : Set ℂ} (hS_comp : IsCompact S)
    (hS_conn : IsConnected S) {y : ℂ} (hy : y ∉ S) :
    IsConnected (frontier (connectedComponentIn Sᶜ y)) := by
  set W := connectedComponentIn Sᶜ y
  have hW_ne : W.Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  have hWc_ne : Wᶜ.Nonempty := by
    rcases hS_conn.nonempty with ⟨s0, hs0⟩
    exact ⟨s0, fun h => connectedComponentIn_subset Sᶜ y h hs0⟩
  refine ⟨frontier_nonempty_of_ne_empty_univ hW_ne hWc_ne, ?_⟩
  by_contra hnotpre
  unfold IsPreconnected at hnotpre
  push Not at hnotpre
  rcases hnotpre with ⟨U1, U2, hU1, hU2, hcov, hne1, hne2, hdisj12⟩
  have hno12 : ∀ z ∈ frontier W, ¬ (z ∈ U1 ∧ z ∈ U2) := fun z hzf ⟨hz1, hz2⟩ => by
    have : z ∈ (∅ : Set ℂ) := hdisj12 ▸ ⟨hzf, hz1, hz2⟩
    exact this
  have hfr_comp : IsCompact (frontier W) :=
    hS_comp.of_isClosed_subset isClosed_frontier
      (frontier_connectedComponentIn_compl_subset hS_comp.isClosed y)
  set K1 : Set ℂ := frontier W \ U2
  set K2 : Set ℂ := frontier W \ U1
  have hK1_comp : IsCompact K1 := hfr_comp.diff hU2
  have hK2_comp : IsCompact K2 := hfr_comp.diff hU1
  have hK1_ne : K1.Nonempty := by
    rcases hne1 with ⟨z, hzf, hz1⟩
    exact ⟨z, hzf, fun hz2 => hno12 z hzf ⟨hz1, hz2⟩⟩
  have hK2_ne : K2.Nonempty := by
    rcases hne2 with ⟨z, hzf, hz2⟩
    exact ⟨z, hzf, fun hz1 => hno12 z hzf ⟨hz1, hz2⟩⟩
  have hK_cov : frontier W = K1 ∪ K2 := by
    ext z
    simp only [K1, K2, Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hzf
      rcases hcov hzf with hz1 | hz2
      · exact Or.inl ⟨hzf, fun hz2 => hno12 z hzf ⟨hz1, hz2⟩⟩
      · exact Or.inr ⟨hzf, fun hz1 => hno12 z hzf ⟨hz1, hz2⟩⟩
    · rintro (⟨hzf, _⟩ | ⟨hzf, _⟩) <;> exact hzf
  have hK_disj : Disjoint K1 K2 := by
    rw [Set.disjoint_left]
    intro z ⟨hzf, hnz2⟩ ⟨_, hnz1⟩
    rcases hcov hzf with hz1 | hz2
    · exact hnz1 hz1
    · exact hnz2 hz2
  obtain ⟨d, hd_pos, hsep⟩ := exists_pos_dist_of_isCompact_disjoint hK1_comp hK2_comp hK1_ne hK_disj
  have hh_pos : 0 < d / 20 := by linarith
  exact isConnected_frontier_component_compl_of_homeo hS_comp hS_conn hy hK1_ne hK2_ne hK_cov
    hd_pos hsep (scaleHomeo (d / 20) hh_pos) (scaleHomeo_dist (d / 20) hh_pos)

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
