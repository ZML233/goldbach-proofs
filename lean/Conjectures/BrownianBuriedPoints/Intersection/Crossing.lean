import Conjectures.BrownianBuriedPoints.Intersection.Janiszewski

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open Complex

private lemma log_lift {X : Type*} [TopologicalSpace X]
    (w : unitInterval × X → ℂ) (hw : Continuous w)
    (h0 : ∀ x, 0 < (w (0,x)).im) (hn : ∀ z, w z ≠ 0) :
    ∃ L : C(unitInterval × X, ℂ), (∀ z, exp (L z) = w z) ∧ ∀ x, L (0,x) = log (w (0,x)) := by
  let H : C(unitInterval × X, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨w z, hn z⟩, hw.subtype_mk _⟩
  have hw0 : Continuous (fun x => w (0,x)) := hw.comp (continuous_const.prodMk continuous_id)
  let g : C(X, ℂ) := ⟨fun x => log (w (0,x)),
    hw0.clog (fun x => mem_slitPlane_iff.mpr (Or.inr (h0 x).ne'))⟩
  let e (z : ℂ) : {z : ℂ // z ≠ 0} := ⟨exp z, exp_ne_zero z⟩
  have he (x : X) : H (0,x) = e (g x) := Subtype.ext (exp_log (hn (0,x))).symm
  let L := isCoveringMap_exp.liftHomotopy H g he
  have hl (z) : exp (L z) = w z :=
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts H g he) z)
  have hl0 (x) : L (0,x) = log (w (0,x)) := isCoveringMap_exp.liftHomotopy_zero H g he x
  exact ⟨L, hl, hl0⟩

/-- A continuous family of paths from the upper to the lower half-plane
cannot go around zero on opposite sides without hitting zero somewhere.
The parameter space need only be preconnected. -/
lemma crossing_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (w : unitInterval × X → ℂ) (hw : Continuous w)
    (h0 : ∀ x, 0 < (w (0,x)).im) (h1 : ∀ x, (w (1,x)).im < 0)
    (a b : X) (ha : ∀ t, (w (t,a)).re < 0) (hb : ∀ t, 0 < (w (t,b)).re) :
    ∃ z, w z = 0 := by
  by_contra! hn
  obtain ⟨L, hl, hl0⟩ := log_lift w hw h0 hn
  have hw1 : Continuous (fun x => w (1,x)) := hw.comp (continuous_const.prodMk continuous_id)
  have hwb : Continuous (fun t => w (t,b)) := hw.comp (continuous_id.prodMk continuous_const)
  have hright : L (1,b) = log (w (1,b)) := by
    have hlg := log_comparison (s := (univ : Set unitInterval)) (f := fun t => L (t,b))
      (g := fun t => log (w (t,b))) isPreconnected_univ
      (L.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (hwb.clog (fun t => mem_slitPlane_iff.mpr (Or.inl (hb t)))).continuousOn
      (fun t _ => (hl _).trans (exp_log (hn _)).symm) (mem_univ 1) (mem_univ 0)
    rw [hl0, sub_self] at hlg
    exact sub_eq_zero.mp hlg
  have hend : L (1,a) = log (w (1,a)) := by
    have hlg := log_comparison (s := (univ : Set X)) (f := fun x => L (1,x))
      (g := fun x => log (w (1,x))) isPreconnected_univ
      (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hw1.clog (fun x => mem_slitPlane_iff.mpr (Or.inr (h1 x).ne))).continuousOn
      (fun x _ => (hl _).trans (exp_log (hn _)).symm) (mem_univ a) (mem_univ b)
    rw [hright, sub_self] at hlg
    exact sub_eq_zero.mp hlg
  have hwa : Continuous (fun t => w (t,a)) := hw.comp (continuous_id.prodMk continuous_const)
  have hneg : Continuous (fun t => log (-w (t,a))) :=
    hwa.neg.clog fun t => mem_slitPlane_iff.mpr (Or.inl (by change 0 < -(w (t,a)).re; exact neg_pos.mpr (ha t)))
  have hconst : L (0,a) - log (-w (0,a)) = L (1,a) - log (-w (1,a)) := by
    apply constant_exp (s := (univ : Set unitInterval)) (f := fun t => L (t,a) - log (-w (t,a)))
      (v := -1) isPreconnected_univ _ _ (mem_univ 0) (mem_univ 1)
    · exact (Continuous.sub (L.continuous.comp (continuous_id.prodMk continuous_const)) hneg).continuousOn
    · intro t _
      rw [exp_sub, hl, exp_log (neg_ne_zero.mpr (hn _)), div_neg, div_self (hn _)]
  rw [hl0, hend] at hconst
  have him := congrArg Complex.im hconst
  simp only [sub_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos (h0 a),
    arg_neg_eq_arg_add_pi_of_im_neg (h1 a)] at him
  linarith [Real.pi_pos]

end Conjectures.BrownianBuriedPoints.IntersectionAux
