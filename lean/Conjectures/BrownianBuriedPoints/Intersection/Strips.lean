import Conjectures.BrownianBuriedPoints.Intersection.Crossing

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open Complex

noncomputable def axis (d : Bool) (z : ℂ) : ℂ :=
  if d then (z.im : ℂ) + (z.re : ℂ) * I else z

lemma axis_inverse (d : Bool) (z : ℂ) : axis d (axis d z) = z := by
  cases d <;> apply Complex.ext <;> simp [axis]

lemma axis_continuous (d : Bool) : Continuous (axis d) := by
  change Continuous (fun z => axis d z)
  cases d <;> simp [axis] <;> fun_prop

def strip (d : Bool) (a b : ℚ) : Set ℂ :=
  {z | (a : ℝ) < (axis d z).re ∧ (axis d z).re < (b : ℝ)}

lemma strip_open (d : Bool) (a b : ℚ) : IsOpen (strip d a b) :=
  isOpen_Ioo.preimage (continuous_re.comp (axis_continuous d))

lemma strip_convex (d : Bool) (a b : ℚ) : Convex ℝ (strip d a b) := by
  cases d
  · exact (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)
  · simpa [strip, axis, Set.inter_def] using
      (convex_halfSpace_im_gt (a : ℝ)).inter (convex_halfSpace_im_lt (b : ℝ))

/-- A continuum stretching past both sides of a strip separates the endpoints of
every transverse path in the strip going from below it to above it. -/
lemma strip_blocks {C : Set ℂ} (hc : IsCompact C) (hk : IsPreconnected C)
    {d : Bool} {a b : ℚ} {x y p q : ℂ} (hx : x ∈ C) (hy : y ∈ C)
    (hxa : (axis d x).re < (a : ℝ)) (hyb : (b : ℝ) < (axis d y).re)
    (hlo : ∀ z ∈ C, (axis d p).im < (axis d z).im)
    (hhi : ∀ z ∈ C, (axis d z).im < (axis d q).im) :
    Blocks (strip d a b) p q C := by
  intro hm
  have hp := connectedComponentIn_nonempty_iff.mp
    (show (connectedComponentIn (strip d a b \ C) p).Nonempty from ⟨q, hm⟩)
  have hcpt := ((strip_open d a b).sdiff hc.isClosed).connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hp)
  obtain ⟨γ, hγ⟩ := hcpt.joinedIn p (mem_connectedComponentIn hp) q hm
  have hg (t) := connectedComponentIn_subset _ _ (hγ t)
  have := isPreconnected_iff_preconnectedSpace.mp hk
  let w (v : unitInterval × C) := axis d v.2 - axis d (γ v.1)
  have hw : Continuous w := ((axis_continuous d).comp
    (continuous_subtype_val.comp continuous_snd)).sub
      ((axis_continuous d).comp (γ.continuous.comp continuous_fst))
  have h0 (z : C) : 0 < (w (0,z)).im := by
    simp only [w, γ.source, sub_im, sub_pos]
    exact hlo z z.property
  have h1 (z : C) : (w (1,z)).im < 0 := by
    simp only [w, γ.target, sub_im, sub_neg]
    exact hhi z z.property
  obtain ⟨⟨t,z⟩, he⟩ := crossing_zero w hw h0 h1 ⟨x,hx⟩ ⟨y,hy⟩
    (fun t => by
      change (axis d x - axis d (γ t)).re < 0
      rw [sub_re, sub_neg]
      exact hxa.trans (hg t).1.1)
    (fun t => by
      change 0 < (axis d y - axis d (γ t)).re
      rw [sub_re, sub_pos]
      exact (hg t).1.2.trans hyb)
  have heq : axis d z = axis d (γ t) := sub_eq_zero.mp he
  have hz : (z : ℂ) = γ t := (Function.LeftInverse.injective (axis_inverse d)) heq
  exact (hg t).2 (hz ▸ z.property)

end Conjectures.BrownianBuriedPoints.IntersectionAux
