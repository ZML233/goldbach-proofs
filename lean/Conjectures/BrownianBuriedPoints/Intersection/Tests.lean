import Conjectures.BrownianBuriedPoints.Intersection.Strips
import Conjectures.BrownianBuriedPoints.Intersection.Piercing

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open Complex SpliceAux LocalAccessMain

abbrev Test := Bool × ℚ × ℚ × ℕ

def window (i : Test) := strip i.1 i.2.1 i.2.2.1

noncomputable def point (d : Bool) (a b : ℚ) (r : ℝ) : ℂ :=
  axis d ((((a : ℝ) + b) / 2 : ℝ) + r * I)

noncomputable def lo (i : Test) := point i.1 i.2.1 i.2.2.1 (-(i.2.2.2 : ℝ))
noncomputable def hi (i : Test) := point i.1 i.2.1 i.2.2.1 i.2.2.2

lemma window_open (i : Test) : IsOpen (window i) := strip_open _ _ _
lemma window_convex (i : Test) : Convex ℝ (window i) := strip_convex _ _ _

lemma point_mem (d : Bool) {a b : ℚ} (h : (a : ℝ) < b) (r : ℝ) :
    point d a b r ∈ strip d a b := by
  simp only [strip, mem_ofPred_eq, point, axis_inverse, add_re, ofReal_re,
    mul_re, ofReal_im, I_re, I_im]
  constructor <;> linarith

lemma point_im (d : Bool) (a b : ℚ) (r : ℝ) : (axis d (point d a b r)).im = r := by
  simp [point, axis_inverse]

lemma distinct_coords {C : Set ℂ} (hn : ¬ C.Subsingleton) :
    ∃ d : Bool, ∃ x ∈ C, ∃ y ∈ C, (axis d x).re < (axis d y).re := by
  obtain ⟨x, hx, y, hy, hne⟩ := not_subsingleton_iff.mp hn
  rcases lt_trichotomy x.re y.re with h | h | h
  · exact ⟨false, x, hx, y, hy, h⟩
  · rcases lt_or_gt_of_ne (show x.im ≠ y.im from fun e => hne (Complex.ext h e)) with e | e
    · exact ⟨true, x, hx, y, hy, by simpa [axis] using e⟩
    · exact ⟨true, y, hy, x, hx, by simpa [axis] using e⟩
  · exact ⟨false, y, hy, x, hx, h⟩

/-- Rational strips in the two possible orientations suffice. The endpoints
can even be placed outside a prescribed compact superset T. -/
lemma exists_test {C T : Set ℂ} (ht : IsCompact T) (hct : C ⊆ T)
    (hc : IsCompact C) (hk : IsPreconnected C) (hn : ¬ C.Subsingleton) :
    ∃ i : Test, lo i ∈ window i \ T ∧ hi i ∈ window i \ T ∧
      Blocks (window i) (lo i) (hi i) C := by
  obtain ⟨d, x, hx, y, hy, hxy⟩ := distinct_coords hn
  obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
  obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
  obtain ⟨R, hR⟩ := ht.bddAbove_image
    (continuous_abs.comp (continuous_im.comp (axis_continuous d))).continuousOn
  obtain ⟨n, hn'⟩ := exists_nat_gt R
  have bound (z : ℂ) (hz : z ∈ T) :
      -(n : ℝ) < (axis d z).im ∧ (axis d z).im < n :=
    abs_lt.mp (lt_of_le_of_lt (hR (mem_image_of_mem _ hz)) hn')
  let i : Test := (d,a,b,n)
  have hl : (axis d (lo i)).im = -(n : ℝ) := point_im d a b _
  have hh : (axis d (hi i)).im = (n : ℝ) := point_im d a b _
  refine ⟨i, ⟨point_mem d hab _, fun he => (bound _ he).1.ne hl.symm⟩,
    ⟨point_mem d hab _, fun he => (bound _ he).2.ne hh⟩, ?_⟩
  exact strip_blocks hc hk hx hy hxa hby (fun z hz => hl.trans_lt (bound z (hct hz)).1)
    (fun z hz => (bound z (hct hz)).2.trans_eq hh.symm)

lemma piercing_set {T : Set ℂ} (ht : IsCompact T) (hs : PropertyS T)
    (htd : IsTotallyDisconnected (K T)) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ C : Set ℂ, C ⊆ T → IsCompact C → IsPreconnected C →
      Disjoint C D → C.Subsingleton := by
  classical
  have h (i : Test) : ∃ D : Set ℂ, D.Countable ∧
      (lo i ∈ window i \ T ∧ hi i ∈ window i \ T →
        ∀ A : Set ℂ, IsClosed A → A ⊆ T → Disjoint A D →
          ¬Blocks (window i) (lo i) (hi i) A) := by
    by_cases he : lo i ∈ window i \ T ∧ hi i ∈ window i \ T
    · obtain ⟨D, hd, hf⟩ := pierce_blocks ht hs htd (window_open i)
        (window_convex i) he.1 he.2
      exact ⟨D, hd, fun _ => hf⟩
    · exact ⟨∅, countable_empty, fun h' => (he h').elim⟩
  choose D hd hD using h
  refine ⟨⋃ i, D i, countable_iUnion hd, ?_⟩
  intro C hct hc hk hcd
  by_contra hn
  obtain ⟨i, hl, hh, hb⟩ := exists_test ht hct hc hk hn
  exact hD i ⟨hl, hh⟩ C hc.isClosed hct (hcd.mono_right (subset_iUnion _ i)) hb

end Conjectures.BrownianBuriedPoints.IntersectionAux
