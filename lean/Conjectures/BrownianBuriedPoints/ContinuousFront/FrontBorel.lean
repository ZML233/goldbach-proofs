import Conjectures.BrownianBuriedPoints.ContinuousFront.ArcBorel
import Conjectures.BrownianBuriedPoints.ContinuousFront.Offsite

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets and Excursions modules (Apache-2.0).
The finite cover argument follows the approach in FrozenTargets.BorelMeas.
-/
open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def west (a : ℝ) := {z : ℂ | z.re ≤ a}

lemma closed_west (a : ℝ) : IsClosed (west a) :=
  isClosed_le Complex.continuous_re continuous_const

variable {f : Ω} {t a b c : ℝ}

lemma front_le_of_cross (ht : 0 ≤ t)
    (h : ∀ n, arc (T f t) (bank b) (west c) n) : front f b t ≤ c := by
  classical
  by_contra! hn
  let K := T f t ∩ west c
  have hk : IsCompact K := (compact_trace f t).inter_right (closed_west c)
  have hsep (x : K) : ∃ r > 0, ∃ D : Finset ℂ,
      FinSepSet (T f t) (bank b) (closedBall x.val r) D :=
    (no_reach_sep (f := f) (p := x.val) ht (fun hr =>
      hn.not_ge ((front_le hr).trans x.property.2))).2
  choose r hr D hD using hsep
  have hcov : K ⊆ ⋃ x : K, ball x.val (r x) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  obtain ⟨g,hg,hsub,ha,hb⟩ := avoid_cut (I.biUnion D) (h _)
  obtain ⟨x,hx,hball⟩ := mem_iUnion₂.mp (hI ⟨(hsub (mem_image_of_mem g one_mem_I_unit)).1,hb⟩)
  obtain ⟨U,V,hu,hv,hd,hc,h₁,h₂⟩ := hD x
  have hs : g '' I_unit ⊆ T f t \ (D x : Set ℂ) :=
    fun _ hz => ⟨(hsub hz).1, fun h' => (hsub hz).2 (Finset.mem_biUnion.mpr ⟨x,hx,h'⟩)⟩
  have h₀ := mem_image_of_mem g zero_mem_I_unit
  have h₁' := mem_image_of_mem g one_mem_I_unit
  exact disjoint_left.mp hd ((isPreconnected_Icc.image g hg).subset_left_of_subset_union
    hu hv hd (hs.trans hc) ⟨_,h₀,h₁ ⟨ha,hs h₀⟩⟩ h₁')
    (h₂ ⟨ball_subset_closedBall hball,hs h₁'⟩)

lemma crosses_of_lt (hc : c ≤ b) (hl : front f b t < c) :
    ∀ n, arc (T f t) (bank b) (west c) n := by
  obtain ⟨z,hz,he⟩ := attained f b t
  have hz' := he.trans_lt hl
  have hnb : z ∉ bank b := (hz'.trans_le hc).not_ge
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_lt Complex.continuous_re (continuous_const (y := c))).mem_nhds hz')
  have hw : closedBall z r ⊆ west c := fun y hy => (show y.re < c from hsub hy).le
  exact fun n => arcs_mono Subset.rfl hw
    (hz.resolve_left hnb r hr n)

theorem measurable_front (t b : ℝ) : Measurable (fun f : Ω => front f b t) := by
  rcases le_or_gt t 0 with h | ht
  · simp only [initial _ b h]
    exact measurable_const
  refine measurable_of_Iio fun a => ?_
  rcases lt_or_ge b a with h | ha
  · have he : (fun f : Ω => front f b t) ⁻¹' Iio a = univ :=
      eq_univ_of_forall fun f => (front_le_bank f b t).trans_lt h
    rw [he]
    exact MeasurableSet.univ
  have he : (fun f : Ω => front f b t) ⁻¹' Iio a =
      ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < a), ⋂ n : ℕ, {f : Ω | arc (T f t) (bank b) (west q) n} := by
    ext f
    constructor
    · intro hf
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show front f b t < a from hf)
      exact mem_iUnion₂.mpr ⟨q,hq',mem_iInter.mpr (crosses_of_lt (hq'.le.trans ha) hq)⟩
    intro hf
    obtain ⟨q,hq,hc⟩ := mem_iUnion₂.mp hf
    exact (front_le_of_cross (b := b) (f := f) (c := q) ht.le (mem_iInter.mp hc)).trans_lt hq
  rw [he]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    MeasurableSet.iInter fun n => measurable_arc ht.le (closed_bank b) (closed_west q) ?_ n
  exact disjoint_left.mpr fun z hz hz' => (hq.trans_le ha).not_ge
    (le_trans (show b ≤ z.re from hz) hz')

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
