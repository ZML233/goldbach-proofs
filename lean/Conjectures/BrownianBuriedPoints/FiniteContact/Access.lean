import Conjectures.BrownianBuriedPoints.FrozenTargets.BuriedNoSep
import Conjectures.BrownianBuriedPoints.FrozenTargets.PeanoMenger

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules FrozenTargets and Splice, Apache-2.0.
-/

open Set Topology Filter Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open FrozenTargets LocalAccessMain ExcursionsBrownianBase
noncomputable section

lemma pathIn_of_open {S : Set ℂ} {x y : ℂ} (ho : IsOpen S)
    (hc : IsConnected S) (hx : x ∈ S) (hy : y ∈ S) : PathIn S x y := by
  obtain ⟨g, hg⟩ := (ho.isConnected_iff_isPathConnected.mp hc).joinedIn x hx y hy
  exact ⟨g.extend, g.continuous_extend.continuousOn,
    fun t ht => by rw [Path.extend_apply g ht]; exact hg _, g.extend_zero, g.extend_one⟩

private lemma pathIn_limit {S : Set ℂ} {x : ℂ} {z : ℕ → ℂ} (hx : x ∈ S)
    (h : ∀ n : ℕ, PathIn (S ∩ ball x (1 / ((n : ℝ) + 1))) (z n) (z (n+1))) :
    PathIn S x (z 0) := by
  choose g hg hm h0 h1 using h
  let f (u : ℝ) := g ⌊u⌋₊ (u - ⌊u⌋₊)
  have hf (n : ℕ) : EqOn f (fun u => g n (u - n)) (Icc (n : ℝ) (n + 1)) := by
    intro u hu
    have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hu.1
    rcases hu.2.eq_or_lt with he | hl
    · subst u
      have he' : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
        rw [← Nat.cast_add_one, Nat.floor_natCast]
      simp [f, he', h0, h1]
    · simp only [f, (Nat.floor_eq_iff hu0).mpr ⟨hu.1, hl⟩]
  have hc (n : ℕ) : ContinuousOn f (Icc 0 (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add_one, ← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n)
        (show (n : ℝ) ≤ n + 1 by linarith)]
      refine ih.union_of_isClosed (ContinuousOn.congr ?_ (hf n)) isClosed_Icc isClosed_Icc
      exact (hg n).comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩)
  have hfc : ContinuousOn f (Ici 0) := by
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact (hc n t ⟨ht, hn.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio n, Iio_mem_nhds hn, fun _ hu => ⟨hu.2, le_of_lt hu.1⟩⟩)
  have hfmem (t : ℝ) (ht : 0 ≤ t) :
      f t ∈ S ∩ ball x (1 / ((⌊t⌋₊ : ℝ) + 1)) :=
    hm ⌊t⌋₊ ⟨sub_nonneg.mpr (Nat.floor_le ht),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le⟩
  have htend : Tendsto f atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : Tendsto (fun t : ℝ => 1 / ((⌊t⌋₊ : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_nat_floor_atTop
    filter_upwards [eventually_ge_atTop (0:ℝ), he.eventually (gt_mem_nhds hε)] with t ht hte
    exact (mem_ball.mp (hfmem t ht).2).trans hte
  let a (t : ℝ) := t⁻¹ - 1
  have ha : MapsTo a (Ioc 0 1) (Ici 0) := fun t ht =>
    sub_nonneg.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  let b (t : ℝ) := if t = 0 then x else f (a t)
  have hb : ContinuousOn b (Ioc 0 1) :=
    (hfc.comp (show ContinuousOn a (Ioc 0 1) from
      (continuousOn_id.inv₀ (fun _ (ht : _ ∈ Ioc (0:ℝ) 1) => ne_of_gt ht.1)).sub continuousOn_const) ha).congr
        (fun t ht => ite_eq_right (ne_of_gt ht.1))
  refine ⟨b, ?_, ?_, by simp [b], by simp [b, a, f, h0]⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he | hl
    · subst t
      have hb0 : ContinuousWithinAt b (Ioi 0) 0 := by
        rw [ContinuousWithinAt, show b 0 = x by simp [b]]
        have hta : Tendsto a (𝓝[>] 0) atTop := by
          simpa only [a, sub_eq_add_neg] using
            (tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-1) tendsto_inv_nhdsGT_zero)
        apply (htend.comp hta).congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_right (show s ≠ 0 from ne_of_gt hs)).symm
      exact (continuousWithinAt_insert_self.mpr hb0).mono (fun u hu =>
        hu.1.eq_or_lt.imp Eq.symm id)
    · exact (hb t ⟨hl, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi 0, Ioi_mem_nhds hl, fun _ hu => ⟨hu.1, hu.2.2⟩⟩)
  · intro t ht
    rcases ht.1.eq_or_lt with he | hl
    · simpa [b, ← he] using hx
    · rw [show b t = f (a t) from ite_eq_right hl.ne']
      exact (hfmem _ (ha ⟨hl, ht.2⟩)).1

/-- Refine a component approaching a boundary point to a smaller one. -/
private lemma refine_component {S : Set ℂ} (hs : IsClosed S) (hps : PropertyS S)
    {x y : ℂ} {W : Set ℂ}
    (hcl : x ∈ closure W) (hsub : W ⊆ connectedComponentIn Sᶜ y)
    {r : ℝ} (hr : 0 < r)
    :
    ∃ z ∈ W ∩ ball x r, x ∈ closure
      (connectedComponentIn (connectedComponentIn Sᶜ y ∩ ball x r) z) := by
  let G := connectedComponentIn Sᶜ y
  have hx : x ∈ closure (W ∩ ball x (r/8)) := by
    exact Metric.mem_closure_iff.mpr fun ε hε => by
      obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp hcl (min ε (r/8)) (by positivity)
      exact ⟨z, ⟨hz, mem_ball.mpr (by rw [dist_comm]; exact (lt_min_iff.mp hxz).2)⟩,
        (lt_min_iff.mp hxz).1⟩
  let C (z : ℂ) := connectedComponentIn (G ∩ ball x r) z
  have hfin : (C '' (W ∩ ball x (r/8))).Finite := by
    by_cases hg : G ⊆ ball x r
    · refine (finite_singleton G).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      change connectedComponentIn (G ∩ ball x r) z = G
      rw [inter_eq_self_of_subset_left hg]
      exact Subset.antisymm (connectedComponentIn_subset _ _)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn (hsub hz.1) Subset.rfl)
    · refine (finite_crossing_components hs hps hr hg).subset ?_
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨z, ⟨hsub hz.1, hz.2⟩, rfl⟩
  have hc : x ∈ closure (⋃ B ∈ C '' (W ∩ ball x (r/8)), B) := by
    refine closure_mono ?_ hx
    intro z hz
    exact mem_biUnion (mem_image_of_mem C hz)
      (mem_connectedComponentIn ⟨hsub hz.1, ball_subset_ball (by linarith) hz.2⟩)
  rw [hfin.closure_biUnion] at hc
  obtain ⟨_, ⟨z,hz,rfl⟩,hzc⟩ := mem_iUnion₂.mp hc
  exact ⟨z, ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩, hzc⟩

/-- A point in the closure of a complementary domain can be joined to a point
of the domain without using any other point of the closed obstacle. -/
theorem approach {S : Set ℂ} (hs : IsClosed S) (hps : PropertyS S)
    {x y : ℂ} (hy : y ∈ Sᶜ) (hx : x ∈ closure (connectedComponentIn Sᶜ y))
    {V : Set ℂ} (hxV : x ∈ V) (hv : Sᶜ ⊆ V) : PathIn V x y := by
  let G := connectedComponentIn Sᶜ y
  have hgo : IsOpen G := hs.isOpen_compl.connectedComponentIn
  have hgv : G ⊆ V := (connectedComponentIn_subset _ _).trans hv
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let C (n : ℕ) (z : ℂ) := connectedComponentIn (G ∩ ball x (r n)) z
  let A (n : ℕ) := {z : ℂ // z ∈ G ∩ ball x (r n) ∧ x ∈ closure (C n z)}
  obtain ⟨z,hz,hzc⟩ := refine_component hs hps hx Subset.rfl (hr 0)
  have next (n : ℕ) (a : A n) : ∃ b : A (n+1), b.val ∈ C n a.val := by
    have hsub : C n a.val ⊆ G := (connectedComponentIn_subset _ _).trans inter_subset_left
    obtain ⟨w, hw, hwc⟩ := refine_component hs hps a.property.2 hsub (hr (n+1))
    exact ⟨⟨w, ⟨hsub hw.1, hw.2⟩, hwc⟩, hw.1⟩
  choose step hs' using next
  let u : (n : ℕ) → A n := Nat.rec (motive := A) ⟨z,hz,hzc⟩ step
  have hl : PathIn V x (u 0).val := by
    refine pathIn_limit (z := fun n => (u n).val) hxV ?_
    intro n
    have hmem := (u n).property.1
    have hw : IsOpen (C n (u n).val) := (hgo.inter isOpen_ball).connectedComponentIn
    exact (pathIn_of_open hw (isConnected_connectedComponentIn_iff.mpr hmem)
      (mem_connectedComponentIn hmem) (hs' n (u n))).mono
        ((connectedComponentIn_subset _ _).trans (inter_subset_inter_left _ hgv))
  exact hl.trans ((pathIn_of_open hgo (isConnected_connectedComponentIn_iff.mpr hy)
    (u 0).property.1.1 (mem_connectedComponentIn hy)).mono hgv)

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
