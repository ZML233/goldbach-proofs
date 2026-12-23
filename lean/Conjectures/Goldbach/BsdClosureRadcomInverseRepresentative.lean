import Mathlib

open Filter Topology

set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.BsdClosureRadcomInverseRepresentative : (by classical exact ∀ {G : Type*} [MetricSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G), IsClosed (K : Set G) → ∃ f : G ⧸ K → G, Measurable f ∧ ∀ g : G, f (QuotientGroup.mk g) * g ∈ K) := by
  classical
  intro G _ _ _ _ _ _ K hK
  let π : G → G ⧸ K := QuotientGroup.mk
  let D : ℕ → G := TopologicalSpace.denseSeq G
  have hd : DenseRange D := TopologicalSpace.denseRange_denseSeq G
  let r : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let A := fun n : ℕ => {f : G ⧸ K → G // Measurable f ∧
    ∀ x, x ∈ π '' (Metric.ball (f x) (r n))}
  have pick (n : ℕ) (P : G ⧸ K → G → Prop)
      (hP : ∀ i, MeasurableSet {x | P x (D i)})
      (hex : ∀ x, ∃ i, x ∈ π '' (Metric.ball (D i) (r n)) ∧ P x (D i)) :
      ∃ f : A n, ∀ x, P x (f.val x) := by
    let Q := fun x i => x ∈ π '' (Metric.ball (D i) (r n)) ∧ P x (D i)
    have hq : ∀ x, ∃ i, Q x i := hex
    have hm (i : ℕ) : MeasurableSet {x | Q x i} := by
      have ho : IsOpen (π '' (Metric.ball (D i) (r n))) :=
        QuotientGroup.isOpenMap_coe _ Metric.isOpen_ball
      have hme : MeasurableSet (π '' (Metric.ball (D i) (r n))) :=
        measurableSet_quotient.mpr (ho.preimage QuotientGroup.continuous_mk).measurableSet
      exact hme.inter (hP i)
    have hf := (measurable_of_countable D).comp (measurable_find hq hm)
    exact ⟨⟨fun x => D (Nat.find (hq x)), hf, fun x => (Nat.find_spec (hq x)).1⟩,
      fun x => (Nat.find_spec (hq x)).2⟩
  obtain ⟨a, _⟩ := pick 0 (fun _ _ => True) (by simp) (by
    intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x
    obtain ⟨i, hi⟩ := hd.exists_dist_lt g (hr 0)
    exact ⟨i, ⟨g, hi, hg⟩, trivial⟩)
  have step (n : ℕ) (f : A n) : ∃ g : A (n+1), ∀ x, dist (f.val x) (g.val x) < 2 * r n := by
    apply pick (n+1) (fun x y => dist (f.val x) y < 2 * r n)
    · intro i
      exact measurableSet_lt (f.property.1.dist measurable_const) measurable_const
    · intro x
      obtain ⟨z, hz, hx⟩ := f.property.2 x
      obtain ⟨i, hi⟩ := hd.exists_dist_lt z (hr (n+1))
      refine ⟨i, ⟨z, hi, hx⟩, ?_⟩
      have hz' : dist (f.val x) z < r n := by rw [dist_comm]; exact hz
      have he : r (n+1) = r n * (1/2) := pow_succ _ _
      linarith only [dist_triangle (f.val x) z (D i), hz', hi, he, hr n]
  let u : ∀ n, A n := Nat.rec (motive := A) a (fun n f => (step n f).choose)
  have hc (x : G ⧸ K) : CauchySeq (fun n => (u n).val x) := by
    apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    intro n
    exact ((step n (u n)).choose_spec x).le
  choose F hF using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hmF : Measurable F := measurable_of_tendsto_metrizable
    (f := fun n => (u n).val) (fun n => (u n).property.1) (tendsto_pi_nhds.mpr hF)
  refine ⟨fun x => (F x)⁻¹, hmF.inv, ?_⟩
  intro g
  let x := π g
  choose z hz he using fun n => (u n).property.2 x
  have hzt : Tendsto z atTop (𝓝 (F x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hr0 : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 := hr0.add (tendsto_iff_dist_tendsto_zero.mp (hF x))
    rw [zero_add] at h0
    apply squeeze_zero (fun _ => dist_nonneg) _ h0
    intro n
    exact (dist_triangle (z n) ((u n).val x) (F x)).trans
      (add_le_add_left (Metric.mem_ball.mp (hz n)).le _)
  have ht : Tendsto (fun n => (z n)⁻¹ * g) atTop (𝓝 ((F x)⁻¹ * g)) :=
    hzt.inv.mul tendsto_const_nhds
  exact hK.mem_of_tendsto ht (Eventually.of_forall fun n => QuotientGroup.eq.mp (he n))
