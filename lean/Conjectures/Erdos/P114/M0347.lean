import Conjectures.Erdos.P114.M0335
import Conjectures.Erdos.P114.M0336
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem projected_ray_eventually_halfline (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ ∀ a : ℝ, R ≤ a →
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε * normalProjection θ (f (u * (a : ℂ)))) := by
  obtain ⟨R, hR, hR₀, hmono, hcont⟩ :=
    projected_ray_eventually_strictMono f R₀ han hO' u hu θ ε hε
  refine ⟨R, hR, hR₀, fun a ha => ?_⟩
  have hsub : Set.Ici a ⊆ Set.Ici R := Set.Ici_subset_Ici.mpr ha
  have hma := hmono.mono hsub
  exact ⟨hma, (hcont.mono hsub).image_Ioi_of_strictMonoOn hma
    (projected_ray_tendsto_atTop f hO u hu θ ε hε)⟩
theorem monotone_end_intersection_count (g : ℝ → ℂ) (a θ ε : ℝ) (hε : ε ≠ 0)
    (hmono : StrictMonoOn (fun r => ε * normalProjection θ (g r)) (Set.Ici a))
    (himage : (fun r => ε * normalProjection θ (g r)) '' Set.Ioi a =
      Set.Ioi (ε * normalProjection θ (g a))) (h : ℝ) :
    curveIntersectionCount (g '' Set.Ioi a) θ h =
      if ε * normalProjection θ (g a) < ε * h then 1 else 0 := by
  classical
  by_cases hh : ε * normalProjection θ (g a) < ε * h
  · rw [ite_eq_left hh]
    obtain ⟨r, hr, her⟩ : ∃ r ∈ Set.Ioi a, ε * normalProjection θ (g r) = ε * h := by
      have hi : ε * h ∈ Set.Ioi (ε * normalProjection θ (g a)) := hh
      rw [← himage] at hi
      exact hi
    have hpr : normalProjection θ (g r) = h := mul_left_cancel₀ hε her
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = {g r} := by
      ext z
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hps⟩
        have hrs : s = r := hmono.injOn (Set.mem_Ioi.mp hs).le (Set.mem_Ioi.mp hr).le (by rw [hps, hpr])
        simp [hrs]
      · intro hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨⟨r, hr, rfl⟩, hpr⟩
    unfold curveIntersectionCount
    rw [heq]
    simp
  · rw [ite_eq_right hh]
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨r, hr, rfl⟩, hpr⟩
      apply hh
      have hi := hmono (show a ∈ Set.Ici a from Set.mem_Ici.mpr le_rfl) (Set.mem_Ioi.mp hr).le hr
      simpa [hpr] using hi
    unfold curveIntersectionCount
    rw [heq]
    simp
theorem core_disjoint_open_end (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    Disjoint (inverseLineTruncation p a)
      ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨r, hr, rfl⟩
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos (ha.trans hr)] using hr.le
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos (ha.trans hr)] using hnorm
  exact (not_le_of_gt hr) (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow)
theorem image_open_rays_disjoint (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hd := image_ray_segments_disjoint f a (max r s) ha hinj u v hu hv huv
  exact Set.disjoint_left.mp hd
    ⟨r, ⟨hr.le, le_max_left _ _⟩, hzr⟩ ⟨s, ⟨hs.le, le_max_right _ _⟩, hzs⟩
theorem inverse_real_intersection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a θ : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (ε : ℂ → ℝ)
    (hε : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ), ε u ≠ 0)
    (hmono : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a))
    (himage : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ))))) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      curveIntersectionCount (inverseLineTruncation p a) θ h +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        if ε u * normalProjection θ (f (u * (a : ℂ))) < ε u * h then 1 else 0 := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcore : Disjoint (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    rw [Set.disjoint_iUnion_right]
    intro u
    rw [Set.disjoint_iUnion_right]
    intro hu
    exact core_disjoint_open_end p hn f a ha hpower u (hunit u hu)
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_open_rays_disjoint f a ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_real_eq_core_and_open_ends p hn f a ha hinj hpower,
    curveIntersectionCount_union hcore,
    curveIntersectionCount_biUnion_finset U E hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  exact monotone_end_intersection_count (fun r => f (u * (r : ℂ))) a θ (ε u)
    (hε u hu) (hmono u hu) (himage u hu) h
end EHP
