import Conjectures.Erdos.P114.M0319
import Conjectures.Erdos.P114.M0276
import Conjectures.Erdos.P114.M0117
import Conjectures.Erdos.P114.M0118
import Conjectures.Erdos.P114.M0305
import Conjectures.Erdos.P114.M0307
section
noncomputable section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem exists_regular_line_tangent_arc (p : ℂ[X]) (z : ℂ)
    (hz : (p.eval z).im = 0) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, p.derivative.eval (A.map t) * deriv A.map t = 1 := by
  obtain ⟨A, U, hU, hzU, hcover, _, hidentity⟩ :=
    exists_regular_analytic_real_arc_in p.eval z
      (AnalyticOnNhd.eval_polynomial p z (mem_univ _))
      (by simpa only [p.hasDerivAt z |>.deriv] using hd) hz univ isOpen_univ (mem_univ z)
  refine ⟨A, U, hU, hzU, hcover, ?_⟩
  intro t ht
  have htcc : t ∈ Icc A.left A.right := ⟨ht.1.le, ht.2.le⟩
  have H := ((p.hasDerivAt _).comp (t : ℂ)
    (A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.hasDerivAt).comp_ofReal
  have heq : (fun s : ℝ => p.eval (A.map (s : ℂ))) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hidentity s ⟨hs.1.le, hs.2.le⟩
  exact (H.congr_of_eventuallyEq heq.symm).unique Complex.ofRealCLM.hasDerivAt
theorem line_tangent_offsets_null (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    volume (normalProjection θ '' {z | (p.eval z).im = 0 ∧
      (p.derivative.eval z * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := {z : ℂ | (p.eval z).im = 0} \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hnullC : volume (normalProjection θ '' C) = 0 :=
    (hC.image _).countable.measure_zero volume
  rcases G.eq_empty_or_nonempty with he | hne
  · apply measure_mono_null (t := normalProjection θ '' C) ?_ hnullC
    rintro h ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hnot
    have H : z ∈ G := ⟨hz.1, hnot⟩
    simp only [he, mem_empty_iff_false] at H
  let : Nonempty G := hne.to_subtype
  have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
      {w | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, p.derivative.eval (A.map t) * deriv A.map t = 1 := by
    apply exists_regular_line_tangent_arc p z.1 z.2.1
    intro hz
    exact z.2.2 ⟨z.1, hz, rfl⟩
  choose A U hU hzU hcover htan using hloc
  have hGcover : G ⊆ ⋃ z : G, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
    U hU hGcover
  let S : ℕ → Set ℝ := fun j => normalProjection θ ''
    {z | z ∈ (A (v j)).trace ∧ (p.derivative.eval z * exp ((θ : ℂ) * I)).im = 0}
  have hSj (j : ℕ) : volume (S j) = 0 :=
    (A (v j)).projection_tangent_values_null θ p.derivative.eval (htan (v j))
  apply measure_mono_null (t := normalProjection θ '' C ∪ ⋃ j, S j) ?_
    (measure_union_null hnullC (measure_iUnion_null hSj))
  rintro h ⟨z, hz, rfl⟩
  by_cases hzC : z ∈ C
  · exact Or.inl ⟨z, hzC, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hv (show z ∈ G from ⟨hz.1, hzC⟩))
  exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, ⟨hcover (v j) ⟨hj, hz.1⟩, hz.2⟩, rfl⟩⟩)
theorem realSlice_derivative_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).derivative.eval x =
      (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im := by
  rw [realSlice, derivative_imaginaryPart, imaginaryPart_eval]
  simp only [derivative_comp, derivative_add, derivative_mul, derivative_C,
    derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X,
    zero_add]
  rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
  rw [mul_comm]
theorem ae_realSlice_simple_real_roots (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (realSlice p (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (realSlice p (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (line_tangent_offsets_null p hn θ)] with h hh
  intro x hx hd
  rw [realSlice_eval] at hx
  rw [realSlice_derivative_eval] at hd
  exact hh ⟨exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I), ⟨hx, hd⟩,
    normalProjection_rotated_line θ h x⟩
end EHP
end
end
section
noncomputable section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
def realRootsIn (p : ℝ[X]) (K : Set ℝ) : Finset ℝ :=
  p.roots.toFinset.filter (fun x => x ∈ K)
theorem mem_realRootsIn (p : ℝ[X]) (hp : p ≠ 0) (K : Set ℝ) (x : ℝ) :
    x ∈ realRootsIn p K ↔ p.eval x = 0 ∧ x ∈ K := by
  simp only [realRootsIn, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot]
theorem eventually_realRootsIn_card_le
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0) :
    ∀ᶠ k in atTop, (realRootsIn (P k) K).card ≤ (realRootsIn p K).card := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, (realRootsIn p K).card < (realRootsIn (P k) K).card := by
    simpa only [Filter.Frequently, not_lt] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  let m := (realRootsIn p K).card + 1
  have hex (k : ℕ) : ∃ f : Fin m ↪ ℝ, range f ⊆ realRootsIn (P (φ k)) K := by
    apply Function.Embedding.exists_of_card_le_finset
    simp only [Fintype.card_fin]
    exact hbad k
  choose f hf using hex
  have hzero (k : ℕ) (i : Fin m) : (P (φ k)).eval (f k i) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hf k ⟨i, rfl⟩)).1)
  have hKin (k : ℕ) (i : Fin m) : f k i ∈ K :=
    (Finset.mem_filter.mp (hf k ⟨i, rfl⟩)).2
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hmem (k : ℕ) : (fun i : Fin m => f k i) ∈ closedBall 0 B := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB.le).mpr (fun i => hbound _ (hKin k i))
  obtain ⟨v, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) B).tendsto_subseq hmem
  have hlimi (i : Fin m) : Tendsto (fun k => f (ψ k) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).tendsto v |>.comp hlim
  have hvK (i : Fin m) : v i ∈ K :=
    hK.isClosed.mem_of_tendsto (hlimi i) (Eventually.of_forall (fun k => hKin (ψ k) i))
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hvroot (i : Fin m) : p.eval (v i) = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => f (ψ k) i) (v i) (hlimi i)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hcoll := derivative_zero_of_colliding_real_roots
      (fun k => P (φ (ψ k))) p d (fun k => hP _) hp hcoeff
      (fun k => f (ψ k) i) (fun k => f (ψ k) j) (v i)
      (hlimi i) (by simpa only [hij] using hlimi j)
      (fun k => ⟨hzero (ψ k) i, hzero (ψ k) j⟩)
      (fun k he => hne ((f (ψ k)).injective he))
    exact hsimple (v i) (hvK i) (hvroot i) hcoll
  let g : Fin m → realRootsIn p K :=
    fun i => ⟨v i, (mem_realRootsIn p hp0 K (v i)).mpr ⟨hvroot i, hvK i⟩⟩
  have hgi : Function.Injective g := by
    intro i j he
    exact hinj (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective g hgi
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  dsimp [m] at hcard
  omega
theorem eventually_realRootsIn_card_eq
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hinterior : ∀ x ∈ K, p.eval x = 0 → x ∈ interior K) :
    ∀ᶠ k in atTop, (realRootsIn (P k) K).card = (realRootsIn p K).card := by
  have hle := eventually_realRootsIn_card_le P p d hP hp hp0 hc K hK hsimple
  have hge := eventually_real_root_count_in_open_le P p d hP hp hc (realRootsIn p K)
    (fun r hr => by
      obtain ⟨hzero, hmem⟩ := (mem_realRootsIn p hp0 K r).mp hr
      exact ⟨hzero, hsimple r hmem hzero⟩) (interior K) isOpen_interior
    (by
      intro r hr
      obtain ⟨hzero, hmem⟩ := (mem_realRootsIn p hp0 K r).mp hr
      exact hinterior r hmem hzero)
  filter_upwards [hle, hge] with k hk hk'
  apply Nat.le_antisymm hk
  apply hk'.trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxroot, hxint⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxroot, interior_subset hxint⟩
end EHP
end
end
section
noncomputable section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
theorem eventually_same_sign_at_roots
    (P G : ℕ → ℝ[X]) (p g : ℝ[X]) (d e : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hG : ∀ k, (G k).natDegree ≤ e) (hg : g.natDegree ≤ e)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (hgc : ∀ j, Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hboundary : ∀ x ∈ K, p.eval x = 0 → g.eval x ≠ 0) :
    ∀ᶠ k in atTop, ∀ x ∈ K, (P k).eval x = 0 →
      (0 ≤ (G k).eval x ↔ 0 ≤ g.eval x) := by
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ∃ x ∈ K, (P k).eval x = 0 ∧
      ¬ (0 ≤ (G k).eval x ↔ 0 ≤ g.eval x) := by
    simpa only [Filter.Frequently, not_exists, not_and, not_not] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  choose x hx hz hsign using hbad
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hx
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hroot : p.eval a = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => x (ψ k)) a hlim
    exact tendsto_nhds_unique H (by simpa only [hz] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hGlim := tendsto_real_eval_of_coeff_tendsto (fun k => G (φ (ψ k))) g e
    (fun k => hG _) hg (fun j => (hgc j).comp (hφ.comp hψ).tendsto_atTop)
    (fun k => x (ψ k)) a hlim
  have hglim : Tendsto (fun k => g.eval (x (ψ k))) atTop (𝓝 (g.eval a)) :=
    g.continuous.continuousAt.tendsto.comp hlim
  have hevent : ∀ᶠ k in atTop,
      (0 ≤ (G (φ (ψ k))).eval (x (ψ k)) ↔ 0 ≤ g.eval (x (ψ k))) := by
    rcases lt_or_gt_of_ne (hboundary a haK hroot) with hneg | hpos
    · filter_upwards [hGlim.eventually (Iio_mem_nhds hneg),
        hglim.eventually (Iio_mem_nhds hneg)] with k hk hk'
      exact iff_of_false (not_le_of_gt hk) (not_le_of_gt hk')
    · filter_upwards [hGlim.eventually (Ioi_mem_nhds hpos),
        hglim.eventually (Ioi_mem_nhds hpos)] with k hk hk'
      exact iff_of_true hk.le hk'.le
  obtain ⟨k, hk⟩ := hevent.exists
  exact hsign (ψ k) hk
theorem eventually_clipped_real_root_count_eq
    (P G : ℕ → ℝ[X]) (p g : ℝ[X]) (d e : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hG : ∀ k, (G k).natDegree ≤ e) (hg : g.natDegree ≤ e)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (hgc : ∀ j, Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hinterior : ∀ x ∈ K, p.eval x = 0 → 0 ≤ g.eval x → x ∈ interior K)
    (hboundary : ∀ x ∈ K, p.eval x = 0 → g.eval x ≠ 0) :
    ∀ᶠ k in atTop,
      ((P k).roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (G k).eval x)).card =
        (p.roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ g.eval x)).card := by
  let S := K ∩ g.eval ⁻¹' Ici 0
  have hS : IsCompact S := hK.inter_right (isClosed_Ici.preimage g.continuous)
  have hstab := eventually_realRootsIn_card_eq P p d hP hp hp0 hc S hS
    (fun x hx hz => hsimple x hx.1 hz) (fun x hx hz => by
      have hpos : 0 < g.eval x := lt_of_le_of_ne hx.2 (Ne.symm (hboundary x hx.1 hz))
      have hnb : S ∈ 𝓝 x := inter_mem
        (mem_interior_iff_mem_nhds.mp (hinterior x hx.1 hz hx.2))
        (g.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds hpos))
      exact mem_interior_iff_mem_nhds.mpr hnb)
  have hsign := eventually_same_sign_at_roots P G p g d e hP hp hG hg hc hgc K hK hboundary
  filter_upwards [hstab, hsign] with k hk hks
  have heq : (P k).roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (G k).eval x) =
      realRootsIn (P k) S := by
    ext x
    simp only [Finset.mem_filter, realRootsIn, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici, S]
    constructor
    · rintro ⟨hx, hxK, hxg⟩
      exact ⟨hx, hxK, (hks x hxK (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))).mp hxg⟩
    · rintro ⟨hx, hxK, hxg⟩
      exact ⟨hx, hxK, (hks x hxK (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))).mpr hxg⟩
  rw [heq, hk]
  simp only [realRootsIn, S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
def circleThroughZero (a : ℂ) (t : ℝ) : Set ℂ :=
  {w | t * ‖w‖ ^ 2 = 2 * (a * w).im}
def clippedCircleInverse (p : ℂ[X]) (a : ℂ) (t R : ℝ) : Set ℂ :=
  {z | p.eval z ∈ circleThroughZero a t ∧ ‖p.eval z‖ ≤ R}
def movingCircleSlice (p : ℂ[X]) (a : ℂ) (t : ℝ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C t * (circleSlice p u h + 1) - C 2 * realSlice (C a * p) u h
def targetDiskSlice (p : ℂ[X]) (R : ℝ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (R ^ 2) - (circleSlice p u h + 1)
theorem movingCircleSlice_eval (p : ℂ[X]) (a : ℂ) (t : ℝ) (u : ℂ) (h x : ℝ) :
    (movingCircleSlice p a t u h).eval x =
      t * ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ^ 2 -
        2 * (a * p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im := by
  simp only [movingCircleSlice, eval_sub, eval_mul, eval_C, eval_add, eval_one,
    circleSlice_eval, realSlice_eval, sub_add_cancel]
theorem targetDiskSlice_eval (p : ℂ[X]) (R : ℝ) (u : ℂ) (h x : ℝ) :
    (targetDiskSlice p R u h).eval x =
      R ^ 2 - ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ^ 2 := by
  simp only [targetDiskSlice, eval_sub, eval_C, eval_add, eval_one,
    circleSlice_eval, sub_add_cancel]
theorem movingCircleSlice_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (movingCircleSlice p a t u h).natDegree ≤ 2 * p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_C_mul_le _ _).trans
    simpa only [natDegree_add_one] using (circleSlice_degree_and_top_coeff p hp hn u hu h).1
  · exact (natDegree_C_mul_le _ _).trans ((realSlice_natDegree_le _ _ _).trans
      ((natDegree_C_mul_le _ _).trans (by omega)))
theorem targetDiskSlice_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (R : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (targetDiskSlice p R u h).natDegree ≤ 2 * p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · simpa only [natDegree_add_one] using (circleSlice_degree_and_top_coeff p hp hn u hu h).1
theorem movingCircleSlice_top_coeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (movingCircleSlice p a t u h).coeff (2 * p.natDegree) = t := by
  have hb : (realSlice (C a * p) u h).natDegree < 2 * p.natDegree :=
    ((realSlice_natDegree_le _ _ _).trans (natDegree_C_mul_le _ _)).trans_lt (by omega)
  simp only [movingCircleSlice, coeff_sub, coeff_C_mul, coeff_add,
    (circleSlice_degree_and_top_coeff p hp hn u hu h).2,
    coeff_one, ite_eq_right (by omega : 2 * p.natDegree ≠ 0),
    coeff_eq_zero_of_natDegree_lt hb, add_zero, mul_one, mul_zero, sub_zero]
theorem movingCircleSlice_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (ht : t ≠ 0)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : movingCircleSlice p a t u h ≠ 0 := by
  intro he
  have H := movingCircleSlice_top_coeff p hp hn a t u hu h
  rw [he, coeff_zero] at H
  exact ht H.symm
theorem tendsto_scaled_realSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : Tendsto A atTop (𝓝 a)) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (realSlice (C (A k) * P k) u h).coeff j) atTop
      (𝓝 ((realSlice (C a * p) u h).coeff j)) := by
  apply Complex.continuous_im.continuousAt.tendsto.comp
  apply tendsto_coeff_comp_fixed (fun k => C (A k) * P k) (C a * p) _ n
    (fun k => (natDegree_C_mul_le _ _).trans (hP k)) ((natDegree_C_mul_le _ _).trans hp)
  intro i
  simp only [coeff_C_mul]
  exact ha.mul (hc i)
theorem tendsto_movingCircleSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (t : ℝ) (ht : Tendsto T atTop (𝓝 t)) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (movingCircleSlice (P k) (A k) (T k) u h).coeff j) atTop
      (𝓝 ((movingCircleSlice p a t u h).coeff j)) := by
  simp only [movingCircleSlice, coeff_sub, coeff_C_mul, coeff_add]
  exact (ht.mul ((tendsto_circleSlice_coeff P p n hP hp hc u h j).add tendsto_const_nhds)).sub
    (tendsto_const_nhds.mul (tendsto_scaled_realSlice_coeff P p n hP hp hc A a ha u h j))
theorem tendsto_targetDiskSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (targetDiskSlice (P k) R u h).coeff j) atTop
      (𝓝 ((targetDiskSlice p R u h).coeff j)) := by
  simp only [targetDiskSlice, coeff_sub, coeff_add]
  exact tendsto_const_nhds.sub
    ((tendsto_circleSlice_coeff P p n hP hp hc u h j).add tendsto_const_nhds)
theorem mem_clippedCircleInverse_slice (p : ℂ[X]) (a : ℂ) (t R : ℝ)
    (hR : 0 ≤ R) (u : ℂ) (h x : ℝ) :
    u * ((x : ℂ) + (h : ℂ) * I) ∈ clippedCircleInverse p a t R ↔
      (movingCircleSlice p a t u h).eval x = 0 ∧ 0 ≤ (targetDiskSlice p R u h).eval x := by
  simp only [clippedCircleInverse, circleThroughZero, mem_ofPred_eq,
    movingCircleSlice_eval, targetDiskSlice_eval]
  rw [sub_eq_zero]
  exact and_congr_right (fun _ => by
    have hn := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * I)))
    constructor <;> intro H <;> nlinarith)
theorem ae_movingCircleSlice_zero_simple (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : a ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (movingCircleSlice p a 0 (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (movingCircleSlice p a 0 (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  have hdeg : 0 < (C a * p).natDegree := by rw [natDegree_C_mul ha]; exact hn
  filter_upwards [ae_realSlice_simple_real_roots (C a * p) hdeg θ] with h hh
  intro x hx hd
  simp only [movingCircleSlice, C_0, zero_mul, zero_sub, eval_neg,
    eval_mul, eval_C, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hx
  apply hh x hx
  simpa only [movingCircleSlice, C_0, zero_mul, zero_sub, derivative_neg,
    derivative_C_mul, eval_neg, eval_mul, eval_C, neg_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] using hd
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Set MeasureTheory Metric
open scoped Topology ENNReal Classical ComplexConjugate
namespace EHP
theorem curveIntersectionCount_eq_realRootsIn (S : Set ℂ) (θ h : ℝ)
    (q : ℝ[X]) (hq : q ≠ 0) (K : Set ℝ)
    (he : ∀ x : ℝ, exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ S ↔
      q.eval x = 0 ∧ x ∈ K) :
    curveIntersectionCount S θ h = ((realRootsIn q K).card : ℝ≥0∞) := by
  let u := exp ((θ : ℂ) * I)
  let f : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have hset : {z | z ∈ S ∧ normalProjection θ z = h} =
      f '' (realRootsIn q K : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (mem_realRootsIn q hq K x).mpr ((he x).mp ?_), hx⟩
      simpa only [hx] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(he x).mpr ((mem_realRootsIn q hq K x).mp hx),
        normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [hset, hinj.encard_image, ← (Finset.finite_toSet _).cast_ncard_eq]
  simp [Set.ncard_coe_finset]
theorem clippedCircle_count_eq (p : ℂ[X]) (a : ℂ) (t R θ h : ℝ)
    (hR : 0 ≤ R)
    (hq : movingCircleSlice p a t (exp ((θ : ℂ) * I)) h ≠ 0) :
    curveIntersectionCount (clippedCircleInverse p a t R) θ h =
      ((realRootsIn (movingCircleSlice p a t (exp ((θ : ℂ) * I)) h)
        {x | 0 ≤ (targetDiskSlice p R (exp ((θ : ℂ) * I)) h).eval x}).card : ℝ≥0∞) := by
  apply curveIntersectionCount_eq_realRootsIn _ _ _ _ hq
  intro x
  exact mem_clippedCircleInverse_slice p a t R hR _ h x
theorem clippedCircle_count_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (a : ℂ) (t R θ h : ℝ) (ht : t ≠ 0) (hR : 0 ≤ R) :
    curveIntersectionCount (clippedCircleInverse p a t R) θ h ≤ 2 * p.natDegree := by
  have hu := norm_exp_ofReal_mul_I θ
  rw [clippedCircle_count_eq p a t R θ h hR (movingCircleSlice_ne_zero p hp hn a t ht _ hu h)]
  have H := (Finset.card_filter_le (s := (movingCircleSlice p a t (exp ((θ : ℂ) * I)) h).roots.toFinset)
    (p := fun x => 0 ≤ (targetDiskSlice p R (exp ((θ : ℂ) * I)) h).eval x)).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (movingCircleSlice_natDegree_le p hp hn a t _ hu h)))
  exact_mod_cast H
theorem circleThroughZero_norm_equivalence (a w : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) :
    w ∈ circleThroughZero a t ↔ ‖(t : ℂ) * w - I * conj a‖ = 1 := by
  have H : ‖(t : ℂ) * w - I * conj a‖ ^ 2 =
      t ^ 2 * ‖w‖ ^ 2 + ‖a‖ ^ 2 - 2 * t * (a * w).im := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im,
      mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
    ring
  rw [ha] at H
  change t * ‖w‖ ^ 2 = 2 * (a * w).im ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro he
    linear_combination H + t * he
  · intro he
    have hf : t * (t * ‖w‖ ^ 2 - 2 * (a * w).im) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left ht)
theorem clippedCircleInverse_subset_lemniscate (p : ℂ[X]) (a : ℂ)
    (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    clippedCircleInverse p a t R ⊆ lemniscate (C (t : ℂ) * p - C (I * conj a)) := by
  intro z hz
  simp only [mem_lemniscate, eval_sub, eval_mul, eval_C]
  exact (circleThroughZero_norm_equivalence a (p.eval z) ha t ht).mp hz.1
theorem isClosed_clippedCircleInverse (p : ℂ[X]) (a : ℂ) (t R : ℝ) :
    IsClosed (clippedCircleInverse p a t R) := by
  change IsClosed ({z : ℂ | p.eval z ∈ circleThroughZero a t} ∩ {z : ℂ | ‖p.eval z‖ ≤ R})
  apply IsClosed.inter
  · exact isClosed_eq (continuous_const.mul (p.continuous.norm.pow 2))
      (continuous_const.mul (continuous_im.comp (continuous_const.mul p.continuous)))
  · exact isClosed_le p.continuous.norm continuous_const
theorem clippedCircle_crofton (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (clippedCircleInverse p a t R) θ h) =
        2 * μH[1] (clippedCircleInverse p a t R) := by
  apply crofton_polynomial_circle_subset (C (t : ℂ) * p - C (I * conj a))
  · simpa only [natDegree_sub_C, natDegree_C_mul (ofReal_ne_zero.mpr ht)] using hn
  · exact (isClosed_clippedCircleInverse p a t R).measurableSet
  · exact clippedCircleInverse_subset_lemniscate p a ha t R ht
theorem clippedCircle_projection_measurability (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    (∀ θ, AEMeasurable (curveIntersectionCount (clippedCircleInverse p a t R) θ) volume) ∧
      Measurable (fun θ => ∫⁻ h : ℝ, curveIntersectionCount (clippedCircleInverse p a t R) θ h) := by
  apply circle_projection_measurability (C (t : ℂ) * p - C (I * conj a))
  · simpa only [natDegree_sub_C, natDegree_C_mul (ofReal_ne_zero.mpr ht)] using hn
  · exact (isClosed_clippedCircleInverse p a t R).measurableSet
  · exact clippedCircleInverse_subset_lemniscate p a ha t R ht
theorem finite_line_clipping_boundary (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    {z | (a * p.eval z).im = 0 ∧ ‖p.eval z‖ = R}.Finite := by
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  have hdeg : 0 < (C a * p).natDegree := by rw [natDegree_C_mul ha0]; exact hn
  apply ((fiber_finite (C a * p) hdeg (R : ℂ)).union
    (fiber_finite (C a * p) hdeg (-(R : ℂ)))).subset
  intro z hz
  have hsq : (a * p.eval z).re ^ 2 = R ^ 2 := by
    have H := normSq_eq_norm_sq (a * p.eval z)
    simp only [normSq_apply, hz.1, mul_zero, add_zero, norm_mul, ha, one_mul, hz.2] at H
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · left
    simp only [eval_mul, eval_C, mem_ofPred_eq]
    exact Complex.ext (by simpa using he) (by simpa using hz.1)
  · right
    simp only [eval_mul, eval_C, mem_ofPred_eq]
    exact Complex.ext (by simpa using he) (by simpa using hz.1)
theorem ae_no_line_clipping_boundary (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (R θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (a * p.eval (exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I))).im = 0 →
      ‖p.eval (exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I))‖ ≠ R := by
  have hnull : volume (normalProjection θ ''
      {z | (a * p.eval z).im = 0 ∧ ‖p.eval z‖ = R}) = 0 :=
    ((finite_line_clipping_boundary p hn a ha R).image _).countable.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  intro x hx he
  exact hh ⟨_, ⟨hx, he⟩, normalProjection_rotated_line θ h x⟩
end EHP
end
end
