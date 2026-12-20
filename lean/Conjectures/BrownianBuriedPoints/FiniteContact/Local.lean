import Conjectures.BrownianBuriedPoints.FiniteContact.Support

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
-/
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux
noncomputable section

lemma tubeAt {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {K : Set B} (hk : IsCompact K) {U : Set D} (hu : IsOpen U)
    {g : A → B → D} (hg : Continuous (fun z : A × B => g z.1 z.2))
    {a : A} (h : ∀ b ∈ K, g a b ∈ U) : ∀ᶠ w in 𝓝 a, ∀ b ∈ K, g w b ∈ U := by
  obtain ⟨s,t,hs,_,ha,ht,hst⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a)) hk (hu.preimage hg) (by
      rintro ⟨z,b⟩ ⟨hz,hb⟩
      obtain rfl : z = a := hz
      exact h b hb)
  filter_upwards [hs.mem_nhds (ha rfl)] with w hw b hb
  exact @hst (w,b) ⟨hw,ht hb⟩

lemma preconnected_local {U : Set ℂ} (hu : IsPreconnected U)
    {G : Set ℂ} (hd : Dense G) {R : ℂ → ℂ → Prop}
    (ht : ∀ x y z, R x y → R y z → R x z)
    (hl : ∀ x ∈ U, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧
      ∀ p ∈ V ∩ G, ∀ q ∈ V ∩ G, R p q)
    {x y : ℂ} (hx : x ∈ U ∩ G) (hy : y ∈ U ∩ G) : R x y := by
  classical
  let A := {z | ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ q ∈ V ∩ G, R x q}
  let B := {z | ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ q ∈ V ∩ G, ¬ R x q}
  have ha : IsOpen A := isOpen_iff_mem_nhds.mpr (by
    rintro z ⟨V,hv,hz,h⟩
    exact mem_of_superset (hv.mem_nhds hz) fun _ h' => ⟨V,hv,h',h⟩)
  have hb : IsOpen B := isOpen_iff_mem_nhds.mpr (by
    rintro z ⟨V,hv,hz,h⟩
    exact mem_of_superset (hv.mem_nhds hz) fun _ h' => ⟨V,hv,h',h⟩)
  have hc : U ⊆ A ∪ B := by
    intro z hz
    obtain ⟨V,hv,hz',h⟩ := hl z hz
    by_cases e : ∃ p ∈ V ∩ G, R x p
    · obtain ⟨p,hp,hp'⟩ := e
      exact .inl ⟨V,hv,hz',fun q hq => ht x p q hp' (h p hp q hq)⟩
    exact .inr ⟨V,hv,hz',fun q hq hq' => e ⟨q,hq,hq'⟩⟩
  obtain ⟨V,hv,hx',h⟩ := hl x hx.1
  by_contra hn
  have hyb : y ∈ B := (hc hy.1).resolve_left (by
    rintro ⟨W,_,hy',h'⟩
    exact hn (h' y ⟨hy',hy.2⟩))
  obtain ⟨z,_,⟨W,hw,hz,hw'⟩,W',hw2,hz2,hw2'⟩ :=
    hu A B ha hb hc ⟨x,hx.1,V,hv,hx',h x ⟨hx',hx.2⟩⟩ ⟨y,hy.1,hyb⟩
  obtain ⟨q,⟨hq,hq'⟩,hg⟩ := hd.inter_open_nonempty _ (hw.inter hw2) ⟨z,hz,hz2⟩
  exact hw2' q ⟨hq',hg⟩ (hw' q ⟨hq,hg⟩)

def avoids (μ : Measure Ω) : Set ℂ := {z | ∀ᵐ f ∂μ, z ∉ T f 1}

lemma dense_avoids {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) : Dense (avoids (P.prod P)) := by
  have h : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ avoids (P.prod P) := by
    apply (Measure.ae_ae_comm (μ := P.prod P) (ν := (volume : Measure ℂ))
      (p := fun f z => z ∉ T f 1) (measurableSet_trace_Icc 0 1 zero_le_one).compl).mp
    filter_upwards [ae_volume_T_eq_zero hB.toIsPreBrownianReal] with f hf
    simpa [ae_iff] using hf
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨x,hx,hx'⟩ := sample_pos (Metric.measure_ball_pos volume z he) h
  exact ⟨x,hx',by rw [dist_comm]; exact hx⟩

def clear (μ : Measure Ω) (N : ℝ) (U : Set ℂ) (p q : ℂ) :=
  ∀ᵐ f ∂μ, f ∉ runs N (Blocks U p q)

lemma clear_trans {μ : Measure Ω} {N : ℝ} {U : Set ℂ}
    (p q s : ℂ) (h : clear μ N U p q) (h' : clear μ N U q s) : clear μ N U p s := by
  filter_upwards [h,h'] with f hf hf'
  rintro ⟨hb,hr⟩
  have hsplit : Robust (T f 1) fun C => Blocks U p q C ∨ Blocks U q s C := by
    apply hr.mono
    intro C _ _ _ he
    by_cases hq : q ∈ connectedComponentIn (U \ C) p
    · right
      unfold Blocks at *
      rwa [← connectedComponentIn_eq hq]
    exact .inl hq
  exact hsplit.split.elim (fun e => hf ⟨hb,e⟩) fun e => hf' ⟨hb,e⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
