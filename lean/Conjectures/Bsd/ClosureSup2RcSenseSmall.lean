import Mathlib

theorem Conjectures.Bsd.ClosureSup2RcSenseSmall : (by classical exact ∀ {R L M : Type*} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] [TopologicalSpace R] [TopologicalSpace L] [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] {S : Submodule R M} (hS : (∀ x ∈ S, ∀ r : R, ∀ᶠ s in nhds r, s • x = r • x) ∧ Module.Finite R (Module.End R S)) (l : Module.End R S →ₗ[R] L) {U : Set L} (hU : U ∈ nhds 0), ∃ xs : Finset S, ∀ f : Module.End R S, (∀ v ∈ xs, f v = 0) → l f ∈ U) := by
  classical
  intro R L M _ _ _ _ _ _ _ _ _ _ S hS l U hU
  letI := hS.2
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := R) (M := Module.End R S)
  let F (a : Fin n → R) := ∑ i, a i • g i
  have sur (f : Module.End R S) : ∃ a, F a = f :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (by rw [hg]; trivial)
  have cont : Continuous (fun a => l (F a)) := by
    simp only [F,map_sum,map_smul]
    fun_prop
  have det (a : Fin n → R) :
      ∃ v : S, ∀ᶠ b in nhds a, F b v = 0 → l (F b) ∈ U := by
    by_cases e : F a = 0
    · refine ⟨0,?_⟩
      have h : ∀ᶠ b in nhds a, l (F b) ∈ U :=
        (cont.tendsto a).eventually (by simpa [e] using hU)
      exact h.mono fun _ z _ => z
    obtain ⟨v,hv⟩ : ∃ v, F a v ≠ 0 := by
      by_contra! bad
      exact e (LinearMap.ext bad)
    refine ⟨v,?_⟩
    have locally : ∀ᶠ b in nhds a, ∀ i, b i • (g i v) = a i • (g i v) := by
      rw [Filter.eventually_all]
      intro i
      have h := hS.1 _ (g i v).property (a i)
      exact ((continuous_apply i).tendsto a).eventually h |>.mono fun _ hh => Subtype.ext hh
    filter_upwards [locally] with b hb
    intro z
    exact (hv (by simpa only [F,LinearMap.sum_apply,LinearMap.smul_apply,hb] using z)).elim
  choose v hv using det
  let N (a : Fin n → R) := {b | F b (v a) = 0 → l (F b) ∈ U}
  obtain ⟨t,_,cover⟩ := isCompact_univ.elim_nhds_subcover N (fun a _ => hv a)
  refine ⟨t.image v,?_⟩
  intro f vanish
  obtain ⟨a,rfl⟩ := sur f
  obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ a))
  exact h (vanish _ (Finset.mem_image_of_mem _ hb))
