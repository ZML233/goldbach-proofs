import Mathlib

-- Adapted from OpenAI math (Apache-2.0), OAI/NumberTheory/RankCircuits/LT/Amp/Invariant.lean
noncomputable section
namespace ClosureHaarAux
open Filter Topology

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

open scoped ENNReal NNReal

omit [T2Space G] in
lemma haar_eq_of_mass (μ ν : Measure G) [μ.IsHaarMeasure]
    [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    {s : Set G} (he : ν s = μ s) (p : μ s ≠ 0) (f : μ s ≠ ∞) :
    ν = μ := by
  let c : ℝ≥0∞ := ν.haarScalarFactor μ
  have e : ν = c • μ := ν.isMulLeftInvariant_eq_smul μ
  rw [e,Measure.smul_apply,smul_eq_mul] at he
  have c1 : c = 1 := (ENNReal.mul_left_inj p f).mp (he.trans (one_mul _).symm)
  rw [e,c1,one_smul]

lemma haar_map_involutive (μ : Measure G) [μ.IsHaarMeasure] {p : G → G}
    [IsFiniteMeasureOnCompacts (μ.map p)] [(μ.map p).IsMulLeftInvariant]
    (c : Continuous p) (i : Function.Involutive p) :
    μ.map p = μ := by
  obtain ⟨K,hK,nK⟩ := exists_compact_mem_nhds (1:G)
  let s := K ∪ p '' K
  have hs := hK.union (hK.image c)
  have ns : s ∈ 𝓝 (1:G) := mem_of_superset nK Set.subset_union_left
  have ps : p ⁻¹' s = s := by
    have m : Set.MapsTo p s s := by
      rintro x (hx|⟨y,hy,rfl⟩)
      · exact Or.inr ⟨x,hx,rfl⟩
      · rw [i]; exact Or.inl hy
    exact Set.Subset.antisymm (fun x hx => i x ▸ m hx) m
  refine haar_eq_of_mass μ _ (s := s) ?_ (μ.measure_pos_of_mem_nhds ns).ne'
    hs.measure_lt_top.ne
  rw [Measure.map_apply c.measurable hs.measurableSet,ps]

lemma haar_map_involution (μ : Measure G) [μ.IsHaarMeasure] {p : G → G}
    (c : Continuous p) (i : Function.Involutive p)
    (m : ∀ x y, p (x*y) = p x * p y) :
    μ.map p = μ := by
  let e : G ≃ₜ* G := {
    toFun := p
    invFun := p
    left_inv := i
    right_inv := i
    map_mul' := m
    continuous_toFun := c
    continuous_invFun := c }
  exact haar_map_involutive μ (p := e) c i

end ClosureHaarAux

theorem Conjectures.Bsd.ClosureHaarMapInvolution : (by classical exact ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] {p : G → G}, Continuous p → Function.Involutive p → (∀ x y, p (x * y) = p x * p y) → MeasureTheory.Measure.map p μ = μ) := by
  intro G _ _ _ _ _ _ _ _ μ _ p c i m
  exact ClosureHaarAux.haar_map_involution μ c i m
