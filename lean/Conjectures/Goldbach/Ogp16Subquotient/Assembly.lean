import Conjectures.Goldbach.Ogp16Subquotient.Cross
import Conjectures.Goldbach.Ogp16Subquotient.Dual

noncomputable section
namespace Subq
open Cyc AbelianVariety Matrix Module
open scoped Classical

def Enough (a b d n : ℕ) : Prop :=
  threshold a b ≤ n ∧ (Nonempty (PI a b) → Bound (PI a b) d n)

theorem Enough.mono {a b d n n' : ℕ} (h : Enough a b d n) (le : n ≤ n') :
    Enough a b d n' := by
  refine ⟨h.1.trans le, ?_⟩
  intro i p hp j E form D multiple H idx acts
  obtain ⟨N,hn,pr⟩ := h.2 i form multiple H idx acts
  exact ⟨N, Set.Icc_subset_Icc_right le hn, pr⟩

theorem enough_exists (g h d : ℕ) :
    ∃ n : ℕ, ∀ a ≤ g, ∀ b ≤ h, Enough a b d n := by
  have one (c : ℕ × ℕ) : ∃ n, Enough c.1 c.2 d n := by
    by_cases hc : Nonempty (PI c.1 c.2)
    · obtain ⟨b,hb⟩ := bound (PI c.1 c.2) d
      have e : Enough c.1 c.2 d (max (threshold c.1 c.2) b) := by
        refine ⟨le_max_left .., ?_⟩
        intro _ p hp j E form D mult G idx act
        obtain ⟨N,hN,pr⟩ := hb form mult G idx act
        exact ⟨N,Set.Icc_subset_Icc_right (le_max_right ..) hN,pr⟩
      exact ⟨_,e⟩
    · exact ⟨_,le_rfl,fun i ↦ (hc i).elim⟩
  choose f hf using one
  obtain ⟨n,hn⟩ := ((Set.finite_Iic (g,h)).image f).bddAbove
  exact ⟨n,fun a ha b hb ↦ (hf (a,b)).mono (hn ⟨(a,b),⟨ha,hb⟩,rfl⟩)⟩

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A B : AbelianVariety K}
  {p n d : ℕ}

omit [NumberField K] in
theorem Link.nonempty (L : Link A B p) : Nonempty (PI A.dim B.dim) := by
  by_contra! empty
  obtain ⟨x,y,_,bad⟩ := L.nontriv
  have : IsEmpty A.PeriodIndex := ⟨fun a ↦ isEmptyElim (Sum.inl a : PI A.dim B.dim)⟩
  obtain ⟨v,rfl⟩ := A.expRealCoord_surjective x
  apply bad
  rw [show v = 0 from Subsingleton.elim _ _, map_zero]
  exact L.D.zero_mem

theorem Link.projection [Fact p.Prime] (L : Link A B p) (degree : finrank ℚ K ≤ d)
    (size : Enough A.dim B.dim d n) :
    ∃ N ∈ Set.Icc 1 n, Projects (jPair A B) (grid L) p N := by
  obtain ⟨a⟩ := A.exists_finiteMorphismToProj
  obtain ⟨b⟩ := B.exists_finiteMorphismToProj
  let r := MulSemiringAction.toRingAut Gal(ℂ/K) ℂ
  have idx : r.range.index ∈ Set.Icc 1 d := by
    rw [show r.range.index = finrank ℚ K from Complex.index_range_toRingAut K]
    exact ⟨finrank_pos,degree⟩
  refine size.2 L.nonempty (a.ample.isRiemannForm.fromBlocks b.ample.isRiemannForm)
    (fun v ↦ ?_) r.range idx ?_
  · change pair A B p (p • v) ∈ L.D
    rw [pair_kill]
    exact L.D.zero_mem
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, (a.isTorusMarking σ).fromBlocks (b.isTorusMarking σ), grid_stable L σ⟩

theorem Link.hom (L : Link A B p) (hp : p.Prime) (degree : finrank ℚ K ≤ d)
    (size : Enough A.dim B.dim d n) (lt : n < p) :
    ∃ e : CP A →+ CP B, Equiv e ∧ e ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N,hn,proj⟩ := L.projection degree size
  obtain ⟨e,f,he,hf,rel⟩ := cross_relation L proj
  let H := subgroup A B
  have idx := subgroup_index A B
  have few : H.index ∈ Set.Ico 1 p := ⟨idx.1,lt_of_le_of_lt (idx.2.trans size.1) lt⟩
  have : H.FiniteIndex := ⟨Nat.ne_zero_of_lt few.1⟩
  let _ := H.fintypeQuotientOfFiniteIndex
  have low : N ∈ Set.Ico 1 p := ⟨hn.1,lt_of_le_of_lt hn.2 lt⟩
  rcases avg_nonzero H L hp few low e f rel with ne|ne
  · exact ⟨avg H e,avg_eq H he le_rfl,ne⟩
  · have le : H ≤ subgroup B A := fun _ h ↦ ⟨h.2,h.1⟩
    exact dual_exists (avg_real H hf) (avg_eq H hf le) ne

end Subq
end
