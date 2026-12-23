import Conjectures.Goldbach.Ogp16Subquotient.Uniform
import Conjectures.Goldbach.Ogp16Subquotient.Projection
import Conjectures.Goldbach.Ogp16DarmonImage.PeriodPair

noncomputable section
namespace Subq
open Matrix ProfiniteInt SiegelSpace Large Cyc

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  {p N : ℕ} {j : Matrix κ κ ℝ} {D : AddSubgroup (κ → ℤ)}

def Projects (j : Matrix κ κ ℝ) (D : AddSubgroup (κ → ℤ)) (p N : ℕ) : Prop :=
  ∃ m, IsComplexTorusHom j j m ∧ (∀ v, m *ᵥ v ∈ D) ∧
    ∀ v ∈ D, ∃ u, m *ᵥ v = N • v + p • u

theorem project_block [Fact p.Prime] {τ : SiegelSpace I}
    (T : BlockPair j τ.complexStructure D) (den : HasTraceDenominator τ.endomorphismRing N) :
    Projects j D p N := by
  obtain ⟨Y, hY, Z, hZ⟩ := trace_inv (p := p) den T.p T.hp
  refine ⟨T.b * (T.p * Y) * T.a, (T.hb.mul (T.hp.mul hY)).mul T.ha, ?_, ?_⟩
  · intro v
    have eq : T.b * (T.p * Y) * T.a = T.δ * (T.d * Y * T.a) := by
      rw [T.p_eq]
      simp only [← Matrix.mul_assoc, T.split, Matrix.one_mul]
    rw [eq, ← mulVec_mulVec]
    change _ ∈ D.toIntSubmodule
    rw [← T.span]
    exact ⟨_, rfl⟩
  intro v hv
  have hv' : v ∈ T.δ.mulVecLin.range := by rw [T.span]; exact hv
  obtain ⟨u, hu⟩ := hv'
  change T.δ *ᵥ u = v at hu
  let x := T.c *ᵥ u
  have reach : T.a *ᵥ v = T.p *ᵥ x := by
    dsimp only [x]
    rw [T.p_eq, mulVec_mulVec, Matrix.mul_assoc _ T.d, T.dc, Matrix.mul_one,
      ← mulVec_mulVec, hu]
  have back : T.b *ᵥ (T.p *ᵥ x) = v := by rw [← reach, mulVec_mulVec, T.split, one_mulVec]
  refine ⟨T.b *ᵥ (Z *ᵥ x), ?_⟩
  rw [← mulVec_mulVec, reach, ← mulVec_mulVec, mulVec_mulVec x,
    hZ, add_mulVec, smul_mulVec, smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul, back]

def Bound (κ : Type) [Fintype κ] [DecidableEq κ] (d b : ℕ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}, IsRiemannForm j E →
    ∀ {D : AddSubgroup (κ → ℤ)}, (∀ a, p • a ∈ D) →
    ∀ (G : Subgroup (ℂ ≃+* ℂ)), G.index ∈ Set.Icc 1 d →
      (∀ g ∈ G, ∃ U, IsTorusMarking g j E j E U ∧
        ∀ a ∈ D, ∃ a' ∈ D, MulVecModEq p U a a') →
      ∃ N ∈ Set.Icc 1 b, Projects j D p N

theorem bound (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (d : ℕ) :
    ∃ b, Bound κ d b := by
  obtain ⟨b,hb⟩ := uniform (PairIndex κ) d
  refine ⟨b, ?_⟩
  intro p hp j E hE D multiple G idx acts
  obtain ⟨τ, red, fixed, _, ⟨T⟩⟩ := stable_pair hE multiple acts
  obtain ⟨N, hn, den⟩ := hb τ red (Subgroup.index_mem_Icc_of_le fixed idx)
  exact ⟨N, ⟨den.pos,hn⟩, project_block T den⟩

end Subq
end
