import Conjectures.MathEncyclopedia.TransGammaReciprocal.Reading

-- SPDX-License-Identifier: Apache-2.0
/-!
# Joint specialization over the field of definition

The construction adapts OpenAI/math's `Graph.exists_of_rel` and
`arrows_joint` (MixedTate.Hoffman.Arithmetic, Apache-2.0) and the
variable embedding in Goldbach's TransCatalan.Transfer. Here constants
range over the whole base number field. This lets us fix both the
coefficients of the forms and a hypothesized algebraic Gamma value.
-/

noncomputable section
namespace GammaReciprocal
open Matrix
open OAI.NumberTheory.Transcendence Curves Drive Groups MixedTate.Hoffman.Arithmetic
open scoped ComplexConjugate

variable {K : IntermediateField ℚ ℂ}

def Fixes (K : IntermediateField ℚ ℂ) (G : Graph) : Prop :=
  ∀ {z : ℂ}, z ∈ K → G.edge z z

open MvPolynomial in
private theorem over_field {ι : Type} {v w : ι → ℂ}
    (h : ∀ p : MvPolynomial ι K, aeval v p = 0 → aeval w p = 0) :
    ∃ g : Graph, Fixes K g ∧ ∀ i, g.edge (v i) (w i) := by
  refine ⟨⟨fun a b => ∃ p : MvPolynomial ι K, aeval v p = a ∧ aeval w p = b,
    ?_, ?_, ?_, ?_⟩, ?_, fun i => ⟨MvPolynomial.X i, by simp⟩⟩
  · exact fun q => ⟨MvPolynomial.C (q : K), by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p+q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p*q, by simp⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h p hp
  · intro z hz
    exact ⟨MvPolynomial.C ⟨z,hz⟩, by simp⟩

abbrev proj2 : ZHat →+* ℤ_[2] := ZHat.proj two

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

def motion (V : Vertex K ι) (s : GK K) (e : ℤ_[2] →+* ℂ) :=
  (GeneralLinearGroup.map (e.comp proj2) (V.gal s)).val

def Action (V : Vertex K ι) (s : GK K) (e : ℤ_[2] →+* ℂ) (G : Graph) : Prop :=
  ∀ i j, G.edge (V.P.val i j)
    ((V.P * GeneralLinearGroup.map (e.comp proj2) (V.gal s)).val i j)

theorem joint [NumberField K] (cl : Drive.Closure) (d : LoopD.DQual)
    (V : Vertex K ι) (U : Vertex K κ)
    (h : V.Ready False) (h' : U.Ready False)
    (hc : Continuous V.gal) (hc' : Continuous U.gal)
    (s : GK K) (e : ℤ_[2] →+* ℂ) :
    ∃ G, Fixes K G ∧ Action V s e G ∧ Action U s e G := by
  obtain ⟨G, hfix, hG⟩ := over_field (fun p hp => d (V.sum U) (h.sum h')
    (Vertex.continuous_gal_sum hc hc') p hp two e s)
  have ha : Action (V.sum U) s e G := fun i j => hG (i,j)
  unfold Action at ha
  rw [Vertex.sum_P, Vertex.sum_gal, map_glSum, ← map_mul] at ha
  exact ⟨G, hfix, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j)⟩

theorem motion_conj (V : Vertex K ι) (s : GK K) (e : ℤ_[2] →+* ℂ)
    (v : ι → ℂ) (hv : conj ∘ v = v) :
    motion V s ((starRingEnd ℂ).comp e) *ᵥ v = conj ∘ (motion V s e *ᵥ v) := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show conj (v j) = v j from congrFun hv j]
  rfl

end GammaReciprocal
