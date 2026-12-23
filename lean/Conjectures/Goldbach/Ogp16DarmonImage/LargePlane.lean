import Conjectures.Goldbach.Ogp16DarmonImage.CommutingActs
import Conjectures.Goldbach.Ogp16DarmonImage.ScalarGraphs
import Conjectures.Goldbach.Ogp16DarmonImage.DetPrime
import Conjectures.Goldbach.Ogp16DarmonImage.OnlyWild
import Conjectures.Goldbach.Ogp16DarmonImage.ResidueBound

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {L : Type} [Field L] [NumberField L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {p : ℕ} [Fact p.Prime]
open scoped MatrixGroups
variable {k : Type} [Field k] [CharP k p] {π : RingOfIntegers L →+* k}
variable {Γ : Type} [Group Γ]
open CategoryTheory AlgebraicGeometry AbelianVariety
variable {A : AbelianVariety K}
variable {e : R ≃+* RM.End A.periodMap.complexStructure}
variable {f : R → (A.toOver ⟶ A.toOver)}

/-- The finite group input, kept separate from the geometric argument. -/
def WildLaw : Prop :=
  ∀ {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k], 5 < p → ∀ H : Subgroup (GL (Fin 2) k), p ∣ Nat.card H →
    (∀ g : H, ∃ a : ZMod p, g.val.val.det = algebraMap (ZMod p) k a) →
    (∀ J : Subgroup H, J.index ≤ 12 → ∀ V : AddSubgroup (Fin 2 → k),
      (∀ g : H, g ∈ J → ∀ v ∈ V, g.val.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
    GeneralLinearGroup.det.ker ≤ H

theorem plane [IsTotallyReal L] [Finite k] (wild : WildLaw)
    (hr : RM.Full R) (act : ∀ r, RM.Acts A (f r) (e r))
    (big : 5 < p) (D : ResidueData p e π)
    (cols : HasColumns p A.periodMap.complexStructure e (rho p A) 12) :
    ∃ G : Gal(ℂ/K) →* GL (Fin 2) k,
      Nonempty (Coordinates e π (rho p A) G) ∧ GeneralLinearGroup.det.ker ≤ G.range := by
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  obtain ⟨v,bv,ev⟩ := D.coords
  have comm : ∀ σ r, Commute (rho p A σ) (redMat p e r) := commutes_red act
  have h1 : rho p A 1 = 1 := by
    unfold rho
    rw [map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hm (σ τ : Gal(ℂ/K)) : rho p A (σ * τ) = rho p A σ * rho p A τ := by
    unfold rho
    rw [map_mul, Matrix.map_mul]
  obtain ⟨G,hG⟩ := representation D.πsurj v.toAddMonoidHom bv ev comm h1 hm
  let c : Coordinates e π (rho p A) G :=
    ⟨v.toAddMonoidHom,bv,ev,fun σ _ hx => mem_action comm σ hx,hG⟩
  have graphs := c.graphs D cols
  have pd : p ∣ Nat.card G.range := only_wild G.range graphs.irr graphs.cent
  refine ⟨G, ⟨c⟩, wild big _ pd ?_ graphs.irr⟩
  rintro ⟨g, σ, rfl⟩
  exact ⟨_, det_prime A hr e σ (fun r => commutes_acts (act r) σ)
    (by omega : 2 < p) D v bv ev (G σ).val (hG σ)⟩

omit [NumberField L] [CharP k p] in
theorem Coordinates.realize {G : Γ →* GL (Fin 2) k}
    {j : Matrix κ κ ℝ} {e : R ≃+* RM.End j} {U : Γ → Matrix κ κ (ZMod p)}
    (c : Coordinates e π U G) (contains : GeneralLinearGroup.det.ker ≤ G.range)
    (M : Matrix (Fin 2) (Fin 2) k) (hM : M.det = 1) :
    ∃ σ : Γ, ∀ x ∈ fiber p e π, c.v (U σ *ᵥ x) = M *ᵥ c.v x := by
  let g := GeneralLinearGroup.mkOfDetNeZero M (hM.trans_ne one_ne_zero)
  have hk : g ∈ GeneralLinearGroup.det.ker := Units.ext hM
  obtain ⟨σ,hσ⟩ := contains hk
  refine ⟨σ, ?_⟩
  intro x hx
  rw [c.image σ x hx, hσ]
  rfl

end Large
end
