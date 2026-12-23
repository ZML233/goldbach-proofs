import Conjectures.Goldbach.Ogp16DarmonImage.ResidueFiber

noncomputable section
namespace Large
open Matrix NumberField Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] {j : Matrix κ κ ℝ}
    {R : Subring (RingOfIntegers L)}
    {k : Type} [Field k] {p : ℕ}


namespace Residual
variable {e : R ≃+* RM.End j} {π : RingOfIntegers L →+* k} [Fact p.Prime]

lemma rank_of_projection [Algebra (ZMod p) k]
    {δ : R} (hδ : π δ.val = 1) (lands : ∀ x, redMat p e δ *ᵥ x ∈ fiber p e π)
    (tr : (redMat p e δ).trace = (2 * finrank (ZMod p) k : ZMod p))
    (hp : Fintype.card κ < p) (hk : 2 * finrank (ZMod p) k < p) :
    finrank (ZMod p) (fiber p e π) = 2 * finrank (ZMod p) k := by
  have proj : LinearMap.IsProj (fiber p e π) (redMat p e δ).toLin' :=
    ⟨lands, fun _ hx => red_fix hδ hx⟩
  have h := proj.trace
  rw [Matrix.trace_toLin'_eq, tr] at h
  have hw : finrank (ZMod p) (fiber p e π) < p := by
    apply lt_of_le_of_lt (Submodule.finrank_le _)
    rwa [Module.finrank_fintype_fun_eq_card]
  have eq : (↑(finrank (ZMod p) (fiber p e π)) : ZMod p) =
      (↑(2 * finrank (ZMod p) k) : ZMod p) := by rw [← h, Nat.cast_mul, Nat.cast_ofNat]
  simpa only [ZMod.val_natCast_of_lt hw, ZMod.val_natCast_of_lt hk] using congrArg ZMod.val eq

lemma coords [Finite k] [Algebra (ZMod p) k]
    (hs : Function.Surjective (fun r : R => π r.val))
    {δ : R} (hδ : π δ.val = 1) (lands : ∀ x, redMat p e δ *ᵥ x ∈ fiber p e π)
    (dim : finrank (ZMod p) (fiber p e π) = 2 * finrank (ZMod p) k) :
    ∃ v : (κ → ZMod p) →ₗ[ZMod p] (Fin 2 → k),
      Set.BijOn v (fiber p e π) Set.univ ∧
      ∀ x ∈ fiber p e π, ∀ a : R, v (redMat p e a *ᵥ x) = π a.val • v x := by
  obtain ⟨ρ, hρ⟩ := factor_action p e hs
  let W := fiber p e π
  let : Module k W := Module.compHom _ ρ
  have tower : IsScalarTower (ZMod p) k W := by
    constructor
    intro c y w
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      smul_assoc]
  have dimK : finrank k W = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank (ZMod p) k from Module.finrank_pos)
    rw [Module.finrank_mul_finrank, mul_comm _ 2]
    exact dim
  let b : W ≃ₗ[k] (Fin 2 → k) := LinearEquiv.ofFinrankEq _ _ (by
    rw [dimK, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let P : (κ → ZMod p) →ₗ[ZMod p] W := (redMat p e δ).toLin'.codRestrict W lands
  let v := (b.toLinearMap.restrictScalars (ZMod p)).comp P
  have hb (x : κ → ZMod p) (hx : x ∈ W) : v x = b ⟨x, hx⟩ := by
    change b (P x) = _
    exact congrArg b (Subtype.ext (red_fix hδ hx))
  refine ⟨v, ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · intro x hx y hy eq
    rw [hb x hx, hb y hy] at eq
    exact congrArg Subtype.val (b.injective eq)
  · intro y _
    obtain ⟨x, rfl⟩ := b.surjective y
    exact ⟨x.val, x.property, hb _ x.property⟩
  · intro x hx a
    rw [hb _ (red_stable a hx), hb x hx, ← map_smul]
    apply congrArg b
    change _ = ρ (π a.val) ⟨x, hx⟩
    rw [hρ]
    rfl

end Residual
end Large
end
