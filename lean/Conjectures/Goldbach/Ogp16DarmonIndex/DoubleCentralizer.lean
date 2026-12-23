import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

noncomputable section
namespace RM
open Matrix Module

/-- On a plane a nonscalar endomorphism has a cyclic vector. An endomorphism
commuting with it is therefore determined by its value at that vector. -/
private theorem plane_scalar {L V : Type} [Field L] [AddCommGroup V] [Module L V]
    (dim : finrank L V = 2) (a b x : Module.End L V)
    (ne : ¬ ∀ u, a (b u) = b (a u))
    (xa : ∀ u, x (a u) = a (x u)) (xb : ∀ u, x (b u) = b (x u)) :
    ∃ s : L, x = s • 1 := by
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro v hv
  let e : Basis (Fin 2) L V :=
    basisOfLinearIndependentOfCardEqFinrank hv (by simp [dim])
  have h0 : e 0 = v := by simp [e]
  have h1 : e 1 = x v := by simp [e]
  let s := e.repr (a v) 0
  let t := e.repr (a v) 1
  have rep : a v = s • v + t • x v := by
    simpa only [Fin.sum_univ_two, h0, h1] using (e.sum_repr (a v)).symm
  have ha : a = s • (1 : Module.End L V) + t • x := by
    apply e.ext
    intro i
    fin_cases i
    · change a (e 0) = s • e 0 + t • x (e 0)
      rw [h0]
      exact rep
    · change a (e 1) = s • e 1 + t • x (e 1)
      rw [h1]
      rw [← xa, rep, map_add, map_smul, map_smul]
  apply ne
  intro u
  rw [ha]
  change s • b u + t • x (b u) = b (s • u + t • x u)
  rw [xb, map_add, map_smul, map_smul]

/-- Two noncommuting endomorphisms of an L-plane have only scalars in
their common L-linear centralizer, expressed over the rational coordinates. -/
theorem double_centralizer {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] [NumberField L] (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    (card : Fintype.card κ = 2 * Module.finrank ℚ L) {a b x : Matrix κ κ ℚ}
    (ha : ∀ t, Commute a (φ t)) (hb : ∀ t, Commute b (φ t)) (ne : ¬ Commute a b)
    (hx : ∀ t, Commute x (φ t)) (xa : Commute x a) (xb : Commute x b) :
    ∃ t, x = φ t := by
  let ρ : L →ₐ[ℚ] Module.End ℚ (κ → ℚ) := Matrix.toLinAlgEquiv'.toAlgHom.comp φ
  let : Module L (κ → ℚ) := Module.compHom _ ρ.toRingHom
  have tower : IsScalarTower ℚ L (κ → ℚ) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change ρ (algebraMap ℚ L r) v = r • v
    rw [ρ.commutes]
    rfl
  have dim : finrank L (κ → ℚ) = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank ℚ L from Module.finrank_pos)
    rw [Module.finrank_mul_finrank, Module.finrank_fintype_fun_eq_card, card, mul_comm]
  let liftM (z : Matrix κ κ ℚ) (hz : ∀ t, Commute z (φ t)) : Module.End L (κ → ℚ) :=
    { toFun := fun v => z *ᵥ v
      map_add' := fun u v => mulVec_add z u v
      map_smul' := by
        intro t v
        change z *ᵥ (φ t *ᵥ v) = φ t *ᵥ (z *ᵥ v)
        rw [mulVec_mulVec, mulVec_mulVec, (hz t).eq] }
  have act {y z : Matrix κ κ ℚ} (hy : ∀ t, Commute y (φ t)) (hz : ∀ t, Commute z (φ t)) :
      Commute y z ↔ ∀ u, liftM y hy (liftM z hz u) = liftM z hz (liftM y hy u) := by
    rw [commute_iff_eq, Matrix.ext_iff_mulVec]
    simp only [← mulVec_mulVec]
    rfl
  obtain ⟨t, ht⟩ := plane_scalar dim (liftM a ha) (liftM b hb) (liftM x hx)
    (fun h => ne ((act ha hb).mpr h)) ((act hx ha).mp xa) ((act hx hb).mp xb)
  refine ⟨t, Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  exact LinearMap.congr_fun ht v

end RM
end
