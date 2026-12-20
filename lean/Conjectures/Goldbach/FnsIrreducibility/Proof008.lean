import Conjectures.Goldbach.FnsIrreducibility.EvenAtTwo
import Conjectures.Goldbach.FnsIrreducibility.NodalAndThree
import Conjectures.Goldbach.FnsIrreducibility.TwistAtTwo
import Conjectures.Goldbach.FnsTwistsAtTwo.FreyNodalModel

/- EvenTwist -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical

variable {p : ℕ} {a b c d : ℤ}
set_option maxHeartbeats 650000 in

private def Squares (p : ℕ) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ P : GeometricPoint E, P ≠ 0 → p • P = 0 →
    ∀ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P → (m : ZMod p)^2 = 1
set_option maxHeartbeats 650000 in

private theorem Squares.congruent {E F : WeierstrassCurve ℚ} {g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))}
    (h : Squares p g F) (hcon : TorsionCongruent p E F) : Squares p g E := by
  intro P hn ht m hm
  obtain ⟨u,hu,he⟩ := hcon
  let Q : torsion p E := ⟨P,by
    change (p:ℤ) • P = 0
    rwa [natCast_zsmul]⟩
  apply h (u Q).val _ _ m
  · have hQ : torsionAction p E g Q = m • Q := Subtype.ext hm
    have huQ := he g Q
    rw [hQ,map_zsmul] at huQ
    exact congrArg Subtype.val huQ.symm
  · intro hz
    have heq : u Q = u 0 := by rw [map_zero]; exact Subtype.ext hz
    exact hn (congrArg Subtype.val (hu.injective heq))
  · rw [← natCast_zsmul]
    exact (u Q).property
set_option maxHeartbeats 650000 in

private theorem Squares.twist {g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))} (h : Squares p g (freyCurve a b d)) (hd : d ≠ 0) :
    Squares p g (frey a b) := by
  rw [show frey a b = freyCurve a b 1 by ext <;> simp [frey, freyCurve]]
  intro P hn ht m hm
  have hd' : (d : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : (AlgebraicClosure ℚ))⁻¹) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h,zero_pow two_ne_zero] at hz
    exact inv_ne_zero hd' hz.symm
  let u := Units.mk0 z hz₀
  have hu : (u : (AlgebraicClosure ℚ)) ^ 2 * (d : (AlgebraicClosure ℚ)) = ((1 : ℤ) : (AlgebraicClosure ℚ)) := by
    rw [Int.cast_one,show (u : (AlgebraicClosure ℚ)) ^ 2 = _ from hz,inv_mul_cancel₀ hd']
  let e := freyTwistPointEquiv a b u hu
  have hne : e P ≠ 0 := fun h => hn (e.injective (h.trans e.map_zero.symm))
  have htp : p • e P = 0 := by rw [← map_nsmul,ht,map_zero]
  have hsq : g (u : (AlgebraicClosure ℚ)) ^ 2 = (u : (AlgebraicClosure ℚ)) ^ 2 := by
    change g z ^ 2 = z ^ 2
    rw [← map_pow,hz,map_inv₀,map_intCast]
  have heq := (congrArg e hm).trans (map_zsmul e m P)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh|hh
  · exact h (e P) hne htp m
      ((freyTwistPointEquiv_intertwines_fixed a b u hu g hh P).symm.trans heq)
  · have he := (freyTwistPointEquiv_intertwines_neg a b u hu g hh P).symm.trans heq
    have aux := h (e P) hne htp (-m)
      ((neg_eq_iff_eq_neg.mp he).trans (neg_smul m (e P)).symm)
    simpa only [Int.cast_neg,neg_sq] using aux
set_option maxHeartbeats 650000 in

theorem even_power_two (hp : p.Prime) (hp11 : 11 ≤ p) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (ho : c % 2 = 0) :
    PowerTwo 2 p a b := by
  obtain ⟨ha,_⟩ := even_c_residues (by omega) cop he ho
  obtain ⟨d,hdo,hda⟩ : ∃ d : ℤ, d % 2 = 1 ∧ (d^3*a) % 4 = 1 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h|h
    · exact ⟨1,by decide,by simpa using h⟩
    · exact ⟨-1,by decide,by norm_num; omega⟩
  intro P hn ht _ I hI h2 g hg m hm
  obtain ⟨V,hv2,hr⟩ := residue_at_two I h2 g hg
  obtain ⟨hC,_,ha₂,_,ha₄,ha₆,_⟩ :=
    frey_nodal_model_at_two V.valuation hv2 hp11 ho hc hdo hda he
  let E := freyNodalCurve a b d
  have ha₁ : (E.baseChange (AlgebraicClosure ℚ)).a₁ = 1 := by
    simp [E,freyNodalCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have ha₃ : (E.baseChange (AlgebraicClosure ℚ)).a₃ = 0 := by
    simp [E,freyNodalCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hs : Squares p g E := nodal_two_square V.valuation hv2 hp (by omega)
    g hr E ha₁ ha₂ ha₃ ha₄.le ha₆.le
  have hcon : TorsionCongruent p (freyCurve a b d) E := by
    unfold E
    rw [← hC]
    exact rational_change_torsion_congruent p _ _
  exact ((hs.congruent hcon).twist (by omega)) P hn ht m hm
set_option maxHeartbeats 650000 in

theorem frey_power_away (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) :
    PowerAway 2 p (frey a b) := by
  apply power_away_of_two (dvd_refl 2) hp (by omega) cop he
  by_cases ho : c % 2 = 0
  · exact even_power_two hp hp11 hc cop he ho
  intro P hn ht hs I hI h2 g hg m hm
  exact frey_two_square hp (by omega) ha he (by omega) I h2 g hg P hn ht hs m hm

end Mazur8
end
