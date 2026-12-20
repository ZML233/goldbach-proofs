import Conjectures.Goldbach.FnsIrreducibility.Proof008
import Conjectures.Goldbach.FnsIrreducibility.Proof010
import Conjectures.Goldbach.FnsIrreducibility.Proof011

/- IntegralFixed -/
section
namespace Mazur9
open FNS29 Mazur8 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical Topology Pointwise
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem integral_sign {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p:𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (V : ValuationSubring (AlgebraicClosure ℚ)) (hv : V.valuation (p:(AlgebraicClosure ℚ)) < 1)
    (hr : ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ z : (AlgebraicClosure ℚ), V.valuation z ≤ 1 → V.valuation (g z - z) < 1)
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hint : LineIntegral V.valuation P) :
    ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P ∧
      (m : ZMod p)^2 = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨χ,hχc,hχ⟩ := stable_character hp hn ht hs
  have hIχ (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : (χ g : ZMod p)^2 = 1 := by
    obtain ⟨m,hm⟩ := hs g
    rw [hχ g m hm]
    exact integral_line_square V.valuation hv hp hp11 cop g (hr g hg) P hn ht m hm
      (fun k x y H hk => hint x ⟨k,y,H,hk⟩)
  have haway := frey_power_away hp hp11 ha hc cop he
  have htriv : χ^2 = 1 := by
    refine absolute_eq_of_inertia _ _ (hχc.pow 2) continuous_const ?_
    intro J hJ g hg
    apply Units.ext
    change (χ g : ZMod p)^2 = 1
    by_cases hj : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ J
    · obtain ⟨σ,rfl⟩ := maximal_conjugate hp I J hi hj
      rw [Ideal.inertia_smul] at hg
      obtain ⟨τ,hτ,rfl⟩ := hg
      change (χ (MulAut.conj σ τ) : ZMod p)^2 = 1
      rw [MulAut.conj_apply,map_mul,map_mul,map_inv,mul_comm (χ σ),mul_assoc,mul_inv_cancel,mul_one]
      exact hIχ τ hτ
    · obtain ⟨m,hm⟩ := hs g
      rw [hχ g m hm]
      exact haway P hn ht hs J hJ hj g hg m hm
  intro g
  obtain ⟨m,hm⟩ := hs g
  refine ⟨m,hm,?_⟩
  rw [← hχ g m hm]
  exact congrArg Units.val (show χ g ^ 2 = 1 from DFunLike.congr_fun htriv g)
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem integral_fixed {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p) (hd : ¬ (p:ℤ) ∣ c)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p:𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (V : ValuationSubring (AlgebraicClosure ℚ)) (hv : V.valuation (p:(AlgebraicClosure ℚ)) < 1)
    (hr : ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ z : (AlgebraicClosure ℚ), V.valuation z ≤ 1 → V.valuation (g z - z) < 1)
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hint : LineIntegral V.valuation P) : FixedAtP p a b := by
  have hp : p.Prime := Fact.out
  have hsign := integral_sign hp11 ha hc cop he I hi V hv hr P hn ht hs hint
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hx : V.valuation x ≤ 1 := hint x ⟨1,y,h,one_zsmul _⟩
    obtain ⟨q,hq⟩ := rat_line_x hp h ht hsign
    have hf := frey_division_zero h ht
    rw [← hq] at hx hf
    obtain ⟨r,hr⟩ := rat_root_at V.valuation hp hv hx hf
    exact fixed_of_root (by omega) he hd hr

end Mazur9
end
