import Conjectures.Goldbach.FnsIrreducibility.Proof041
import Conjectures.Goldbach.FnsIrreducibility.Proof055
import Conjectures.Goldbach.FnsIrreducibility.Proof060

/- OrbitRational13 -/
section
namespace FNSBridge.Mod13
open WeierstrassCurve WeierstrassCurve.Affine FNS29 Descent
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical
set_option maxHeartbeats 1400000 in

theorem rational_parameter {a b c : ℤ} (hc : c ≠ 0) (he : a^2+b^3=c^13)
    [(frey a b).IsElliptic] (st : Stable 13 (frey a b)) :
    ∃ h : ℚ, projects (frey a b).j (h+1) 1 := by
  obtain ⟨P,hp,ht,hs⟩ := st
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ho := addOrderOf_eq_prime ht hp
  obtain ⟨r,hr⟩ := cycle_rational ho hs
  obtain ⟨h,e,f⟩ := equations he ho
  rw [← hr] at e f
  have hc' : (c:(AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hc
  have hn : (r:(AlgebraicClosure ℚ)) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at e
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc') e
  have hr' : r ≠ 0 := by exact_mod_cast hn
  let u : ℚ := -1728*(c:ℚ)^13/r
  have hu : (u:(AlgebraicClosure ℚ)) = h := by
    unfold u
    push_cast
    exact (div_eq_iff hn).mpr e
  rw [← hu] at f
  have ef : (-144*(b:ℚ))^3 = r * (u^2+5*u+13)*(u^4+7*u^3+20*u^2+19*u+1)^3 := by
    exact_mod_cast f
  have ej : (frey a b).j * u = (u^2+5*u+13)*(u^4+7*u^3+20*u^2+19*u+1)^3 := by
    apply mul_left_cancel₀ hr'
    rw [← mul_assoc r (u^2+5*u+13),← ef,frey_j hc he]
    have hcq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
    unfold u
    field_simp
    ring
  refine ⟨u,?_⟩
  unfold projects
  rw [add_sub_cancel_right,one_pow,mul_one,ej]
  ring
set_option maxHeartbeats 1400000 in

theorem rescale {j u v : ℚ} (hv : v ≠ 0) (he : projects j (u/v) 1) : projects j u v := by
  unfold projects at *
  field_simp at he
  linear_combination he
set_option maxHeartbeats 1400000 in

theorem integral_parameter {a b c : ℤ} (hc : c ≠ 0) (he : a^2+b^3=c^13)
    [(frey a b).IsElliptic] (st : Stable 13 (frey a b)) :
    ∃ u v : ℤ, IsCoprime u v ∧ projects (frey a b).j u v := by
  obtain ⟨h,hh⟩ := rational_parameter hc he st
  let x := h+1
  refine ⟨x.num,x.den,x.isCoprime_num_den,rescale ?_ ?_⟩
  · exact_mod_cast x.den_ne_zero
  · rw [Int.cast_natCast,Rat.num_div_den]
    exact hh

end FNSBridge.Mod13
end

/- Complete13 -/
section
namespace FNSBridge
open Mazur9 FNS29

theorem no_line13 {a b c : ℤ} (h0 : a*b*c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13) : ¬ Stable 13 (frey a b) := by
  intro hs
  have hc := right_ne_zero_of_mul h0
  have hu := survivor (by decide : Nat.Prime 13) (by decide)
    (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) hc cop he hs
  have hn := Joint.direct_bounds hu hc cop he
  let _ := frey_elliptic hc he
  obtain ⟨_,_,hp,hj⟩ := Mod13.integral_parameter hc he hs
  exact Descent.no_projective_parameter h0 cop he hu hn hp hj

theorem at13 {a b c : ℤ} (h0 : a*b*c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13) : Pointwise 13 a b :=
  pointwise_of_no_line (no_line13 h0 cop he)

theorem from13 {p : ℕ} {a b c : ℤ} (hp : p.Prime) (h13 : 13 ≤ p)
    (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^p) :
    Pointwise p a b := by
  by_cases h : 17 ≤ p
  · exact from17 hp h h0 cop he
  have : p = 13 := by interval_cases p <;> first | rfl | exact absurd hp (by decide)
  subst p
  exact at13 h0 cop he

theorem remaining_eleven : Frozen ↔ Remaining 11 := by
  rw [remaining_two]
  exact ⟨And.left,fun h => ⟨h,fun _ _ _ h0 cop he _ => at13 h0 cop he⟩⟩

theorem all_from13 : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ a b c : ℤ,
    a*b*c ≠ 0 → Nat.Coprime a.natAbs b.natAbs → a^2 + b^3 = c^p →
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    let E (d : ℤ) : WeierstrassCurve ℚ :=
      ⟨0,0,0,3*((d:ℚ)^2*(b:ℚ)),-2*((d:ℚ)^3*(a:ℚ))⟩
    (∀ P : T (E 1), P ≠ 0 → ¬ ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, act (E 1) g P = m • P)) := by
  intro p hp h13 a b c h0 cop he
  exact from13 hp h13 h0 cop he

end FNSBridge
end
