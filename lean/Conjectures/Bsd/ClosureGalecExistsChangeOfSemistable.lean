import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

namespace GalECIntegral
open WeierstrassCurve Polynomial

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K]

lemma clear_u (u : Kˣ) (d : ℕ) {x y : K} (h : (↑(u⁻¹) : K)^d * x = y) :
    (u : K)^d * y = x := by
  rw [← h, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

lemma four (x : K) (a b c : R)
    (h : x^4 = algebraMap R K a * x^2 + algebraMap R K b * x + algebraMap R K c) :
    ∃ y : R, algebraMap R K y = x := by
  apply IsIntegrallyClosedIn.algebraMap_eq_of_integral
  refine ⟨X^4 - (C a * X^2 + C b * X + C c), monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    change (C a * X^2 + C b * X + C c).natDegree < (4:ℕ)
    have h₁ := natDegree_add_le (C a * X^2) (C b * X)
    have h₂ := natDegree_add_le (C a * X^2 + C b * X) (C c)
    have h₃ := natDegree_C_mul_X_pow_le a 2
    have h₄ := natDegree_C_mul_X_pow_le b 1
    rw [pow_one] at h₄
    rw [natDegree_C] at h₂
    omega
  · rw [← aeval_def]
    simp only [map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,h,sub_self]

lemma two (x : K) (a b : R) (h : x^2 = algebraMap R K a * x + algebraMap R K b) :
    ∃ y : R, algebraMap R K y = x := by
  apply IsIntegrallyClosedIn.algebraMap_eq_of_integral
  refine ⟨X^2 - (C a * X + C b), monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    change (C a * X + C b).natDegree < (2:ℕ)
    have h₁ := natDegree_add_le (C a * X) (C b)
    have h₂ := natDegree_C_mul_X_pow_le a 1
    rw [pow_one] at h₂
    rw [natDegree_C] at h₁
    omega
  · rw [← aeval_def]
    simp only [map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,h,sub_self]

lemma coords {W W' : WeierstrassCurve R} {v : VariableChange K}
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a : R, algebraMap R K a = ↑v.u) :
    (∃ r : R, algebraMap R K r = v.r) ∧ (∃ s : R, algebraMap R K s = v.s) ∧
    ∃ t : R, algebraMap R K t = v.t := by
  obtain ⟨a,ha⟩ := hu
  have h6 := congrArg WeierstrassCurve.b₆ h
  have h8 := congrArg WeierstrassCurve.b₈ h
  rw [variableChange_b₆, map_b₆, map_b₆, map_b₄, map_b₂] at h6
  rw [variableChange_b₈, map_b₈, map_b₈, map_b₄, map_b₂, map_b₆] at h8
  have hr : ∃ r : R, algebraMap R K r = v.r := by
    apply four v.r W.b₄ (2*W.b₆+a^6*W'.b₆) (W.b₈-a^8*W'.b₈)
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,ha]
    rw [clear_u v.u 6 h6, clear_u v.u 8 h8]
    ring
  obtain ⟨r,hr⟩ := hr
  refine ⟨⟨r,hr⟩,?_,?_⟩
  · have h2 := congrArg WeierstrassCurve.a₂ h
    rw [variableChange_a₂, map_a₂, map_a₂, map_a₁] at h2
    apply two v.s (-W.a₁) (W.a₂ + 3*r - a^2*W'.a₂)
    simp only [map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,ha,hr]
    rw [clear_u v.u 2 h2]
    ring
  · have h2 := congrArg WeierstrassCurve.a₆ h
    rw [variableChange_a₆, map_a₆, map_a₆, map_a₁, map_a₂, map_a₃, map_a₄] at h2
    apply two v.t (-(W.a₃+r*W.a₁)) (W.a₆+r*W.a₄+r^2*W.a₂+r^3-a^6*W'.a₆)
    simp only [map_neg,map_sub,map_add,map_mul,map_pow,ha,hr]
    rw [clear_u v.u 6 h2]
    ring


lemma unit_u {a b : R} (u : Kˣ) {d : ℕ} (hd : 0 < d) (hb : IsUnit b)
    (he : (u : K)^d * algebraMap R K b = algebraMap R K a) :
    ∃ r : R, algebraMap R K r = ↑u := by
  obtain ⟨w,rfl⟩ := hb
  apply IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hd
  refine IsIntegrallyClosedIn.isIntegral_iff.mpr ⟨a * ↑(w⁻¹),?_⟩
  rw [map_mul, ← he, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

lemma descended {W W' : WeierstrassCurve R} {v : VariableChange K}
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : IsUnit W'.Δ ∨ IsUnit W'.c₄) :
    ∃ a : R, algebraMap R K a = ↑v.u := by
  rcases hu with hd|hc
  · have he := congrArg WeierstrassCurve.Δ h
    rw [variableChange_Δ, map_Δ, map_Δ] at he
    exact unit_u v.u (by decide : 0 < 12) hd (clear_u v.u 12 he)
  · have he := congrArg WeierstrassCurve.c₄ h
    rw [variableChange_c₄, map_c₄, map_c₄] at he
    exact unit_u v.u (by decide : 0 < 4) hc (clear_u v.u 4 he)

end GalECIntegral

theorem Conjectures.Bsd.ClosureGalecExistsChangeOfSemistable : (by classical exact ∀ {R : Type*} {K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K] {W W' : WeierstrassCurve R} {v : WeierstrassCurve.VariableChange K}, v • W.map (algebraMap R K) = W'.map (algebraMap R K) → (IsUnit W.Δ ∨ IsUnit W.c₄) → (IsUnit W'.Δ ∨ IsUnit W'.c₄) → ∃ w : WeierstrassCurve.VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W') := by
  classical
  intro R K _ _ _ _ W W' v h hW hW'
  have hf : Function.Injective (algebraMap R K) :=
    (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn R K)).1
  have hu := GalECIntegral.descended h hW'
  have hinv : v⁻¹ • W'.map (algebraMap R K) = W.map (algebraMap R K) := by
    rw [← h, inv_smul_smul]
  obtain ⟨b,hb⟩ := GalECIntegral.descended hinv hW
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩ := GalECIntegral.coords h hu
  obtain ⟨a,ha⟩ := hu
  change algebraMap R K b = ↑(v.u⁻¹) at hb
  have hab : a*b = 1 := hf (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  let u : Rˣ := ⟨a,b,hab,(mul_comm b a).trans hab⟩
  let w : WeierstrassCurve.VariableChange R := ⟨u,r,s,t⟩
  have he : w.map (algebraMap R K) = v := by
    exact WeierstrassCurve.VariableChange.ext (Units.ext ha) hr hs ht
  refine ⟨w, he, WeierstrassCurve.map_injective hf ?_⟩
  dsimp only
  rw [← WeierstrassCurve.map_variableChange, he, h]
