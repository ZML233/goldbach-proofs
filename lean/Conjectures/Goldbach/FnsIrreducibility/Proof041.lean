import Conjectures.Goldbach.FnsIrreducibility.Proof034
import Conjectures.Goldbach.FnsIrreducibility.Proof036
import Conjectures.Goldbach.FnsIrreducibility.Proof039
import Conjectures.Goldbach.FnsIrreducibility.Proof040

/- PrimeFields -/
section
namespace FNSBridge
open Mazur9

def residues13 : List ℕ := [0, 1, 4, 9, 12]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem at13mod19 {a b c : ℤ} (hs : Survivor 19 a b c) (he : a^2+b^3=c^19) :
    Allowed 13 residues13 c := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact diagonal hs he (q := 13) (by decide) 2 _ (by decide)
    (by decide +kernel) (by unfold Row; decide +kernel)
    (by unfold Row; decide +kernel) (by unfold Row; decide +kernel)

def residues23 : List ℕ := [0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem at23mod19 {a b c : ℤ} (hs : Survivor 19 a b c) (he : a^2+b^3=c^19) :
    Allowed 23 residues23 c := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact diagonal hs he (q := 23) (by decide) 11 _ (by decide)
    (by decide +kernel) (by unfold Row; decide +kernel)
    (by unfold Row; decide +kernel) (by unfold Row; decide +kernel)

def residues29 : List ℕ := [0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem at29mod19 {a b c : ℤ} (hs : Survivor 19 a b c) (he : a^2+b^3=c^19) :
    Allowed 29 residues29 c := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact diagonal hs he (q := 29) (by decide) 14 _ (by decide)
    (by decide +kernel) (by unfold Row; decide +kernel)
    (by unfold Row; decide +kernel) (by unfold Row; decide +kernel)

def residues31 : List ℕ := [0, 15, 23, 27, 29, 30]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem at31mod19 {a b c : ℤ} (hs : Survivor 19 a b c) (he : a^2+b^3=c^19) :
    Allowed 31 residues31 c := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact diagonal hs he (q := 31) (by decide) 5 _ (by decide)
    (by decide +kernel) (by unfold Row; decide +kernel)
    (by unfold Row; decide +kernel) (by unfold Row; decide +kernel)

def residues37 : List ℕ := [0, 6, 8, 14, 23, 29, 31]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem at37mod19 {a b c : ℤ} (hs : Survivor 19 a b c) (he : a^2+b^3=c^19) :
    Allowed 37 residues37 c := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact diagonal hs he (q := 37) (by decide) 6 _ (by decide)
    (by decide +kernel) (by unfold Row; decide +kernel)
    (by unfold Row; decide +kernel) (by unfold Row; decide +kernel)

end FNSBridge
end

/- TwentyThree -/
section
namespace FNSBridge
open Mazur9 FNS29

variable {p : ℕ} {a b c : ℤ}

theorem base2310 (hp : p.Prime) (h19 : 19 ≤ p) (h0 : a*b*c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) : (2310 : ℤ) ∣ c := by
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc := right_ne_zero_of_mul h0
  have h6 := six_dvd hp (by omega) ha cop he hs
  have h5 := primorial_dvd hp (by omega) ha hc cop he hs (by decide : Nat.Prime 5) (by omega)
  have h7 := primorial_dvd hp (by omega) ha hc cop he hs (by decide : Nat.Prime 7) (by omega)
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h11 := forced (q := 11) hp (by omega) h0 cop he hs (by decide) (trace11 rfl) (by omega)
  norm_num at h5 h7 h11
  change (6*5*7*11 : ℤ) ∣ c
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h11
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h7
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) h6 h5

theorem base23 (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^23) (hs : Stable 23 (frey a b)) : (690690 : ℤ) ∣ c := by
  have hp : Nat.Prime 23 := by decide
  have m := base2310 hp (by decide) h0 cop he hs
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h13 := forced (q := 13) hp (by decide) h0 cop he hs (by decide) (trace13 rfl) (by decide)
  have h23 := (survivor hp (by decide) (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
    (right_ne_zero_of_mul h0) cop he hs).2.1.resolve_left (by decide)
  norm_num at h13 h23
  change (2310*13*23 : ℤ) ∣ c
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h23
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) m h13

theorem at23 (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^23) : Pointwise 23 a b := by
  apply pointwise_of_no_line
  intro hs
  have hmin : 690690 ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (right_ne_zero_of_mul h0))
    (Int.natCast_dvd.mp (show ((690690 : ℕ) : ℤ) ∣ c from base23 h0 cop he hs))
  obtain ⟨hc,eq⟩ := signed (by decide : Nat.Prime 23) cop he
  have hz : 2 ≤ |c| := by rw [← Int.natCast_natAbs]; omega
  have hmax := (Direct.bounded23 hz hc eq).1
  rw [← Int.natCast_natAbs] at hmax
  omega

theorem from23 (hp : p.Prime) (h23 : 23 ≤ p) (h0 : a*b*c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^p) : Pointwise p a b := by
  by_cases h : 29 ≤ p
  · exact large hp h h0 cop he
  have : p = 23 := by interval_cases p <;> first | rfl | exact absurd hp (by decide)
  subst p
  exact at23 h0 cop he

end FNSBridge
end

/- Nineteen -/
section
namespace FNSBridge
open Mazur9 FNS29
variable {a b c : ℤ}

theorem base19 (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^19) (hs : Stable 19 (frey a b)) : (43890 : ℤ) ∣ c := by
  have hp : Nat.Prime 19 := by decide
  have m := base2310 hp (by decide) h0 cop he hs
  have h19 := (survivor hp (by decide) (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
    (right_ne_zero_of_mul h0) cop he hs).2.1.resolve_left (by decide)
  norm_num at h19
  change (2310*19 : ℤ) ∣ c
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) m h19

private def entry (i : Fin 615) : ℤ := 43890 * ((i.val : ℤ) - 307)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem lastCheck :
    ∀ i : Fin 615, Allowed 31 residues31 (entry i) → Allowed 37 residues37 (entry i) →
      Allowed 13 residues13 (entry i) → Allowed 23 residues23 (entry i) →
      Allowed 29 residues29 (entry i) → entry i = 0 := by
  decide +kernel

theorem at19 (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^19) : Pointwise 19 a b := by
  apply pointwise_of_no_line
  intro hs
  have hp : Nat.Prime 19 := by decide
  have hc := right_ne_zero_of_mul h0
  have hu := survivor hp (by decide) (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) hc cop he hs
  obtain ⟨hy,eq⟩ := signed hp cop he
  obtain ⟨k,hk⟩ := base19 h0 cop he hs
  have hlow : 2 ≤ |c| := by rw [le_abs]; omega
  have hcap := abs_le.mp (Direct.bounded19 hlow hy eq).1
  let i : Fin 615 := ⟨(k+307).toNat, by omega⟩
  have hci : entry i = c := by
    change 43890 * (((k+307).toNat : ℤ) - 307) = c
    omega
  have test := lastCheck i
  rw [hci] at test
  exact hc (test (at31mod19 hu he) (at37mod19 hu he) (at13mod19 hu he)
    (at23mod19 hu he) (at29mod19 hu he))

theorem from19 {p : ℕ} (hp : p.Prime) (h19 : 19 ≤ p) (h0 : a*b*c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^p) : Pointwise p a b := by
  by_cases h : 23 ≤ p
  · exact from23 hp h h0 cop he
  have : p = 19 := by interval_cases p <;> first | rfl | exact absurd hp (by decide)
  subst p
  exact at19 h0 cop he

end FNSBridge
end

/- Reduction -/
section
namespace FNSBridge
open Mazur9

def Frozen : Prop := by
  classical
  exact
    ∀ p : ℕ, p.Prime → 11 ≤ p → ∀ a b c : ℤ,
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
    (∀ P : T (E 1), P ≠ 0 → ¬ ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, act (E 1) g P = m • P)

theorem all_from19 : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 19 ≤ p → ∀ a b c : ℤ,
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
  intro p hp h19 a b c h0 cop he
  exact from19 hp h19 h0 cop he

def Remaining (p : ℕ) : Prop :=
  ∀ a b c : ℤ, a*b*c ≠ 0 → Nat.Coprime a.natAbs b.natAbs → a^2+b^3=c^p →
    Survivor p a b c → Pointwise p a b

theorem remaining_iff : Frozen ↔ Remaining 11 ∧ Remaining 13 ∧ Remaining 17 := by
  constructor
  · intro h
    have step (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : Remaining p := by
      intro a b c h0 cop he _
      exact h p hp h11 a b c h0 cop he
    exact ⟨step 11 (by decide) (by decide), step 13 (by decide) (by decide),
      step 17 (by decide) (by decide)⟩
  · rintro ⟨u,v,w⟩ p hp h11 a b c h0 cop he
    by_cases h19 : 19 ≤ p
    · exact from19 hp h19 h0 cop he
    by_cases hs : Survivor p a b c
    · have hsmall : p = 11 ∨ p = 13 ∨ p = 17 := by
        interval_cases p <;> first | decide | exact absurd hp (by decide)
      rcases hsmall with rfl | rfl | rfl
      · exact u a b c h0 cop he hs
      · exact v a b c h0 cop he hs
      · exact w a b c h0 cop he hs
    · exact sieve_cases p hp h11 a b c hs h0 cop he

end FNSBridge
end

/- Seventeen -/
section
namespace FNSBridge
open Mazur9

theorem at17 {a b c : ℤ} (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^17) : Pointwise 17 a b := by
  apply pointwise_of_no_line
  intro hs
  have hc := right_ne_zero_of_mul h0
  have hu := survivor (by decide : Nat.Prime 17) (by decide)
    (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) hc cop he hs
  obtain ⟨k,hk,lo,hi,even⟩ := P17.quotient h0 cop he hu
  let n := (k+200070).toNat
  have hnk : (n:ℤ) = k+200070 := Int.toNat_of_nonneg (by omega)
  apply hc
  apply P17.eliminate (n := n) hu he (by omega) (by omega)
  unfold P17.inRange
  apply decide_eq_true
  omega

theorem from17 {p : ℕ} {a b c : ℤ} (hp : p.Prime) (h17 : 17 ≤ p)
    (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^p) :
    Pointwise p a b := by
  by_cases h : 19 ≤ p
  · exact from19 hp h h0 cop he
  have : p = 17 := by interval_cases p <;> first | rfl | exact absurd hp (by decide)
  subst p
  exact at17 h0 cop he

theorem remaining_two : Frozen ↔ Remaining 11 ∧ Remaining 13 := by
  rw [remaining_iff]
  have h17 : Remaining 17 := fun _ _ _ h0 cop he _ => at17 h0 cop he
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h17⟩⟩

theorem all_from17 : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 17 ≤ p → ∀ a b c : ℤ,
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
  intro p hp h17 a b c h0 cop he
  exact from17 hp h17 h0 cop he

end FNSBridge
end
