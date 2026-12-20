import Conjectures.Goldbach.FnsIrreducibility.Proof001
import Conjectures.Goldbach.FnsIrreducibility.Proof003
import Conjectures.Goldbach.FnsIrreducibility.Proof004

/- TraceParameters -/
section
namespace Mazur8

theorem cubic_parameter {K : Type*} [Field K] {a B u v : K}
    (hB : B ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (h : u^3*a^2 + v^2*B^3 = 0) :
    ∃ r : K, r ≠ 0 ∧ B = -u*r^2 ∧ a = v*r^3 := by
  let r := -u*a / (v*B)
  have hr : r*(v*B) = -u*a := div_mul_cancel₀ _ (mul_ne_zero hv hB)
  have hb : B = -u*r^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hv hB))
    rw [mul_assoc (-u),← mul_pow,hr]
    linear_combination h
  have hn : r ≠ 0 := fun h0 => hB (by rw [hb,h0]; ring)
  refine ⟨r,hn,hb,?_⟩
  rw [hb] at hr
  apply mul_left_cancel₀ hu
  linear_combination hr

variable {p : ℕ} [Fact p.Prime] {a b c : ℤ}

private theorem prime_small_unit (hp : 29 ≤ p) (n : ℕ) (hn : 0 < n) (hl : n < 29) :
    (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hn (hl.trans_le hp))

theorem parameter_relation {j : ZMod p} (he : a^2+b^3=c^p) (hc : ¬ (p:ℤ) ∣ c)
    (hj : localJ p p b c = j) (hn : j ≠ 0) :
    (b : ZMod p) ≠ 0 ∧ 1728 * (b : ZMod p)^3 = j * ((a : ZMod p)^2 + (b : ZMod p)^3) := by
  have hc' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc
  have h : (a : ZMod p)^2 + (b : ZMod p)^3 = (c : ZMod p)^p := by
    simpa only [map_add,map_pow,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod p)) he
  unfold localJ at hj
  constructor
  · intro hb
    apply hn
    rw [← hj,hb,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_div]
  · rw [h]
    exact (div_eq_iff (pow_ne_zero p hc')).mp hj

theorem param_three (hp : 29 ≤ p) (he : a^2+b^3=c^p) (hc : ¬ (p:ℤ) ∣ c)
    (hj : localJ p p b c = 54000) :
    ∃ r : ZMod p, r ≠ 0 ∧ (b : ZMod p) = -5*r^2 ∧ (a : ZMod p) = 11*r^3 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 3 (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 5 (by decide) (by decide)
  have h11 : (11 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 11 (by decide) (by decide)
  have h432 := mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)
  have hj' : (54000 : ZMod p) ≠ 0 := by
    rw [show (54000 : ZMod p) = 2^4 * 3^3 * 5^3 by ring]
    exact mul_ne_zero h432 (pow_ne_zero 3 h5)
  obtain ⟨hb,h⟩ := parameter_relation he hc hj hj'
  apply cubic_parameter hb h5 h11
  apply mul_left_cancel₀ h432
  linear_combination -h

theorem param_four (hp : 29 ≤ p) (he : a^2+b^3=c^p) (hc : ¬ (p:ℤ) ∣ c)
    (hj : localJ p p b c = 287496) :
    ∃ r : ZMod p, r ≠ 0 ∧ 3*(b : ZMod p) = -11*r^2 ∧ (a : ZMod p) = 7*r^3 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 3 (by decide) (by decide)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 7 (by decide) (by decide)
  have h11 : (11 : ZMod p) ≠ 0 := by simpa using prime_small_unit hp 11 (by decide) (by decide)
  have h216 := mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  have hj' : (287496 : ZMod p) ≠ 0 := by
    rw [show (287496 : ZMod p) = 2^3 * 3^3 * 11^3 by ring]
    exact mul_ne_zero h216 (pow_ne_zero 3 h11)
  obtain ⟨hb,h⟩ := parameter_relation he hc hj hj'
  apply cubic_parameter (mul_ne_zero h3 hb) h11 h7
  apply mul_left_cancel₀ h216
  linear_combination -h

end Mazur8
end

/- SelectedTrace -/
section
namespace Mazur8
open scoped Classical
def FixedAtP (p : ℕ) [Fact p.Prime] (a b : ℤ) : Prop :=
  let L := AlgebraicClosure (ZMod p)
  ∃ P : ((residueFrey p a b).toAffine.baseChange L).Point, P ≠ 0 ∧ p • P = 0 ∧
    residueFrob p a b L (residueFrob p a b L P) = P

end Mazur8
end
