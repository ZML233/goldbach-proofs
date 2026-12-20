import Conjectures.Goldbach.FnsIrreducibility.Proof001
import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveRootCases
import Conjectures.Goldbach.FnsTwistsAtTwo.FractionalRadical
import Conjectures.Goldbach.FnsTwistsAtTwo.FreyInertiaKernel
import Conjectures.Goldbach.FnsTwistsAtTwo.GoodFourthFrobenius
import Conjectures.Goldbach.FnsTwistsAtTwo.GoodFrobenius
import Conjectures.Goldbach.FnsTwistsAtTwo.InertiaValueGroup
import Conjectures.Goldbach.FnsTwistsAtTwo.LocalCompatibility
import Conjectures.Goldbach.FnsTwistsAtTwo.RadicalBase
import Conjectures.Goldbach.FnsTwistsAtTwo.ReductionCases
import Conjectures.Goldbach.FnsTwistsAtTwo.TwistPoint
import Mathlib

/- Inertia -/
section
namespace FNS29
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open WeierstrassCurve WeierstrassCurve.Affine
open AdditiveCertificates AdditiveRootCases QuarticSeparation
open scoped Classical

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

def trivialResidue (v : Valuation (AlgebraicClosure ℚ) Γ₀) : Subgroup ((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) where
  carrier := {g | ∀ z, v z ≤ 1 → v (g z - z) < 1}
  one_mem' := by intro z _; simp
  mul_mem' := fun {g h} hg hh => residue_trivial_at_product v g h hg hh
  inv_mem' := by
    intro g hg z hz
    change ∀ z, v z ≤ 1 → v (g z - z) < 1 at hg
    have hle : v (g⁻¹ z) ≤ 1 := by
      by_contra! hlt
      have h0 : z ≠ 0 := by intro h; simp [h] at hlt
      have hu : (v (g⁻¹ z))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
      have hv : v ((g⁻¹ z)⁻¹) < 1 := by rwa [v.map_inv]
      have hw := v.map_add_lt (hg _ hv.le) hv
      rw [sub_add_cancel, map_inv₀, show g (g⁻¹ z) = z from g.apply_symm_apply z, v.map_inv] at hw
      have hp : 0 < v z := zero_lt_iff.mpr ((map_ne_zero v).mpr h0)
      exact hw.not_ge (one_le_inv₀ hp |>.mpr hz)
    have hh := hg _ hle
    rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at hh
    change v (g⁻¹ z - z) < 1
    rwa [← neg_sub, v.map_neg]

theorem generator_fixes_one (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h₂ : v 2 < 1)
    {a b : ℤ} (ha : a ≠ 0) {B : RadicalBasis (AlgebraicClosure ℚ)} {center : (AlgebraicClosure ℚ)} {level : ℕ}
    (C : LocalRoot v B a b center level) (g : trivialResidue v) :
    let R := C.resolvent
    g.val R.r₀ = R.r₀ ∨ g.val R.r₁ = R.r₁ ∨ g.val R.r₂ = R.r₂ := by
  let R := C.resolvent
  have hg : ResidueTrivial v g.val.toRingEquiv := by
    intro z hz
    change v (z - g.val z) < 1
    rw [← neg_sub (g.val z) z, v.map_neg]
    exact g.property z hz
  have he : g.val R.eta = R.eta := C.eta_fixed _ hg
  have hz : g.val R.zeta = R.zeta := C.fixes_zeta h₂ _ hg
  have h0 : g.val R.r₀ ^ 2 = R.r₀ ^ 2 := by
    rw [← map_pow, R.r₀_sq, map_add, he, map_neg, map_intCast]
  have h1 : g.val R.r₁ ^ 2 = R.r₁ ^ 2 := by
    rw [← map_pow, R.r₁_sq, map_add, map_mul, he, hz, map_neg, map_intCast]
  have h2 : g.val R.r₂ ^ 2 = R.r₂ ^ 2 := by
    rw [← map_pow, R.r₂_sq, map_add, map_mul, map_pow, he, hz, map_neg, map_intCast]
  dsimp only
  by_contra! hn
  have h0' := (sq_eq_sq_iff_eq_or_eq_neg.mp h0).resolve_left hn.1
  have h1' := (sq_eq_sq_iff_eq_or_eq_neg.mp h1).resolve_left hn.2.1
  have h2' := (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_left hn.2.2
  have e := congrArg g.val R.prod
  rw [map_mul, map_mul, h0', h1', h2', neg_mul_neg, mul_neg, R.prod, map_intCast] at e
  have e' : -(a : ℤ) = a := by exact_mod_cast e
  omega

theorem fixed_radical_of_stable (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h₂ : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℤ} (ha : a ≠ 0)
    {B : RadicalBasis (AlgebraicClosure ℚ)} {center : (AlgebraicClosure ℚ)} {level : ℕ}
    (C : LocalRoot v B a b center level)
    (hpot : HasSupersingularModel v (freyCurve a b 1))
    (hΔ : ((freyCurve a b 1).baseChange (AlgebraicClosure ℚ)).Δ ≠ 0)
    (P : GeometricPoint (freyCurve a b 1)) (ht : p • P = 0) (hne : P ≠ 0)
    (hst : ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∃ m : ℤ,
      Point.map (W' := (freyCurve a b 1).toAffine) g.toAlgHom P = m • P) :
    let R := C.resolvent
    (∀ g : trivialResidue v, g.val R.r₀ = R.r₀) ∨
    (∀ g : trivialResidue v, g.val R.r₁ = R.r₁) ∨
    (∀ g : trivialResidue v, g.val R.r₂ = R.r₂) := by
  let E := freyCurve a b 1
  let R := C.resolvent
  let A (g : trivialResidue v) := Point.map (W' := E.toAffine) g.val.toAlgHom
  have hone (x) : A 1 x = x := by cases x <;> rfl
  have hmul (g h x) : A (g * h) x = A g (A h x) := point_map_mul E g.val h.val x
  obtain ⟨g, hg⟩ := inertia_generator A hone hmul hp P ht hne (fun g => hst g.val)
  obtain ⟨D, s, hD, hs⟩ := hpot
  have ker (t : trivialResidue v) (hfix : A t P = P) :
      t.val R.r₀ = R.r₀ ∧ t.val R.r₁ = R.r₁ ∧ t.val R.r₂ = R.r₂ := by
    apply R.fixes_radicals_of_fixes_roots t.val.toRingEquiv
    intro j
    obtain ⟨y, hxy, -, hthree⟩ := frey_three_point_of_quartic (R.quartic_zero j) hΔ
    have hh := supersingular_fixed_of_one_prime_point v h₂ E D hD hs t.val t.property hp
      (by omega) hne ht hfix (by decide : Odd (3 : ℕ)) hthree
    rw [Point.map_some] at hh
    have e := (Point.some.inj hh).1
    change t.val _ = _ at e
    simpa using e
  have fix (x : (AlgebraicClosure ℚ)) (hgen : g.val x = x)
      (hk : ∀ t : trivialResidue v, A t P = P → t.val x = x) (t : trivialResidue v) :
      t.val x = x := by
    obtain ⟨n, hn⟩ := hg t
    have hk' := hk ((g ^ n)⁻¹ * t) (by rw [hmul, hn, ← hmul, inv_mul_cancel, hone])
    have hgn : (g ^ n).val x = x := by
      clear hn hk'
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply, hgen, ih]
    have htot : ((g ^ n) * ((g ^ n)⁻¹ * t)).val x = x := by
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hk', hgn]
    rwa [mul_inv_cancel_left] at htot
  rcases generator_fixes_one v h₂ ha C g with h | h | h
  · exact Or.inl (fix R.r₀ h fun t ht' => (ker t ht').1)
  · exact Or.inr (Or.inl (fix R.r₁ h fun t ht' => (ker t ht').2.1))
  · exact Or.inr (Or.inr (fix R.r₂ h fun t ht' => (ker t ht').2.2))

end FNS29
end

/- Radicals -/
section
namespace FNS29
open Conjectures.Goldbach.FnsTwistsAtTwoAux.QuarticSeparation

variable {K Γ₀ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

namespace RadicalValues

omit [CharZero K] in
private theorem val_zeta {z : K} (hz : z ^ 2 + z + 1 = 0) : v z = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
  rw [← map_pow, show z ^ 3 = 1 by linear_combination (z - 1) * hz, map_one]

private theorem val_int_le_one (n : ℤ) : v (n : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases n with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)

private theorem val_int_of_pow_dvd {n : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ n) :
    v (n : K) ≤ v (2 : K) ^ k := by
  obtain ⟨m, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow]
  exact (mul_le_mul_of_nonneg_left (val_int_le_one v m) zero_le).trans_eq (mul_one _)

private theorem val_unit_int (h₂ : v (2 : K) < 1) (m : ℤ) : v (1 + 2 * (m : K)) = 1 := by
  apply v.map_one_add_of_lt
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (val_int_le_one v m) zero_le).trans_lt (by rwa [mul_one])

private theorem val_odd_int (h₂ : v (2 : K) < 1) {n : ℤ} (hn : n % 2 = 1) : v (n : K) = 1 := by
  rw [show n = 1 + 2 * (n / 2) by omega, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  exact val_unit_int v h₂ _

omit [CharZero K] in
private theorem cube_difference_value (h₂ : v (2 : K) < 1) {x y : K} (hy : v y = 1)
    (hn : v (x - y) < 1) : v (x ^ 3 - y ^ 3) = v (x - y) := by
  have hx : v x ≤ 1 := by
    rw [show x = (x - y) + y by ring]
    exact v.map_add_le hn.le hy.le
  have hterm : v (x + 2 * y) ≤ 1 := by
    apply v.map_add_le hx
    rw [map_mul, hy, mul_one]
    exact h₂.le
  have hsmall : v ((x - y) * (x + 2 * y)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hterm zero_le).trans_lt (by rwa [mul_one])
  have h₃ : v (3 * y ^ 2) = 1 := by
    rw [map_mul, map_pow, hy, one_pow, mul_one, show (3 : K) = 1 + 2 by norm_num, v.map_one_add_of_lt h₂]
  have hp : v (x ^ 2 + x * y + y ^ 2) = 1 := by
    rw [show x ^ 2 + x * y + y ^ 2 = (x - y) * (x + 2 * y) + 3 * y ^ 2 by ring]
    exact (v.map_add_eq_of_lt_right (hsmall.trans_eq h₃.symm)).trans h₃
  rw [show x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring, map_mul, hp, mul_one]

private theorem sq_sub_value (h₂ : v (2 : K) < 1) {x y : K} (hy : v y = 1)
    (hgap : v (x ^ 2 - y ^ 2) = v (2 : K)) : v (x - y) ^ 2 = v (2 : K) := by
  have h₂pos : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hval : v (2 * y) = v (2 : K) := by rw [map_mul, hy, mul_one]
  have hsum : x + y = (x - y) + 2 * y := by ring
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, map_mul] at hgap
  have hdom : v (2 : K) < v (x - y) := by
    by_contra! h
    have ht : v (x + y) ≤ v (2 : K) := by rw [hsum]; exact v.map_add_le h hval.le
    have hle : v (x - y) * v (x + y) ≤ v (2 : K) * v (2 : K) := by gcongr
    rw [hgap] at hle
    exact ((mul_lt_mul_of_pos_left h₂ h₂pos).trans_eq (mul_one _)).not_ge hle
  have hplus : v (x + y) = v (x - y) := by
    rw [hsum]
    exact v.map_add_eq_of_lt_left (hval.trans_lt hdom)
  rwa [hplus, ← pow_two] at hgap

end RadicalValues

open RadicalValues

theorem even_pair (h₂ : v (2 : K) < 1) {a b : ℤ}
    (R : Resolvent (a : K) (b : K)) (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hη : R.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3) (hn : v (R.eta - 1) ≤ v (2 : K)) :
    v (R.r₁ * R.r₂ - 1) ^ 2 = v (2 : K) := by
  have ht : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hlt : v (2 : K) ^ 2 < v (2 : K) := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ ht h₂ (by decide : 1 < 2)
  have hbu := val_odd_int v h₂ hb
  have hb₁ : v ((b : K) - 1) ≤ v (2 : K) := by
    rw [← Int.cast_one, ← Int.cast_sub]
    have h : (2 : ℤ) ^ 1 ∣ b - 1 := by change (2 : ℤ) ∣ _; omega
    simpa only [pow_one] using val_int_of_pow_dvd v h
  have hetaB : v (R.eta - (b : K)) ≤ v (2 : K) ^ 2 := by
    have h : v (R.eta - (b : K)) < 1 := by
      rw [show R.eta - (b : K) = (R.eta - 1) - ((b : K) - 1) by ring]
      exact (v.map_sub_le hn hb₁).trans_lt h₂
    rw [← cube_difference_value v h₂ hbu h, hη, add_sub_cancel_right, map_pow]
    have hₐ : (2 : ℤ) ^ 1 ∣ a := by change (2 : ℤ) ∣ _; omega
    have hvₐ : v (a : K) ≤ v (2 : K) := by simpa only [pow_one] using val_int_of_pow_dvd v hₐ
    exact pow_le_pow_left₀ zero_le hvₐ 2
  have hb₂ : v ((b : K) + 1) ≤ v (2 : K) := by
    rw [show (b : K) + 1 = ((b : K) - 1) + 2 by ring]
    exact v.map_add_le hb₁ le_rfl
  have hbsmall : v (((b : K) - 1) * ((b : K) + 1)) < v (2 : K) := by
    rw [map_mul]
    refine lt_of_le_of_lt ?_ hlt
    rw [pow_two]
    gcongr
  have ht₁ : v (R.eta + 2 * (b : K)) ≤ 1 := by
    apply v.map_add_le
    · rw [show R.eta = (R.eta - 1) + 1 by ring]
      exact v.map_add_le (hn.trans h₂.le) v.map_one.le
    · rw [map_mul, hbu, mul_one]
      exact h₂.le
  have ht₀ : v ((R.eta - (b : K)) * (R.eta + 2 * (b : K))) < v (2 : K) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left ht₁ zero_le).trans_lt (by rw [mul_one]; exact hetaB.trans_lt hlt)
  have hn₂ : v (2 * (b : K) ^ 2) = v (2 : K) := by
    rw [map_mul, map_pow, hbu, one_pow, mul_one]
  have heq : (R.r₁ * R.r₂) ^ 2 - 1 ^ 2 =
      (R.eta - (b : K)) * (R.eta + 2 * (b : K)) + ((b : K) - 1) * ((b : K) + 1) +
      2 * (b : K) ^ 2 := by
    rw [mul_pow, R.r₁_sq, R.r₂_sq]
    linear_combination ((R.zeta - 1) * R.eta ^ 2 - (b : K) * R.eta) * R.zeta_quadratic
  apply sq_sub_value v h₂ v.map_one
  rw [heq]
  exact (v.map_add_eq_of_lt_right ((v.map_add_lt ht₀ hbsmall).trans_eq hn₂.symm)).trans hn₂

theorem odd_second (h₂ : v (2 : K) < 1) {a b : ℤ}
    (R : Resolvent (a : K) (b : K)) (ha : a % 2 = 1) (hb : b % 4 = 2)
    (hη : R.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3) (hn : v (R.eta - 1) ≤ v (2 : K)) :
    v (R.r₁ - R.zeta ^ 2) ^ 2 = v (2 : K) := by
  have ht : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hlt : v (2 : K) ^ 2 < v (2 : K) := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ ht h₂ (by decide : 1 < 2)
  have hbv : v (b : K) = v (2 : K) := by
    have he : b = 2 * (1 + 2 * (b / 4)) := by omega
    nth_rw 1 [he]
    rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, map_mul,
      val_unit_int v h₂, mul_one]
  have hD : (2 : ℤ) ^ 2 ∣ a ^ 2 + b ^ 3 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 1 + 2 * m := ⟨a / 2, by omega⟩
    obtain ⟨n, hn'⟩ : ∃ n : ℤ, b = 2 * n := ⟨b / 2, by omega⟩
    refine ⟨m + m ^ 2 + 2 * n ^ 3, ?_⟩
    rw [hm, hn']
    ring
  have hsmall : v (R.eta - 1) < v (2 : K) := by
    rw [← cube_difference_value v h₂ v.map_one (hn.trans_lt h₂), hη, one_pow,
      show (a : K) ^ 2 + (b : K) ^ 3 - 1 = ((a ^ 2 + b ^ 3 - 1 : ℤ) : K) by push_cast; rfl]
    exact (val_int_of_pow_dvd v hD).trans_lt hlt

  have hz := val_zeta v R.zeta_quadratic
  have hz₃ : R.zeta ^ 3 = 1 := by linear_combination (R.zeta - 1) * R.zeta_quadratic
  have hζ : v (R.zeta * (R.eta - 1)) < v (2 : K) := by
    rw [map_mul, hz, one_mul]
    exact hsmall
  apply sq_sub_value v h₂ (by rw [map_pow, hz, one_pow])
  have heq : R.r₁ ^ 2 - (R.zeta ^ 2) ^ 2 = R.zeta * (R.eta - 1) - (b : K) := by
    rw [R.r₁_sq]
    linear_combination -R.zeta * hz₃
  rw [heq]
  exact (v.map_sub_eq_of_lt_right (hζ.trans_eq hbv.symm)).trans hbv

end FNS29
end

/- Move -/
section
namespace FNS29

open Conjectures.Goldbach.FnsTwistsAtTwoAux
open AdditiveCertificates AdditiveRootCases FractionalRadical QuarticSeparation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private theorem moved_of_shift (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h₂ : v 2 < 1)
    {r t : (AlgebraicClosure ℚ)} (hval : v (r - t) ^ 2 = v 2)
    (ht : ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ResidueTrivial v g.toRingEquiv → g t = t) :
    ∃ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧ g r ≠ r := by
  by_contra! hall
  have hne : r - t ≠ 0 := by
    intro he
    rw [he, map_zero, zero_pow (by decide : 2 ≠ 0)] at hval
    exact ((map_ne_zero v).mpr (by norm_num)) hval.symm
  obtain ⟨j, hj⟩ := exists_zpow_of_inertia_fixed v h₂ hne fun g hg => by
    have hres : ResidueTrivial v g.toRingEquiv := by
      intro z hz
      change v (z - g z) < 1
      rw [← neg_sub (g z) z, v.map_neg]
      exact hg z hz
    rw [map_sub, hall g hg, ht g hres]
  exact not_integer_power_of_two v h₂ hval j hj

private noncomputable def swapRadicals {a b : (AlgebraicClosure ℚ)} (R : Resolvent a b) : Resolvent a b where
  eta := R.eta
  zeta := R.zeta ^ 2
  r₀ := R.r₀
  r₁ := R.r₂
  r₂ := R.r₁
  zeta_quadratic := by
    linear_combination (R.zeta ^ 2 - R.zeta + 1) * R.zeta_quadratic
  r₀_sq := R.r₀_sq
  r₁_sq := R.r₂_sq
  r₂_sq := by
    have he : (R.zeta ^ 2) ^ 2 = R.zeta := by
      linear_combination (R.zeta ^ 2 - R.zeta) * R.zeta_quadratic
    rw [he, R.r₁_sq]
  prod := by rw [mul_right_comm, R.prod]

theorem each_moved (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h₂ : v 2 < 1) {a b : ℤ}
    (ha : a ≠ 0) (hodd : Odd (a ^ 2 + b ^ 3))
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)))
    {B : RadicalBasis (AlgebraicClosure ℚ)} {center : (AlgebraicClosure ℚ)} {level : ℕ} (C : LocalRoot v B a b center level) :
    let R := C.resolvent
    let moves := fun x : (AlgebraicClosure ℚ) => ∃ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧ g x ≠ x
    moves R.r₀ ∧ moves R.r₁ ∧ moves R.r₂ := by
  let R := C.resolvent
  let S := swapRadicals R
  have hn := C.eta_near_one_of_odd h₂ hodd
  have hz (g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) (hg : ResidueTrivial v g.toRingEquiv) : g R.zeta = R.zeta :=
    C.fixes_zeta h₂ g.toRingEquiv hg
  have hs (g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) (hg : ResidueTrivial v g.toRingEquiv) : g S.zeta = S.zeta := by
    change g (R.zeta ^ 2) = R.zeta ^ 2
    rw [map_pow, hz g hg]
  rcases hpar with ⟨ha₂, hb⟩ | ⟨ha₂, hb⟩
  · refine ⟨?_, moved_of_shift v h₂ (even_a_radical_value v h₂ R ha₂ hb C.eta_cube hn) hz,
      moved_of_shift v h₂ (even_a_radical_value v h₂ S ha₂ hb C.eta_cube hn) hs⟩
    obtain ⟨g, hg, hmove⟩ := moved_of_shift v h₂ (even_pair v h₂ R ha₂ hb C.eta_cube hn)
      (fun g _ => map_one g)
    refine ⟨g, hg, fun hfix => hmove ?_⟩
    have hp : R.r₀ * (R.r₁ * R.r₂) = (a : (AlgebraicClosure ℚ)) := by rw [← mul_assoc, R.prod]
    have hne : R.r₀ ≠ 0 := by
      intro h
      rw [h, zero_mul] at hp
      exact (Int.cast_ne_zero.mpr ha) hp.symm
    apply mul_left_cancel₀ hne
    have he := congrArg g hp
    rw [map_mul, hfix, map_intCast] at he
    exact he.trans hp.symm
  · have hb₄ : b % 4 = 2 := by omega
    refine ⟨moved_of_shift v h₂ (odd_a_even_b_radical_value v h₂ R ha₂ hb₄ C.eta_cube hn)
        (fun g _ => map_one g),
      moved_of_shift v h₂ (odd_second v h₂ R ha₂ hb₄ C.eta_cube hn) ?_,
      moved_of_shift v h₂ (odd_second v h₂ S ha₂ hb₄ C.eta_cube hn) ?_⟩
    · intro g hg
      rw [map_pow, hz g hg]
    · intro g hg
      rw [map_pow, hs g hg]

end FNS29
end

/- AtTwo -/
section
namespace FNS29

open Conjectures.Goldbach.FnsTwistsAtTwoAux
open AdditiveCertificates RadicalBase AdditiveRootCases
open scoped Classical

theorem four_dvd_of_odd_base {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {a b c : ℤ} (ha : a ≠ 0) (he : a^2 + b^3 = c^p) (hc : c % 2 = 1)
    (h : Stable p (frey a b)) : (4 : ℤ) ∣ b := by
  by_contra hn
  have hodd := odd_sum_of_odd_c he hc
  have hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)) := by
    have := parity_of_odd_sum hodd
    omega
  have hcurve : frey a b = freyCurve a b 1 := by simp [frey, freyCurve]
  rw [hcurve] at h
  obtain ⟨P, hne, ht, hst⟩ := h
  obtain ⟨V, h₂⟩ := exists_place_at_two
  let v := V.valuation
  obtain ⟨B⟩ := exists_realization (K := AlgebraicClosure ℚ)
  obtain ⟨s, -, j, -, ⟨C⟩⟩ := root_case (B := B.basis) h₂ hodd hpar
  have hu : v ((a : AlgebraicClosure ℚ)^2 + (b : AlgebraicClosure ℚ)^3) = 1 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add]
    refine (intCast_valuation_le_one v _).antisymm (not_lt.mp fun hl => ?_)
    have := (intCast_valuation_lt_one_iff v h₂ _).mp hl
    have := Int.odd_iff.mp hodd
    omega
  obtain ⟨hpot,hΔ⟩ := frey_supersingular_of_disc_bound v h₂ (one_ne_zero : (1:ℤ) ≠ 0)
    ((pow_le_one₀ zero_le h₂.le (n := 3)).trans_eq hu.symm)
  obtain ⟨⟨g,hg,eg⟩, ⟨f,hf,ef⟩, ⟨k,hk,ek⟩⟩ := each_moved v h₂ ha hodd hpar C
  rcases fixed_radical_of_stable v h₂ hp hp5 ha C hpot hΔ P ht hne hst with h0|h1|h2
  · exact eg (h0 ⟨g,hg⟩)
  · exact ef (h1 ⟨f,hf⟩)
  · exact ek (h2 ⟨k,hk⟩)

end FNS29
end

/- GoodLine -/
section
namespace FNS29
open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

namespace GoodLine

private theorem valuation_good_coefficients {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (A B : ℤ) :
    let W := (goodCurve A B).baseChange L
    v W.a₁ = 0 ∧ v W.a₂ = 0 ∧ v W.a₃ = 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
  norm_num [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    intCast_valuation_le_one v]

private theorem good_frobenius_square_iff
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (h2 : v 2 < 1) {p : ℕ} (hp : Odd p) {A B : ℤ}
    (g : L ≃ₐ[ℚ] L) {x y : L}
    (hxy : ((goodCurve A B).baseChange L).toAffine.Nonsingular x y)
    (hP : p • (Point.some x y hxy) = 0)
    (hgx : v (g (g x) - x ^ 4) < 1) (hgy : v (g (g y) - y ^ 4) < 1) :
    let P : GeometricPoint (goodCurve A B) := .some x y hxy
    let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
    G (G P) = -((2 : ℕ) • P) ↔ (2 : ℤ) ∣ A := by
  let W := ((goodCurve A B).baseChange L).toAffine
  let P : W.Point := .some x y hxy
  let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  change G (G P) = -((2 : ℕ) • P) ↔ (2 : ℤ) ∣ A
  obtain ⟨hx, hy⟩ := good_coords_integral v h2 hp hxy hP
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := valuation_good_coefficients v A B
  have heq : y ^ 2 + y = x ^ 3 + (A : L) * x + (B : L) := by
    simpa [W, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using
      (W.equation_iff x y).mp hxy.1
  have hden := double_denominator_valuation v h2 hy
  have hne : y ≠ W.negY x y := by
    intro h
    have h' : y = -y - 1 := by
      simpa [W, negY, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using h
    have h0 : 2 * y + 1 = 0 := by linear_combination h'
    rw [h0, map_zero] at hden
    exact zero_ne_one hden
  let m := (3 * x ^ 2 + (A : L)) / (2 * y + 1)
  let X := m ^ 2 - x - x
  let Y := m * (X - x) + y
  have hs : W.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hne]
    simp [W, m, negY, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    congr 1
    ring
  have hX : W.addX x x (W.slope x x y y) = X := by
    rw [hs, addX]
    simp [W, X, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hY : W.negAddY x x y (W.slope x x y y) = Y := by
    unfold negAddY
    rw [hX, hs]
  have hXY : W.Nonsingular X Y := by
    have ht := W.nonsingular_negAdd hxy hxy (fun h => hne h.2)
    rwa [hX, hY] at ht
  have hD : -((2 : ℕ) • P) = .some X Y hXY := by
    change -((2 : ℕ) • (Point.some x y hxy)) = _
    rw [two_nsmul, Point.add_self_of_Y_ne' hne, neg_neg, Point.some.injEq]
    exact ⟨hX, hY⟩
  obtain ⟨hGxy, hG⟩ : ∃ hGxy : W.Nonsingular (g (g x)) (g (g y)),
      G (G P) = .some (g (g x)) (g (g y)) hGxy := by
    dsimp only [G, P]
    rw [Point.map_some, Point.map_some]
    exact ⟨_, rfl⟩
  have hKillD : p • (Point.some X Y hXY) = 0 := by
    have ht : p • ((2 : ℕ) • P) = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, hP, nsmul_zero]
    rw [← hD]
    calc
      p • -((2 : ℕ) • P) = p • -((2 : ℕ) • P) + p • ((2 : ℕ) • P) := by rw [ht, add_zero]
      _ = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
  have hKillG : p • (Point.some (g (g x)) (g (g y)) hGxy) = 0 := by
    rw [← hG, ← map_nsmul, ← map_nsmul, hP, map_zero, map_zero]
  obtain ⟨hXcongr, hYcongr⟩ := frobenius_double_coordinates v h2 hx hy
    (intCast_valuation_le_one v A) (intCast_valuation_le_one v B)
    (valuation_int_sq_sub_self_lt_one v h2 B) heq
  change v (X - (x ^ 4 + (A : L) ^ 2)) < 1 at hXcongr
  change v (A : L) < 1 → v (Y - y ^ 4) < 1 at hYcongr
  rw [hG, hD]
  constructor
  · intro h
    have hh := (Point.some.inj h).1
    have hsum := v.map_sub_lt hgx hXcongr
    rw [hh, show X - x ^ 4 - (X - (x ^ 4 + (A : L) ^ 2)) = (A : L) ^ 2 by ring, map_pow] at hsum
    apply (intCast_valuation_lt_one_iff v h2 A).mp
    exact (sq_lt_sq₀ zero_le zero_le).mp (by simpa only [one_pow] using hsum)
  · intro h
    have hA := (intCast_valuation_lt_one_iff v h2 A).mpr h
    have hA₂ : v ((A : L) ^ 2) < 1 := by
      rw [map_pow]
      simpa only [one_pow] using pow_lt_pow_left₀ hA zero_le (by decide : 2 ≠ 0)
    have hxclose : v (g (g x) - X) < 1 := by
      have hsum := v.map_add_lt hXcongr hA₂
      rw [show X - (x ^ 4 + (A : L) ^ 2) + (A : L) ^ 2 = X - x ^ 4 by ring] at hsum
      have hsub := v.map_sub_lt hgx hsum
      rwa [show g (g x) - x ^ 4 - (X - x ^ 4) = g (g x) - X by ring] at hsub
    have hyclose : v (g (g y) - Y) < 1 := by
      have hsub := v.map_sub_lt hgy (hYcongr hA)
      rwa [show g (g y) - y ^ 4 - (Y - y ^ 4) = g (g y) - Y by ring] at hsub
    exact odd_torsion_eq_of_close v hp h2 (ha₁.trans_lt zero_lt_one) (ha₂.trans_le zero_le_one)
      ha₃ ha₄ ha₆ hGxy hXY hKillG hKillD hxclose hyclose

end GoodLine

open GoodLine

theorem good_scalar {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {A B : ℤ}
    (P : GeometricPoint (goodCurve A B)) (ht : p • P = 0) (hne : P ≠ 0)
    (hst : ∀ g : L ≃ₐ[ℚ] L, ∃ m : ℤ,
      Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom P = m • P) :
    ∃ t : ZMod p, (2 ∣ A ∧ t ^ 2 = -2) ∨ (¬ 2 ∣ A ∧ t ^ 4 = -4) := by
  let : Fact p.Prime := ⟨hp⟩
  have hord : addOrderOf P = p := addOrderOf_eq_prime ht hne
  have hscalar (a : ℤ) (b : ℕ) (he : a • P = -(b • P)) :
      (a : ZMod p) = -(b : ZMod p) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub, ← hord,
      addOrderOf_dvd_sub_iff_zsmul_eq_zsmul, neg_smul, natCast_zsmul, he]
  have hpodd := hp.odd_of_ne_two (by omega)
  obtain ⟨R, h2⟩ := exists_place_at_two
  let v := R.valuation
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (hne rfl).elim
  let P : GeometricPoint (goodCurve A B) := .some x y hxy
  obtain ⟨hx, hy⟩ := good_coords_integral v h2 hpodd hxy ht
  obtain ⟨g, hg⟩ := exists_frobenius_powers_on_finset_at_two v h2 {x, y}
  obtain ⟨m, hm⟩ := hst g
  let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  have hpow (n : ℕ) :
      Point.map (W' := (goodCurve A B).toAffine) (g ^ n).toAlgHom P = m ^ n • P := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_smul]
      rfl
    | succ n ih =>
      rw [pow_succ' g, pow_succ m]
      change G (Point.map (W' := (goodCurve A B).toAffine) (g ^ n).toAlgHom P) = _
      change G P = m • P at hm
      rw [ih, map_zsmul, hm, mul_smul]
  refine ⟨m, ?_⟩
  by_cases hA : (2 : ℤ) ∣ A
  · refine Or.inl ⟨hA, ?_⟩
    have hF := (good_frobenius_square_iff v h2 hpodd g hxy ht
      (hg x (by simp) hx 2) (hg y (by simp) hy 2)).mpr hA
    have hh : m ^ 2 • P = -((2 : ℕ) • P) := by
      rw [← hpow]
      exact hF
    simpa only [Int.cast_pow, Nat.cast_ofNat] using hscalar (m ^ 2) 2 hh
  · refine Or.inr ⟨hA, ?_⟩
    have hF := good_frobenius_fourth_eq v h2 hpodd g hxy ht
      (hg x (by simp) hx 4) (hg y (by simp) hy 4)
    rw [ite_eq_right hA] at hF
    have hh : m ^ 4 • P = -((4 : ℕ) • P) := (hpow 4).symm.trans hF
    simpa only [Int.cast_pow, Nat.cast_ofNat] using hscalar (m ^ 4) 4 hh

end FNS29
end

/- Split -/
section
namespace FNS29

theorem good_split {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {b : ℤ}
    (h : ∃ t : ZMod p, ((8 : ℤ) ∣ b ∧ t ^ 2 = -2) ∨ (¬ (8 : ℤ) ∣ b ∧ t ^ 4 = -4)) :
    ((8 : ℤ) ∣ b ∧ (p % 8 = 1 ∨ p % 8 = 3)) ∨ (¬ (8 : ℤ) ∣ b ∧ p % 4 = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ⟨hb, ht⟩ | ⟨hb, ht⟩⟩ := h
  · refine Or.inl ⟨hb, (ZMod.exists_sq_eq_neg_two_iff hp2).mp ⟨t, ?_⟩⟩
    rw [← pow_two, ht]
  · refine Or.inr ⟨hb, ?_⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hs : (t ^ 2) ^ 2 = -(2 : ZMod p) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 4 by rfl, ht]
      norm_num
    have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h2 hs
    have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    omega

end FNS29
end

/- TwistLine -/
section
namespace FNS29

open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

private abbrev TwistField := AlgebraicClosure ℚ

theorem Stable.of_congruent {p : ℕ} {E F : WeierstrassCurve ℚ} (h : Stable p E)
    (hc : TorsionCongruent p E F) : Stable p F := by
  obtain ⟨P, hn, hp, hs⟩ := h
  obtain ⟨u, hu, he⟩ := hc
  let Q : torsion p E := ⟨P, by
    change (p : ℤ) • P = 0
    rwa [natCast_zsmul]⟩
  refine ⟨(u Q).val, ?_, ?_, ?_⟩
  · intro hz
    have hz' : u Q = u 0 := by rw [map_zero]; exact Subtype.ext hz
    exact hn (congrArg Subtype.val (hu.injective hz'))
  · rw [← natCast_zsmul]
    exact (u Q).property
  · intro g
    obtain ⟨m, hm⟩ := hs g
    have hQ : torsionAction p E g Q = m • Q := Subtype.ext hm
    have huQ := he g Q
    rw [hQ, map_zsmul] at huQ
    exact ⟨m, congrArg Subtype.val huQ.symm⟩

theorem Stable.frey_twist {p : ℕ} {a b : ℤ} (hs : Stable p (frey a b))
    {d : ℤ} (hd : d ≠ 0) : Stable p (freyCurve a b d) := by
  rw [show frey a b = freyCurve a b 1 by ext <;> simp [frey, freyCurve]] at hs
  obtain ⟨P, hn, hp, hP⟩ := hs
  have hd' : (d : TwistField) ≠ 0 := by exact_mod_cast hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : TwistField)⁻¹) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact inv_ne_zero hd' hz.symm
  let u := Units.mk0 z hz₀
  have hu : (u : TwistField) ^ 2 * (d : TwistField) = ((1 : ℤ) : TwistField) := by
    rw [Int.cast_one, show (u : TwistField) ^ 2 = _ from hz, inv_mul_cancel₀ hd']
  let e := freyTwistPointEquiv a b u hu
  refine ⟨e P, fun h => hn (e.injective (h.trans e.map_zero.symm)), ?_, ?_⟩
  · rw [← map_nsmul, hp, map_zero]
  · intro g
    obtain ⟨m, hm⟩ := hP g
    have hsq : g (u : TwistField) ^ 2 = (u : TwistField) ^ 2 := by
      change g z ^ 2 = z ^ 2
      rw [← map_pow, hz, map_inv₀, map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · refine ⟨m, ?_⟩
      rw [← freyTwistPointEquiv_intertwines_fixed a b u hu g h P, hm, map_zsmul]
    · refine ⟨-m, ?_⟩
      have he := freyTwistPointEquiv_intertwines_neg a b u hu g h P
      rw [hm, map_zsmul] at he
      rw [neg_smul]
      exact neg_eq_iff_eq_neg.mp he.symm

theorem good_twist {p : ℕ} {a b : ℤ} (ha : a % 2 = 1) (hb : (4 : ℤ) ∣ b)
    (hs : Stable p (frey a b)) :
    ∃ A B : ℤ, (2 ∣ A ↔ (8 : ℤ) ∣ b) ∧ Stable p (goodCurve A B) := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨δ, hδ, hm⟩ : ∃ δ : ℤ, δ ^ 2 = 1 ∧ (4 : ℤ) ∣ δ ^ 3 * a + 1 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
    · exact ⟨-1, by decide, by norm_num; omega⟩
    · exact ⟨1, by decide, by norm_num; omega⟩
  obtain ⟨m, hm⟩ := hm
  have hd : 2 * δ ≠ 0 :=
    mul_ne_zero (by decide) (fun h => by rw [h] at hδ; norm_num at hδ)
  have hc : scaleTwo 0 0 4 • freyCurve a b (2 * δ) = goodCurve (3 * k) (-m) := by
    rw [good_model_change a b δ k m (by rw [hδ, one_mul, hk]) hm]
    ext <;> simp [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  refine ⟨3 * k, -m, by omega, ?_⟩
  rw [← hc]
  exact (hs.frey_twist hd).of_congruent (rational_change_torsion_congruent _ _ _)

end FNS29
end

/- Cases -/
section
namespace FNS29

open Conjectures.Goldbach.FnsTwistsAtTwoAux

private theorem odd_square_mod_eight (x : ℤ) (hx : x % 2 = 1) : (x : ZMod 8)^2 = 1 := by
  obtain ⟨k, hk⟩ := Int.odd_iff.mpr hx
  rw [hk, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
  exact (by decide : ∀ z : ZMod 8, (2 * z + 1)^2 = 1) _

theorem odd_base_residue {p : ℕ} (hodd : Odd p) {a b c : ℤ}
    (ha : a % 2 = 1) (hb : (4 : ℤ) ∣ b) (hc : c % 2 = 1)
    (he : a^2 + b^3 = c^p) : c % 8 = 1 := by
  have e : (a : ZMod 8)^2 + (b : ZMod 8)^3 = (c : ZMod 8)^p := by
    simpa only [map_add, map_pow, Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod 8)) he
  obtain ⟨d, hd⟩ := hb
  have hb0 : (b : ZMod 8)^3 = 0 := by
    rw [hd, Int.cast_mul, Int.cast_ofNat, mul_pow, show (4:ZMod 8)^3 = 0 by decide, zero_mul]
  obtain ⟨k,hk⟩ := hodd
  rw [odd_square_mod_eight a ha, hb0, add_zero, hk, pow_succ, pow_mul, odd_square_mod_eight c hc,
    one_pow, one_mul] at e
  have hd8 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 1) 8).mp (by
    rw [Int.cast_sub, Int.cast_one, e, sub_self])
  norm_num at hd8
  omega

def Remaining (p : ℕ) (a b c : ℤ) : Prop :=
  a % 2 = 1 ∧
    ((6 ∣ c ∧ b % 8 = 7) ∨
     (c % 24 = 9 ∧
       ((b % 8 = 0 ∧ (p % 8 = 1 ∨ p % 8 = 3)) ∨ (b % 8 = 4 ∧ p % 4 = 1))))

theorem remaining_of_stable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {a b c : ℤ}
    (ha : a ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2 + b^3 = c^p) (hs : Stable p (frey a b)) : Remaining p a b c := by
  have h3 : (3 : ℤ) ∣ c := by
    by_contra h3
    obtain ⟨P, hn, ht, hst⟩ := hs
    exact no_line_at_three hp hp5 h3 he P ht hn hst
  by_cases hc : c % 2 = 0
  · obtain ⟨ha', hb'⟩ := even_c_residues (by omega : 3 ≤ p) cop he hc
    exact ⟨ha', Or.inl ⟨by omega, hb'⟩⟩
  have ho : c % 2 = 1 := by omega
  have hb := four_dvd_of_odd_base hp hp5 ha he ho hs
  have ha' : a % 2 = 1 := by
    have := parity_of_odd_sum (odd_sum_of_odd_c he ho)
    omega
  have hc8 := odd_base_residue (hp.odd_of_ne_two (by omega)) ha' hb ho he
  refine ⟨ha', Or.inr ⟨by omega, ?_⟩⟩
  obtain ⟨A, B, hAB, P, hn, ht, hst⟩ := good_twist ha' hb hs
  have h := good_scalar hp hp5 P ht hn hst
  rw [hAB] at h
  rcases good_split hp hp5 h with ⟨h8, hsplit⟩ | ⟨h8, hsplit⟩
  · exact Or.inl ⟨by omega, hsplit⟩
  · exact Or.inr ⟨by omega, hsplit⟩

theorem irreducible_outside_remaining :
by
  classical
  exact
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a b c : ℤ,
    ¬ Remaining p a b c → a*b*c ≠ 0 → Nat.Coprime a.natAbs b.natAbs → a^2 + b^3 = c^p →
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
    (∀ P : T (E 1), P ≠ 0 → ¬ ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, act (E 1) g P = m • P) := by
  classical
  intro p hp hp5 a b c hrem habc cop he K T act E P hn hs
  have ha : a ≠ 0 := fun h => habc (by rw [h,zero_mul,zero_mul])
  apply hrem
  apply remaining_of_stable hp hp5 ha cop he
  have hE : E 1 = frey a b := by simp [E, frey]
  rw [← hE]
  refine ⟨P.val, fun h => hn (Subtype.ext h), ?_, ?_⟩
  · simpa only [natCast_zsmul] using (show (p:ℤ) • P.val = 0 from P.property)
  · intro g
    obtain ⟨m, hm⟩ := hs g
    exact ⟨m, congrArg Subtype.val hm⟩

end FNS29
end

/- OddSignature -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

def SignatureLine (p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (P : GeometricPoint E), P ≠ 0 ∧ p • P = 0 ∧
    ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P ∧
      (g ζ = ζ ^ 2 → (m : ZMod p) ^ 12 = 1 ∨ (m : ZMod p) ^ 12 = 2 ^ 12)

theorem SignatureLine.stable {p : ℕ} {E : WeierstrassCurve ℚ}
    (h : SignatureLine p E) : Stable p E := by
  obtain ⟨_,_,P,hn,ht,hs⟩ := h
  refine ⟨P,hn,ht,fun g => ?_⟩
  obtain ⟨m,hm,_⟩ := hs g
  exact ⟨m,hm⟩

private theorem unity_val {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime) {z : (AlgebraicClosure ℚ)} (hz : z^p = 1) :
    v z = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).mp
  rw [← map_pow,hz,map_one]

theorem frobenius_unity_at_two {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) {ζ : (AlgebraicClosure ℚ)} (hζ : IsPrimitiveRoot ζ p)
    (hg : v (g ζ - ζ^2) < 1) : g ζ = ζ^2 := by
  let u := g ζ / ζ^2
  have hpw : u^p = 1 := by
    rw [show u = _ from rfl,div_pow,← map_pow,pow_right_comm,hζ.pow_eq_one,
      map_one,one_pow,div_one]
  have hz : ζ^2 ≠ 0 := pow_ne_zero _ (hζ.ne_zero hp.ne_zero)
  have hu : v (u - 1) < 1 := by
    rw [show u = _ from rfl,div_sub_one hz,map_div₀,map_pow v ζ,
      unity_val v hp hζ.pow_eq_one,one_pow,div_one]
    exact hg
  by_contra h
  have hne : u ≠ 1 := fun e => h ((div_eq_one_iff_eq hz).mp e)
  have hsum : ∑ i ∈ Finset.range p, u ^ i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,hpw,sub_self]
  let O := v.valuationSubring
  let k := IsLocalRing.ResidueField O
  let ρ := IsLocalRing.residue O
  let z : O := ⟨u,(unity_val v hp hpw).le⟩
  have hzsum : ∑ i ∈ Finset.range p, z ^ i = 0 := by
    apply O.subtype_injective
    simpa only [map_sum,map_pow,map_zero,ValuationSubring.coe_subtype,z] using hsum
  have hred : ρ z = 1 := by
    rw [← sub_eq_zero,← map_one ρ,← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr hu)
  have hk₂ : (2 : k) = 0 := by
    have hm : (2 : O) ∈ IsLocalRing.maximalIdeal O := v.mem_maximalIdeal_iff.mpr h2
    simpa only [map_ofNat] using (IsLocalRing.residue_eq_zero_iff (2 : O)).mpr hm
  have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero hk₂
  have hpbar : (p : k) = 1 := by
    rw [CharTwo.natCast_eq_ite,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  have he : (p : k) = 0 := by simpa [map_sum,hred] using congrArg ρ hzsum
  exact one_ne_zero (hpbar.symm.trans he)

theorem signature_scalar_impossible {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (t : ZMod p) (hfour : t^4 = 4 ∨ t^4 = -4) (hs : t^12 = 1 ∨ t^12 = 2^12) :
    False := by
  let : Fact p.Prime := ⟨hp⟩
  have small (n : ℕ) (h : 0 < n) (hl : n < 17) : (n : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt h (hl.trans_le hp17))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small 3 (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using small 5 (by decide) (by decide)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using small 7 (by decide) (by decide)
  have h13 : (13 : ZMod p) ≠ 0 := by simpa using small 13 (by decide) (by decide)
  have ha := mul_ne_zero (pow_ne_zero 2 h3) h7
  have hb := mul_ne_zero h5 h13
  rw [show 12 = 4 * 3 by rfl, pow_mul t] at hs
  rcases hfour with e|e <;> rw [e] at hs <;> rcases hs with h|h
  · apply ha
    linear_combination h
  · apply mul_ne_zero (pow_ne_zero 6 h2) ha
    linear_combination -h
  · apply hb
    linear_combination -h
  · apply mul_ne_zero (pow_ne_zero 6 h2) hb
    linear_combination -h

theorem no_signature_good {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    {A B : ℤ} : ¬ SignatureLine p (goodCurve A B) := by
  rintro ⟨ζ,hζ,P,hn,ht,hs⟩
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨R,h2⟩ := exists_place_at_two
  let v := R.valuation
  rcases P with _ | ⟨x,y,hxy⟩
  · exact hn rfl
  let P : GeometricPoint (goodCurve A B) := .some x y hxy
  have hord : addOrderOf P = p := addOrderOf_eq_prime ht hn
  obtain ⟨hx,hy⟩ := good_coords_integral v h2 ho hxy ht
  obtain ⟨g,hg⟩ := exists_frobenius_powers_on_finset_at_two v h2 {x,y,ζ}
  have hgζ : g ζ = ζ^2 := by
    apply frobenius_unity_at_two v h2 hp ho g hζ
    simpa using hg ζ (by simp) (unity_val v hp hζ.pow_eq_one).le 1
  obtain ⟨m,hm,hsig⟩ := hs g
  let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  have hpow (n : ℕ) :
      Point.map (W' := (goodCurve A B).toAffine) (g ^ n).toAlgHom P = m ^ n • P := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,one_smul]
      rfl
    | succ n ih =>
      rw [pow_succ' g,pow_succ m]
      change G (Point.map (W' := (goodCurve A B).toAffine) (g ^ n).toAlgHom P) = _
      change G P = m • P at hm
      rw [ih,map_zsmul,hm,mul_smul]
  have hF := good_frobenius_fourth_eq v h2 ho g hxy ht (hg x (by simp) hx 4)
    (hg y (by simp) hy 4)
  have hscalar (b : ℤ) (he : m ^ 4 • P = b • P) : (m : ZMod p) ^ 4 = (b : ZMod p) := by
    rw [← Int.cast_pow,ZMod.intCast_eq_intCast_iff_dvd_sub,← hord,
      addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,he]
  apply signature_scalar_impossible hp hp17 m _ (hsig hgζ)
  split at hF
  · left
    have he : m ^ 4 • P = (4 : ℕ) • P := (hpow 4).symm.trans hF
    simpa using hscalar (↑(4 : ℕ)) (by rw [natCast_zsmul,he])
  · right
    have he : m ^ 4 • P = -((4 : ℕ) • P) := (hpow 4).symm.trans hF
    simpa using hscalar (-(↑(4 : ℕ))) (by rw [neg_smul,natCast_zsmul,he])

end Mazur8
end

/- OddAtTwo -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

def SignatureAtTwo (p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ P : GeometricPoint E, P ≠ 0 → p • P = 0 →
    (∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∃ m : ℤ,
      Point.map (W' := E.toAffine) g.toAlgHom P = m • P) →
    ∃ ζ : (AlgebraicClosure ℚ), IsPrimitiveRoot ζ p ∧
      ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), g ζ = ζ ^ 2 →
        ∀ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P →
          (m : ZMod p)^12 = 1 ∨ (m : ZMod p)^12 = 2^12

theorem SignatureAtTwo.line {p : ℕ} {E : WeierstrassCurve ℚ}
    (h : SignatureAtTwo p E) (hs : Stable p E) : SignatureLine p E := by
  obtain ⟨P,hn,ht,hst⟩ := hs
  obtain ⟨ζ,hζ,hg⟩ := h P hn ht hst
  refine ⟨ζ,hζ,P,hn,ht,fun g => ?_⟩
  obtain ⟨m,hm⟩ := hst g
  exact ⟨m,hm,fun he => hg g he m hm⟩

end Mazur8
end

/- InertiaSignature -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical Topology

variable {p : ℕ} {E : WeierstrassCurve ℚ}

private theorem near_one_fixes (x : (AlgebraicClosure ℚ)) : ∀ᶠ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) in 𝓝 1, g x = x := by
  let M := (FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))).toIntermediateField
  filter_upwards [M.fixingSubgroup_isOpen.mem_nhds M.fixingSubgroup.one_mem] with g hg
  exact (M.mem_fixingSubgroup_iff g).mp hg x
    (FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp))

private theorem near_one_fixes_point (P : GeometricPoint E) :
    ∀ᶠ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) in 𝓝 1, Point.map (W' := E.toAffine) g.toAlgHom P = P := by
  cases P with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | some x y h =>
    filter_upwards [near_one_fixes x, near_one_fixes y] with g hx hy
    rw [Point.map_some, Point.some.injEq]
    exact ⟨hx,hy⟩

theorem stable_character (hp : p.Prime) {P : GeometricPoint E} (hn : P ≠ 0)
    (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P) :
    ∃ χ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) →* (ZMod p)ˣ, Continuous χ ∧ ∀ (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (m : ℤ),
      Point.map (W' := E.toAffine) g.toAlgHom P = m • P → (χ g : ZMod p) = m := by
  let : Fact p.Prime := ⟨hp⟩
  have hord : addOrderOf P = p := addOrderOf_eq_prime ht hn
  have hscalar (a b : ℤ) : (a : ZMod p) = (b : ZMod p) ↔ a • P = b • P := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← hord, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,
      eq_comm]
  choose c hc using hs
  have h1 : Point.map (W' := E.toAffine) (1 : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))).toAlgHom P = P := by cases P <;> rfl
  let χ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) →* ZMod p :=
    { toFun := fun g => c g
      map_one' := by
        rw [← Int.cast_one (R := ZMod p), hscalar, ← hc, h1, one_smul]
      map_mul' := by
        intro g h
        rw [← Int.cast_mul, hscalar, ← hc, point_map_mul, hc h, map_zsmul, hc g,
          mul_comm (c g), mul_smul] }
  refine ⟨χ.toHomUnits, continuous_of_continuousAt_one _ ?_, fun g m hm =>
    (hscalar (c g) m).mpr ((hc g).symm.trans hm)⟩
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [near_one_fixes_point P] with g hg
  exact Units.ext ((hscalar (c g) (c 1)).mpr
    ((hc g).symm.trans (hg.trans (h1.symm.trans (hc 1)))))

section Roots
variable [Fact p.Prime] {ζ : (AlgebraicClosure ℚ)} (hζ : IsPrimitiveRoot ζ p)

theorem cyclotomic_continuous : Continuous (hζ.autToPow ℚ) := by
  apply continuous_of_continuousAt_one
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [near_one_fixes ζ] with g hg
  apply Units.ext
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((hζ.autToPow_spec ℚ g).trans (hg.trans (hζ.autToPow_spec ℚ 1).symm))

include hζ in

theorem inertia_fixes_root (I : Ideal (𝓞 (AlgebraicClosure ℚ))) (hI : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : g ζ = ζ := by
  let z : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, hζ.isIntegral (Fact.out : p.Prime).pos⟩
  have hz : z ^ p = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow, map_one]
    exact hζ.pow_eq_one
  have hz' : g • z ^ p = 1 := by rw [hz, smul_one]
  let u := (g • z) * z ^ (p - 1)
  have hu : u ^ p = 1 := by
    rw [show u = _ from rfl, mul_pow, ← smul_pow', hz', pow_right_comm, hz, one_pow, mul_one]
  have huz : z ^ (p - 1) * z = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, hz]
  have red : Ideal.Quotient.mk I u = 1 := by
    rw [show u = _ from rfl, map_mul, Ideal.Quotient.eq.mpr (hg z), mul_comm,
      ← map_mul, huz, map_one]
  have ue : u = 1 := by
    by_contra h
    have hs : ∑ i ∈ Finset.range p, u ^ i = 0 :=
      (mul_eq_zero.mp (by rw [geom_sum_mul, hu, sub_self] :
        (∑ i ∈ Finset.range p, u ^ i) * (u - 1) = 0)).resolve_right (sub_ne_zero.mpr h)
    apply hI
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [map_sum, red] using congrArg (Ideal.Quotient.mk I) hs
  have hgz : g • z = z := by
    calc
      g • z = u * z := by rw [show u = _ from rfl, mul_assoc, huz, mul_one]
      _ = z := by rw [ue, one_mul]
  exact congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)) hgz

end Roots

def PowerAway (d p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ P : GeometricPoint E, P ≠ 0 → p • P = 0 →
    (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P) →
    ∀ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal → (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I →
      ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P →
        (m : ZMod p) ^ d = 1

def PowerAbove (d p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ P : GeometricPoint E, P ≠ 0 → p • P = 0 →
    (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P) →
    ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (k : ℕ), (k = 0 ∨ k = d) ∧
      ∀ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal → (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I →
        ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P →
          ∀ n : ℕ, n < p → g ζ = ζ ^ n → (m : ZMod p) ^ d = (n : ZMod p) ^ k

theorem power_global (d : ℕ) (hp : p.Prime) (ha : PowerAway d p E) (hb : PowerAbove d p E)
    {P : GeometricPoint E} (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P) :
    ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (k : ℕ), (k = 0 ∨ k = d) ∧
      ∀ (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (m : ℤ), Point.map (W' := E.toAffine) g.toAlgHom P = m • P →
        ∀ n : ℕ, n < p → g ζ = ζ ^ n → (m : ZMod p) ^ d = (n : ZMod p) ^ k := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ,hc,hχ⟩ := stable_character hp hn ht hs
  obtain ⟨ζ,hζ,k,hk,h⟩ := hb P hn ht hs
  let ψ := hζ.autToPow ℚ
  have he : χ ^ d = ψ ^ k := by
    refine absolute_eq_of_inertia _ _ (hc.pow d) ((cyclotomic_continuous hζ).pow k) ?_
    intro I hI g hg
    obtain ⟨m,hm⟩ := hs g
    apply Units.ext
    change (χ g : ZMod p) ^ d = (ψ g : ZMod p) ^ k
    rw [hχ g m hm]
    by_cases hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I
    · have he := h I hI hi g hg m hm _ (ZMod.val_lt _) (hζ.autToPow_spec ℚ g).symm
      rwa [ZMod.natCast_zmod_val] at he
    · have hf : ψ g = 1 := by
        rw [← map_one ψ]
        apply Units.ext
        apply ZMod.val_injective
        exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
          ((hζ.autToPow_spec ℚ g).trans
            ((inertia_fixes_root hζ I hi g hg).trans (hζ.autToPow_spec ℚ 1).symm))
      rw [ha P hn ht hs I hI hi g hg m hm, hf, Units.val_one, one_pow]
  refine ⟨ζ,hζ,k,hk,fun g m hm n hn' hgn => ?_⟩
  have hu : (ψ g : ZMod p).val = n :=
    hζ.pow_inj (ZMod.val_lt _) hn' ((hζ.autToPow_spec ℚ g).trans hgn)
  have hψ : (ψ g : ZMod p) = n := by rw [← hu, ZMod.natCast_zmod_val]
  rw [← hχ g m hm, ← hψ]
  exact congrArg Units.val (show χ g ^ d = ψ g ^ k from DFunLike.congr_fun he g)

abbrev SignatureAway := PowerAway 12
abbrev SignatureAbove := PowerAbove 12

theorem signature_global (hp : p.Prime) (ha : SignatureAway p E) (hb : SignatureAbove p E)
    {P : GeometricPoint E} (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P) :
    ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (k : ℕ), (k = 0 ∨ k = 12) ∧
      ∀ (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (m : ℤ), Point.map (W' := E.toAffine) g.toAlgHom P = m • P →
        ∀ n : ℕ, n < p → g ζ = ζ ^ n → (m : ZMod p) ^ 12 = (n : ZMod p) ^ k :=
  power_global 12 hp ha hb hn ht hs

theorem signature_at_two (hp : p.Prime) (hp2 : 2 < p)
    (ha : SignatureAway p E) (hb : SignatureAbove p E) : SignatureAtTwo p E := by
  intro P hn ht hs
  obtain ⟨ζ,hζ,k,hk,h⟩ := signature_global hp ha hb hn ht hs
  refine ⟨ζ,hζ,fun g hg m hm => ?_⟩
  have e := h g m hm 2 hp2 hg
  rcases hk with rfl | rfl
  · exact Or.inl (by simpa using e)
  · exact Or.inr (by simpa using e)

end Mazur8
end

/- Signs -/
section
namespace Mazur8

def PrimeSigns (p m : ℕ) (n : ℤ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → (q : ℤ) ∣ n →
    (q % m = 1 ∧ q % p = 1) ∨ (q % m = m - 1 ∧ q % p = p - 1)

def Signed (p m : ℕ) (x : ℤ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x ≡ s [ZMOD (m : ℤ)] ∧ x ≡ s [ZMOD (p : ℤ)]

variable {p m : ℕ} {x y : ℤ}

theorem PrimeSigns.of_dvd (h : PrimeSigns p m x) (hd : y ∣ x) : PrimeSigns p m y :=
  fun q hq hq' => h q hq (hq'.trans hd)

theorem Signed.mul (hx : Signed p m x) (hy : Signed p m y) : Signed p m (x*y) := by
  obtain ⟨s, hs, hsm, hsp⟩ := hx
  obtain ⟨t, ht, htm, htp⟩ := hy
  refine ⟨s*t, ?_, hsm.mul htm, hsp.mul htp⟩
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

theorem Signed.neg (hx : Signed p m x) : Signed p m (-x) := by
  obtain ⟨s, hs, hsm, hsp⟩ := hx
  refine ⟨-s, ?_, hsm.neg, hsp.neg⟩
  rcases hs with rfl | rfl <;> norm_num

theorem Signed.pow (hx : Signed p m x) (n : ℕ) : Signed p m (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨1, Or.inl rfl, .refl _, .refl _⟩
  | succ k ih => rw [pow_succ]; exact ih.mul hx

theorem Signed.transfer (hm : 3 ≤ m) (hx : Signed p m x) (hy : Signed p m y)
    (h : x ≡ y [ZMOD (m : ℤ)]) : x ≡ y [ZMOD (p : ℤ)] := by
  obtain ⟨s, hs, hsm, hsp⟩ := hx
  obtain ⟨t, ht, htm, htp⟩ := hy
  have he := Int.modEq_iff_dvd.mp ((hsm.symm.trans h).trans htm)
  have hn : ¬ (m : ℤ) ∣ 2 := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < m)
  have est : s = t := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num at he ⊢ <;>
      exact hn he
  subst t
  exact hsp.trans htp.symm

private theorem plus_sign {q n : ℕ} (h : q % n = 1) : (q : ℤ) ≡ 1 [ZMOD (n : ℤ)] := by
  have u := (Int.mod_modEq (q : ℤ) (n : ℤ)).symm
  rwa [← Int.natCast_emod, h, Nat.cast_one] at u

private theorem minus_sign {q n : ℕ} (hn : 1 ≤ n) (h : q % n = n - 1) :
    (q : ℤ) ≡ -1 [ZMOD (n : ℤ)] := by
  have u := (Int.mod_modEq (q : ℤ) (n : ℤ)).symm
  rw [← Int.natCast_emod, h, Int.natCast_sub hn, Nat.cast_one] at u
  apply u.trans
  rw [Int.modEq_iff_dvd, show (-1 : ℤ) - (n - 1) = -(n : ℤ) by ring]
  exact dvd_neg.mpr (dvd_refl _)

private theorem signs_nat (hp : 29 ≤ p) (hm : 3 ≤ m) (n : ℕ) (h : PrimeSigns p m n) :
    Signed p m n := by
  induction n using Nat.recOnMul with
  | zero =>
    have hh := h 2 Nat.prime_two (by simp)
    have hn : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  | one => rw [Nat.cast_one]; exact ⟨1, Or.inl rfl, .refl _, .refl _⟩
  | prime q hq =>
    rcases h q hq (dvd_refl _) with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨1, Or.inl rfl, plus_sign a, plus_sign b⟩
    · exact ⟨-1, Or.inr rfl, minus_sign (by omega) a, minus_sign (by omega) b⟩
  | mul a b ih jh =>
    rw [Nat.cast_mul] at h ⊢
    exact (ih (h.of_dvd (dvd_mul_right ..))).mul (jh (h.of_dvd (dvd_mul_left ..)))

theorem PrimeSigns.signed (h : PrimeSigns p m x) (hp : 29 ≤ p) (hm : 3 ≤ m) :
    Signed p m x := by
  have hb := signs_nat hp hm x.natAbs (h.of_dvd (Int.natAbs_dvd.mpr (dvd_refl _)))
  rw [Int.natCast_natAbs] at hb
  rcases le_total 0 x with hn | hn
  · rwa [abs_of_nonneg hn] at hb
  · rw [abs_of_nonpos hn] at hb
    simpa using hb.neg

private theorem prime_not_small (hp : 29 ≤ p) (q : ℕ) (h : 0 < q) (hq : q < 29) :
    ¬ (p : ℤ) ∣ q :=
  fun hd => Nat.not_dvd_of_pos_of_lt h (hq.trans_le hp) (Int.natCast_dvd_natCast.mp hd)

variable [Fact p.Prime]

private theorem test_dvd (hm : 3 ≤ m) (c d k : ℤ)
    (hd : d * (m : ℤ) ∣ c^p) (hk : ¬ (p : ℤ) ∣ k)
    (hx : Signed p m x) (hy : Signed p m y) (he : y - x = k * (c^p / d)) :
    (p : ℤ) ∣ c := by
  have hmod : x ≡ y [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd, he]
    exact dvd_mul_of_dvd_right (Int.dvd_ediv_of_mul_dvd hd) _
  have hs := Int.modEq_iff_dvd.mp (Signed.transfer hm hx hy hmod)
  rw [he] at hs
  have pi := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  apply pi.dvd_of_dvd_pow (n := p)
  rw [← Int.mul_ediv_cancel' ((dvd_mul_right ..).trans hd : d ∣ c^p)]
  exact dvd_mul_of_dvd_right ((pi.dvd_mul.mp hs).resolve_left hk) _

theorem signs_three (hp : 29 ≤ p) (b c : ℤ) (h6 : (6 : ℤ) ∣ c) (_hb : ¬ (3 : ℤ) ∣ b)
    (h : PrimeSigns p 3 ((b^3 - 125 * (c^p / 4)) * b)) : (p : ℤ) ∣ c := by
  have hu := (h.of_dvd (dvd_mul_right ..)).signed hp (by decide)
  have hv := (h.of_dvd (dvd_mul_left ..)).signed hp (by decide)
  refine test_dvd (by decide : 3 ≤ 3) c 4 125 ?_ ?_ hu (hv.pow 3) (by ring)
  · exact dvd_trans (by norm_num : (4 : ℤ) * ↑(3 : ℕ) ∣ 6^2)
      ((pow_dvd_pow_of_dvd h6 2).trans (pow_dvd_pow c (by omega)))
  · rw [show (125 : ℤ) = 5^3 by norm_num]
    have pi := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    exact fun hd => prime_not_small hp 5 (by decide) (by decide) (pi.dvd_of_dvd_pow hd)

theorem signs_four (hp : 29 ≤ p) (a c : ℤ) (h6 : (6 : ℤ) ∣ c) (_ha : a % 2 = 1)
    (h : PrimeSigns p 4 ((a^2 + 1323 * (c^p / 8)) * a)) : (p : ℤ) ∣ c := by
  have hu := (h.of_dvd (dvd_mul_right ..)).signed hp (by decide)
  have hv := (h.of_dvd (dvd_mul_left ..)).signed hp (by decide)
  refine test_dvd (by decide : 3 ≤ 4) c 8 1323 ?_ ?_ (hv.pow 2) hu (by ring)
  · exact dvd_trans (by norm_num : (8 : ℤ) * ↑(4 : ℕ) ∣ 6^5)
      ((pow_dvd_pow_of_dvd h6 5).trans (pow_dvd_pow c (by omega)))
  · rw [show (1323 : ℤ) = 3^3 * 7^2 by norm_num]
    have pi := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    intro hd
    rcases pi.dvd_mul.mp hd with h3 | h7
    · exact prime_not_small hp 3 (by decide) (by decide) (pi.dvd_of_dvd_pow h3)
    · exact prime_not_small hp 7 (by decide) (by decide) (pi.dvd_of_dvd_pow h7)

end Mazur8
end

/- SignsRat -/
section
namespace Mazur8

def cmThree (j : ℚ) : ℚ := (j - 54000) / j

def cmFour (j : ℚ) : ℚ := (j - 287496) / (j - 1728)

def RatSigns (p m : ℕ) (z : ℚ) : Prop := PrimeSigns p m (z.num * z.den)

variable {p m : ℕ} {a b c : ℤ}

theorem three_identity {j : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p) :
    ((cmThree j).num - (cmThree j).den) * (4 * b^3) =
      -125 * c^p * ((cmThree j).den : ℤ) := by
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have h : (cmThree j - 1) * (4 * (b : ℚ)^3) = -125 * (c : ℚ)^p := by
    rw [cmThree, hj]
    field_simp
    ring
  generalize cmThree j = z at *
  rw [← Rat.num_div_den z] at h
  have hd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
  rw [div_sub_one hd, div_mul_eq_mul_div, div_eq_iff hd] at h
  exact_mod_cast h

theorem four_identity {j : ℚ} (ha : a ≠ 0) (hc : c ≠ 0)
    (he : a^2 + b^3 = c^p) (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p) :
    ((cmFour j).num - (cmFour j).den) * (8 * a^2) =
      1323 * c^p * ((cmFour j).den : ℤ) := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have he' : (a : ℚ)^2 + (b : ℚ)^3 = (c : ℚ)^p := by exact_mod_cast he
  have hj' : j - 1728 = -1728 * (a : ℚ)^2 / (c : ℚ)^p := by
    rw [hj]
    field_simp
    rw [← he']
    ring
  have h : (cmFour j - 1) * (8 * (a : ℚ)^2) = 1323 * (c : ℚ)^p := by
    rw [cmFour, show j - 287496 = j - 1728 - 285768 by ring, hj']
    field_simp
    ring
  generalize cmFour j = z at *
  rw [← Rat.num_div_den z] at h
  have hd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
  rw [div_sub_one hd, div_mul_eq_mul_div, div_eq_iff hd] at h
  exact_mod_cast h

theorem primitive_coprime (hp : 29 ≤ p) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2 + b^3 = c^p) : IsCoprime c a ∧ IsCoprime c b := by
  have h := Int.isCoprime_iff_nat_coprime.mpr cop
  constructor
  · apply (IsCoprime.pow_left_iff (by omega : 0 < p)).mp
    rw [← he, sq]
    exact h.symm.pow_left.mul_add_left_left _
  · apply (IsCoprime.pow_left_iff (by omega : 0 < p)).mp
    rw [← he, pow_succ b 2]
    exact h.pow_left.add_mul_right_left _

private theorem deep_congruence {z : ℚ} {d u k : ℤ} (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c)
    (hd : d ∣ 6^3) (hne : d ≠ 0) (hu : IsCoprime c u)
    (he : (z.num - z.den) * (d * u) = k * c^p * (z.den : ℤ)) :
    c^2 ∣ z.num - (z.den : ℤ) := by
  have hd' : d * c^2 ∣ c^p := by
    have hd3 := hd.trans (pow_dvd_pow_of_dvd h6 3)
    exact (mul_dvd_mul_right hd3 (c^2)).trans
      (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))
  apply hu.pow_left.dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_left hne).mp
  rw [show d * ((z.num - z.den) * u) = (z.num - z.den) * (d * u) by ring, he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' k) _

theorem reduced_support {z : ℚ} (hd : c^2 ∣ z.num - (z.den : ℤ)) :
    IsCoprime c (z.num * (z.den : ℤ)) := by
  have h := z.isCoprime_num_den
  have hc := (dvd_pow_self c (by decide : 2 ≠ 0)).trans hd
  have h1 : IsCoprime (z.num - (z.den : ℤ)) (z.den : ℤ) := by
    simpa only [mul_one] using (IsCoprime.sub_mul_left_left_iff (z := (1 : ℤ))).mpr h
  have h2 : IsCoprime (z.num - (z.den : ℤ)) z.num := by
    simpa only [mul_one] using (IsCoprime.mul_sub_left_left_iff (z := (1 : ℤ))).mpr h.symm
  exact (h2.of_isCoprime_of_dvd_left hc).mul_right (h1.of_isCoprime_of_dvd_left hc)

private theorem coprime_ne_zero {u : ℤ} (h6 : (6 : ℤ) ∣ c) (hu : IsCoprime c u) : u ≠ 0 := by
  intro he
  subst u
  have h := hu.isUnit_of_dvd (dvd_zero _)
  exact (by decide : ¬ IsUnit (6 : ℤ)) (isUnit_of_dvd_unit h6 h)

theorem three_congruence (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    {j : ℚ} (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p) :
    c^2 ∣ (cmThree j).num - ((cmThree j).den : ℤ) := by
  have hu := (primitive_coprime hp cop he).2
  have hb := coprime_ne_zero h6 hu
  exact deep_congruence hp h6 (by decide : (4 : ℤ) ∣ 6^3) (by decide) hu.pow_right
    (three_identity hb hc hj)

theorem four_congruence (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    {j : ℚ} (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p) :
    c^2 ∣ (cmFour j).num - ((cmFour j).den : ℤ) := by
  have hu := (primitive_coprime hp cop he).1
  have ha := coprime_ne_zero h6 hu
  exact deep_congruence hp h6 (by decide : (8 : ℤ) ∣ 6^3) (by decide) hu.pow_right
    (four_identity ha hc he hj)

theorem RatSigns.transfer {z : ℚ} (h : RatSigns p m z) (hp : 29 ≤ p) (hm : 3 ≤ m)
    (hd : (m : ℤ) ∣ z.num - (z.den : ℤ)) : (p : ℤ) ∣ z.num - (z.den : ℤ) := by
  unfold RatSigns at h
  have hu := (h.of_dvd (dvd_mul_right ..)).signed hp hm
  have hv := (h.of_dvd (dvd_mul_left ..)).signed hp hm
  exact Int.modEq_iff_dvd.mp (Signed.transfer hm hv hu (Int.modEq_iff_dvd.mpr hd))

variable [Fact p.Prime]

private theorem deduce {z : ℚ} {d k : ℤ} (h : (p : ℤ) ∣ z.num - (z.den : ℤ))
    (hk : ¬ (p : ℤ) ∣ k) (he : (z.num - z.den) * d = k * c^p * (z.den : ℤ)) :
    (p : ℤ) ∣ c := by
  have pi := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hd : ¬ (p : ℤ) ∣ z.den := by
    intro hd
    have hn : (p : ℤ) ∣ z.num := by simpa using dvd_add h hd
    exact pi.not_isUnit (z.isCoprime_num_den.isUnit_of_dvd' hn hd)
  have hs := dvd_mul_of_dvd_left h d
  rw [he] at hs
  exact pi.dvd_of_dvd_pow ((pi.dvd_mul.mp ((pi.dvd_mul.mp hs).resolve_right hd)).resolve_left hk)

omit [Fact p.Prime] in
private theorem small_factor (hp : 29 ≤ p) {q : ℤ} (hq : 0 < q) (hq' : q < 29) :
    ¬ (p : ℤ) ∣ q := by
  intro hd
  have := Int.le_of_dvd hq hd
  omega

theorem signs_three_rat (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    {j : ℚ} (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p)
    (h : RatSigns p 3 (cmThree j)) : (p : ℤ) ∣ c := by
  have hb := coprime_ne_zero h6 (primitive_coprime hp cop he).2
  have hs := three_congruence hp h6 hc cop he hj
  have hm : (3 : ℤ) ∣ c^2 := dvd_pow ((by decide : (3 : ℤ) ∣ 6).trans h6) (by decide)
  refine deduce (h.transfer hp (by decide) (hm.trans hs)) ?_ (three_identity hb hc hj)
  rw [dvd_neg, show (125 : ℤ) = 5^3 by norm_num]
  have pi := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  exact fun hd => small_factor hp (q := 5) (by decide) (by decide) (pi.dvd_of_dvd_pow hd)

theorem signs_four_rat (hp : 29 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    {j : ℚ} (hj : j = 1728 * (b : ℚ)^3 / (c : ℚ)^p)
    (h : RatSigns p 4 (cmFour j)) : (p : ℤ) ∣ c := by
  have ha := coprime_ne_zero h6 (primitive_coprime hp cop he).1
  have hs := four_congruence hp h6 hc cop he hj
  have hm : (4 : ℤ) ∣ c^2 := (by decide : (4 : ℤ) ∣ 6^2).trans (pow_dvd_pow_of_dvd h6 2)
  refine deduce (h.transfer hp (by decide) (hm.trans hs)) ?_ (four_identity ha hc he hj)
  rw [show (1323 : ℤ) = 3^3 * 7^2 by norm_num]
  have pi := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  intro hd
  rcases pi.dvd_mul.mp hd with h3 | h7
  · exact small_factor hp (q := 3) (by decide) (by decide) (pi.dvd_of_dvd_pow h3)
  · exact small_factor hp (q := 7) (by decide) (by decide) (pi.dvd_of_dvd_pow h7)

end Mazur8
end
