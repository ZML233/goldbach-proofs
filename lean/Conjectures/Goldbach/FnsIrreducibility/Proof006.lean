import Conjectures.Goldbach.FnsIrreducibility.Proof004
import Mathlib

/- CubicSum -/
section
namespace Mazur9
open Finset Polynomial

variable {q : ℕ} [Fact q.Prime]

private theorem shifted_sum (hq3 : 3 < q) (B : ZMod q) :
    ∑ z : ZMod q, quadraticChar (ZMod q) (z+B) = 0 := by
  refine (Fintype.sum_equiv (Equiv.addRight B) _ (quadraticChar (ZMod q))
    (fun _ => rfl)).trans (quadraticChar_sum_zero ?_)
  rw [ZMod.ringChar_zmod_n]
  omega

theorem inert_three (hq3 : 3 < q) (hi : q % 3=2) (B : ZMod q) :
    (∑ x : ZMod q, quadraticChar (ZMod q) (x^3+B)) = 0 := by
  have he : Function.Bijective (fun x : ZMod q => x^3) := by
    apply Finite.surjective_iff_bijective.mp
    intro x
    by_cases hx : x = 0
    · exact ⟨0,by simp [hx]⟩
    refine ⟨x^((2*q-1)/3),?_⟩
    dsimp only
    rw [← pow_mul,show (2*q-1)/3*3 = (q-1)*2+1 by omega,
      pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,one_mul]
  exact (Fintype.sum_bijective _ he _ (fun z => quadraticChar (ZMod q) (z+B))
    (fun _ => rfl)).trans (shifted_sum hq3 B)

section Count
variable {K : Type*} [Field K] {χ : MulChar (ZMod q) K}

private theorem value_cube (ho : orderOf χ = 3) {z : ZMod q} (hz : z ≠ 0) :
    χ z ^ 3 = 1 := by
  rw [← χ.pow_apply' (by decide : 3 ≠ 0),← ho,pow_orderOf_eq_one,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]

private theorem cube_of_value (ho : orderOf χ = 3) {z : ZMod q} (hz : z ≠ 0)
    (hz' : χ z = 1) : ∃ x, x^3 = z := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 z hz)))
  have hn' : (g : ZMod q)^n = z := by
    simpa using congrArg Units.val hn
  have hd : 3 ∣ n := by
    rw [← ho,orderOf_dvd_iff_pow_eq_one,MulChar.eq_iff hg,
      MulChar.pow_apply_coe,MulChar.one_apply_coe,← map_pow,hn',hz']
  obtain ⟨m,rfl⟩ := hd
  exact ⟨(g : ZMod q)^m,by rw [← pow_mul,mul_comm m]; exact hn'⟩

theorem cube_fiber (ho : orderOf χ = 3) (z : ZMod q) :
    ((univ.filter fun x : ZMod q => x^3=z).card : K) = 1 + (χ z + χ⁻¹ z) := by
  by_cases hz : z = 0
  · have he : (univ.filter fun x : ZMod q => x^3=z) = {0} := by
      ext; simp [hz]
    rw [he,hz,MulChar.map_zero,MulChar.map_zero]; simp
  have hd : 3 ∣ Fintype.card (ZMod q)ˣ := by
    rw [Fintype.card_units,← ho]
    exact MulChar.orderOf_dvd_card_sub_one _ χ
  obtain ⟨ζ,hζ⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hω : IsPrimitiveRoot (ζ : ZMod q) 3 :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hζ)
  have he : (univ.filter fun x : ZMod q => x^3=z) = (nthRoots 3 z).toFinset := by
    ext; simp [mem_nthRoots (by decide : 0 < 3)]
  rw [he,Multiset.toFinset_card_of_nodup (hω.nthRoots_nodup hz),hω.card_nthRoots,
    MulChar.inv_apply_eq_inv']
  by_cases h : χ z = 1
  · rw [ite_eq_left (cube_of_value ho hz h),h,inv_one]
    norm_num
  have hn : ¬ ∃ x, x^3=z := by
    rintro ⟨x,rfl⟩
    exact h ((map_pow χ x 3).trans (value_cube ho (by rintro rfl; simp at hz)))
  rw [ite_eq_right hn,Nat.cast_zero]
  have hc := value_cube ho hz
  have hi : (χ z)⁻¹ = χ z ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc])
  rw [hi]
  symm
  apply (mul_eq_zero.mp (show (χ z - 1) * (1 + (χ z + χ z ^ 2)) = 0 by
    linear_combination hc)).resolve_left (sub_ne_zero.mpr h)

end Count

variable {p : ℕ} [Fact p.Prime]

theorem cubic_sum (_hp11 : 11 ≤ p) (hq3 : 3 < q) {χ : MulChar (ZMod q) (AlgebraicClosure (ZMod p))}
    (ho : orderOf χ = 3) (B : ZMod q) :
    ((∑ x : ZMod q, quadraticChar (ZMod q) (x^3+B) : ℤ) : (AlgebraicClosure (ZMod p))) =
      ∑ z : ZMod q, (χ z + χ⁻¹ z) * ((quadraticChar (ZMod q) (z+B) : ℤ) : (AlgebraicClosure (ZMod p))) := by
  let f : ZMod q → (AlgebraicClosure (ZMod p)) := fun z => ((quadraticChar (ZMod q) (z+B) : ℤ) : (AlgebraicClosure (ZMod p)))
  have hs : ∑ z : ZMod q, f z = 0 := by
    unfold f
    rw [← Int.cast_sum,shifted_sum hq3,Int.cast_zero]
  rw [Int.cast_sum]
  change ∑ x : ZMod q, f (x^3) = ∑ z, (χ z + χ⁻¹ z) * f z
  rw [← sum_fiberwise univ (fun x : ZMod q => x^3),← zero_add (∑ z, (χ z + χ⁻¹ z) * f z),
    ← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  calc
    _ = ∑ _x ∈ univ.filter (fun x : ZMod q => x^3=z), f z := by
      apply sum_congr rfl
      intro x hx
      exact congrArg f (mem_filter.mp hx).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,cube_fiber ho,add_mul,one_mul]

end Mazur9
end

/- CMChar -/
section
namespace Mazur9

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem quartic_sq (_hp11 : 11 ≤ p) (hq3 : 3 < q)
    {χ : MulChar (ZMod q) (AlgebraicClosure (ZMod p))} (ho : orderOf χ = 4) (x : ZMod q) :
    (χ x)^2 = ((quadraticChar (ZMod q) x : ℤ) : (AlgebraicClosure (ZMod p))) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hχ : (χ^2) g = -1 := by
    have he : ((χ^2) g)^2 = 1 := by
      rw [← MulChar.pow_apply_coe, ← pow_mul, show 2 * 2 = orderOf χ by omega,
        pow_orderOf_eq_one, MulChar.one_apply_coe]
    apply (sq_eq_one_iff.mp he).resolve_left
    intro h
    have hd : orderOf χ ∣ 2 :=
      orderOf_dvd_of_pow_eq_one ((MulChar.eq_iff hg _ _).mpr (by rw [h, MulChar.one_apply_coe]))
    rw [ho] at hd
    exact (by decide : ¬ 4 ∣ 2) hd
  have hq : quadraticChar (ZMod q) g = -1 := by
    apply (quadraticChar_eq_neg_one_iff_not_one g.ne_zero).mpr
    intro h
    apply quadraticChar_ne_one (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; omega)
    exact (MulChar.eq_iff hg _ _).mpr (by rw [h, MulChar.one_apply_coe])
  have he : χ^2 = (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom (AlgebraicClosure (ZMod p))) := by
    rw [MulChar.eq_iff hg, hχ, MulChar.ringHomComp_apply, hq, map_neg, map_one]
  rw [← MulChar.pow_apply' _ (by decide : 2 ≠ 0), he]
  rfl

theorem cm_char (hp11 : 11 ≤ p) (hq3 : 3 < q) {d : ℕ} (hd : d = 3 ∨ d = 4)
    (hs : q % d = 1) : ∃ χ : MulChar (ZMod q) (AlgebraicClosure (ZMod p)), orderOf χ = d := by
  have h : NeZero (d : ZMod p) :=
    ⟨(ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) d
  apply MulChar.exists_mulChar_orderOf (ZMod q) _ hζ
  rw [ZMod.card, ← Nat.modEq_iff_dvd' (by omega)]
  exact (show 1 % d = q % d by rw [hs, Nat.mod_eq_of_lt (by omega : 1 < d)])

end Mazur9
end

/- QuarticSum -/
section
namespace Mazur9

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem quartic_sum (hp11 : 11 ≤ p) (hq3 : 3 < q) {χ : MulChar (ZMod q) (AlgebraicClosure (ZMod p))}
    (ho : orderOf χ = 4) (B : ZMod q) :
    ((∑ x : ZMod q, quadraticChar (ZMod q) (x^3+B*x) : ℤ) : (AlgebraicClosure (ZMod p))) =
      ∑ z : ZMod q, (χ z + χ⁻¹ z) * ((quadraticChar (ZMod q) (z+B) : ℤ) : (AlgebraicClosure (ZMod p))) := by
  have hq : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hinv : χ⁻¹ = χ^3 := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ,show 3 + 1 = 4 by rfl,← ho,pow_orderOf_eq_one]
  rw [Int.cast_sum,← Finset.sum_fiberwise _ (fun x : ZMod q => x^2)]
  apply Finset.sum_congr rfl
  intro z _
  let s := Finset.univ.filter (fun x : ZMod q => x^2 = z)
  have hc : (s.card : (AlgebraicClosure (ZMod p))) = χ z ^ 2 + 1 := by
    have he : s = {x : ZMod q | x^2 = z}.toFinset := by ext x; simp [s]
    rw [quartic_sq hp11 hq3 ho, he]
    simpa using congrArg (fun t : ℤ => (t : (AlgebraicClosure (ZMod p)))) (quadraticChar_card_sqrts hq z)
  have he (x : ZMod q) (hx : x ∈ s) :
      (quadraticChar (ZMod q) (x^3+B*x) : (AlgebraicClosure (ZMod p))) =
      χ z * (quadraticChar (ZMod q) (z+B) : (AlgebraicClosure (ZMod p))) := by
    have hx' := (Finset.mem_filter.mp hx).2
    rw [show x^3+B*x = x*(x^2+B) by ring,map_mul,Int.cast_mul,
      ← quartic_sq hp11 hq3 ho,← map_pow,hx']
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,hc,hinv,
    χ.pow_apply' (by decide : (3:ℕ) ≠ 0)]
  ring

theorem inert_four (hq3 : 3 < q) (hi : q % 4 = 3) (B : ZMod q) :
    (∑ x : ZMod q, quadraticChar (ZMod q) (x^3+B*x)) = 0 := by
  have hq : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hh : quadraticChar (ZMod q) (-1) = -1 := by
    rw [quadraticChar_neg_one hq,ZMod.card,ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  let f (x : ZMod q) := quadraticChar (ZMod q) (x^3+B*x)
  have hf (x : ZMod q) : f ((Equiv.neg _) x) = -f x := by
    change quadraticChar (ZMod q) ((-x)^3+B*(-x)) = -f x
    rw [show (-x)^3+B*(-x) = (-1)*(x^3+B*x) by ring,map_mul,hh,neg_one_mul]
  have h := Equiv.sum_comp (Equiv.neg (ZMod q)) f
  simp only [hf,Finset.sum_neg_distrib] at h
  change ∑ x, f x = 0
  omega

end Mazur9
end

/- CountTwist -/
section
namespace Mazur9
open Mazur8 WeierstrassCurve WeierstrassCurve.Affine

noncomputable def intTrace (q : ℕ) [Fact q.Prime] (a b : ℤ) : ℤ :=
  ∑ x : ZMod q, quadraticChar (ZMod q) (x^3 + 3*(b : ZMod q)*x - 2*(a : ZMod q))

variable {q : ℕ} [Fact q.Prime]

theorem count_eq {a b : ℤ} (hq3 : 3 < q) (hell : (residueFrey q a b).IsElliptic) :
    (pointCount q a b : ℤ) = (q : ℤ) + 1 + intTrace q a b := by
  let := hell
  let f (x : ZMod q) := x^3 + 3*(b : ZMod q)*x - 2*(a : ZMod q)
  have heq (z : ZMod q × ZMod q) :
      (residueFrey q a b).toAffine.Equation z.1 z.2 ↔ z.2^2 = f z.1 := by
    rw [equation_iff]
    simp [residueFrey, f, sub_eq_add_neg]
  let e : (residueFrey q a b).toAffine.Point ≃
      Option (Σ x : ZMod q, {y : ZMod q // y^2 = f x}) :=
    (residueFrey q a b).toAffine.pointEquiv.trans
      ((Equiv.subtypeEquivProp (funext fun z => propext (heq z))).trans
        (Equiv.subtypeProdEquivSigmaSubtype (fun x y => y^2 = f x))).optionCongr
  have hr : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hcount (z : ZMod q) : (Fintype.card {y : ZMod q // y^2 = z} : ℤ) =
      quadraticChar (ZMod q) z + 1 := by
    have h := quadraticChar_card_sqrts hr z
    rw [Set.toFinset_card] at h
    exact h
  rw [pointCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_sigma, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp_rw [hcount]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one]
  change intTrace q a b + q + 1 = _
  ring

theorem twist_int_trace (a b : ℤ) {d : ℤ} (hd : (d : ZMod q) ≠ 0) :
    intTrace q (a*d^3) (b*d^2) = quadraticChar (ZMod q) (d : ZMod q) * intTrace q a b := by
  unfold intTrace
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (d : ZMod q) hd)
    (fun x => quadraticChar (ZMod q)
      (x^3 + 3*((b*d^2 : ℤ) : ZMod q)*x - 2*((a*d^3 : ℤ) : ZMod q))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change quadraticChar (ZMod q) (((d : ZMod q)*x)^3 + 3*((b*d^2 : ℤ) : ZMod q)*(d*x) -
    2*((a*d^3 : ℤ) : ZMod q)) = _
  have hx : ((d : ZMod q)*x)^3 + 3*((b*d^2 : ℤ) : ZMod q)*(d*x) -
      2*((a*d^3 : ℤ) : ZMod q) = (d : ZMod q)^3 *
        (x^3 + 3*(b : ZMod q)*x - 2*(a : ZMod q)) := by
    push_cast
    ring
  rw [hx, map_mul, map_pow, pow_succ _ 2, quadraticChar_sq_one hd, one_mul]

theorem intTrace_bound (q : ℕ) [Fact q.Prime] (a b : ℤ) : |intTrace q a b| ≤ q := by
  have h (z : ZMod q) : |quadraticChar (ZMod q) z| ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz]
    rcases quadraticChar_dichotomy hz with hs | hs <;> simp [hs]
  unfold intTrace
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x : ZMod q, (1 : ℤ) := Finset.sum_le_sum fun _ _ => h _
    _ = q := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one]

end Mazur9
end

/- TwoIntSum -/
section
namespace Mazur9

variable {q : ℕ} [Fact q.Prime]

noncomputable def twoIntSum (A B : ZMod q) : ℤ :=
  ∑ x : ZMod q, quadraticChar (ZMod q) (x^3 + A*x^2 + B*x)

private theorem int_row (A B x : ZMod q) (hB : B ≠ 0) :
    quadraticChar (ZMod q) (x^3 + A*x^2 + B*x) =
      ∑ y : ZMod q, if x^2 - y*x + B = 0 then quadraticChar (ZMod q) (y+A) else 0 := by
  by_cases hx : x = 0
  · simp [hx,hB]
  have hy (y : ZMod q) : x^2 - y*x + B = 0 ↔ y = (x^2+B)/x := by
    rw [eq_div_iff hx]
    constructor <;> intro he <;> linear_combination -he
  simp_rw [hy]
  rw [Fintype.sum_ite_eq', show x^3 + A*x^2 + B*x = x^2 * ((x^2+B)/x + A) by
    field_simp
    ring, map_mul, map_pow, quadraticChar_sq_one hx, one_mul]

private theorem int_col (hp : 3 < q) (A B y : ZMod q) :
    (∑ x : ZMod q, if x^2 - y*x + B = 0 then quadraticChar (ZMod q) (y+A) else 0) =
      (quadraticChar (ZMod q) (y^2 - 4*B) + 1) * quadraticChar (ZMod q) (y+A) := by
  have h₂ : (2 : ZMod q) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₄ : (4 : ZMod q) ≠ 0 := by rw [show (4 : ZMod q) = 2*2 by ring]; exact mul_ne_zero h₂ h₂
  let e := (Equiv.mulLeft₀ 2 h₂).trans (Equiv.subRight y)
  have hi (x : ZMod q) : x^2 - y*x + B = 0 ↔ (e x)^2 = y^2 - 4*B := by
    change _ ↔ (2*x-y)^2 = y^2-4*B
    constructor
    · intro h
      linear_combination 4*h
    · intro h
      apply mul_left_cancel₀ h₄
      linear_combination h
  have hr : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hs := quadraticChar_card_sqrts hr (y^2 - 4*B)
  rw [Set.toFinset_card,Fintype.card_subtype] at hs
  simp only [Set.mem_ofPred_eq] at hs
  simp_rw [hi]
  rw [Equiv.sum_comp e (fun z => if z^2 = y^2 - 4*B then quadraticChar (ZMod q) (y+A) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hs]

theorem two_int_sum (hp : 3 < q) (A B : ZMod q) (hB : B ≠ 0) :
    twoIntSum A B = twoIntSum (-2*A) (A^2-4*B) := by
  have hr : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hs : (∑ y : ZMod q, quadraticChar (ZMod q) (y+A)) = 0 :=
    (Equiv.sum_comp (Equiv.addRight A) (quadraticChar (ZMod q))).trans (quadraticChar_sum_zero hr)
  unfold twoIntSum
  simp_rw [int_row A B _ hB]
  rw [Finset.sum_comm]
  simp_rw [int_col hp A B, add_mul, one_mul]
  rw [Finset.sum_add_distrib, hs, add_zero, ← Equiv.sum_comp (Equiv.addRight A)
    (fun x => quadraticChar (ZMod q) (x^3 + -2*A*x^2 + (A^2-4*B)*x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = quadraticChar (ZMod q) ((y+A)^3 + -2*A*(y+A)^2 + (A^2-4*B)*(y+A))
  rw [← map_mul]
  congr 1
  ring

end Mazur9
end
