import Conjectures.Goldbach.FnsIrreducibility.Proof005
import Conjectures.Goldbach.FnsIrreducibility.Proof006
import Mathlib

/- CMShift -/
section
namespace Mazur9
open Mazur8

variable {p q : ℕ} [Fact q.Prime] {a b c : ℤ}
set_option maxHeartbeats 500000 in

private theorem cm_nz (h3 : 3 < q) :
    (2 : ZMod q) ≠ 0 ∧ (3 : ZMod q) ≠ 0 ∧ (1728 : ZMod q) ≠ 0 := by
  have ht (n : ℕ) (h : 0 < n) (hl : n ≤ 3) : (n : ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt h (hl.trans_lt h3))
  have hd : (2 : ZMod q) ≠ 0 := by simpa using ht 2 (by decide) (by decide)
  have ht' : (3 : ZMod q) ≠ 0 := by simpa using ht 3 (by decide) (by decide)
  refine ⟨hd,ht',?_⟩
  rw [show (1728 : ZMod q) = 2^6 * 3^3 by ring]
  exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ ht')
set_option maxHeartbeats 500000 in

private theorem eq_eleven (h3 : 3 < q) (h : (11 : ZMod q) = 0) : q = 11 := by
  have hd : q ∣ 11 := (ZMod.natCast_eq_zero_iff 11 q).mp (by simpa using h)
  rw [Nat.dvd_prime (by decide : Nat.Prime 11)] at hd
  omega
set_option maxHeartbeats 500000 in

private theorem shift_int_sum (s : ZMod q) (f g : ZMod q → ZMod q)
    (h : ∀ x, f x = g (x+s)) :
    (∑ x, quadraticChar (ZMod q) (f x)) = ∑ x, quadraticChar (ZMod q) (g x) := by
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.addRight s) (fun x => quadraticChar (ZMod q) (g x))
set_option maxHeartbeats 500000 in

theorem cm_three_shift (h3 : 3 < q) (he : a^2+b^3=c^p) (hc : ¬ (q:ℤ) ∣ c)
    (hj : localJ p q b c = 0 ∨ localJ p q b c = 54000) :
    ∃ B : ZMod q, B ≠ 0 ∧ intTrace q a b = ∑ x : ZMod q, quadraticChar (ZMod q) (x^3+B) := by
  obtain ⟨hd,ht,hu⟩ := cm_nz h3
  have hn : (c:ZMod q)^p ≠ 0 := pow_ne_zero _ (by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd])
  have he' := congrArg (Int.castRingHom (ZMod q)) he
  simp only [map_add,map_pow,Int.coe_castRingHom] at he'
  by_cases hb : (b : ZMod q) = 0
  · have ha : (a : ZMod q) ≠ 0 := fun ha => hn (by rw [← he',ha,hb]; ring)
    refine ⟨-(2*(a : ZMod q)),neg_ne_zero.mpr (mul_ne_zero hd ha),?_⟩
    simp only [intTrace,hb,mul_zero,zero_mul,add_zero,sub_eq_add_neg]
  have hj' := hj.resolve_left fun hz =>
    mul_ne_zero hu (pow_ne_zero 3 hb) ((div_eq_zero_iff.mp hz).resolve_right hn)
  have h := (div_eq_iff hn).mp hj'
  rw [← he'] at h
  have hrel : (5 : ZMod q)^3*(a : ZMod q)^2 + 11^2*(b : ZMod q)^3 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hd) (pow_ne_zero 3 ht))
    linear_combination -h
  by_cases h11 : (11 : ZMod q) = 0
  · have hq := eq_eleven h3 h11
    have h5 : (5 : ZMod q) ≠ 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 5 q).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [h11,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,add_zero] at hrel
    have ha : (a : ZMod q) = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 h5))
    refine ⟨1,one_ne_zero,?_⟩
    rw [inert_three h3 (by omega),intTrace]
    simpa only [ha,mul_zero,sub_zero] using inert_four h3 (by omega : q % 4 = 3) (3*b)
  have h5 : (5 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (3 : ℕ) ≠ 0),zero_mul,zero_add] at hrel
    exact mul_ne_zero (pow_ne_zero 2 h11) (pow_ne_zero 3 hb) hrel
  obtain ⟨r,hr,hb',ha⟩ := cubic_parameter hb h5 h11 hrel
  have hs := two_int_sum h3 (3*r) (3*r^2) (mul_ne_zero ht (pow_ne_zero 2 hr))
  refine ⟨-(r^3),neg_ne_zero.mpr (pow_ne_zero _ hr),?_⟩
  unfold intTrace
  simp_rw [hb',ha]
  refine Eq.trans (b := twoIntSum (-2*(3*r)) ((3*r)^2-4*(3*r^2))) ?_ ?_
  · unfold twoIntSum
    apply shift_int_sum (2*r)
    intro x
    ring
  rw [← hs,twoIntSum]
  apply shift_int_sum r
  intro x
  ring
set_option maxHeartbeats 500000 in

theorem cm_four_shift (h3 : 3 < q) (he : a^2+b^3=c^p) (hc : ¬ (q:ℤ) ∣ c)
    (hj : localJ p q b c = 1728 ∨ localJ p q b c = 287496) :
    ∃ B : ZMod q, B ≠ 0 ∧ intTrace q a b = ∑ x : ZMod q, quadraticChar (ZMod q) (x^3+B*x) := by
  obtain ⟨hd,ht,hu⟩ := cm_nz h3
  have hn : (c:ZMod q)^p ≠ 0 := pow_ne_zero _ (by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd])
  have he' := congrArg (Int.castRingHom (ZMod q)) he
  simp only [map_add,map_pow,Int.coe_castRingHom] at he'
  by_cases ha : (a : ZMod q) = 0
  · have hb : (b : ZMod q) ≠ 0 := fun hb => hn (by rw [← he',ha,hb]; ring)
    refine ⟨3*(b : ZMod q),mul_ne_zero ht hb,?_⟩
    simp only [intTrace,ha,mul_zero,sub_zero]
  have hj' := hj.resolve_left fun hz => by
    have hb := mul_left_cancel₀ hu ((div_eq_iff hn).mp hz)
    exact pow_ne_zero 2 ha (by linear_combination he' - hb)
  have h := (div_eq_iff hn).mp hj'
  rw [← he'] at h
  have hrel : (11 : ZMod q)^3*(a : ZMod q)^2 + 7^2*(3*(b : ZMod q))^3 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 3 ht))
    linear_combination -h
  by_cases h11 : (11 : ZMod q) = 0
  · have hq := eq_eleven h3 h11
    have h7 : (7 : ZMod q) ≠ 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 7 q).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [h11,zero_pow (by decide : (3 : ℕ) ≠ 0),zero_mul,zero_add] at hrel
    have hb : 3*(b : ZMod q) = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 2 h7))
    refine ⟨1,one_ne_zero,?_⟩
    rw [inert_four h3 (by omega),intTrace]
    simpa only [hb,zero_mul,add_zero,sub_eq_add_neg] using inert_three h3 (by omega) (-(2*a))
  have hx : 7^2*(3*(b : ZMod q))^3 ≠ 0 := by
    intro hz
    rw [hz,add_zero] at hrel
    exact mul_ne_zero (pow_ne_zero 3 h11) (pow_ne_zero 2 ha) hrel
  have h7 : (7 : ZMod q) ≠ 0 := fun hz => hx (by rw [hz]; ring)
  have hb : 3*(b : ZMod q) ≠ 0 := fun hz => hx (by rw [hz]; ring)
  obtain ⟨r,hr,hb',ha'⟩ := cubic_parameter hb h11 h7 hrel
  have hs := two_int_sum h3 (3*r) (2*r^2) (mul_ne_zero hd (pow_ne_zero 2 hr))
  refine ⟨-(r^2),neg_ne_zero.mpr (pow_ne_zero _ hr),?_⟩
  unfold intTrace
  simp_rw [hb',ha']
  refine Eq.trans (b := twoIntSum (-2*(3*r)) ((3*r)^2-4*(2*r^2))) ?_ ?_
  · unfold twoIntSum
    apply shift_int_sum (2*r)
    intro x
    ring
  rw [← hs,twoIntSum]
  apply shift_int_sum r
  intro x
  ring

end Mazur9
end

/- JacobiNorm -/
section
namespace Mazur9
noncomputable section

private theorem shifted_jacobi {F E : Type*} [Field F] [Fintype F] [Field E]
    (χ φ : MulChar F E) (B : F) (hn : B ≠ 0) :
    (∑ z : F, χ z * φ (z+B)) = χ (-B) * φ B * jacobiSum χ φ := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-B) (neg_ne_zero.mpr hn))
    (fun z => χ z * φ (z+B)),jacobiSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change χ (-B*x) * φ (-B*x+B) = _
  rw [show -B*x+B = B*(1-x) by ring,map_mul,map_mul,mul_mul_mul_comm]

theorem shifted_jacobi_norm {F E : Type*} [Field F] [Fintype F] [Field E]
    (hc : ringChar E ≠ ringChar F) {χ φ : MulChar F E} (hχ : χ ≠ 1)
    (hφ : φ ≠ 1) (hprod : χ * φ ≠ 1) (B : F) (hn : B ≠ 0) :
    (∑ z : F, χ z * φ (z+B)) * (∑ z : F, χ⁻¹ z * φ⁻¹ (z+B)) = Fintype.card F := by
  rw [shifted_jacobi χ φ B hn,shifted_jacobi χ⁻¹ φ⁻¹ B hn,mul_mul_mul_comm,
    jacobiSum_mul_jacobiSum_inv hc hχ hφ hprod,mul_mul_mul_comm,
    ← MulChar.mul_apply,← MulChar.mul_apply,mul_inv_cancel,mul_inv_cancel,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hn)),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hn),one_mul,one_mul]

theorem conjugate_norm_one {E : Type*} [Field E] (σ : E →+* E) {u v t : E}
    (hf : σ u = v) (hn : u*v = t) (hs : (u+v)^2 = (t+1)^2) : t = 1 := by
  rw [← hn] at hs ⊢
  have h : (u^2-1)*(v^2-1) = 0 := by linear_combination -hs
  have hu : u^2 = 1 := by
    rcases mul_eq_zero.mp h with h|h
    · exact sub_eq_zero.mp h
    apply σ.injective
    rw [map_pow,hf,map_one,sub_eq_zero.mp h]
  have he : σ u = u := by
    rcases sq_eq_one_iff.mp hu with h|h
    · rw [h,map_one]
    rw [h,map_neg,map_one]
  rw [← hf,he,← sq,hu]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem jacobi_norm (hp11 : 11 ≤ p) (hq3 : 3 < q) (hne : q ≠ p)
    (χ : MulChar (ZMod q) (AlgebraicClosure (ZMod p)))
    (hord : orderOf χ = 3 ∧ p % 3=2 ∨ orderOf χ = 4 ∧ p % 4=3)
    (B : ZMod q) (hn : B ≠ 0)
    (hs : (∑ z : ZMod q, (χ z + χ⁻¹ z) *
      ((quadraticChar (ZMod q) (z+B) : ℤ) : (AlgebraicClosure (ZMod p))))^2 = ((q : (AlgebraicClosure (ZMod p)))+1)^2) :
    (q : ZMod p) = 1 := by
  let φ := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom (AlgebraicClosure (ZMod p)))
  have hφq : φ.IsQuadratic := (quadraticChar_isQuadratic (ZMod q)).comp _
  have hφ : φ ≠ 1 := by
    obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one'
      (show ringChar (ZMod q) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
    intro h
    have he : φ a = 1 := by rw [h,MulChar.one_apply a.isUnit]
    unfold φ at he
    rw [MulChar.ringHomComp_apply,ha,map_neg,map_one] at he
    have ht : (2 : (AlgebraicClosure (ZMod p))) = 0 := by linear_combination -he
    have h2 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p 2).mp (by simpa using ht)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) h2
  have hd : 2 < orderOf χ := by omega
  have hχ : χ ≠ 1 := by intro h; rw [h,orderOf_one] at hd; omega
  have hprod : χ * φ ≠ 1 := by
    intro he
    have hχφ := eq_inv_of_mul_eq_one_left he
    rw [hφq.inv] at hχφ
    have hu : χ^2 = 1 := by rw [hχφ]; exact hφq.sq_eq_one
    exact hd.not_ge (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hu))
  have hc : ringChar (AlgebraicClosure (ZMod p)) ≠ ringChar (ZMod q) := by
    rw [ringChar.eq (AlgebraicClosure (ZMod p)) p,ZMod.ringChar_zmod_n]
    exact Ne.symm hne
  have hnorm := shifted_jacobi_norm hc hχ hφ hprod B hn
  rw [ZMod.card,hφq.inv] at hnorm
  have hdiv : orderOf χ ∣ p+1 := by
    rcases hord with ⟨ho,hm⟩|⟨ho,hm⟩ <;> rw [ho] <;> omega
  have hpow : χ^p = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact orderOf_dvd_iff_pow_eq_one.mp hdiv
  have hf : frobenius (AlgebraicClosure (ZMod p)) p (∑ z : ZMod q, χ z * φ (z+B)) =
      ∑ z : ZMod q, χ⁻¹ z * φ (z+B) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul,frobenius_def,frobenius_def,← χ.pow_apply' hp.out.ne_zero,
      ← φ.pow_apply' hp.out.ne_zero,hpow,hφq.pow_char p]
  have hs' : ((∑ z : ZMod q, χ z * φ (z+B)) + (∑ z : ZMod q, χ⁻¹ z * φ (z+B)))^2 =
      ((q : (AlgebraicClosure (ZMod p)))+1)^2 := by
    simp_rw [add_mul,Finset.sum_add_distrib] at hs
    exact hs
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [map_natCast,map_one]
  exact conjugate_norm_one _ hf hnorm hs'

end
end Mazur9
end
