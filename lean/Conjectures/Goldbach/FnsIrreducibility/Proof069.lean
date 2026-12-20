import Conjectures.Goldbach.FnsIrreducibility.Proof061
import Conjectures.Goldbach.FnsIrreducibility.Proof063
import Conjectures.Goldbach.FnsIrreducibility.Proof064
import Conjectures.Goldbach.FnsIrreducibility.Proof068

/-
Frey irreducibility, Freitas, Naskręcki and Stoll, Proposition 2.4.
The common arithmetic restrictions come from inertia, Frobenius and
the prime divisors of the denominator of the j invariant. For p at least
17 we combine height bounds with finite computations. At p = 13 the
orbit of a generator gives a rational parameter and a primitive cubic
cover. The lower bound from three auxiliary primes contradicts the
height bound. At p = 11 we descend on a second elliptic curve and
show that a stable line would give an integral j invariant.

The signed height arguments adapt the Apache-2.0 work of sstmminer
on Goldbach-Proofs FctCube25, including PArch, Bridge, PCover,
PEnvelope, PCredit, PSum, PGain and DegreeSix, at revision
973a2e6f72fea328c4e934a7a9be6d17dda7836d. We use Goldbach-Proofs
FctCubeprime and Oai14Beal, and the Cyclic tools from OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676. The number field
arguments adapt FctCube9 to the polynomial X³ − 2X² + 2X − 2.
All certificates used here are checked by the kernel.
-/

/- Frey11 -/
section
noncomputable section
namespace FNSBridge.Mod11
open WeierstrassCurve WeierstrassCurve.Affine FNS29 Mod13
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {a b : ℤ} {P : GeometricPoint (frey a b)}
set_option maxHeartbeats 1600000 in

theorem invariants {c : ℤ} (he : a^2+b^3=c^11) (ho : addOrderOf P=11) :
    -144*(b:(AlgebraicClosure ℚ)) / step P^2 = fourQ (ratio P 4) (ratio P 3) ∧
    -1728*(c:(AlgebraicClosure ℚ))^11 / step P^6 = discQ (ratio P 4) (ratio P 3) := by
  have hp : P ≠ 0 := by simpa using mult_ne_zero ho (i:=1) (by decide) (by decide)
  have h2 := mult_ne_zero ho (i:=2) (by decide) (by decide)
  have hd := step_ne ho
  have h3 := ratio_ne ho (i:=3) (by decide) (by decide)
  have h4 := ratio_ne ho (i:=4) (by decide) (by decide)
  have hf := compute_invariants (X:=ax P/step P) (A:=3*(b:(AlgebraicClosure ℚ))/step P^2)
    (B:= -2*(a:(AlgebraicClosure ℚ))/step P^3) h4.1 h3.1 h3.2 (chain ho).1
  have et := triple_eq hp h2 (sub_ne_zero.mp hd)
  have ex := (tangent_eq hp h2).1
  have eb := on_curve hp
  rw [show ax (2 • P)-ax P=step P from rfl] at et ex
  specialize hf (by unfold ratio coeff; field_simp; linear_combination et)
    (by unfold coeff; field_simp; linear_combination ex)
    (by unfold coeff; field_simp; linear_combination eb)
  rw [← hf.1,← hf.2]
  have e : (a:(AlgebraicClosure ℚ))^2+(b:(AlgebraicClosure ℚ))^3=(c:(AlgebraicClosure ℚ))^11 := by exact_mod_cast he
  rw [← e]
  constructor <;> field_simp <;> ring
set_option maxHeartbeats 1600000 in

theorem relation {c : ℤ} (hc : c ≠ 0) (he : a^2+b^3=c^11)
    [(frey a b).IsElliptic] (ho : addOrderOf P=11) :
    let t := ratio P 3
    let q := ratio P 4
    let d := discN q t*(q*(t-1))^5
    d ≠ 0 ∧ fourN q t ^3=((frey a b).j:(AlgebraicClosure ℚ))*d := by
  have hd := step_ne ho
  have hq := (ratio_ne ho (i:=4) (by decide) (by decide)).1
  have ht := sub_ne_zero.mpr (ratio_ne ho (i:=3) (by decide) (by decide)).2
  have hn : (c:(AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hc
  obtain ⟨hf,hg⟩ := invariants he ho
  unfold fourQ fourD at hf
  unfold discQ discD at hg
  have hf' := (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 2 ht))).mp hf
  have hg' := (eq_div_iff (mul_ne_zero hq ht)).mp hg
  dsimp only
  rw [← hf',← hg',frey_j hc he]
  push_cast
  constructor
  · exact mul_ne_zero (mul_ne_zero (div_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (pow_ne_zero _ hd))
      (mul_ne_zero hq ht)) (pow_ne_zero _ (mul_ne_zero hq ht))
  · field_simp
    ring
set_option maxHeartbeats 1600000 in

theorem j_list {q r t j : (AlgebraicClosure ℚ)} (hq : q ≠ 0) (hq1 : q ≠ 1) (ht : t=1+r*(q-1))
    (hd : discN q t*(q*(t-1))^5 ≠ 0)
    (hj : fourN q t ^3=j*(discN q t*(q*(t-1))^5))
    (h : (tx q=5 ∧ (ty q r=11 ∨ ty q r= -11)) ∨
         (tx q=16 ∧ (ty q r=121 ∨ ty q r= -121))) :
    j= -121 ∨ j= -32768 ∨ j= -24729001 := by
  have nx : xd q ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (sub_ne_zero.mpr hq1))
  have ny : yd q ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (sub_ne_zero.mpr hq1))
  unfold tx ty at h
  simp only [div_eq_iff nx,div_eq_iff ny] at h
  rcases h with ⟨hx,hy|hy⟩|⟨hx,hy|hy⟩
  · exact .inl (mul_right_cancel₀ hd (hj.symm.trans (valueFirst ht hx hy)))
  · exact .inr (.inl (mul_right_cancel₀ hd (hj.symm.trans (valueSecond ht hx hy))))
  · exact (hd (valueCusp ht hx hy)).elim
  · exact .inr (.inr (mul_right_cancel₀ hd (hj.symm.trans (valueThird ht hx hy))))
set_option maxHeartbeats 1600000 in

theorem frey_list {c : ℤ} (hc : c ≠ 0) (he : a^2+b^3=c^11)
    [(frey a b).IsElliptic] (hs : Stable 11 (frey a b)) :
    (frey a b).j= -121 ∨ (frey a b).j= -32768 ∨ (frey a b).j= -24729001 := by
  obtain ⟨P,hp,ht,hs⟩ := hs
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ho := addOrderOf_eq_prime ht hp
  obtain ⟨x,y,hx,hy,heq⟩ := rational_pair ho hs
  have hx0 := x0_points heq
  have hl : (x=5 ∧ (y=11 ∨ y= -11)) ∨ (x=16 ∧ (y=121 ∨ y= -121)) := by
    rcases hx0 with rfl|rfl
    · exact .inl ⟨rfl,sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num at heq ⊢;linarith)⟩
    · exact .inr ⟨rfl,sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num at heq ⊢;linarith)⟩
  have hq := ratio_ne ho (i:=4) (by decide) (by decide)
  have h3 : ratio P 3=1+ratio (2 • P) 4*(ratio P 4-1) := by
    rw [(shifted ho).1,div_mul_cancel₀ _ (sub_ne_zero.mpr hq.2)]
    ring
  obtain ⟨hd,hj⟩ := relation hc he ho
  have h := j_list hq.1 hq.2 h3 hd hj (by
    change ((pair P).1=5 ∧ ((pair P).2=11 ∨ (pair P).2= -11)) ∨
      ((pair P).1=16 ∧ ((pair P).2=121 ∨ (pair P).2= -121))
    rw [← hx,← hy]
    exact_mod_cast hl)
  exact_mod_cast h

end FNSBridge.Mod11
end
end

/- Complete11 -/
section
namespace FNSBridge
open Mazur9 FNS29

theorem no_line11 {a b c : ℤ} (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^11) : ¬ Stable 11 (frey a b) := by
  intro hs
  have hc := right_ne_zero_of_mul h0
  have hu := survivor (by decide : Nat.Prime 11) (by decide)
    (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) hc cop he hs
  obtain ⟨hE,hD⟩ := pole_three (by decide : 5 ≤ 11) hc cop he ((by decide : (3:ℤ) ∣ 6).trans hu.1)
  let _ := hE
  rcases Mod11.frey_list hc he hs with h|h|h <;> rw [h] at hD <;> revert hD <;> decide +kernel

theorem at11 {a b c : ℤ} (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^11) : Pointwise 11 a b :=
  pointwise_of_no_line (no_line11 h0 cop he)

theorem solved : Frozen :=
  remaining_eleven.mpr fun _ _ _ h0 cop he _ => at11 h0 cop he

end FNSBridge
end
