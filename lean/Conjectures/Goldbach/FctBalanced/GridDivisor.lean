import Conjectures.Goldbach.FctBalanced.GridSides

/-
SPDX-License-Identifier: Apache-2.0
A rational zero of the binary cubic gives an elementary divisor test.
A short list of divisors suffices once its residual factor divides 8 * 3^80.
-/
namespace HighGrid
open SquareSmall

def miss (m : ℕ) := 3*(Nat.sqrt (m / 3))^2 != m

def inspect (z n G k : ℕ) :=
  let a := z*(n*k)^2
  let b := G/k
  G % k != 0 || (miss (a+b) && (decide (a < b) || miss (a-b)))

def factorCheck (z n G : ℕ) :=
  8*3^80 % G == 0 &&
  (List.range 81).all fun i => [1,2,4,8].all fun j => inspect z n G (j*3^i)

lemma miss_ok {m x : ℕ} (h : miss m = true) (he : 3*x^2=m) : False := by
  rw [miss,← he,Nat.mul_div_cancel_left _ (by decide),pow_two x,Nat.sqrt_eq] at h
  simp [pow_two] at h

lemma inspect_ok {z n G k x : ℕ} (h : inspect z n G k = true) (hk : k ∣ G)
    (he : 3*x^2=z*(n*k)^2+G/k ∨ (G/k ≤ z*(n*k)^2 ∧ 3*x^2=z*(n*k)^2-G/k)) :
    False := by
  simp only [inspect,Nat.mod_eq_zero_of_dvd hk,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases he with g|g
  · exact miss_ok h.1 g
  exact miss_ok (h.2.resolve_left (not_lt_of_ge g.1)) g.2

lemma factor_ok {z n G k x : ℕ} (h : factorCheck z n G = true) (hk : k ∣ G)
    (he : 3*x^2=z*(n*k)^2+G/k ∨ (G/k ≤ z*(n*k)^2 ∧ 3*x^2=z*(n*k)^2-G/k)) :
    False := by
  simp only [factorCheck,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,
    List.all_eq_true,List.mem_range] at h
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (hk.trans h.1)
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hb
  have hh : a ∈ [1,2,4,8] := by
    have hb : a ≤ 8 := Nat.le_of_dvd (by decide) ha
    exact (show ∀ j : Fin 9, j.val ∣ 8 → j.val ∈ [1,2,4,8] by decide +kernel) ⟨a,by omega⟩ ha
  exact inspect_ok (h.2 i (by omega) a hh) hk he

lemma residual {z n D b : ℕ} {v h : ℤ}
    (hf : factorCheck z n (D*b^3/n) = true)
    (hd : (n:ℤ) ∣ v) (hv : v ≠ 0)
    (he : v.natAbs * (3*h^2-(z:ℤ)*v^2).natAbs = D*b^3) : False := by
  obtain ⟨k,hk⟩ := (Int.natCast_dvd.mp hd)
  have hl : 0 < v.natAbs := Int.natAbs_pos.mpr hv
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [hk,h] at hl)
  have hh : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [hk,h] at hl)
  let G := D*b^3/n
  have hG : k*(3*h^2-(z:ℤ)*v^2).natAbs = G := by
    apply Nat.eq_div_of_mul_eq_right hn.ne'
    rw [← mul_assoc,← hk,he]
  have hq := Nat.eq_div_of_mul_eq_right hh.ne' hG
  refine factor_ok (x:=h.natAbs) hf (Dvd.intro _ hG) ?_
  change _ = _ + G/k ∨ G/k ≤ _ ∧ _ = _ - G/k
  rw [← hq,← hk]
  have ht : (v:ℤ)^2 = (v.natAbs^2:ℕ) := by rw [Nat.cast_pow,Int.natAbs_sq]
  have hu : (h:ℤ)^2 = (h.natAbs^2:ℕ) := by rw [Nat.cast_pow,Int.natAbs_sq]
  rw [ht,hu]
  rw [← Nat.cast_mul (m:=z) (α:=ℤ)]
  omega

end HighGrid

namespace HighGrid
open SquareSmall

lemma Solves.no_root {g : Form} {z D n b : ℕ} {i j : ℤ} (hg : Solves true z D g)
    (hw : Witness true z D n g i j) (hz : g.F i j = 0) (hb : (g.H i j).natAbs = b^2)
    (hf : factorCheck z n (D*b^3/n) = true) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := hg
  obtain ⟨hn,hv⟩ := hi.denominator (hw.move hi hd)
  rw [Form.move_F] at hz
  rw [Form.move_H hi.good hd] at hb
  let w := u*i+r*j
  let t := v*i+s*j
  have he := Form.transfer hi.good hi.hA w t
  change f.F w t = 0 at hz
  rw [hz,hi.ha,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,
    Form.T,hi.hd,ite_eq_left rfl,neg_mul,← sub_eq_add_neg] at he
  refine residual (h:=f.h w t) hf hn hv ?_
  have hh := congrArg Int.natAbs he
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    Int.natAbs_pow,hb] at hh
  rw [show D^2*(b^2)^3=(D*b^3)^2 by ring] at hh
  exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hh

end HighGrid
