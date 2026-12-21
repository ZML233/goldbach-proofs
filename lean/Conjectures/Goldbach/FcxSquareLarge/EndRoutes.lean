import Conjectures.Goldbach.FcxSquareLarge.EndRead

/-
SPDX-License-Identifier: Apache-2.0
A direction for each admissible line modulo three. The zero leading
coefficient often permits an immediate test at the horizontal direction.
-/
namespace EndGrid.Read
open SquareSmall SquareSmall.Verify
open HighGrid.Read (signedForm recover chooseMod)

def ramified (D n F H : ℕ) :=
  D % (3*n) == 0 && F % (3*n) == 0 && Nat.gcd n H == 1

def ray (neg : Bool) (z D : ℕ) (x : Raw) (i j : ℤ) (a : ℕ) :=
  let g := signedForm x
  if 3 ∣ g.H i j ∨ ¬9 ∣ g.F i j then true else
  let F := x.valF (r a) (s a) bias
  let H := x.valH (r a) (s a) bias
  let n := chooseMod true 9 D F H
  decide (3 ∣ i*(vec a).2-j*(vec a).1) &&
    ramified D n F H && valid neg z D n F H a

def bundle (neg : Bool) (z D : ℕ) (x : Raw) (a : ℕ) :=
  z % 3 == 0 &&
    ray neg z D x 1 0 a &&
    ray neg z D x 0 1 (a/width) &&
    ray neg z D x 1 1 (a/width^2) &&
    ray neg z D x 1 (-1) (a/width^3)

variable {neg : Bool} {z D n a : ℕ} {x : Raw} {g : Form} {F H i j : ℤ}

lemma ramified_ok (h : ramified D n F.natAbs H.natAbs) :
    3*(n:ℤ) ∣ (D:ℤ) ∧ 3*(n:ℤ) ∣ F ∧ IsCoprime (n:ℤ) H := by
  simp only [ramified,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at h
  refine ⟨by exact_mod_cast h.1.1,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.natCast_dvd.mpr h.1.2
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Int.natAbs_natCast]
  exact h.2

lemma ray_ok (hf : x.Fits g) (hr : ray neg z D x i j a) : Track neg z D g i j := by
  intro hH hF
  simp only [ray,recover hf,hH,hF,not_true_eq_false,or_self,ite_false,Bool.and_eq_true,
    decide_eq_true_eq] at hr
  have ht := hr.1.2
  generalize chooseMod true 9 D _ _ = n at ht hr
  rw [hf.valF,hf.valH] at ht
  exact ⟨_,_,_,valid_ok hf hr.2,hr.1.1,ramified_ok ht⟩

lemma bundle_ok (hf : x.Fits g) (h : bundle neg z D x a) : ¬Solves neg z D g := by
  simp only [bundle,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at h
  intro hg
  exact four_lines hg (by exact_mod_cast h.1.1.1.1) (ray_ok hf h.1.1.1.2)
    (ray_ok hf h.1.1.2) (ray_ok hf h.1.2) (ray_ok hf h.2)

def test (neg : Bool) (z D : ℕ) (x : Raw) (a : ℕ) : ℕ :=
  if x.a == 0 && direct neg z D x (1+bias*unit) then a else
  if a % 2 == 0 then
    if direct neg z D x (a/2) then a/(2*width) else 0
  else if bundle neg z D x (a/2) then a/(2*width^4) else 0

lemma test_ok (hf : x.Fits g) (ht : test neg z D x a ≠ 0) : ¬Solves neg z D g := by
  unfold test at ht
  split at ht
  · rename_i h
    exact direct_ok hf (Bool.and_eq_true_iff.mp h).2
  split at ht
  · split at ht
    · rename_i h; exact direct_ok hf h
    contradiction
  split at ht
  · rename_i h; exact bundle_ok hf h
  contradiction

end EndGrid.Read
