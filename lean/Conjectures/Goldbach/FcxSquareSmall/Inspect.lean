import Conjectures.Goldbach.FcxSquareSmall.Direction

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for small congruence witnesses.
-/

namespace SquareSmall.Verify

def cut (neg : Bool) (z D n F H : ℕ) : Bool :=
  decide (2*D^2 * (H^3 + if neg then 0 else 2*z*F^2) < z^2*n^6)

def tryMod (neg : Bool) (z D n F H : ℕ) : Bool :=
  ((D % n == 0 && F % n == 0 && Nat.gcd n (3*H) == 1) ||
  (z % 9 == 0 && D % (3*n) == 0 && F % (3*n) == 0 && Nat.gcd n H == 1)) &&
  cut neg z D n F H

def fallback (m H z : ℕ) : ℕ :=
  let v := m / Nat.gcd m ((Nat.gcd m H)^128)
  if v % 3 == 0 then
    if z % 9 == 0 then v / 3 else v / Nat.gcd v (3^64)
  else v

def quick (neg : Bool) (z D F H : ℕ) : Bool :=
  let m := Nat.gcd D F
  if Nat.gcd m (3*H) == 1 then cut neg z D m F H
  else tryMod neg z D (fallback m H z) F H

def test (neg : Bool) (z D : ℕ) (g : Form) (r s : ℤ) : Bool :=
  let F := (g.F r s).natAbs
  Nat.gcd r.natAbs s.natAbs == 1 && F != D &&
    quick neg z D F (g.H r s).natAbs

variable {neg : Bool} {z D n : ℕ} {F H : ℤ} {g : Form} {r s : ℤ}

theorem cut_ok (h : cut neg z D n F.natAbs H.natAbs = true) : Short neg z D n F H := by
  have h₁ := Int.ofNat_lt.mpr (of_decide_eq_true h)
  unfold Short
  cases neg <;> simpa only [Bool.false_eq_true,ite_false,ite_true,Int.natCast_mul,
    Int.natCast_add,Int.natCast_pow,Int.natCast_natAbs,Nat.cast_ofNat,sq_abs,
    Int.natCast_zero] using h₁

theorem mod_regular (h₁ : n ∣ D) (h₂ : n ∣ F.natAbs)
    (h₃ : n.gcd (3*H.natAbs) = 1) : Modular z D n F H := by
  refine Or.inl ⟨Int.natCast_dvd_natCast.mpr h₁,Int.natCast_dvd.mpr h₂,?_⟩
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Int.natAbs_natCast,
    Int.natAbs_mul]
  exact h₃

theorem mod_three (hz : 9 ∣ z) (h₁ : 3*n ∣ D) (h₂ : 3*n ∣ F.natAbs)
    (h₃ : n.gcd H.natAbs = 1) : Modular z D n F H := by
  refine Or.inr ⟨by exact_mod_cast hz,by exact_mod_cast h₁,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.natCast_dvd.mpr h₂
  rwa [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Int.natAbs_natCast]

theorem quick_ok (h : quick neg z D F.natAbs H.natAbs = true) :
    ∃ m : ℤ, Modular z D m F H ∧ Short neg z D m F H := by
  unfold quick at h
  dsimp only at h
  split at h
  · rename_i hc
    exact ⟨_,mod_regular (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (eq_of_beq hc),cut_ok h⟩
  rw [tryMod,Bool.and_eq_true] at h
  refine ⟨_,?_,cut_ok h.2⟩
  have hm := h.1
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at hm
  rcases hm with ⟨⟨h₁,h₂⟩,h₃⟩|⟨⟨⟨hz,h₁⟩,h₂⟩,h₃⟩
  · exact mod_regular h₁ h₂ h₃
  exact mod_three hz h₁ h₂ h₃

theorem test_ok (h : test neg z D g r s = true) : ¬ Represents neg z D g := by
  intro he
  simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨n,hn,hs⟩ := quick_ok h.2
  apply he.no_cert (i:=r) (j:=s) (n:=n)
  refine ⟨Int.isCoprime_iff_nat_coprime.mpr h.1.1,?_,hn,hs⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.1.2

/-- One packed witness has a 52-bit nonnegative first coordinate and
a signed second coordinate shifted into 48 bits. -/
def probe (neg : Bool) (z D : ℕ) (g : Form) (data : ℕ) : ℕ :=
  let r := data % 4503599627370496
  let s := data / 4503599627370496 % 281474976710656
  if test neg z D g r ((s:ℤ)-140737488355328) then
    data / 1267650600228229401496703205376
  else 0

theorem probe_ok {data : ℕ} (h : probe neg z D g data ≠ 0) :
    ¬ Represents neg z D g := by
  simp only [probe] at h
  split at h
  · rename_i he
    exact test_ok he
  contradiction

end SquareSmall.Verify
