import Conjectures.Goldbach.FcxSquareSmall.Solution

/-
SPDX-License-Identifier: Apache-2.0
Uniform coefficient bounds for reduced cubics of both signs.
-/

namespace ShortGrid
open SquareSmall (Form)

structure Initial (neg : Bool) (z D : ℤ) (f : Form) : Prop where
  good : f.good
  hd : f.disc = if neg then -z else z
  ha : f.a = D
  hz : 0 < z
  hD : 0 < D
  hA : f.A ≠ 0
  cop : IsCoprime f.A f.disc
  cpA : IsCoprime D f.A
  cpJ : IsCoprime D f.J
  pow : ∃ k : ℕ, D = z^k ∧ 0 < k
  size : if neg then 0 < f.A ∧ f.A^3 ≤ 2*z*D^2
         else f.J^2 ≤ 2*z*D^2

structure Reduced (neg : Bool) (z : ℤ) (g : Form) : Prop where
  good : g.good
  hd : g.disc = if neg then -z else z
  hn : g.normal
  hA : 3*g.A^2 ≤ 4*z
  ha : if neg then 0 < g.A ∧ 3*g.a^2 ≤ 4*g.A else 27*g.a^4 ≤ 256*z
  content : Nat.gcd (Nat.gcd g.A.natAbs g.B.natAbs) g.C.natAbs = 1
  at3 : 3 ∣ z → 3 ∣ g.a ∧ 3 ∣ g.e

def Represents (neg : Bool) (z D : ℤ) (g : Form) : Prop :=
  ∃ (f : Form) (u v r s : ℤ), Initial neg z D f ∧ (u*s-v*r)^2 = 1 ∧ g = f.move u v r s

namespace Initial
variable {neg : Bool} {z D : ℤ} {f : Form}

lemma active_three (hi : Initial neg z D f) (ht : 3 ∣ z) (u v : ℤ) : 3 ∣ f.F u v := by
  have hd : 3 ∣ f.disc := by rw [hi.hd]; split <;> simp [ht]
  obtain ⟨k,hk,hp⟩ := hi.pow
  have hD : 3 ∣ f.a := by rw [hi.ha,hk]; exact dvd_pow ht hp.ne'
  have hc := hi.cop.symm.of_isCoprime_of_dvd_left hd
  apply (hc.pow_right (n:=3)).dvd_of_dvd_mul_left
  rw [Form.cubic hi.good]
  refine dvd_add (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_right ?_ _)
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)) _

end Initial
end ShortGrid
