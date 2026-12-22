import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace LagBalanced

def project {Q : ℕ} (h : 3 ∣ Q) := ZMod.castHom h (ZMod 3)

def target (n r : ℕ) : ZMod 3 := n - (r : ZMod 3)

lemma target_ne {n r : ℕ} (hr : r < 3) (hne : r ≠ n % 3) :
    target n r ≠ 0 := by
  intro h
  have e : (n : ZMod 3) = (r : ZMod 3) := sub_eq_zero.mp h
  have f : n % 3 = r % 3 := (ZMod.natCast_eq_natCast_iff n r 3).mp e
  exact hne ((f.trans (Nat.mod_eq_of_lt hr)).symm)

lemma step_mod {d Q : ℕ} (h : 3 ∣ Q) (hp : 2^d ≡ 1 [MOD Q]) (a i : ℕ) :
    (2:ZMod 3)^(a+1+d*i) = project h ((2:ZMod Q)^a) * 2 := by
  have e : (2:ZMod 3)^d = 1 := by
    have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hp.of_dvd h)
    simpa using ht
  rw [map_pow,map_ofNat,pow_add,pow_mul,e,one_pow,mul_one,pow_succ]

/-- In the wheel coordinates the exponent is one less than the physical exponent.
Both prime endpoints are assigned the same nonzero projected class. -/
theorem edge_residue {n r Q d : ℕ} (h : 3 ∣ Q) (hp : 2^d ≡ 1 [MOD Q]) (he : Even n)
    (hr : r < 3) (x y : ZMod Q) (a b c i j k e f : ℕ)
    (hxy : x + y + 2^a + 2^b + 2^c = ((n/2:ℕ) : ZMod Q))
    (hx : project h (x - 2^e) = target n r)
    (hy : project h (y - 2^f) = target n r) :
    (2^(a+1+d*i) + 2^(b+1+d*j) + 2^(c+1+d*k) + 2^(e+1) + 2^(f+1)) % 3 = r := by
  have hn : (2:ZMod 3) * ((n/2:ℕ):ZMod 3) = (n:ZMod 3) := by
    have en : 2 * (n/2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun m : ℕ => (m:ZMod 3)) en
  have ht := congrArg (project h) hxy
  rw [map_add,map_add,map_add,map_add,map_natCast] at ht
  rw [map_sub,map_pow,map_ofNat] at hx hy
  unfold target at hx hy
  have e3 : (3:ZMod 3) = 0 := by decide
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hr)
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  push_cast
  rw [step_mod h hp,step_mod h hp,step_mod h hp,pow_succ,pow_succ]
  have ht' : project h (2^a) + project h (2^b) + project h (2^c) =
      ((n/2:ℕ):ZMod 3) - project h x - project h y := by
    rw [← ht]; ring
  calc
    _ = 2 * (project h (2^a) + project h (2^b) + project h (2^c)) +
          2 * (2:ZMod 3)^e + 2 * (2:ZMod 3)^f := by ring
    _ = 2 * ((n/2:ℕ):ZMod 3) - 2 * (project h x - 2^e) -
          2 * (project h y - 2^f) := by rw [ht']; ring
    _ = r + (3:ZMod 3) * ((r:ZMod 3) - n) := by rw [hx,hy,hn]; ring
    _ = _ := by rw [e3,zero_mul,add_zero]

end LagBalanced
