import Conjectures.Goldbach.FcxSquareSmall.Split

/-
SPDX-License-Identifier: Apache-2.0
Remaining singular leading columns of the binary cubics.
-/

namespace SquareSmall.Verify

def zeroEntry (neg : Bool) (b c i : ℕ) : Raw :=
  ⟨0,b,c,0,if neg then 0 else i,if neg then i else 0⟩


def zeroZ (neg : Bool) (b c i : ℕ) : ℕ :=
  let u := Nat.mul (Nat.pow b 3) i
  let v := Nat.mul 3 (Nat.pow (Nat.div (Nat.mul b c) 2) 2)
  if neg then Nat.add u v else Nat.sub u v

def zeroTest (neg : Bool) (b c i data : ℕ) : ℕ :=
  let z := zeroZ neg b c i
  if Nat.beq (Nat.gcd (Nat.mul 3 b) z) 1 || decide (Nat.mul 4 z < Nat.mul 3 (Nat.pow b 4)) ||
      !(Fast.safeBase neg z) then data
  else Fast.check neg (zeroEntry neg b c i) data

def maxB (neg : Bool) : ℕ := if neg then 27 else 14

def ZeroSpan (neg : Bool) (b c l u : ℕ) :=
  ∀ (z : ℕ) (g : Form), Base neg z → Reduced neg z g →
    g.a = 0 → g.b = b → g.c = c → 0 < b → c ≤ b →
    Nat.gcd (3*b) z ≠ 1 →
    (l:ℤ) ≤ flip neg g.e → flip neg g.e < (u:ℤ) → Excluded neg z g

def ZeroPair (neg : Bool) (b c : ℕ) := ZeroSpan neg b c 0 (lastZero neg b)
def ZeroRow (neg : Bool) (b : ℕ) := Cover (ZeroPair neg b) 0 (b+1)
def AllZero (neg : Bool) := Cover (ZeroRow neg) 1 (maxB neg + 1)

def zeroScan (neg : Bool) (b c l u data : ℕ) :=
  sweep (u-l) (fun i => zeroTest neg b c (l+i)) data

variable {neg : Bool} {z b c l m u i data : ℕ} {g : Form}

private lemma zero_size (hg : Reduced neg z g) (ha : g.a = 0) (hb : g.b = b) :
    3*b^4 ≤ 4*z := by
  have h := hg.hA
  rw [Form.A,ha,hb] at h
  have : 3*(b:ℤ)^4 ≤ 4*z := by linarith only [h]
  exact_mod_cast this


private lemma zeroZ_eq (hg : Reduced neg z g) (ha : g.a = 0) (hb : g.b = b)
    (hc : g.c = c) (he : flip neg g.e = (i:ℤ)) : zeroZ neg b c i = z := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : g.disc = g.b^3*g.e-3*g.B^2 := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  have hv : ((b*c / 2:ℕ):ℤ) = g.B := by
    rw [Int.natCast_ediv,Nat.cast_mul,Nat.cast_ofNat,← hb,← hc,← hB]
    omega
  rw [hg.hd,hb] at hd
  cases neg
  · change b^3*i-3*(b*c/2)^2 = z
    change g.e = i at he
    change (z:ℤ) = _ at hd
    have h : b^3*i = z+3*(b*c/2)^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [he,← show (b:ℤ)*c/2 = g.B by simpa using hv] at hd
      linarith only [hd]
    omega
  change b^3*i+3*(b*c/2)^2 = z
  change -g.e = i at he
  change -(z:ℤ) = _ at hd
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,hv,← he,Nat.cast_ofNat]
  linarith only [hd]

theorem zeroTest_ok (hz : Base neg z) (hg : Reduced neg z g) (ha : g.a = 0)
    (hb : g.b = b) (hc : g.c = c) (he : flip neg g.e = (i:ℤ)) (_hp : 0 < b)
    (h₁ : Nat.gcd (3*b) z ≠ 1) (h : zeroTest neg b c i data ≠ 0) : Excluded neg z g := by
  have hm : (zeroEntry neg b c i).Fits g := by
    refine ⟨ha,hb,?_,?_,hg.good⟩
    · simp [zeroEntry,hc]
    cases neg <;> simp [zeroEntry,flip] at he ⊢ <;> omega

  have h₂ : ¬ 4*z < 3*b^4 := not_lt.mpr (zero_size hg ha hb)
  let Z := zeroZ neg b c i
  change (if Nat.gcd (3*b) Z == 1 || decide (4*Z < 3*b^4) || !safeBase neg Z
    then data else Fast.check neg (zeroEntry neg b c i) data) ≠ 0 at h
  have ht : Z = z := zeroZ_eq hg ha hb hc he
  simp [ht,h₁,h₂,safeBase_ok hz] at h
  exact Fast.sound h hm hz hg

theorem zeroScan_ok (data : ℕ) (h : zeroScan neg b c l u data = 1) : ZeroSpan neg b c l u := by
  intro z g hz hg ha hb hc hp _ hn hl hu
  have h₁ : zeroScan neg b c l u data ≠ 0 := h.symm ▸ one_ne_zero
  let j := (flip neg g.e).toNat - l
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 j (by unfold j; omega)
  exact zeroTest_ok hz hg ha hb hc (by unfold j; omega) hp hn hd

theorem appendZero (h₁ : ZeroSpan neg b c l m) (h₂ : ZeroSpan neg b c m u) :
    ZeroSpan neg b c l u := by
  intro z g hz hg ha hb hc hp hbc hn hl hu
  rcases lt_or_ge (flip neg g.e) (m:ℤ) with h|h
  · exact h₁ z g hz hg ha hb hc hp hbc hn hl h
  exact h₂ z g hz hg ha hb hc hp hbc hn h hu

theorem finishZero (h : ZeroSpan neg b c 0 u) (hu : u = lastZero neg b) : ZeroPair neg b c := by
  rwa [hu] at h

theorem AllZero.elim (h : AllZero neg) (hz : Base neg z) (hg : Reduced neg z g)
    (ha : g.a = 0) (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b) : Excluded neg z g := by
  by_cases hn : Nat.gcd (3*g.b.natAbs) z = 1
  · exact zero_first hz hg ha hn
  have hmax : g.b.natAbs < maxB neg + 1 := by
    have hh := (A_range hz hg).2
    simp only [Form.A,ha,zero_mul,sub_zero] at hh
    by_contra! hu
    have h₁ := pow_le_pow_left₀ (show (0:ℤ) ≤ maxB neg + 1 by positivity)
      (show (maxB neg:ℤ)+1 ≤ g.b by omega) 2
    cases neg <;> norm_num [maxB,maxA] at hh h₁ <;> omega
  obtain ⟨hl,hu⟩ := zero_e hz hg ha hb hc hbc hn
  exact h g.b.natAbs (by omega) hmax g.c.natAbs (by omega) (by omega) z g hz hg ha
    (by omega) (by omega) (by omega) (by omega) hn hl hu

theorem clear_all (h : Complete neg) (h₀ : AllZero neg) (g : Form) : Clear neg g := by
  intro z hz hg
  rcases hg.hn with ⟨ha,hb,hab⟩|⟨ha,hb,hc,hbc⟩
  · exact h.elim hz hg ha hb hab
  exact h₀.elim hz hg ha hb hc hbc

end SquareSmall.Verify
