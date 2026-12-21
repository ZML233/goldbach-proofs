import Conjectures.Goldbach.FctBalanced.ShortColumns

/-
SPDX-License-Identifier: Apache-2.0
A distinguished rational zero of the cubic.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

variable {neg : Bool} {z k : ℕ} {g : Form}

lemma zero_first (hz : Base neg z) (hg : Reduced neg z g) (ha : g.a = 0)
    (hc : Nat.gcd (3*g.b.natAbs) z = 1) : Excluded neg z g := by
  intro k _ _ hr
  let D : ℤ := ↑(z^k:ℕ)
  have hz' : 2 ≤ (z:ℤ) := by have := hz.1; omega
  have hA : g.A = g.b^2 := by simp [Form.A,ha]
  have h₁ : g.b^2 ≤ (z:ℤ) := by
    have hh := hg.hA
    rw [hA] at hh
    by_contra! hlt
    nlinarith
  have hcp : IsCoprime D (3*g.b^2) := by
    have hb : IsCoprime (z:ℤ) (3*g.b) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_mul,Nat.coprime_comm]
      exact hc
    unfold D
    rw [Nat.cast_pow]
    apply IsCoprime.pow_left
    convert hb.mul_right (hb.of_isCoprime_of_dvd_right (dvd_mul_left _ _)) using 1
    ring
  have hD : (z:ℤ) ≤ D := by
    obtain ⟨f,u,v,r,s,hi,_,_⟩ := hr
    obtain ⟨j,hj,hp⟩ := hi.pow
    unfold D
    rw [hj]
    exact le_self_pow₀ (by omega) hp.ne'
  have hd : 0 < D := by omega
  have ht : 2*(g.b^2)^3 < (z:ℤ)^2 * D^4 := by
    have h₂ := pow_le_pow_left₀ (sq_nonneg g.b) h₁ 3
    have h₃ : (2:ℤ) * z < D^4 := by
      have h₄ : (2:ℤ) * z < (z:ℤ)^4 := by
        have hh : 2 < (z:ℤ)^3 := lt_of_lt_of_le (by decide : (2:ℤ)<2^3)
          (pow_le_pow_left₀ (by norm_num) hz' 3)
        linarith only [mul_lt_mul_of_pos_right hh (show 0 < (z:ℤ) by omega)]
      exact h₄.trans_le (pow_le_pow_left₀ (by omega) hD 4)
    linarith only [h₂,mul_lt_mul_of_pos_left h₃ (by positivity : 0 < (z:ℤ)^2)]
  apply hr.no_cert (i:=1) (j:=0) (n:=D)
  have F₀ : g.F 1 0 = 0 := by simp [Form.F,ha]
  have H₀ : g.H 1 0 = g.b^2 := by simp [Form.H,hA]
  change Cert neg (z:ℤ) D g 1 0 D
  rw [Cert,F₀,H₀,abs_zero]
  refine ⟨⟨1,0,by norm_num⟩,hd.ne,Or.inl ⟨dvd_refl _,dvd_zero _,hcp⟩,?_⟩
  unfold Short
  simp only [abs_of_nonneg (sq_nonneg g.b),ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,ite_self,add_zero]
  linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_pos hd)]

lemma two_odd (hg : Reduced neg z g) (ha : g.a = 0) (hb : g.b = 2) : ¬ 2 ∣ z := by
  intro he
  have hA : g.A = 4 := by norm_num [Form.A,ha,hb]
  have hB : g.B = g.c := by
    have h := hg.good
    rw [Form.good,ha,hb] at h
    omega
  have hd : (2:ℤ) ∣ g.disc := by
    have ha : (2:ℤ) ∣ z := by exact_mod_cast he
    rw [hg.hd]; split <;> simp [ha]
  have hc : (2:ℤ) ∣ g.c := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=2)
    rw [Form.disc,hA,hB] at hd
    omega
  have hC : (2:ℤ) ∣ g.C := by
    rw [Form.C,hb]
    exact dvd_sub (dvd_pow hc (by decide : (2:ℕ) ≠ 0)) (dvd_mul_right _ _)
  have h₁ := hg.content
  rw [hA,hB] at h₁
  have h₂ : 2 ∣ Nat.gcd (Nat.gcd (4:ℤ).natAbs g.c.natAbs) g.C.natAbs :=
    Nat.dvd_gcd (Nat.dvd_gcd (by decide) (Int.natCast_dvd.mp hc)) (Int.natCast_dvd.mp hC)
  rw [h₁] at h₂
  contradiction

def zeroCap (neg : Bool) (b : ℕ) :=
  if b ≤ 2 then (if neg then 9246 else 100) else cap neg

lemma zero_cap (hz : Base neg z) (hg : Reduced neg z g)
    (ha : g.a = 0) (hb : 0 < g.b) (hc : Nat.gcd (3*g.b.natAbs) z ≠ 1) :
    z ≤ zeroCap neg g.b.natAbs := by
  unfold zeroCap
  split
  · rename_i h₂
    have h₃ : 3 ∣ z := by
      by_contra h
      have hh := Nat.prime_three.coprime_iff_not_dvd.mpr h
      apply hc
      apply Nat.Coprime.gcd_eq_one
      apply hh.mul_left
      rcases show g.b = 1 ∨ g.b = 2 by omega with h₁|h₁
      · simp [h₁]
      rw [h₁]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (two_odd hg ha h₁)
    apply hz.2.2.trans
    unfold allowance
    rw [beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h₃),ite_eq_left rfl]
    split_ifs <;> decide
  exact hz.le

def lastZero (neg : Bool) (b : ℕ) := zeroCap neg b / b^3 + b + 1

lemma zero_e (hz : Base neg z) (hg : Reduced neg z g) (ha : g.a = 0)
    (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b)
    (hn : Nat.gcd (3*g.b.natAbs) z ≠ 1) :
    0 ≤ flip neg g.e ∧ flip neg g.e < (lastZero neg g.b.natAbs : ℤ) := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : 4*g.disc = 4*g.b^3*g.e - 3*g.b^2*g.c^2 := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  rw [hg.hd] at hd
  have h₁ : 3*g.b^4 ≤ 4*(z:ℤ) := by
    have h := hg.hA
    simp [Form.A,ha] at h
    linarith only [h]
  have h₂ : g.b^2*g.c^2 ≤ g.b^4 := by
    rw [show g.b^4=g.b^2*g.b^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hbc 2) (sq_nonneg _)
  have h₃ : (z:ℤ) ≤ zeroCap neg g.b.natAbs := by exact_mod_cast zero_cap hz hg ha hb hn
  have h₄ : 0 ≤ g.b^2*g.c^2 := by positivity
  have hz' := hz.1
  constructor
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hb 3)
    unfold flip
    split_ifs at hd ⊢ <;> linarith only [hd,h₁,h₂,h₄,sq_nonneg (g.b^2)]
  rw [lastZero,Nat.cast_add,Nat.cast_add,Nat.cast_one,Int.lt_add_one_iff,
    Int.natCast_ediv,Nat.cast_pow,Int.natCast_natAbs,abs_of_pos hb,← sub_le_iff_le_add,
    Int.le_ediv_iff_mul_le (pow_pos hb 3)]
  unfold flip
  split_ifs at hd ⊢ <;> linarith only [hd,h₂,h₃,h₄,sq_nonneg (g.b^2)]

end ShortGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
Remaining singular leading columns of the binary cubics.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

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

def maxB (neg : Bool) : ℕ := if neg then 27 else 7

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

end ShortGrid.Verify
