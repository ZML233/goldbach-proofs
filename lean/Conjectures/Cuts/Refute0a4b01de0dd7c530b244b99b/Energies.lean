import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
The three spectral bands and their exact constants.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Mass, archimedean contribution and prime overlaps of the three-cell profile.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LPN : Cell := ⟨1/5,5/18,1⟩
def MPN : Cell := ⟨5/18,7/10,2⟩
def HPN : Cell := ⟨7/10,1,1⟩

def RPN (_k : Cover) : ℝ := LPN.mass + MPN.mass + HPN.mass

lemma R_valPN (k : Cover) : RPN k = 11/9 := by norm_num [RPN,Cell.mass,LPN,MPN,HPN]

lemma mass_posPN (k : Cover) : 0 < RPN k := by norm_num [R_valPN]

def archPN (_k : Cover) := same LPN + same MPN + same HPN + cross LPN MPN +
    cross LPN HPN + cross MPN HPN +
    reflection LPN LPN + reflection LPN MPN + reflection LPN HPN +
    reflection MPN LPN + reflection MPN MPN + reflection MPN HPN +
    reflection HPN LPN + reflection HPN MPN + reflection HPN HPN

def overlapPN (_k : Cover) (q : ℝ) :=
    intersection LPN LPN q + intersection LPN MPN q + intersection LPN HPN q +
    intersection MPN LPN q + intersection MPN MPN q + intersection MPN HPN q +
    intersection HPN LPN q + intersection HPN MPN q + intersection HPN HPN q

lemma largePN {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlapPN k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1) (hb : 1/5 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/5 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapPN,hz LPN LPN,hz LPN MPN,hz LPN HPN,hz MPN LPN,hz MPN MPN,hz MPN HPN,hz HPN LPN,hz HPN MPN,hz HPN HPN] <;>
    norm_num [LPN,MPN,HPN]

def contactPN (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapPN k (p.val^(i+1) : ℕ))

lemma contact_eqPN (k : Cover) (p : Nat.Primes) :
    contactPN k p = log p.val * (overlapPN k p.val + overlapPN k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapPN k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 5 ≤ p.val ^ (i+1) := by omega
    exact hi (largePN k (by exact_mod_cast h))
  rw [contactPN,finsum_eq_sum_of_support_subset _ h]; simp

lemma supportPN (k : Cover) : Function.support (contactPN k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqPN,largePN k (by exact_mod_cast hl),largePN k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CPN (k : Cover) := ∑ᶠ p, contactPN k p

lemma total_contactPN (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactPN k v.resPrime) (CPN k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportPN k))

end OrderTriple.Energy

/-
The scaled profile has integer frequency endpoints 35, 50, 126, 175.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LPS : Cell := ⟨1/175,1/126,1⟩
def MPS : Cell := ⟨1/126,1/50,2⟩
def HPS : Cell := ⟨1/50,1/35,1⟩

def RPS (_k : Cover) : ℝ := LPS.mass + MPS.mass + HPS.mass

lemma R_valPS (k : Cover) : RPS k = 11/315 := by norm_num [RPS,Cell.mass,LPS,MPS,HPS]

lemma mass_posPS (k : Cover) : 0 < RPS k := by norm_num [R_valPS]

def archPS (_k : Cover) := same LPS + same MPS + same HPS + cross LPS MPS +
    cross LPS HPS + cross MPS HPS +
    reflection LPS LPS + reflection LPS MPS + reflection LPS HPS +
    reflection MPS LPS + reflection MPS MPS + reflection MPS HPS +
    reflection HPS LPS + reflection HPS MPS + reflection HPS HPS

def overlapPS (_k : Cover) (q : ℝ) :=
    intersection LPS LPS q + intersection LPS MPS q + intersection LPS HPS q +
    intersection MPS LPS q + intersection MPS MPS q + intersection MPS HPS q +
    intersection HPS LPS q + intersection HPS MPS q + intersection HPS HPS q

lemma largePS {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlapPS k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1/35) (hb : 1/175 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/175 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapPS,hz LPS LPS,hz LPS MPS,hz LPS HPS,hz MPS LPS,hz MPS MPS,hz MPS HPS,hz HPS LPS,hz HPS MPS,hz HPS HPS] <;>
    norm_num [LPS,MPS,HPS]

def contactPS (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapPS k (p.val^(i+1) : ℕ))

lemma contact_eqPS (k : Cover) (p : Nat.Primes) :
    contactPS k p = log p.val * (overlapPS k p.val + overlapPS k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapPS k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 5 ≤ p.val ^ (i+1) := by omega
    exact hi (largePS k (by exact_mod_cast h))
  rw [contactPS,finsum_eq_sum_of_support_subset _ h]; simp

lemma supportPS (k : Cover) : Function.support (contactPS k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqPS,largePS k (by exact_mod_cast hl),largePS k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CPS (k : Cover) := ∑ᶠ p, contactPS k p

lemma total_contactPS (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactPS k v.resPrime) (CPS k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportPS k))

end OrderTriple.Energy

/-
Evaluating the two contributions to the fee.
-/
noncomputable section
namespace OrderTriple.Energy
open Real

lemma C_valPN (k : Cover) : CPN k = (143/180)*log 2 + (2/9)*log 3 := by
  rw [CPN,finsum_eq_sum_of_support_subset _ (supportPN k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqPN,contact_eqPN]
  norm_num [p₂,p₃,overlapPN,intersection,LPN,MPN,HPN]
  ring

lemma arch_valPN (k : Cover) : archPN k = (-31/30)*Γ + (-179/90)*log 2 + (41/20)*log 3 + (-29/36)*log 5 + (259/180)*log 7 + (-22/45)*log 11 + (-13/36)*log 13 + (17/20)*log 17 + (-19/90)*log 19 + (-23/36)*log 23 + (43/180)*log 43 := by
  norm_num [archPN,same,cross,reflection,LPN,MPN,HPN,F]
  have h15 : log 15 = log 3+log 5 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h45 : log 45 = log 3+log 15 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h90 : log 90 = log 2+log 45 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h9 : log 9 = log 3+log 3 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h18 : log 18 = log 2+log 9 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h10 : log 10 = log 2+log 5 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h22 : log 22 = log 2+log 11 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h44 : log 44 = log 2+log 22 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h6 : log 6 = log 2+log 3 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h6,h9,h10,h15,h18,h22,h44,h45,h90]
  ring

end OrderTriple.Energy

namespace OrderTriple
open Real Energy

def Cover.feePN (k : Cover) := (archPN k + CPN k)/(2*RPN k)

lemma fee_eqPN (k : Cover) : (archPN k + CPN k)/(2*RPN k) = k.feePN := rfl

end OrderTriple
end

/-
Rational enclosures for the logarithms in the fee.
-/
noncomputable section
namespace OrderTriple
open Real Energy

lemma lxPN7 : 1945910148/1000000000 ≤ log 7 ∧ log 7 ≤ 1945910151/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 7 1 1945910148 1945910151 (by decide) (by decide +kernel)

lemma lxPN11 : 2397895271/1000000000 ≤ log 11 ∧ log 11 ≤ 2397895274/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 11 1 2397895271 2397895274 (by decide) (by decide +kernel)

lemma lxPN13 : 2564949356/1000000000 ≤ log 13 ∧ log 13 ≤ 2564949359/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 13 1 2564949356 2564949359 (by decide) (by decide +kernel)

lemma lxPN17 : 2833213343/1000000000 ≤ log 17 ∧ log 17 ≤ 2833213346/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 17 1 2833213343 2833213346 (by decide) (by decide +kernel)

lemma lxPN19 : 2944438978/1000000000 ≤ log 19 ∧ log 19 ≤ 2944438981/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 19 1 2944438978 2944438981 (by decide) (by decide +kernel)

lemma lxPN23 : 3135494214/1000000000 ≤ log 23 ∧ log 23 ≤ 3135494217/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 23 1 3135494214 3135494217 (by decide) (by decide +kernel)

lemma lxPN43 : 3761200114/1000000000 ≤ log 43 ∧ log 43 ≤ 3761200117/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 43 1 3761200114 3761200117 (by decide) (by decide +kernel)

lemma fee_upperPN (k : Cover) : k.feePN < -0.3028927 := by
  rw [Cover.feePN,arch_valPN,C_valPN,R_valPN,div_lt_iff₀ (by norm_num)]
  linarith only [gamma_lower,log_two_gt_d9,log_three_lt_d9,log_five_gt_d9,
    lxPN7.2,lxPN11.1,lxPN13.1,lxPN17.2,lxPN19.1,lxPN23.1,lxPN43.2]

end OrderTriple
end

/-
The change of scale cancels in the normalized inequality.
-/
noncomputable section
namespace OrderTriple.Energy
open Real

lemma C_valPS (k : Cover) : CPS k = CPN k / 35 := by
  rw [C_valPN]
  rw [CPS,finsum_eq_sum_of_support_subset _ (supportPS k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqPS,contact_eqPS]
  norm_num [p₂,p₃,overlapPS,intersection,LPS,MPS,HPS]
  ring

lemma arch_valPS (k : Cover) : archPS k = archPN k / 35 := by
  rw [arch_valPN]
  norm_num [archPS,same,cross,reflection,LPS,MPS,HPS,F]
  have h25 : log 25 = log 5+log 5 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h75 : log 75 = log 3+log 25 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h225 : log 225 = log 3+log 75 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h450 : log 450 = log 2+log 225 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h35 : log 35 = log 5+log 7 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h175 : log 175 = log 5+log 35 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h21 : log 21 = log 3+log 7 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h63 : log 63 = log 3+log 21 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h126 : log 126 = log 2+log 63 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h350 : log 350 = log 2+log 175 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h525 : log 525 = log 3+log 175 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h1575 : log 1575 = log 3+log 525 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h3150 : log 3150 = log 2+log 1575 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h70 : log 70 = log 2+log 35 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h50 : log 50 = log 2+log 25 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h105 : log 105 = log 3+log 35 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h315 : log 315 = log 3+log 105 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h630 : log 630 = log 2+log 315 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h9 : log 9 = log 3+log 3 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h22 : log 22 = log 2+log 11 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h44 : log 44 = log 2+log 22 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h6 : log 6 = log 2+log 3 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h6,h9,h21,h22,h25,h35,h44,h50,h63,h70,h75,h105,h126,h175,h225,h315,h350,h450,h525,h630,h1575,h3150]
  ring

end OrderTriple.Energy
namespace OrderTriple
open Energy

lemma fee_eqPS (k : Cover) : (archPS k + CPS k)/(2*RPS k) = k.feePN := by
  rw [Cover.feePN,arch_valPS,C_valPS,R_valPS,R_valPN]
  ring

end OrderTriple
end
