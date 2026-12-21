import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def DLGP : Cell := ⟨1/3,1/2,1⟩

def RGP (_k : Cover) : ℝ := DLGP.mass + DH.mass

lemma R_val (k : Cover) : RGP k = 7/6 := by norm_num [RGP,Cell.mass,DLGP,DH]

lemma mass_posGP (k : Cover) : 0 < RGP k := by norm_num [R_val]

def archGP (_k : Cover) := same DLGP + same DH + cross DLGP DH + reflection DLGP DLGP +
    reflection DLGP DH + reflection DH DLGP + reflection DH DH

lemma arch_val (k : Cover) : archGP k = (13*log 2 + 5*log 5 - 13*Γ)/12 := by
  norm_num [archGP,same,cross,reflection,DLGP,DH,F]
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  simp (disch := norm_num) only [log_div,log_one,h4,h6]
  ring

def overlapGP (_k : Cover) (q : ℝ) := intersection DLGP DLGP q + intersection DH DLGP q +
    intersection DLGP DH q + intersection DH DH q

lemma largeGP {q : ℝ} (k : Cover) (hq : 3 ≤ q) : overlapGP k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1) (hb : 1/3 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/3 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapGP,hz DLGP DLGP,hz DH DLGP,hz DLGP DH,hz DH DH] <;> norm_num [DLGP,DH]

def contactGP (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapGP k (p.val^(i+1) : ℕ))

lemma contact_eqGP (k : Cover) (p : Nat.Primes) :
    contactGP k p = log p.val * (overlapGP k p.val + overlapGP k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapGP k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 3 ≤ p.val ^ (i+1) := by omega
    exact hi (largeGP k (by exact_mod_cast h))
  rw [contactGP,finsum_eq_sum_of_support_subset _ h]; simp


lemma supportGP (k : Cover) : Function.support (contactGP k) ⊆
    (↑({p₂} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hp₂ : p.val ≠ 2 := fun h => hn (by
    have : p = p₂ := Subtype.ext h
    simp [this])
  have hl : 3 ≤ p.val := by have := p.prop.two_le; omega
  have hl' : 3 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqGP,largeGP k (by exact_mod_cast hl),largeGP k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CGP (k : Cover) := ∑ᶠ p, contactGP k p

lemma C_val (k : Cover) : CGP k = 1/3 * log 2 := by
  rw [CGP,finsum_eq_sum_of_support_subset _ (supportGP k),Finset.sum_singleton,contact_eqGP]
  norm_num [p₂,overlapGP,intersection,DLGP,DH]
  ring

lemma total_contactGP (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactGP k v.resPrime) (CGP k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportGP k))

end OrderTriple.Energy

namespace OrderTriple
open Real Energy

def Cover.feeGP (_k : Cover) : ℝ := (17*log 2+5*log 5-13*Γ)/28

lemma fee_eqGP (k : Cover) : (archGP k + CGP k)/(2*RGP k) = k.feeGP := by
  rw [C_val,R_val,arch_val,Cover.feeGP]
  ring

lemma fee_upper (k : Cover) : k.feeGP < -0.413 := by
  unfold Cover.feeGP
  linarith only [gamma_lower,log_two_lt_d9,log_five_lt_d9]

end OrderTriple
end
