import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Factorization
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ATDone
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AIDone
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AMDone

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Conclusion for blocks of at most eighteen consecutive factors.
-/
namespace Neighbours.Sieve
open Check Finset

lemma sequence_eq (a k : ℕ) : sequence a k = blockProduct a k := by
  induction k with
  | zero => simp [sequence,blockProduct]
  | succ k ih =>
    rw [sequence,ih,blockProduct,blockProduct,prod_range_succ]
    rfl

lemma shortCertificate : Scans :=
  ⟨TOne,TBase,TTwo,TThree,TSix,TEvenA,TEvenB,TEvenC,TEvenD,TOddA,TOddB⟩

theorem Run.long {a k : ℕ} (h : Run a k) : 19 ≤ k := by
  have ha := h.pos
  have hk := h.len
  by_contra! hs
  by_cases hb : 12000 < a
  · exact h.short shortCertificate hb (by omega)
  have hh := directAll a ha (by omega)
  have ht := allBelow_ok hh (show k-3 < 16 by omega)
  change trial (sequence a (k-3+3)) = true at ht
  rw [Nat.sub_add_cancel hk,sequence_eq] at ht
  exact trial_ok (blockPos ha k) h.full ht

end Neighbours.Sieve

/-
Lower bounds on size for the uniform spectral comparison.
-/
namespace Neighbours.Sieve
open Check
variable {a k : ℕ}

lemma Run.initial (h : Run a k) : 2^19 ≤ a := by
  by_contra! ha
  have hk := h.long
  have hx := h.above
  have hl : 344 ≤ a := by
    have := Nat.sub_add_cancel (show 1 ≤ k by omega)
    nlinarith
  obtain ⟨w,p,hw,hw',hp,hd,hp'⟩ := allInitial a hl (by omega)
  have he : a+(w-a)=w := by omega
  have hc : k ≤ p := by
    by_contra! hh
    have := Nat.sub_add_cancel (show 1 ≤ k by omega)
    nlinarith
  have hv := h.force (i:=w-a) (by omega) hp (by omega) (by omega) (by rwa [he])
  rw [he] at hv
  have := Nat.le_of_dvd (by omega : 0 < w) hv
  exact (not_le.mpr hp') (by rwa [sq] at this)

lemma Run.privateTerms (h : Run a k) (hk : k ≤ 28) (i : ℕ) (hi : 11 ≤ i) (hi' : i ≤ 16) :
    SmoothSimple 30030 (a+i) := by
  intro p hp hd
  have hh := h.long
  rcases le_or_gt p 16 with he|he
  · exact .inl ((through_sixteen.iff p hp).mpr he)
  exact .inr (h.force (by omega) hp (by omega) (by omega) hd)

lemma Run.noTerm (h : Run a k) (hk : k ≤ 28) (i : ℕ) (hi : 11 ≤ i) (hi' : i ≤ 16) :
    midTerm (a+i) ≠ true := by
  have ha := h.pos
  have hp := (h.privateTerms hk i hi hi').padded (by omega) (by decide)
  exact trial_ok (x:=30030^2*(a+i)) (by positivity) hp

lemma Run.noMidTest (h : Run a k) (hk : k ≤ 28) (ht : midTest (a+13) = true) : False := by
  have ha := h.initial
  change (Nat.ble (a+13) 524288 || midTerm (a+13-1) || midTerm (a+13+1) ||
    midTerm (a+13-2) || midTerm (a+13+2) || midTerm (a+13+3)) = true at ht
  simp only [Bool.or_eq_true,show a+13-1=a+12 by omega, show a+13-2=a+11 by omega,
    show a+13+1=a+14 by omega, show a+13+2=a+15 by omega, show a+13+3=a+16 by omega] at ht
  rcases ht with ((((h₀|h₁)|h₂)|h₃)|h₄)|h₅
  · have := Nat.le_of_ble_eq_true h₀
    omega
  · exact h.noTerm hk _ (by decide) (by decide) h₁
  · exact h.noTerm hk _ (by decide) (by decide) h₂
  · exact h.noTerm hk _ (by decide) (by decide) h₃
  · exact h.noTerm hk _ (by decide) (by decide) h₄
  exact h.noTerm hk _ (by decide) (by decide) h₅

end Neighbours.Sieve

/-
Enumeration of the possible products of simple primes.
-/
namespace Neighbours.Sieve
open Check

def smallParts : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 35, 39, 42, 55, 65, 66, 70, 77, 78, 91, 105, 110, 130, 143, 154, 165, 182, 195, 210, 231, 273, 286, 330, 385, 390, 429, 455, 462, 546, 715, 770, 858, 910, 1001, 1155, 1365, 1430, 2002, 2145, 2310, 2730, 3003, 4290, 5005, 6006, 10010, 15015, 30030]

def matched (d : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod 30030 d) 0) (smallParts.contains d) true

lemma scanDivisors :
    allBelow (fun i => allBelow (fun j => matched (Nat.add (Nat.mul i 256) j)) 256)
      118 = true := by decide +kernel

lemma ungrid {m n i j : ℕ} {f : ℕ → Bool}
    (h : allBelow (fun i => allBelow (fun j => f (Nat.add (Nat.mul i n) j)) n) m = true)
    (hi : i < m) (hj : j < n) : f (i*n+j) = true := by
  have h₁ := allBelow_ok h hi
  exact allBelow_ok (f:=fun j => f (Nat.add (Nat.mul i n) j)) h₁ hj

lemma divisor_mem {d : ℕ} (h : d ∣ 30030) : d ∈ smallParts := by
  have hl : d < 30031 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)
  have ha : d/256 < 118 := by omega
  have hb : d % 256 < 256 := by omega
  have hc : d/256*256+d % 256=d := by omega
  have he := ungrid (f:=matched) scanDivisors ha hb
  have hm : Nat.mod 30030 d = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [hc,matched,hm,show Nat.beq 0 0 = true from rfl,Bool.cond_true] at he
  exact List.contains_iff_mem.mp he

def Covered (v : List ℕ) : Prop := ∀ d ∈ v, Sweep midTest d (2^30) 1 1

lemma Covered.cons {d : ℕ} {v : List ℕ} (h : Sweep midTest d (2^30) 1 1) (g : Covered v) :
    Covered (d::v) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|he
  · exact h
  exact g _ he

lemma Covered.empty : Covered [] := by simp [Covered]

lemma midParts : Covered smallParts :=
  (Covered.cons MidD1
  (Covered.cons MidD2
  (Covered.cons MidD3
  (Covered.cons MidD5
  (Covered.cons MidD6
  (Covered.cons MidD7
  (Covered.cons MidD10
  (Covered.cons MidD11
  (Covered.cons MidD13
  (Covered.cons MidD14
  (Covered.cons MidD15
  (Covered.cons MidD21
  (Covered.cons MidD22
  (Covered.cons MidD26
  (Covered.cons MidD30
  (Covered.cons MidD33
  (Covered.cons MidD35
  (Covered.cons MidD39
  (Covered.cons MidD42
  (Covered.cons MidD55
  (Covered.cons MidD65
  (Covered.cons MidD66
  (Covered.cons MidD70
  (Covered.cons MidD77
  (Covered.cons MidD78
  (Covered.cons MidD91
  (Covered.cons MidD105
  (Covered.cons MidD110
  (Covered.cons MidD130
  (Covered.cons MidD143
  (Covered.cons MidD154
  (Covered.cons MidD165
  (Covered.cons MidD182
  (Covered.cons MidD195
  (Covered.cons MidD210
  (Covered.cons MidD231
  (Covered.cons MidD273
  (Covered.cons MidD286
  (Covered.cons MidD330
  (Covered.cons MidD385
  (Covered.cons MidD390
  (Covered.cons MidD429
  (Covered.cons MidD455
  (Covered.cons MidD462
  (Covered.cons MidD546
  (Covered.cons MidD715
  (Covered.cons MidD770
  (Covered.cons MidD858
  (Covered.cons MidD910
  (Covered.cons MidD1001
  (Covered.cons MidD1155
  (Covered.cons MidD1365
  (Covered.cons MidD1430
  (Covered.cons MidD2002
  (Covered.cons MidD2145
  (Covered.cons MidD2310
  (Covered.cons MidD2730
  (Covered.cons MidD3003
  (Covered.cons MidD4290
  (Covered.cons MidD5005
  (Covered.cons MidD6006
  (Covered.cons MidD10010
  (Covered.cons MidD15015
  (Covered.cons MidD30030 Covered.empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Neighbours.Sieve

/-
Size thresholds used in the analytic argument.
-/
namespace Neighbours.Sieve

variable {a k : ℕ}

theorem Run.large (h : Run a k) (hk : k ≤ 28) : 2^30 ≤ a+(k-1) := by
  have hi := h.long
  by_contra! hh
  have hn : 0 < a+13 := by omega
  have hm : a+13 < 2^30 := by omega
  have hv := (h.privateTerms hk 13 (by decide) (by decide)).dvd hn (by decide)
  obtain ⟨u,x,hu,hx,he⟩ := simpleFactors hn
  have hs := midParts _ (divisor_mem hv)
  apply h.noMidTest hk
  rw [he] at hm ⊢
  exact hs u x hu hx hm (hit_one _)

end Neighbours.Sieve
