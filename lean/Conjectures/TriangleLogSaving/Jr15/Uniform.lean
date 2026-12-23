import Conjectures.TriangleLogSaving.Jr15.Balance
import Conjectures.TriangleLogSaving.Jr15.Five

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (V)

open Filter

def amount (a k : ℕ) : ℤ := match k with
  | 0 => countRow a
  | 1 => countRow a + countRow (up a)
  | _ => countRow a + countRow (up a) + countRow (par a)

def Stable (K u : ℕ) (a b c d : V) (p q r t : ℤ) : Prop :=
  ∀ i j : ℕ, i ≤ K → j ≤ K → Clear a b c d i j → ∀ X Y Z T S : ℝ,
    system4 (shift a (rate ^ i)) (shift b (rate ^ i)) (shift c (rate ^ i))
      (shift d (rate ^ j)) (shift (fixedPart u) (tailValue (initialValue u) terminal K))
      X Y Z T S →
    (p : ℝ)*X + q*Y + r*Z + t*T = (283*(K : ℝ) + ((-2 : ℤ) : ℝ))*S →
    X = 0 ∧ Y = 0 ∧ Z = 0 ∧ T = 0

def Uniform (K : ℕ) : Prop :=
  ∀ u : Fin 492, ∀ a b c d : Fin 2962, ∀ p q r : Fin 3,
    Stable K u (bv a p) (bv b q) (bv c r) (vec d)
      (amount a p) (amount b q) (amount c r) (countRow d)

lemma sufficiently_many : ∃ N, ∀ K, N ≤ K → Uniform K := by
  apply eventually_atTop.mp
  unfold Uniform
  simp only [eventually_all]
  intro u a b c d p q r
  exact eventually_unique _ _ _ _ _ _ _ _ _ _ _ _

lemma dep_le (a : ℕ) : dep a < 3 := by unfold dep; split_ifs <;> omega

lemma specialization {L : Layout} (h : Uniform L.K) (hu : L.u < 492)
    {a b c d p q r : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hp : p ≤ dep a) (hq : q ≤ dep b) (hr : r ≤ dep c) :
    Stable L.K L.u (bv a p) (bv b q) (bv c r) (vec d)
      (amount a p) (amount b q) (amount c r) (countRow d) :=
  h ⟨_,hu⟩ ⟨_,mem_range.mp ha⟩ ⟨_,mem_range.mp hb⟩ ⟨_,mem_range.mp hc⟩ ⟨_,mem_range.mp hd⟩
    ⟨p,hp.trans_lt (dep_le a)⟩ ⟨q,hq.trans_lt (dep_le b)⟩ ⟨r,hr.trans_lt (dep_le c)⟩

lemma exterior_form {L : Layout} (i : ℕ) (hi : i < L.K) {a : Pos} (ha : a ∈ readers L) :
    ∃ j r : ℕ, j ≤ L.K ∧ r ∈ I ∧ r ≠ 4 ∧ (r < 3 → j = i) ∧ a = link j r := by
  obtain ⟨m,r,hm,hr,_,rfl⟩ := reader_rep ha
  by_cases h : r < 3
  · exact ⟨i,r,hi.le,hr,by omega,fun _ => rfl,by simp [link,h]⟩
  by_cases he : r = 4
  · subst r
    exact ⟨m+1,3,hm,parent_valid (by decide),by decide,fun h => (lt_irrefl _ h).elim,rfl⟩
  exact ⟨m,r,hm.le,hr,he,fun h' => (h h').elim,rfl⟩

end TLS09.J15
