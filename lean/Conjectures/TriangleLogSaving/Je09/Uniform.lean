import Conjectures.TriangleLogSaving.Je09.Balance
import Conjectures.TriangleLogSaving.Je09.Five

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS09
open Finset
open Puncture (V)

open Filter

def amount (r : ℕ) (u : Bool) := if u then countRow r + countRow (par r) else countRow r

def Stable (K u v : ℕ) (a b c d : V) (p q r t : ℤ) : Prop :=
  ∀ i j : ℕ, i ≤ K → j ≤ K → Clear a b c d i j → ∀ X Y Z T S : ℝ,
    system4 (shift a (rate ^ i)) (shift b (rate ^ i)) (shift c (rate ^ i))
      (shift d (rate ^ j)) (shift (fixedPart u v) (tailValue (initialValue u v) terminal K))
      X Y Z T S →
    (p : ℝ)*X + q*Y + r*Z + t*T = (136*(K : ℝ)-2)*S →
    X = 0 ∧ Y = 0 ∧ Z = 0 ∧ T = 0

def Uniform (K : ℕ) : Prop :=
  ∀ u : Fin 560, ∀ v : Fin 1120, ∀ a b c d : Fin 1131, ∀ p q r : Bool,
    Stable K u v (bv a p) (bv b q) (bv c r) (vec d)
      (amount a p) (amount b q) (amount c r) (countRow d)

lemma sufficiently_many : ∃ N, ∀ K, N ≤ K → Uniform K := by
  apply eventually_atTop.mp
  unfold Uniform
  simp only [eventually_all]
  intro u v a b c d p q r
  exact eventually_unique _ _ _ _ _ _ _ _ _ _ _

lemma specialization {L : Layout} (h : Uniform L.K)
    (hu : L.u < 560) (hv : L.v < 1120)
    {a b c d : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (p q r : Bool) :
    Stable L.K L.u L.v (bv a p) (bv b q) (bv c r) (vec d)
      (amount a p) (amount b q) (amount c r) (countRow d) :=
  h ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,mem_range.mp ha⟩ ⟨_,mem_range.mp hb⟩
    ⟨_,mem_range.mp hc⟩ ⟨_,mem_range.mp hd⟩ p q r

lemma exterior_form {L : Layout} (i : ℕ) (hi : i < L.K)
    {a : Pos} (ha : a ∈ readers L) :
    ∃ j r : ℕ, j ≤ L.K ∧ r ∈ I ∧ r ≠ 4 ∧ (r < 3 → j = i) ∧ a = link j r := by
  obtain ⟨m,r,hm,hr,_,rfl⟩ := reader_rep ha
  by_cases h : r < 3
  · exact ⟨i,r,hi.le,hr,by omega,fun _ => rfl,by simp [link,h]⟩
  by_cases he : r = 4
  · subst r
    exact ⟨m+1,3,hm,parent_valid (by decide),by decide,fun h => (lt_irrefl _ h).elim,rfl⟩
  exact ⟨m,r,hm.le,hr,he,fun h' => (h h').elim,rfl⟩

lemma exterior_clear {i j a b c d : ℕ} {u v w : Bool}
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c)
    (ha : tcheck a b c = true) (he : d ∈ I) (ho : d ≠ 4)
    (hg : d < 3 → j = i) (hx : link j d ∉ ({link i a,link i b,link i c} : Finset Pos)) :
    Clear (bv a u) (bv b v) (bv c w) (vec d) i j := by
  have hn {s : ℕ} (h : link j d = link i s) : Avoid a b c s := by
    rw [h] at hx
    simp only [Avoid,mem_insert,mem_singleton,(link_inj i).eq_iff] at hx ⊢
    exact ⟨fun e => hx (.inl e),fun e => hx (.inr (.inl e)),fun e => hx (.inr (.inr e))⟩
  apply clear_cert hu hv hw ha he ho hg
  · intro e
    exact hn (by rw [e])
  · intro h e
    apply hn
    rw [h,e]
    rfl

end TLS09
