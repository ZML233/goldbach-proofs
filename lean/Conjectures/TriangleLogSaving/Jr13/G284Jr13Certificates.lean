import Conjectures.TriangleLogSaving.Jr13.G278Jr13Geometry

namespace JR13
open Finset
open Puncture (fits)

def priv : Finset ℕ := I \ range 5

lemma private_iff {r : ℕ} : r ∈ priv ↔ r ∈ I ∧ 5 ≤ r := by
  simp [priv,mem_sdiff,mem_range,I,Nat.not_lt]

def Clash (B A : Finset ℕ) (e : ℕ) : Prop :=
  ∃ r ∈ priv, r ≠ e ∧ ∃ s ∈ priv, s ≠ e ∧
    (R r ∩ A).card = 1 ∧ (R s ∩ A).card = 1 ∧ Disjoint (R r ∩ B) (R s ∩ B)

def Single (x y e r : ℕ) : Prop :=
  r ∈ I ∧ r ≠ e ∧ (R r ∩ {x,y}).card = 1

structure PairCert (x y e : ℕ) : Prop where
  localize : ∃ r, Single x y e r ∧ 5 ≤ r ∧
    ∃ s, Single x y e s ∧ 5 ≤ s ∧ Disjoint (R r) (R s)
  restrict : ∀ z ∈ D, (∀ r, Single x y e r → ∀ s, Single x y e s →
    fits z (R r) (R s)) → z ∈ ({x,y} : Finset ℕ)

class DisjointCertificates : Prop where
  empty_reader : ∀ {p q : ℕ}, p < 140 → q < 140 → ∀ e : ℕ,
    ∃ r, 5 ≤ r ∧ r < 140 ∧ r ≠ e ∧ Disjoint (R r) (R p ∪ R q)
  boxed : ∀ {p q : ℕ}, p < 140 → q < 140 → ∀ {A : Finset ℕ},
    A ⊆ R p ∪ R q → 1 < A.card → ∀ e : ℕ,
    (∀ x ∈ A, ∀ r ∈ priv, R r ∩ (R p ∪ R q) = {x} → r = e) →
      Clash (R p ∪ R q) A e
  pair : ∀ {p x y : ℕ}, p < 140 → x ∈ R p → y ∈ R p → x ≠ y →
    ∀ e : ℕ, PairCert x y e

end JR13
