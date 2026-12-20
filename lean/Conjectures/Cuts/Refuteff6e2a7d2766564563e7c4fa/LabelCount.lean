import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Splice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cost of repeated labels. The hypotheses count occurrences, regardless
of the number of distinct primes. The bound on distinct primes follows by
partitioning the inner occurrences into fibers. -/

namespace GN06.Segments

open GN06.Obstruction

variable {b G m j k K k₀ n : ℕ} {P : Layout} {S : Segment} {B : Block n}

/-- Grid incidences and the remaining connections may be counted
separately. Each inner label occurs at least b times. -/
structure Ledger (P : Layout) (b G m : ℕ) where
  inner : Finset (ℕ × ℕ)
  ordinary : Finset (ℕ × ℕ)
  listed : P.primes ⊆ inner.image Prod.snd ∪ ordinary.image Prod.snd
  innerCount : inner.card ≤ 16 * (b * G)
  ordinaryCount : ordinary.card ≤ 16 * (m - b*G)
  repeated : ∀ p ∈ inner.image Prod.snd, b ≤ (inner.filter (fun e => e.2 = p)).card
  enough : m ≤ (b+4) * G
  fits : b * G ≤ m

theorem count_repeats {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (h : ∀ p ∈ I.image f, b ≤ (I.filter (fun e => f e = p)).card) :
    b * (I.image f).card ≤ I.card := by
  calc
    b * (I.image f).card = ∑ _p ∈ I.image f, b := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ I.image f, (I.filter (fun e => f e = p)).card := Finset.sum_le_sum h
    _ = I.card := (Finset.card_eq_sum_card_image f I).symm

namespace Ledger

theorem inner_labels (L : Ledger P b G m) (hb : 0 < b) :
    (L.inner.image Prod.snd).card ≤ 16 * G := by
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Nat.mul_left_comm b 16]
  exact le_trans (count_repeats L.inner Prod.snd L.repeated) L.innerCount

theorem labels (L : Ledger P b G m) (hb : 0 < b) : P.primes.card ≤ 80 * G := by
  have h₁ := L.enough
  rw [Nat.add_mul] at h₁
  have h₂ := L.inner_labels hb
  have h₃ := L.ordinaryCount
  have h₄ := Finset.card_image_le (s := L.ordinary) (f := Prod.snd)
  exact le_trans (Finset.card_le_card L.listed)
    (le_trans (Finset.card_union_le ..) (by omega))

theorem cost (L : Ledger P b G m) (hb : 0 < b) : b * P.primes.card ≤ 80 * m := by
  calc
    _ ≤ b * (80*G) := Nat.mul_le_mul_left b (L.labels hb)
    _ = 80 * (b*G) := Nat.mul_left_comm ..
    _ ≤ _ := Nat.mul_le_mul_left _ L.fits

theorem rows (L : Ledger P b G m) (hb : 2 ≤ b) : m ≤ 2 * ((b+1)*G) := by
  have h := L.enough
  have hm := Nat.mul_le_mul_right G hb
  rw [Nat.add_mul] at h
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Ledger

namespace Layout

/-- Size-free local conditions on the primes of the layout. -/
def Local (P : Layout) (b k K : ℕ) : Prop :=
  cut b k ≤ 2 * scale k ∧ 2 * scale k ≤ cut b K ∧
  1 < P.start₁ ∧ P.start₁ + 2 < P.start₂ ∧ P.start₂ + 3 < P.stop₁ ∧
  P.stop₁ + 2 < P.stop₂ ∧
  (∀ c ∈ ({P.start₁,P.start₂,P.stop₁,P.stop₂} : Finset ℕ), 15 ∣ c ∧ c % 2 = 1) ∧
  P.value 2 % 2 = 1 ∧ P.value 3 % 3 = 0 ∧ P.value 5 % 5 = 0 ∧
  (∀ p ∈ P.primes, p.Prime ∧ 3 ≤ p ∧ cut b K < p ∧ scale K < 2*p ∧ p ≤ 2 * scale K) ∧
  (∀ a ∈ pair P.stop₁ P.stop₂, ∀ q, P.included b K q → ¬ q ∣ P.value q + a)

theorem Local.valid (h : P.Local b k K) (hb : 2 ≤ b)
    (L : Ledger P b G (copies K)) : P.Valid b k K := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
    le_trans (L.cost (by omega)) (Nat.mul_le_mul_right _ (by decide)),h11,h12⟩

def Place (b k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (P : Layout) (G n : ℕ) (B : Block n),
      P.Local b k (advance k) ∧
      P.Built S b k (advance k) B ((b+1)*G) (2 * copies (advance k)) ∧
      B.first = pair P.start₁ P.start₂ ∧ B.last = pair P.stop₁ P.stop₂ ∧
      Nonempty (Ledger P b G (copies (advance k)))

theorem Place.assemble (h : Place b k₀) (hb : 2 ≤ b) : Assemble b k₀ := by
  intro k hk S hs
  obtain ⟨P,G,n,B,hl,ht,hf,hz,⟨L⟩⟩ := h k hk S hs
  exact ⟨P,G,n,B,hl.valid hb L,ht,hf,hz,L.rows hb⟩

theorem refute_of_placement {C : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (ha : Place b k₀) (ht : Terminal b k₀ C) : ¬ Frozen :=
  refute_of_assembly hk hz (ha.assemble hb) ht

end Layout
end GN06.Segments
