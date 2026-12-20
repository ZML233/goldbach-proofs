import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFreeError
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointSieve
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTables

/-!
For each triple of endpoint indices, sieve the two low neighbors
and the three label offsets on one center progression. The resulting
model lower bound is transferred to actual prime labels by triple_error.
-/

namespace GN06.JointFree

open GN06.Segments GN06.EdgeFourier GN06.ColumnGraph GN06.ColumnGraph.Concrete
open GN06.Obstruction GN06.Translate GN06.Translate.Bounds GN06.Translate.Bounded
open Finset

noncomputable section
open scoped Classical


variable {S : Segment} {s j M N X : ℕ} {a b c : ℤ} {A x y z : ℕ}


set_option maxRecDepth 16384 in
theorem neighbor_add (hA : 0 < A) (u : ℕ) (i : Bool) :
    neighbor (A+u) i = neighbor A i + u := by
  unfold neighbor
  split <;> omega

set_option maxRecDepth 16384 in
theorem early_primes (st : Stage S s j) :
    early (tested (2^s) j (baseModulus S (2^s) j)) j ⊆ (primes (baseModulus S (2^s) j) (advance j)) := by
  intro p hp
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  obtain ⟨hpr,_,hn⟩ := mem_tested.mp ht
  refine mem_primes.mpr ⟨hl.le.trans ?_,hpr,hn⟩
  have hj : 10 ≤ j := by
    have h := st.index
    have h' := Nat.pow_pos (n := s) (by decide : 0 < 2)
    omega
  rw [Nat.mul_comm 500 j,pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hj

set_option maxRecDepth 16384 in
/-- Only the center's two low neighbors occur here. This makes the
domain independent of the endpoints throughout Fourier substitution. -/
def clean (S : Segment) (s j : ℕ) (v : ℕ → ℕ) (A : ℕ) :=
  (range (SizeBudget.length S s j)).filter fun t =>
    ∀ i, Joint.Sift S s j v (neighbor (A+baseModulus S (2^s) j*t) i)

set_option maxRecDepth 16384 in
theorem clean_subset (S : Segment) (s j : ℕ) (v : ℕ → ℕ) (A : ℕ) :
    clean S s j v A ⊆ range (SizeBudget.length S s j) := filter_subset ..

set_option maxRecDepth 16384 in
private theorem five (u v a b c : ℤ) : ( {u,v,a,b,c} : Finset ℤ).card ≤ 9 := by
  apply (card_insert_le ..).trans
  apply (Nat.succ_le_succ (card_insert_le ..)).trans
  apply (Nat.succ_le_succ (Nat.succ_le_succ (card_insert_le ..))).trans
  apply (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (card_insert_le ..)))).trans
  rw [card_singleton]
  decide

set_option maxRecDepth 16384 in
theorem model_support (st : Stage S s j) (v : ℕ → ℕ) (hA : 0 < A)
    (a b c : ℤ) (x y z : ℕ) :
    ∃ U ⊆ clean S s j v A, (SizeBudget.length S s j) ≤ 2^1450 * U.card ∧ ∀ t ∈ U, ∀ p ∈ (primes (baseModulus S (2^s) j) (advance j)),
      ¬ (p:ℤ) ∣ step (baseModulus S (2^s) j) a true t x ∧ ¬ (p:ℤ) ∣ step (baseModulus S (2^s) j) b false t y ∧
      ¬ (p:ℤ) ∣ step (baseModulus S (2^s) j) c false t z := by
  let Z := fun p : ℕ => ({(v p:ℤ) + (neighbor A true : ℤ),
      (v p:ℤ) + (neighbor A false : ℤ),a-((baseModulus S (2^s) j):ℤ)*x,-(b+((baseModulus S (2^s) j):ℤ)*y),
      -(c+((baseModulus S (2^s) j):ℤ)*z)} : Finset ℤ)
  obtain ⟨hp,hs⟩ := st.pair_sieve
  obtain ⟨U,hu,hc,hh⟩ := JointSieve.avoid hp hs Z (fun _ _ => five ..)
  refine ⟨U,?_,hc,?_⟩
  · intro t ht
    refine mem_filter.mpr ⟨hu ht,?_⟩
    intro i p hq hd
    apply hh t ht p (early_primes st hq) ((v p:ℤ) + (neighbor A i:ℤ))
    · cases i <;> simp [Z]
    rw [neighbor_add hA] at hd
    have h := Int.natCast_dvd_natCast.mpr hd
    rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,← add_assoc] at h
    exact h
  · intro t ht p hq
    refine ⟨?_,?_,?_⟩
    · have he : step (baseModulus S (2^s) j) a true t x = a - ((baseModulus S (2^s) j):ℤ)*x + ((baseModulus S (2^s) j):ℤ)*t := by
        simp [step,orient]
        ring
      rw [he]
      exact hh t ht p hq _ (by simp [Z])
    · have he : -step (baseModulus S (2^s) j) b false t y = -(b+((baseModulus S (2^s) j):ℤ)*y) + ((baseModulus S (2^s) j):ℤ)*t := by
        simp [step,orient]
        ring
      rw [← dvd_neg,he]
      exact hh t ht p hq _ (by simp [Z])
    · have he : -step (baseModulus S (2^s) j) c false t z = -(c+((baseModulus S (2^s) j):ℤ)*z) + ((baseModulus S (2^s) j):ℤ)*t := by
        simp [step,orient]
        ring
      rw [← dvd_neg,he]
      exact hh t ht p hq _ (by simp [Z])
set_option maxRecDepth 16384 in
theorem model_lower (st : Stage S s j) (hd : Distribution S s j)
    (v : ℕ → ℕ) (hA : 0 < A)
    (ha : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) a) (hb : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) b)
    (hc : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) c) (hx : x < (SizeBudget.length S s j)) (hy : y < (SizeBudget.length S s j)) (hz : z < (SizeBudget.length S s j)) :
    4 * ((SizeBudget.length S s j):ℝ) ≤ score (baseModulus S (2^s) j) (clean S s j v A) a b c (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x y z * ((advance j):ℝ) := by
  obtain ⟨U,hu,hcard,hs⟩ := model_support st v hA a b c x y z
  have hw := clean_subset S s j v A
  have he := st.pair_estimate hd
  let f := fun t => factor (baseModulus S (2^s) j) a true (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x t * factor (baseModulus S (2^s) j) b false (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y t *
    factor (baseModulus S (2^s) j) c false (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z t
  have hh : (U.card:ℝ) ≤ score (baseModulus S (2^s) j) (clean S s j v A) a b c (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x y z := by
    calc
      _ = ∑ _ ∈ U, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ ∑ t ∈ U, f t := by
        refine sum_le_sum fun t ht => ?_
        have h := mem_range.mp (hw (hu ht))
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            ((he.model _ (ha.step true h hx)).2.2 (fun p hp => (hs t ht p hp).1))
            ((he.model _ (hb.step false h hy)).2.2 (fun p hp => (hs t ht p hp).2.1)))
          ((he.model _ (hc.step false h hz)).2.2 (fun p hp => (hs t ht p hp).2.2))
      _ ≤ ∑ t ∈ clean S s j v A, f t := by
        refine sum_le_sum_of_subset_of_nonneg hu fun t ht _ => ?_
        have h := mem_range.mp (hw ht)
        exact mul_nonneg (mul_nonneg (ha.model st hd true hx t h).1
          (hb.model st hd false hy t h).1) (hc.model st hd false hz t h).1
  have hk : 4*2^1450 ≤ (advance j) :=
    (Nat.mul_le_mul_right (2^1450) (by decide : 4 ≤ 4*1568)).trans st.large.leaf
  have hn : 4*(SizeBudget.length S s j) ≤ U.card*(advance j) := by
    calc
      _ ≤ 4*(2^1450*U.card) := Nat.mul_le_mul_left 4 hcard
      _ = U.card*(4*2^1450) := by rw [← Nat.mul_assoc,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  exact le_trans (by exact_mod_cast hn : 4*((SizeBudget.length S s j):ℝ) ≤ U.card*((advance j):ℝ))
    (mul_le_mul_of_nonneg_right hh (by positivity))

set_option maxRecDepth 16384 in
def Strong (X : ℕ) (q : ℤ) : Prop :=
  q.toNat.Prime ∧ X < 2*q.toNat ∧ q.toNat ≤ 2*X

set_option maxRecDepth 16384 in
def genuine (M X : ℕ) (a b c : ℤ) (x y z t : ℕ) : Prop :=
  Strong X (step M a true t x) ∧ Strong X (step M b false t y) ∧
    Strong X (step M c false t z)

set_option maxRecDepth 16384 in
theorem actual_prime (st : Stage S s j) (hd : Distribution S s j)
    {q : ℤ} (hq : inBand (scale (advance j)) q) (hn : (PrimeWeights.F (baseModulus S (2^s) j)) q ≠ 0) : Strong (scale (advance j)) q := by
  refine ⟨((st.pair_estimate hd).prime _ hq).2.2 hn,?_⟩
  unfold inBand at hq
  omega

set_option maxRecDepth 16384 in
theorem prime_upper (st : Stage S s j) (hd : Distribution S s j)
    (ha : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) a) (hb : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) b)
    (hc : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) c) (hx : x < (SizeBudget.length S s j)) (hy : y < (SizeBudget.length S s j)) (hz : z < (SizeBudget.length S s j))
    {W : Finset ℕ} (hw : W ⊆ range (SizeBudget.length S s j)) :
    score (baseModulus S (2^s) j) W a b c (PrimeWeights.F (baseModulus S (2^s) j)) x y z ≤
      ((W.filter (genuine (baseModulus S (2^s) j) (scale (advance j)) a b c x y z)).card:ℝ) * ((advance j):ℝ)^6 := by
  rw [card_filter,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun t ht => ?_
  have h := mem_range.mp (hw ht)
  split
  · rw [Nat.cast_one,one_mul]
    have ht₁ := ha.actual st hd true hx t h
    have ht₂ := hb.actual st hd false hy t h
    have ht₃ := hc.actual st hd false hz t h
    exact (mul_le_mul (mul_le_mul ht₁.2 ht₂.2 ht₂.1 (sq_nonneg _)) ht₃.2
      ht₃.1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
  · rename_i hbad
    rw [Nat.cast_zero,zero_mul]
    apply le_of_eq
    by_contra hne
    obtain ⟨h₁₂,h₃⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₁₂
    exact hbad ⟨actual_prime st hd (ha.step true h hx) h₁,
      actual_prime st hd (hb.step false h hy) h₂,actual_prime st hd (hc.step false h hz) h₃⟩
set_option maxRecDepth 16384 in
private theorem transfer {n k t : ℕ} {u v : ℝ} (hk : 0 < k)
    (h₁ : 4*(n:ℝ) ≤ v*(k:ℝ)) (h₂ : (v-u)*(k:ℝ)^6 ≤ 3*(n:ℝ))
    (h₃ : u ≤ (t:ℝ)*(k:ℝ)^6) : n ≤ t*k^7 := by
  have hm : (v-u)*(k:ℝ) ≤ 3*(n:ℝ) := by
    by_cases h : 0 ≤ v-u
    · have he : k ≤ k^6 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hk (by decide : 1 ≤ 6)
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast he : (k:ℝ) ≤ (k:ℝ)^6) h).trans h₂
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
        (by positivity : 0 ≤ (k:ℝ))).trans (by positivity)
  have hh : (n:ℝ) ≤ u*(k:ℝ) := by linarith only [hm,h₁]
  have h₄ := hh.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  rw [mul_assoc,← pow_succ] at h₄
  exact_mod_cast h₄

set_option maxRecDepth 16384 in
/-- Low residues are fixed arbitrarily. Off the exceptional triples,
at least N/K^7 distinct indices yield three genuine prime labels. -/
theorem slot_supply (st : Stage S s j) (hd : Distribution S s j)
    (v : ℕ → ℕ) (hA : 0 < A)
    (ha : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) a) (hb : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) b)
    (hc : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) c) :
    ∃ E : Finset Triple, E.card * (advance j)^244 ≤ 3*(SizeBudget.length S s j)^3 ∧ ∀ x y z, x < (SizeBudget.length S s j) → y < (SizeBudget.length S s j) → z < (SizeBudget.length S s j) →
      (x,y,z) ∉ E → ∃ U ⊆ range (SizeBudget.length S s j), (SizeBudget.length S s j) ≤ U.card*(advance j)^7 ∧ ∀ t ∈ U,
        (∀ i, Joint.Sift S s j v (neighbor (A+(baseModulus S (2^s) j)*t) i)) ∧ genuine (baseModulus S (2^s) j) (scale (advance j)) a b c x y z t := by
  have hw := clean_subset S s j v A
  obtain ⟨E,hE,he⟩ := triple_error st hd ha hb hc hw
  refine ⟨E,hE,?_⟩
  intro x y z hx hy hz hn
  let U := (clean S s j v A).filter (genuine (baseModulus S (2^s) j) (scale (advance j)) a b c x y z)
  refine ⟨U,Subset.trans (filter_subset ..) hw,?_,?_⟩
  · exact transfer st.large.pos (model_lower st hd v hA ha hb hc hx hy hz)
      (he x y z hx hy hz hn) (prime_upper st hd ha hb hc hx hy hz hw)
  · intro t ht
    obtain ⟨hu,ht'⟩ := mem_filter.mp ht
    exact ⟨(mem_filter.mp hu).2,ht'⟩
end
end GN06.JointFree
