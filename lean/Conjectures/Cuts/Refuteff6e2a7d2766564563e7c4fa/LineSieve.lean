import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Dyadic

/-!
A one-dimensional lower bound for a finite sieve on a long range.
The primes are combined into one inclusion-exclusion calculation.
Dyadic subdivision is used only to bound the density budget.
-/

namespace GN06.Segments.LineSieve
open Finset GroupSieve

variable {P : Finset ℕ} {B : ℕ → Finset ℕ} {a m K w e ell h : ℕ}

/-- Each doubling of the exponent adds at most 16 K bits to the budget. -/
theorem budget_blocks (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^a ≤ p ∧ p < 2^(2^m*a))
    (hb : ∀ p ∈ P, (B p).card ≤ K) :
    Dyadic.budget B P ≤ (2:ℚ)^(16*K*m) := by
  induction m generalizing P with
  | zero =>
    have he : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p h => by
      have ht := (hp p h).2.2
      rw [pow_zero, one_mul] at ht
      exact (Nat.not_lt_of_ge (hp p h).2.1) ht
    simp [he, Dyadic.budget]
  | succ m ih =>
    let A := P.filter (fun p => p < 2^(2^m*a))
    let D := P.filter (fun p => ¬p < 2^(2^m*a))
    have hA : Dyadic.budget B A ≤ (2:ℚ)^(16*K*m) := by
      refine ih ?_ (fun p h => hb p (mem_filter.mp h).1)
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact ⟨(hp p h1).1, (hp p h1).2.1, h2⟩
    have hD : Dyadic.budget B D ≤ (2:ℚ)^(16*K) := by
      refine Dyadic.budget_bound (a := 2^m*a) (by positivity) ?_
        (fun p h => hb p (mem_filter.mp h).1)
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      refine ⟨(hp p h1).1, le_of_not_gt h2, ?_⟩
      rw [← mul_assoc, ← pow_succ']
      exact (hp p h1).2.2
    have he : Dyadic.budget B P = Dyadic.budget B A * Dyadic.budget B D :=
      (prod_filter_mul_prod_filter_not P (fun p => p < 2^(2^m*a)) _).symm
    rw [he, Nat.mul_succ, pow_add]
    exact mul_le_mul hA hD (zero_le_one.trans (Dyadic.budget_ge B D)) (by positivity)

/-- At a failed residue the gap dominates the upper truncation. At a
successful residue the latter equals one and the gap is nonnegative. -/
theorem sample_difference (P : Finset ℕ) (B : ℕ → Finset ℕ) (ell : ℕ) (hh : Even h) :
    (∑ i ∈ interval ell, sample B P (upper h) i) -
      (∑ i ∈ interval ell, sample B P (gap h) i) ≤
      (((interval ell).filter (fun i => ∀ p ∈ P, i % p ∉ B p)).card : ℚ) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ interval ell, if ∀ p ∈ P, i % p ∉ B p then (1:ℚ) else 0 := by
      apply sum_le_sum
      intro i _
      split
      · rename_i hgood
        rw [upper_at_success h hgood]
        exact sub_le_self _ (sum_nonneg (fun A _ => gap_nonneg _ _ _))
      · rename_i hbad
        push Not at hbad
        obtain ⟨p,hp,hu⟩ := hbad
        exact sub_nonpos.mpr (le_gap hh hp hu)
    _ = _ := by rw [sum_boole]

private theorem arithmetic {L A E u g M R c : ℚ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hU : 1 ≤ A * u) (hG : (A * 2) * g ≤ 1)
    (hE : A * 2 * E * 4 ≤ L)
    (hu : -E ≤ M - L * u) (hg : R - L * g ≤ E)
    (hc : M - R ≤ c) :
    L ≤ A * 2 * 2 * c := by
  linarith only [mul_le_mul_of_nonneg_left hU hL, mul_le_mul_of_nonneg_left hG hL,
    mul_le_mul_of_nonneg_left hu hA, mul_le_mul_of_nonneg_left hg hA,
    mul_le_mul_of_nonneg_left hc hA, hE]

/-- The gap and the two rounding errors together use at most three
quarters of the proved lower bound for the even truncation. -/
theorem interval_bound
    (hp : ∀ p ∈ P, p.Prime ∧ 2 * (B p).card ≤ p ∧ p ≤ 2^w)
    (hr : ∀ p ∈ P, B p ⊆ range p)
    (he : Dyadic.budget B P ≤ (2:ℚ)^e)
    (hl : 2^(e+2 + (w*(2*(e+1))+e) + 2) ≤ ell) :
    ell ≤ 2^(e+3) * ((interval ell).filter (fun i => ∀ p ∈ P, i % p ∉ B p)).card := by
  let h := 2*(e+1)
  have hu : 1 ≤ (2:ℚ)^(e+1) * poly P (upper h) (density B) :=
    Dyadic.main_lower (fun p ht => ⟨(hp p ht).1.pos, (hp p ht).2.1⟩)
      he (by unfold h; omega)
  have hg : (2:ℚ)^(e+1) * 2 * poly P (gap h) (density B) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^e)
    rw [← pow_succ, ← mul_assoc, ← pow_add, show e+(e+1+1) = h by unfold h; omega, mul_one]
    exact (Dyadic.gap_bound ..).trans he
  have hc (c : Finset ℕ → ℚ) (hcut : c = upper h ∨ c = gap h) :
      |(∑ i ∈ interval ell, sample B P c i) - ell * poly P c (density B)| ≤
        (2:ℚ)^(w*h+e) := by
    have hs := ((control_one ell (fun p ht => (hp p ht).1) hr).group
      (Subset.refl P) (by simp) c).estimate
    simp only [mul_one] at hs
    rw [pow_add]
    exact hs.trans ((Dyadic.volume_bound hcut
      (fun p ht => ⟨(hp p ht).1.pos, (hp p ht).2.2⟩)).trans
        (mul_le_mul_of_nonneg_left he (by positivity)))
  have hE : (2:ℚ)^(e+1) * 2 * 2^(w*h+e) * 4 ≤ ell := by
    rw [show (4:ℚ) = 2^2 by decide, ← pow_succ, ← pow_add, ← pow_add]
    exact_mod_cast hl
  have ht := arithmetic (by positivity) (Nat.cast_nonneg ell) hu hg hE
    (abs_le.mp (hc _ (Or.inl rfl))).1 (abs_le.mp (hc _ (Or.inr rfl))).2
    (sample_difference P B ell (even_two_mul (e+1)))
  rw [← pow_succ, ← pow_succ] at ht
  exact_mod_cast ht

private theorem widen {L d r : ℕ} (hd : 2+d ≤ r) : 4 * (2^d * L) ≤ 2^r * L := by
  rw [← mul_assoc, show (4:ℕ) = 2^2 by decide, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)

/-- For nine forbidden residues per prime and ten exponent doublings,
a range with at least three million times the initial exponent in bits
has a fixed positive surviving fraction. -/
theorem lower_bound {a N : ℕ} (ha : 5 ≤ a) (hN : 2^(3000000*a) ≤ N)
    (P : Finset ℕ) (B : ℕ → Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^a ≤ p ∧ p < 2^(1024*a))
    (hb : ∀ p ∈ P, B p ⊆ range p ∧ (B p).card ≤ 9) :
    N ≤ 2^1450 * ((range N).filter (fun i => ∀ p ∈ P, i % p ∉ B p)).card := by
  have he : Dyadic.budget B P ≤ (2:ℚ)^1440 :=
    budget_blocks (a := a) (K := 9) (m := 10) (by omega) hp
      (fun p ht => (hb p ht).2)
  have hw (p : ℕ) (ht : p ∈ P) :
      p.Prime ∧ 2 * (B p).card ≤ p ∧ p ≤ 2^(1024*a) := by
    have h32 : 32 ≤ p :=
      (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) ha).trans (hp p ht).2.1
    have h9 := (hb p ht).2
    exact ⟨(hp p ht).1, by omega, (hp p ht).2.2.le⟩
  have hL : 2^(1440+2 + (1024*a*(2*(1440+1))+1440) + 2) ≤ N / 2 := by
    have ht := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (show 1440+2 + (1024*a*(2*(1440+1))+1440) + 2 + 1 ≤ 3000000*a by omega)).trans hN
    rw [pow_succ] at ht
    omega
  have hcount := interval_bound hw (fun p ht => (hb p ht).1) he hL
  have hs : (interval (N/2)).filter (fun i => ∀ p ∈ P, i % p ∉ B p) ⊆
      (range N).filter (fun i => ∀ p ∈ P, i % p ∉ B p) := by
    intro i hi
    obtain ⟨ht,hi⟩ := mem_filter.mp hi
    have hi' := (mem_Ico.mp ht).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩
  have htwo : 2 ≤ N := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
    (show 1 ≤ 3000000*a by omega)).trans hN
  calc
    N ≤ 4 * (N/2) := by omega
    _ ≤ 4 * (2^(1440+3) *
        ((range N).filter (fun i => ∀ p ∈ P, i % p ∉ B p)).card) :=
      Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_left _ (card_le_card hs)))
    _ ≤ _ := widen (by decide)

end GN06.Segments.LineSieve
