import Mathlib
import Conjectures.Erdos.P436.C29PrimeTwist
import Conjectures.Erdos.P436.C34Sample
import Conjectures.Erdos.P436.C35Prefix

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Bins.Dense
/-! # Extracting dense bins in a dyadic interval

Partition the dyadic interval into n² equal parts. Discard each part
with fewer than Y / (16 n² log Y) primes. The elementary dyadic lower
bound ensures enough primes remain, and the threshold gives the cap
required by the ascent. No prime count in a short interval is needed.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy Chowla.Law
namespace Chowla.Bins

/-- Conditions on a single bin in the slot construction. -/
structure Fits (n : ℕ) (A Z : ℝ) (b : Bin) : Prop where
  lo : A ≤ b.x
  hi : ∀ p ∈ b.S, (p : ℝ) < Z
  narrow : ∀ p ∈ b.S, (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * b.x
  cap : b.cap ≤ 256 * (n : ℝ)^2 * Real.log b.x

theorem Admissible.fits {n : ℕ} {A Z : ℝ} {s : Slot}
    (h : Admissible n A Z s) (i : s.Label) : Fits n A Z (s.bin i) :=
  ⟨h.lo i, h.hi i, h.narrow i, h.cap i⟩

/-- Reindex a disjoint family using the finite type required by a slot. -/
theorem pack {n : ℕ} {A Z : ℝ} {ι : Type} [Fintype ι] (b : ι → Bin)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).S (b j).S)
    (hf : ∀ i, Fits n A Z (b i)) (hm : 0 < ∑ i, (b i).mass) :
    ∃ s : Slot, s.V = ∑ i, (b i).mass ∧ Admissible n A Z s := by
  have hpos : 0 < Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at hm
  let e := (Fintype.equivFin ι).symm
  let s : Slot := ⟨Fintype.card ι, hpos, fun i => b (e i),
    fun i j hij => hd _ _ (e.injective.ne hij)⟩
  refine ⟨s, e.sum_comp (fun i => (b i).mass), ?_⟩
  refine ⟨fun i => (hf (e i)).lo, fun i => (hf (e i)).hi, fun i => (hf (e i)).narrow,
    fun i => ?_, fun i => (hf (e i)).cap⟩
  exact (div_le_one (s.bin i).x_pos).mp (s.bin i).mass_le_one

namespace Shell

/-- Conditions sufficient for a whole band of good bins. -/
structure Large (n Y : ℕ) : Prop where
  hn : 2 ≤ n
  hY : 200^4 ≤ Y
  hnY : 4096 * (n : ℝ)^4 ≤ Y

variable {n Y i p : ℕ}

/-- Subinterval index and lower endpoint. -/
def index (n Y p : ℕ) : ℕ := (p - Y) * n^2 / Y

def left (n Y i : ℕ) : ℝ := Y + (i : ℝ) * Y / (n : ℝ)^2

def piece (n Y i : ℕ) : Finset ℕ := (primes Y).filter fun p => index n Y p = i

def kept (n Y : ℕ) : Finset ℕ :=
  (range (n^2)).filter fun i =>
    (Y : ℝ) ≤ 16 * (n : ℝ)^2 * Real.log Y * (piece n Y i).card

variable (d : Large n Y)

theorem left_lo (n Y i : ℕ) : (Y : ℝ) ≤ left n Y i := by
  unfold left
  exact le_add_of_nonneg_right (by positivity)

theorem sub_band {p : ℕ} (hp : p ∈ piece n Y i) : Y ≤ p ∧ p < 2 * Y :=
  (mem_primes.mp (mem_filter.mp hp).1).1

theorem prime (p : ℕ) (hp : p ∈ piece n Y i) : p.Prime :=
  (mem_primes.mp (mem_filter.mp hp).1).2

include d in
theorem pos : 0 < (Y : ℝ) := by
  exact_mod_cast (show 0 < Y from (by have := d.hY; omega))

include d in
theorem npos : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n from (by have := d.hn; omega))

include d in
theorem log_lower : 8 ≤ Real.log Y := by
  have hY : (2 : ℝ)^16 ≤ Y := by
    exact_mod_cast (show 2^16 ≤ Y by have := d.hY; omega)
  have h := Real.log_le_log (by positivity) hY
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

include d in
theorem index_lt (hp : p ∈ primes Y) : index n Y p < n^2 := by
  obtain ⟨h₁,h₂⟩ := (mem_primes.mp hp).1
  have hy := d.hY
  have hn := d.hn
  rw [index, Nat.div_lt_iff_lt_mul (by omega), mul_comm (n^2)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

include d in
theorem piece_range (hp : p ∈ piece n Y i) :
    left n Y i ≤ p ∧ (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * left n Y i := by
  have hY : 0 < Y := by have := d.hY; omega
  have hn := npos d
  have hpr := (sub_band hp).1
  have hi := (mem_filter.mp hp).2
  have hlow : i * Y ≤ (p-Y) * n^2 := by
    rw [← hi]
    exact Nat.div_mul_le_self _ _
  have hupp : (p-Y) * n^2 < (i+1) * Y := by
    rw [← Nat.div_lt_iff_lt_mul hY, ← hi]
    exact Nat.lt_succ_self _
  have hlow' : (i : ℝ) * Y ≤ ((p : ℝ)-Y) * (n : ℝ)^2 := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hlow
  have hupp' : ((p : ℝ)-Y) * (n : ℝ)^2 < (i+1 : ℝ) * Y := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hupp
  constructor
  · unfold left
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    exact hlow'
  · have h : (p : ℝ) ≤ left n Y i + (Y : ℝ)/(n : ℝ)^2 := by
      unfold left
      rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith only [hupp']
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact h.trans (add_le_add_right (div_le_div_of_nonneg_right (left_lo n Y i) (by positivity)) _)

include d in
theorem large_threshold : 32 * (n : ℝ)^2 * Real.log Y ≤ Y := by
  have hy := pos d
  have hlog : Real.log Y ≤ 2 * Real.sqrt Y := by
    have h := Real.log_le_self (Real.sqrt_nonneg (Y : ℝ))
    rw [Real.log_sqrt hy.le] at h
    linarith
  have hroot : 64 * (n : ℝ)^2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    linarith only [d.hnY]
  calc
    _ ≤ 32 * (n : ℝ)^2 * (2 * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (64 * (n : ℝ)^2) * Real.sqrt Y := by ring
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := Real.mul_self_sqrt hy.le

include d in
theorem piece_large (hi : i ∈ kept n Y) : 2 ≤ (piece n Y i).card := by
  have hn := npos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h : (2 : ℝ) ≤ (piece n Y i).card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (n : ℝ)^2 * Real.log Y)
    linarith only [large_threshold d, (mem_filter.mp hi).2]
  exact_mod_cast h

include d in
theorem piece_small (i : ℕ) : ∑ p ∈ piece n Y i, (p : ℝ)⁻¹ ≤ 1/2 := by
  have hy := pos d
  have hc : ((piece n Y i).card : ℝ) * Real.log Y ≤ 2 * (2 * (Y : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (fun p hp => Real.log_le_log hy
      (Nat.cast_le.mpr (sub_band hp).1))) (sum_log_primes_le (by positivity) _ prime ?_)
    intro p hp
    exact_mod_cast (sub_band hp).2.le
  have hcount : ((piece n Y i).card : ℝ) ≤ Y / 2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left (log_lower d) (Nat.cast_nonneg (piece n Y i).card)]
  calc
    _ ≤ ∑ _p ∈ piece n Y i, (Y : ℝ)⁻¹ :=
      sum_le_sum fun p hp => by
        simpa only [one_div] using one_div_le_one_div_of_le hy (Nat.cast_le.mpr (sub_band hp).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hy]
      linarith only [hcount]

/-- Each retained part defines one actual bin. -/
def bin (d : Large n Y) (i : ↥(kept n Y)) : Bin where
  x := left n Y i.val
  S := piece n Y i.val
  hx := le_trans (by exact_mod_cast (show 1 ≤ Y by have := d.hY; omega)) (left_lo n Y _)
  hm := piece_large d i.property
  hp := prime
  lo p hp := (piece_range d hp).1
  hi p hp := by
    have h : (p : ℝ) ≤ 2 * Y := by exact_mod_cast (sub_band hp).2.le
    exact h.trans (mul_le_mul_of_nonneg_left (left_lo n Y _) (by norm_num))
  small := piece_small d _

theorem bin_hi (i : ↥(kept n Y)) : (bin d i).x ≤ 2 * (Y : ℝ) := by
  obtain ⟨p, hp⟩ := card_pos.mp (bin d i).m_pos
  exact ((bin d i).lo p hp).trans (by exact_mod_cast (sub_band hp).2.le)

theorem bin_fits (i : ↥(kept n Y)) : Fits n (Y : ℝ) (2*Y) (bin d i) := by
  refine ⟨left_lo _ _ _, fun p hp => ?_, fun p hp => (piece_range d hp).2, ?_⟩
  · exact_mod_cast (sub_band hp).2
  · rw [Bin.cap, div_le_iff₀ (show 0 < ((bin d i).m : ℝ) by exact_mod_cast (bin d i).m_pos)]
    have h := (mem_filter.mp i.property).2
    change (Y : ℝ) ≤ 16 * (n : ℝ)^2 * Real.log Y * (bin d i).m at h
    have hlog : Real.log Y ≤ Real.log (bin d i).x := Real.log_le_log (pos d) (left_lo n Y _)
    have hinc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16 * (n : ℝ)^2 by positivity))
      (Nat.cast_nonneg (bin d i).m)
    linarith only [bin_hi d i, h, hinc]

theorem bin_disjoint (i j : ↥(kept n Y)) (hne : i ≠ j) :
    Disjoint (bin d i).S (bin d j).S := by
  refine disjoint_left.mpr fun p hi hj => hne (Subtype.ext ?_)
  exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

include d in
theorem kept_count :
    (Y : ℝ) ≤ 16 * Real.log Y * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) := by
  let T : ℝ := 16 * (n : ℝ)^2 * Real.log Y
  have htotal : (primes Y).card = ∑ i ∈ range (n^2), (piece n Y i).card :=
    card_eq_sum_card_fiberwise (s := primes Y) (f := index n Y) (t := range (n^2))
      fun _ hp => mem_range.mpr (index_lt d hp)
  have hfull : ((primes Y).card : ℝ) =
      ∑ i ∈ range (n^2), ((piece n Y i).card : ℝ) := by exact_mod_cast htotal
  have hus : T * (primes Y).card ≤
      T * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) + (n : ℝ)^2 * Y := by
    rw [hfull, kept, sum_filter, mul_sum, mul_sum]
    have hy : (n : ℝ)^2 * Y = ∑ _i ∈ range (n^2), (Y : ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow]
    rw [hy, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · next h =>
      rw [mul_zero, zero_add]
      exact (not_le.mp h).le
  have hn := npos d
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  unfold T at hus
  linarith only [hus, mul_le_mul_of_nonneg_left (Sieve.prime_count d.hY)
    (show (0 : ℝ) ≤ (n : ℝ)^2 by positivity)]

theorem mass_lower :
    1 / (32 * Real.log Y) ≤ ∑ i : ↥(kept n Y), (bin d i).mass := by
  have hy := pos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have hcount : (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) ≤
      2 * (Y : ℝ) * (∑ i : ↥(kept n Y), (bin d i).mass) := by
    rw [← sum_coe_sort, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (bin_hi d i) (bin d i).mass_pos.le
    rw [Bin.mass, mul_div_cancel₀ _ (bin d i).x_pos.ne'] at h
    exact h
  rw [div_le_iff₀ (by positivity : 0 < 32 * Real.log Y)]
  apply le_of_mul_le_mul_left _ hy
  linarith only [kept_count d, mul_le_mul_of_nonneg_left hcount hl.le]

include d in
theorem exists_slot :
    ∃ s : Slot, 1 / (32 * Real.log Y) ≤ s.V ∧ Admissible n (Y : ℝ) (2*Y) s := by
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h := mass_lower d
  obtain ⟨s, hs, hf⟩ := pack (bin d) (bin_disjoint d) (bin_fits d)
    (lt_of_lt_of_le (by positivity) h)
  exact ⟨s, h.trans_eq hs.symm, hf⟩

end Shell
end Chowla.Bins
end
end

-- Chowla.Bins.Existence
/-! # Slots of prescribed mass with deterministic cutoffs

Accumulate dyadic bands. The increments of the double logarithm
telescope, so the upper cutoff can be fixed before any bin is chosen.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy
namespace Chowla.Bins

variable {n Y : ℕ} {A B Z v : ℝ} {s t : Slot}

theorem Admissible.weaken {a z : ℝ} (h : Admissible n A Z s)
    (ha : a ≤ A) (hz : Z ≤ z) : Admissible n a z s :=
  ⟨fun i => ha.trans (h.lo i), fun i p hp => (h.hi i p hp).trans_le hz,
    h.narrow, h.size, h.cap⟩

theorem Admissible.disjoint (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (i : s.Label) (j : t.Label) : Disjoint (s.bin i).S (t.bin j).S :=
  disjoint_left.mpr fun p hp hq =>
    (hs.hi i p hp).not_ge ((ht.lo j).trans ((t.bin j).lo p hq))

theorem Admissible.append (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (hab : A ≤ B) (hbz : B ≤ Z) :
    ∃ u : Slot, u.V = s.V + t.V ∧ Admissible n A Z u := by
  let b : s.Label ⊕ t.Label → Bin := Sum.elim s.bin t.bin
  have hd (i j : s.Label ⊕ t.Label) (hne : i ≠ j) : Disjoint (b i).S (b j).S := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact s.disj i j (fun e => hne (congrArg _ e))
      | inr j => exact hs.disjoint ht i j
    | inr i =>
      cases j with
      | inl j => exact (hs.disjoint ht j i).symm
      | inr j => exact t.disj i j (fun e => hne (congrArg _ e))
  have hf (i : s.Label ⊕ t.Label) : Fits n A Z (b i) := by
    cases i with
    | inl i => exact (hs.weaken le_rfl hbz).fits i
    | inr i => exact (ht.weaken hab le_rfl).fits i
  have he : (∑ i, (b i).mass) = s.V + t.V := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨u,hu,hf⟩ := pack b hd hf (he.symm ▸ add_pos s.V_pos t.V_pos)
  exact ⟨u,hu.trans he,hf⟩

/-- Stop accumulating bins once the requested mass is reached. -/
theorem Admissible.trim (hs : Admissible n A Z s) (hv : 0 < v) (h : v ≤ s.V) :
    ∃ t : Slot, v ≤ t.V ∧ t.V ≤ v + 1 ∧ Admissible n A Z t := by
  have aux (I : Finset s.Label) (hI : v ≤ ∑ i ∈ I, (s.bin i).mass) :
      ∃ J : Finset s.Label, v ≤ ∑ i ∈ J, (s.bin i).mass ∧
        (∑ i ∈ J, (s.bin i).mass) ≤ v + 1 := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty] at hI; exact (hv.not_ge hI).elim
    | @insert i I hi ih =>
      by_cases h' : v ≤ ∑ j ∈ I, (s.bin j).mass
      · exact ih h'
      refine ⟨insert i I, hI, ?_⟩
      rw [sum_insert hi]
      linarith only [h', (s.bin i).mass_le_one]
  obtain ⟨J,hlo,hhi⟩ := aux univ h
  let b : ↥J → Bin := fun i => s.bin i.val
  have he : (∑ i, (b i).mass) = ∑ i ∈ J, (s.bin i).mass :=
    sum_coe_sort J (fun i => (s.bin i).mass)
  obtain ⟨t,ht,hf⟩ := pack b
    (fun i j h => s.disj _ _ fun he => h (Subtype.ext he)) (fun i => hs.fits i.val)
    (hv.trans_le (hlo.trans_eq he.symm))
  rw [← he, ← ht] at hlo hhi
  exact ⟨t,hlo,hhi,hf⟩

private theorem log_increment (d : Shell.Large n Y) :
    Real.log (Real.log (2 * (Y : ℝ))) - Real.log (Real.log Y) ≤
      32 * (1 / (32 * Real.log Y)) := by
  have hY := Shell.pos d
  have hlog : 0 < Real.log Y := by linarith only [Shell.log_lower d]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_mul (by norm_num) hY.ne', ← Real.log_div (by positivity) hlog.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Total mass on consecutive complete dyadic bands. -/
theorem accumulated (d : Shell.Large n Y) (k : ℕ) :
    ∃ s : Slot, Real.log (Real.log ((Y : ℝ) * 2^(k+1))) - Real.log (Real.log Y) ≤
      32 * s.V ∧ Admissible n Y ((Y : ℝ) * 2^(k+1)) s := by
  induction k with
  | zero =>
    obtain ⟨s,hm,hs⟩ := Shell.exists_slot d
    rw [pow_one, mul_comm (Y : ℝ)]
    exact ⟨s,(log_increment d).trans (mul_le_mul_of_nonneg_left hm (by norm_num)),hs⟩
  | succ k ih =>
    obtain ⟨s,hms,hs⟩ := ih
    let D := Y * 2^(k+1)
    have hYD : Y ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
    have hYD' : (Y : ℝ) ≤ D := by exact_mod_cast hYD
    have hD : (D : ℝ) = (Y : ℝ) * 2^(k+1) := by unfold D; push_cast; rfl
    have d' : Shell.Large n D := ⟨d.hn,d.hY.trans hYD,d.hnY.trans hYD'⟩
    obtain ⟨t,hmt,ht⟩ := Shell.exists_slot d'
    rw [← hD] at hms hs
    obtain ⟨u,hu,hf⟩ := hs.append ht hYD' (by linarith only [Shell.pos d'])
    have he : (Y : ℝ) * 2^(k+1+1) = 2 * (D : ℝ) := by
      rw [pow_succ _ (k+1), ← mul_assoc, ← hD, mul_comm]
    rw [he]
    refine ⟨u,?_,hf⟩
    rw [hu]
    linarith only [hms, hmt, log_increment d']

private theorem ceiling_cost (hA : 200^4 ≤ A) (hv : 1 ≤ v) :
    2 * (⌈A⌉₊ : ℝ) ^ Real.exp (32*v) ≤ A ^ Real.exp (34*v) := by
  have hA0 : 0 < A := by linarith
  have hA2 : 2 ≤ A := by linarith
  have hB0 : 0 < (⌈A⌉₊ : ℝ) := hA0.trans_le (Nat.le_ceil A)
  have hB : (⌈A⌉₊ : ℝ) ≤ A^2 := by
    nlinarith only [hA2, Nat.ceil_lt_add_one hA0.le]
  have hlB := Real.log_le_log hB0 hB
  rw [Real.log_pow, Nat.cast_ofNat] at hlB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have he1 : 1 ≤ Real.exp (32*v) := Real.one_le_exp (by linarith)
  have he2 : 3 ≤ Real.exp (2*v) := by linarith only [hv, Real.add_one_le_exp (2*v)]
  rw [Real.le_rpow_iff_log_le (by positivity) hA0,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB0,
    show 34*v = 32*v + 2*v by ring, Real.exp_add]
  calc
    _ ≤ Real.exp (32*v) * Real.log A + Real.exp (32*v) * (2 * Real.log A) :=
      (add_le_add) ((Real.log_le_log (by norm_num) hA2).trans
        (le_mul_of_one_le_left hlA.le he1))
        (mul_le_mul_of_nonneg_left hlB (Real.exp_pos _).le)
    _ = Real.exp (32*v) * 3 * Real.log A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le) hlA.le

/-- Construct a slot of prescribed mass. All primes lie below the indicated
deterministic cutoff, and every bin has a narrow range and a small cap. -/
theorem exists_slot_bounded (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ s.V ≤ v+1 ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  let B := ⌈A⌉₊
  have hAB : A ≤ B := Nat.le_ceil _
  have hB : 200^4 ≤ B := by exact_mod_cast hA.trans hAB
  have d : Shell.Large n B := ⟨hn,hB,hnA.trans hAB⟩
  have hB0 := Shell.pos d
  have hB1 : 1 ≤ (B : ℝ) := by linarith
  have hlog : 0 < Real.log B := by linarith only [Shell.log_lower d]
  let T := (B : ℝ) ^ Real.exp (32*v)
  have hBT : (B : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1
      (Real.one_le_exp (by linarith : 0 ≤ 32*v))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hB0).mpr hBT)
    (by norm_num : (1 : ℝ) < 2)
  have hlo : T ≤ (B : ℝ) * 2^(k+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hB0).mp hk').le
  have hhi : (B : ℝ) * 2^(k+1) ≤ A ^ Real.exp (34*v) := by
    apply le_trans _ (ceiling_cost hA hv)
    calc
      _ = 2 * (2^k * (B : ℝ)) := by rw [pow_succ]; ring
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB0).mp hk) (by norm_num)
  obtain ⟨s,hm,hs⟩ := accumulated d k
  have hlogT : Real.log T = Real.exp (32*v) * Real.log B := Real.log_rpow hB0 _
  have hT : 0 < Real.log T := hlogT.symm ▸ mul_pos (Real.exp_pos _) hlog
  have hmax := Real.log_le_log hT (Real.log_le_log (hB0.trans_le hBT) hlo)
  rw [hlogT, Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at hmax
  exact (hs.weaken hAB hhi).trim (by linarith only [hv]) (by linarith only [hm,hmax])

theorem exists_slot (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  obtain ⟨s,hlo,_,hs⟩ := exists_slot_bounded hn hA hnA hv
  exact ⟨s,hlo,hs⟩

end Chowla.Bins
end
end

-- Chowla.Bins.Supply
/-! # Disjoint slots on the deterministic schedule

The slots are sampled once for each site. A stage is a row of consecutive
sites and a block consists of all rows before a given cut. The growth of
the schedule pays for the product of the upper endpoints.
-/

noncomputable section

noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

structure Supply (Q : ℕ) where
  ranges : Ranges Q
  site : ℕ → Slot
  volume : ∀ t, v Q t ≤ (site t).V
  volume_le : ∀ t, (site t).V ≤ v Q t + 1
  adm : ∀ t, Admissible (n Q) ((X Q t)^4) (((X Q t)^4)^Real.exp (34*v Q t)) (site t)

namespace Supply

variable {Q : ℕ}

theorem exists_supply (h : Ranges Q) : Nonempty (Supply Q) := by
  have hl (t : ℕ) : X Q 0 ≤ (X Q t)^4 := (X_mono Q (Nat.zero_le t)).trans
    (le_self_pow₀ (X_gt_one Q t).le (by decide))
  let slots (t : ℕ) := exists_slot_bounded h.hn
    (h.large.trans (hl t)) (h.wide.trans (hl t)) (h.hv t)
  exact ⟨⟨h, fun t => (slots t).choose, fun t => (slots t).choose_spec.1,
    fun t => (slots t).choose_spec.2.1, fun t => (slots t).choose_spec.2.2⟩⟩

variable (s : Supply Q)

abbrev stage (j : ℕ) (i : Fin (k Q)) : Slot := s.site (j*k Q + i.val)
abbrev block (r : ℕ) (ji : Fin r × Fin (k Q)) : Slot := s.stage ji.1.val ji.2

theorem site_X (t : ℕ) (a : (s.site t).Label) :
    X Q t * ((s.site t).bin a).x ≤ X Q (t+1) := by
  obtain ⟨p,hp⟩ := card_pos.mp ((s.site t).bin a).m_pos
  exact (mul_le_mul_of_nonneg_left ((((s.site t).bin a).lo p hp).trans
    ((s.adm t).hi a p hp).le) (X_pos ..).le).trans (s.ranges.next t)

theorem site_lower (t : ℕ) : ∀ p ∈ (s.site t).S, X Q t < (p : ℝ) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact (lt_self_pow₀ (X_gt_one Q t) (by decide : 1 < 4)).trans_le
    (((s.adm t).lo a).trans (((s.site t).bin a).lo p ha))

theorem site_upper (t : ℕ) : ∀ p ∈ (s.site t).S, (p : ℝ) < X Q (t+1) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact ((s.adm t).hi a p ha).trans_le
    ((le_mul_of_one_le_left (by have := X_pos Q t; positivity)
      (X_gt_one Q t).le).trans (s.ranges.next t))

theorem site_separate : StageBins.Separate s.site := by
  have disj (i j : ℕ) (h : i < j) : Disjoint (s.site i).S (s.site j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    exact (s.site_lower j p hj).not_ge ((s.site_upper i p hi).le.trans (X_mono Q h))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj i j h
  · exact (disj j i h).symm

theorem stage_separate (j : ℕ) : StageBins.Separate (s.stage j) := by
  intro i i' h
  exact s.site_separate (show j*k Q + i.val ≠ j*k Q + i'.val from
    fun he => h (Fin.ext (Nat.add_left_cancel he)))

theorem stage_lower (j : ℕ) : ∀ p ∈ StageBins.S (s.stage j), X Q (j*k Q) < (p : ℝ) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (X_mono Q (Nat.le_add_right _ i.val)).trans_lt (s.site_lower _ p hi)

theorem stage_upper (j : ℕ) :
    ∀ p ∈ StageBins.S (s.stage j), (p : ℝ) < X Q ((j+1)*k Q) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  apply (s.site_upper (j*k Q + i.val) p hi).trans_le
  apply X_mono
  rw [Nat.succ_mul, Nat.add_assoc]
  exact Nat.add_le_add_left i.isLt _

theorem stage_coprime (j : ℕ) {M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ X Q (j*k Q)) :
    (StageBins.q (s.stage j)).Coprime M := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun a _ =>
    Nat.Coprime.prod_left fun p hp => ?_
  have hmem : p ∈ StageBins.S (s.stage j) :=
    mem_biUnion.mpr ⟨i, mem_univ _, (s.stage j i).bin_subset a hp⟩
  have hprime := StageBins.prime _ hmem
  exact hprime.coprime_iff_not_dvd.mpr fun hd =>
    (s.stage_lower j p hmem).not_ge (h p hprime hd)

theorem block_separate (r : ℕ) : StageBins.Separate (s.block r) := by
  have disj (i j : Fin r × Fin (k Q)) (h : i.1.val < j.1.val) :
      Disjoint (s.block r i).S (s.block r j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hlo := s.stage_lower j.1.val p (mem_biUnion.mpr ⟨j.2, mem_univ _, hj⟩)
    have hhi := s.stage_upper i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
    exact hlo.not_ge (hhi.le.trans (X_mono Q (Nat.mul_le_mul_right _ h)))
  rintro ⟨i,x⟩ ⟨j,y⟩ hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact disj (i,x) (j,y) h
  · have he : i = j := Fin.ext h
    subst j
    exact s.stage_separate i.val (show x ≠ y by rintro rfl; exact hij rfl)
  · exact (disj (j,y) (i,x) h).symm

theorem block_lower (r : ℕ) : ∀ p ∈ StageBins.S (s.block r), 2*Q < p := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have hl := s.stage_lower i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
  have hQ : (2 : ℝ) ≤ Q := by exact_mod_cast s.ranges.hQ
  have h : 2*(Q : ℝ) < (p : ℝ) :=
    (le_self_pow₀ (by linarith : 1 ≤ 2*(Q : ℝ)) (by decide : (2 : ℕ) ≠ 0)).trans_lt
      ((s.ranges.base.trans (X_mono Q (Nat.zero_le _))).trans_lt hl)
  exact_mod_cast h

/-- A consecutive family of one-step growth bounds telescopes. -/
private theorem chain (Y : ℕ → ℝ) {r : ℕ} (f : Fin r → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, Y i.val * f i ≤ Y (i.val+1)) :
    Y 0 * ∏ i, f i ≤ Y r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (ih (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => h i.castSucc))
        (hf _)).trans (h (Fin.last r))

theorem stage_X (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) * Fixed.X (chosen (s.stage j) a) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.succ_mul]
  exact chain (fun i => X Q (j*k Q + i))
    (fun i => (chosen (s.stage j) a i).x)
    (fun i => (chosen (s.stage j) a i).x_pos.le) (fun i => s.site_X _ (a i))

theorem block_X (r : ℕ) (a : Label (s.block r)) :
    X Q 0 * Fixed.X (chosen (s.block r) a) ≤ X Q (r*k Q) := by
  rw [Fixed.X, Fintype.prod_prod_type]
  have h := chain (fun j => X Q (j*k Q))
    (fun j : Fin r => Fixed.X (chosen (s.stage j.val) (fun i => a (j,i))))
    (fun _ => (Fixed.X_pos _).le) (fun j => s.stage_X j.val (fun i => a (j,i)))
  rw [zero_mul] at h
  exact h

theorem stage_x_le (j : ℕ) (a : Label (s.stage j)) (i : Fin (k Q)) :
    (chosen (s.stage j) a i).x ≤ Fixed.X (chosen (s.stage j) a) := by
  let b := chosen (s.stage j) a
  rw [Fixed.X, ← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (b i).x_pos.le (one_le_prod₀ fun j _ => (b j).hx)

theorem stage_cap (j : ℕ) (hj : j < m Q) (a : Label (s.stage j)) :
    Fixed.cap (chosen (s.stage j) a) ≤ R Q j := by
  let b := chosen (s.stage j) a
  have hu : Fixed.X b ≤ X Q ((j+1)*k Q) :=
    (le_mul_of_one_le_left (Fixed.X_pos b).le (X_gt_one Q (j*k Q)).le).trans (s.stage_X j a)
  calc
    _ ≤ ∏ _ : Fin (k Q), Chowla.Sample.Schedule.cmp Q j := by
      refine prod_le_prod₀ (fun i _ => (b i).cap_pos.le) (fun i _ => ?_)
      exact ((s.adm _).cap (a i)).trans
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (b i).x_pos
          ((s.stage_x_le j a i).trans hu)) (by positivity)).trans (s.ranges.cap j hj))
    _ = R Q j := by rw [prod_const, card_univ, Fintype.card_fin]; rfl

theorem stage_v (Q j : ℕ) (i : Fin (k Q)) :
    v Q (j*k Q + i.val) = v Q (j*k Q) := by
  unfold v
  by_cases hj : j < h Q
  · have hu : j*k Q + i.val < h Q*k Q := by
      calc
        _ < j*k Q + k Q := Nat.add_lt_add_left i.isLt _
        _ = (j+1)*k Q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hj
    rw [ite_eq_left hu, ite_eq_left ((Nat.le_add_right _ _).trans_lt hu)]
  · have hl := Nat.mul_le_mul_right (k Q) (not_lt.mp hj)
    rw [ite_eq_right (not_lt.mpr (hl.trans (Nat.le_add_right _ _))),
      ite_eq_right (not_lt.mpr hl)]

theorem stage_budget (j : ℕ) :
    StageBins.budget (s.stage j) ≤ 8 * k Q / v Q (j*k Q) := by
  have hv : 0 < v Q (j*k Q) := zero_lt_one.trans_le (s.ranges.hv _)
  calc
    _ ≤ ∑ _ : Fin (k Q), 8 / v Q (j*k Q) := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num) hv ?_
      rw [← stage_v Q j i]
      exact s.volume _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Supply
end Chowla.Bins
end
end

-- Chowla.Witness.Split
/-! # Splitting a centered mean into residue classes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Extract Chowla.Reverse Chowla.LinearForms

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

/-- Sum the centered lift over the complete cyclic group. -/
theorem placed_sum (hf : Supported N f) (hL : 10 * N ≤ L) :
    (∑ x, (placed L f x).re) = ∑ i ∈ Finset.range N, (f i).re := by
  have hval (i : ℕ) (hi : i ∈ Finset.range N) : (i : ZMod L).valMinAbs = (i : ℤ) := by
    have hlt := Finset.mem_range.mp hi
    have hc : Centered L i := ⟨by omega, by omega⟩
    simpa only [Int.cast_natCast] using hc.val
  symm
  refine Finset.sum_of_injOn (fun i : ℕ => (i : ZMod L)) ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i hi j hj he
    have h := congrArg ZMod.valMinAbs he
    change (i : ZMod L).valMinAbs = (j : ZMod L).valMinAbs at h
    rw [hval i hi, hval j hj] at h
    exact Int.ofNat_inj.mp h
  · intro x _ hx
    have hnx : x.valMinAbs ∉ window N := by
      intro hm
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hm
      apply hx
      refine ⟨x.valMinAbs.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change (↑x.valMinAbs.toNat : ZMod L) = x
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀, ZMod.coe_valMinAbs]
    simp [placed, hf _ hnx]
  · intro i hi
    rw [placed, hval i hi]

omit [NeZero L] in
theorem sum_strands (hf : Supported N f) (hp : 0 < p) :
    (∑ i ∈ Finset.range N, (f i).re) =
      ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range N, (strand p a f j).re := by
  rw [← Finset.sum_product' (Finset.range p) (Finset.range N)
    (fun a j => (strand p a f j).re)]
  let e : ℕ → ℕ × ℕ := fun i => (i % p, i / p)
  refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
  · intro x _ y _ he
    have h := congrArg (fun r => r.1 + p * r.2) he
    simpa only [e, Nat.mod_add_div] using h
  · intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
      Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (Finset.mem_range.mp hi))⟩
  · rintro ⟨a, j⟩ haj hne
    have ha := Finset.mem_range.mp (Finset.mem_product.mp haj).1
    change a < p at ha
    have hnj : a + p * j ∉ Finset.range N := by
      intro hlt
      apply hne
      refine ⟨a + p * j, hlt, ?_⟩
      simp only [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left a j hp, Nat.div_eq_of_lt ha, zero_add]
    have hn : ((a : ℤ) + p * (j : ℤ)) ∉ window N := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      simp only [Finset.mem_range] at hnj
      simp only [window, Finset.mem_Ico]
      omega
    simp only [strand, hf _ hn, Complex.zero_re]
  · intro i _
    simp only [e, strand, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- The zeroth Gowers moment of the lift is the sum of the moments
    of the lifted rows, with all means taken in the same ambient group. -/
theorem placed_zero_moment (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    (gowersMoment 0 (placed L f)).re =
      ∑ a ∈ Finset.range p, (gowersMoment 0 (placed L (strand p a f))).re := by
  simp only [gowersMoment, expect_re]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [placed_sum hf hL, sum_strands hf hp, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact (placed_sum (strand_supported hf (Finset.mem_range.mp ha)) hL).symm

variable {a : ℕ}

/-- The steps capable of joining two points in a length-N window. -/
def short (L : ℕ) [NeZero L] (N : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun h => |h.valMinAbs| < (N : ℤ)

/-- The corresponding set of row increments. -/
def scaled (L : ℕ) [NeZero L] (N p : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun k => |(p : ℤ) * k.valMinAbs| < (N : ℤ)

omit [NeZero L] in
theorem short_of_scaled (hp : 0 < p) (k : ℤ) (hk : |(p : ℤ) * k| < (N : ℤ)) :
    |k| < (N : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at hk
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ (p : ℤ))) hk

theorem short_cast (hL : 10 * N ≤ L) (k : ℤ) (hk : |k| < (N : ℤ)) :
    (k : ZMod L).valMinAbs = k := by
  obtain ⟨h₀, h₁⟩ := abs_lt.mp hk
  exact Centered.val ⟨by omega, by omega⟩

theorem sum_short_multiples (hL : 10 * N ≤ L) (hp : 0 < p) (F : ℤ → ℝ) :
    (∑ h ∈ short L N with (p : ℤ) ∣ h.valMinAbs, F h.valMinAbs) =
      ∑ k ∈ scaled L N p, F ((p : ℤ) * k.valMinAbs) := by
  have hv (k : ZMod L) (hk : k ∈ scaled L N p) :
      (↑((p : ℤ) * k.valMinAbs) : ZMod L).valMinAbs = (p : ℤ) * k.valMinAbs :=
    short_cast hL _ (Finset.mem_filter.mp hk).2
  symm
  refine Finset.sum_bij (fun k _ => (↑((p : ℤ) * k.valMinAbs) : ZMod L)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [short, Finset.mem_filter, Finset.mem_univ, true_and, hv k hk]
    exact ⟨(Finset.mem_filter.mp hk).2, dvd_mul_right _ _⟩
  · intro k hk k' hk' he
    have hh := congrArg ZMod.valMinAbs he
    rw [hv k hk, hv k' hk'] at hh
    exact ZMod.injective_valMinAbs (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hh)
  · intro h hh
    obtain ⟨hh', k, hk⟩ := Finset.mem_filter.mp hh
    have hs : |h.valMinAbs| < (N : ℤ) := (Finset.mem_filter.mp hh').2
    rw [hk] at hs
    have hk' := short_cast hL k (short_of_scaled hp k hs)
    refine ⟨(k : ZMod L), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk']; exact hs⟩
    · rw [hk', ← hk, ZMod.coe_valMinAbs]
  · intro k hk
    rw [hv k hk]

omit [NeZero L] in
theorem derivative_zero {G : Type*} [AddCommGroup G] (h : G) :
    multiplicativeDerivative (fun _ : G => 0) h = fun _ => 0 := by
  funext x
  simp [multiplicativeDerivative]

omit [NeZero L] in
theorem gowersMoment_zero {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) :
    gowersMoment s (fun _ : G => 0) = 0 := by
  induction s with
  | zero => simp [gowersMoment]
  | succ s ih => simp [gowersMoment, derivative_zero, ih]

theorem strand_moment_succ (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p) (s : ℕ) :
    (gowersMoment (s + 1) (placed L (strand p a f))).re =
      (∑ k ∈ scaled L N p, (gowersMoment s (placed L (strand p a
        (multiplicativeDerivative f (p * k.valMinAbs))))).re) / L := by
  rw [gowersMoment, expect_re, Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have hzero (k : ZMod L) (_ : k ∈ Finset.univ) (hk : k ∉ scaled L N p) :
      (gowersMoment s (multiplicativeDerivative (placed L (strand p a f)) k)).re = 0 := by
    have hn : ¬ |(p : ℤ) * k.valMinAbs| < (N : ℤ) := by simpa [scaled] using hk
    rw [strand_diff_zero hf hL ha hn, gowersMoment_zero, Complex.zero_re]
  rw [← Finset.sum_subset (Finset.subset_univ (scaled L N p)) hzero]
  apply Finset.sum_congr rfl
  intro k hk
  have hks := short_of_scaled (N := N) (by omega : 0 < p) k.valMinAbs (Finset.mem_filter.mp hk).2
  rw [placed_derivative (strand_supported hf ha) hL hks, strand_derivative]

end Chowla.Witness
end
end

-- Chowla.Witness.Recursion
/-! # Two recursions for the local powers

The exact row expression and the box with sampled steps agree at order
zero. At higher orders their recursions differ only by the step weights
on the central window.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

def rowPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  (p : ℝ) ^ s * ∑ a ∈ Finset.range p, (gowersMoment s (placed L (strand p a f))).re

def gridPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  box (List.replicate s (grid L p)) (placed L f)

theorem power_zero (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    gridPower 0 L p f = rowPower 0 L p f := by
  rw [gridPower, rowPower, List.replicate_zero, box_nil, pow_zero, one_mul,
    ← placed_zero_moment hf hL hp, gowersMoment, expect_re]

theorem rowPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) (s : ℕ) :
    rowPower (s + 1) L p f = ∑ h ∈ short L N, ideal L p h *
      rowPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  simp only [ideal, ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_short_multiples hL hp (fun t =>
    (p : ℝ) / L * rowPower s L p (multiplicativeDerivative f t))]
  unfold rowPower
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := scaled L N p)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [strand_moment_succ hf hL (Finset.mem_range.mp ha), ← Finset.mul_sum, ← Finset.mul_sum, pow_succ]
  ring

theorem box_zero {G : Type*} [AddCommGroup G] [Fintype G] (A : List (Dir G)) :
    box A (fun _ => 0) = 0 := by
  induction A with
  | nil => simp
  | cons Q A ih =>
    rw [box_cons]
    simp [derivative_zero, ih]

theorem gridPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (p s : ℕ) :
    gridPower (s + 1) L p f = ∑ h ∈ short L N, mu L p h *
      gridPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  let A := List.replicate s (grid L p)
  let F := fun h => box A (multiplicativeDerivative (placed L f) h)
  unfold gridPower
  rw [List.replicate_succ, box_cons, pairs, Finset.expect_product]
  change (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) = _
  rw [mu_expect]
  have hzero (h : ZMod L) (_ : h ∈ Finset.univ) (hh : h ∉ short L N) :
      mu L p h * F h = 0 := by
    have hn : ¬ |h.valMinAbs| < (N : ℤ) := by simpa [short] using hh
    unfold F
    rw [placed_diff_zero hf hL hn, box_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (short L N)) hzero]
  apply Finset.sum_congr rfl
  intro h hh
  unfold F
  rw [placed_derivative hf hL (Finset.mem_filter.mp hh).2]

end Chowla.Witness
end
end

-- Chowla.Witness.Error
/-! # Boundary error when transferring row powers

The distribution of differences of two multiples differs from the
constant density on centered multiples by O((N/L)^2) in total variation
on the short window. Keeping the support factor at each step supplies
an extra N/L in the final estimate.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

theorem ideal_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |ideal L p h|) ≤ 3 * ((N : ℝ) / L) := by
  refine le_trans (le_of_eq ?_) (ideal_mass hp hpn hl)
  apply Finset.sum_congr rfl
  intro h _
  exact abs_of_nonneg (by unfold ideal; split <;> positivity)

theorem mu_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |mu L p h|) ≤ 103 * ((N : ℝ) / L) := by
  have hu : (N : ℝ) / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast NeZero.pos L)]
    exact_mod_cast (by omega : N ≤ L)
  calc
    _ ≤ ∑ h ∈ short L N, (|mu L p h - ideal L p h| + |ideal L p h|) := by
      apply Finset.sum_le_sum
      intro h _
      exact le_trans (le_of_eq (by rw [sub_add_cancel])) (abs_add_le _ _)
    _ ≤ 100 * ((N : ℝ) / L)^2 + 3 * ((N : ℝ) / L) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (mu_distance hp hpn hl) (ideal_abs_mass hp hpn hl)
    _ ≤ _ := by nlinarith [show 0 ≤ (N : ℝ) / L by positivity]

omit [NeZero L] in
theorem abs_sum_weights {X : Type*} (A : Finset X) (w v : X → ℝ) {a b : ℝ}
    (ha : (∑ i ∈ A, |w i|) ≤ a) (hb : 0 ≤ b) (hv : ∀ i ∈ A, |v i| ≤ b) :
    |∑ i ∈ A, w i * v i| ≤ a * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)

theorem grid_bound (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f| ≤ 103^s * ((N : ℝ) / L)^(s+1) := by
  induction s generalizing f with
  | zero =>
    rw [gridPower, List.replicate_zero, box_nil, Fintype.expect_eq_sum_div_card, ZMod.card,
      placed_sum hf hl, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L), pow_zero, one_mul, pow_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (hu i)
      _ = N := by simp
  | succ s ih =>
    rw [gridPower_succ hf hl]
    refine le_trans (abs_sum_weights _ _ _ (mu_abs_mass hp hpn hl)
      (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity) (fun h _ =>
        ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))) ?_
    rw [pow_succ 103, pow_succ _ (s+1)]
    exact le_of_eq (by ring)

def leakage : ℕ → ℝ
  | 0 => 0
  | s + 1 => 100 * 103^s + 3 * leakage s

omit [NeZero L] in
theorem leakage_nonneg (s : ℕ) : 0 ≤ leakage s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => rw [leakage]; positivity

/-- Compare local row moments and the cyclic box at the same order. -/
theorem power_error (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f - rowPower s L p f| ≤ leakage s * ((N : ℝ) / L)^(s+2) := by
  induction s generalizing f with
  | zero => simp only [power_zero hf hl hp, sub_self, abs_zero, leakage, zero_mul, le_refl]
  | succ s ih =>
    let g : ZMod L → ℝ := fun h => gridPower s L p (multiplicativeDerivative f h.valMinAbs)
    let r : ZMod L → ℝ := fun h => rowPower s L p (multiplicativeDerivative f h.valMinAbs)
    have he : gridPower (s + 1) L p f - rowPower (s + 1) L p f =
        (∑ h ∈ short L N, (mu L p h - ideal L p h) * g h) +
        ∑ h ∈ short L N, ideal L p h * (g h - r h) := by
      rw [gridPower_succ hf hl, rowPower_succ hf hl hp, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold g r
      ring
    rw [he]
    have hn := leakage_nonneg s
    have h₁ := abs_sum_weights (short L N) (fun h => mu L p h - ideal L p h) g
      (mu_distance hp hpn hl) (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity)
      (fun h _ => grid_bound hp hpn hl (support_derivative hf _)
        (multiplicativeDerivative_norm_le_one f hu _) s)
    have h₂ := abs_sum_weights (short L N) (ideal L p) (fun h => g h - r h)
      (ideal_abs_mass hp hpn hl) (b := leakage s * ((N : ℝ) / L)^(s+2)) (by positivity)
      (fun h _ => ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [leakage]
    exact le_of_eq (by ring)

end Chowla.Witness
end
end

-- Chowla.Witness.Lower
/-! # Lower bounds from normalized row Gowers norms

The rows may have their exact lengths or any larger padding up to the
ambient word length. The cube-count bound is uniform in the choice of
padding.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {L N p a M s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Average of normalized row energies with possibly varying lengths. -/
def rowEnergy (s : ℕ) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)

theorem window_gowers_nonneg (hs : 0 < s) (M : ℕ) (f : ℤ → ℂ) :
    0 ≤ finiteSupportGowersNorm s (window M) f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * M ≤ 10 * M + 1 by omega)
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  exact restrictedGowersNorm_nonneg _ _ _

theorem rowEnergy_nonneg (hs : 0 < s) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) :
    0 ≤ rowEnergy s m S f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    pow_nonneg (window_gowers_nonneg hs _ _) _

theorem rowEnergy_le_one (hs : 0 < s) (m : ℕ → ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (hu : ∀ x, ‖f x‖ ≤ 1) :
    rowEnergy s m S f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply Finset.expect_le hS
  intro p hp'
  apply Finset.expect_le ⟨0, Finset.mem_range.mpr (hp p hp')⟩
  intro a _
  have h := window_fits (show 10 * m p a ≤ 10 * m p a + 1 by omega)
  exact Direct.finiteSupportGowersNorm_pow_le_one_of_embedding h.reflects j
    (strand p a f) (fun _ _ => hu _)

/-- The cost of normalizing a single progression by the number of its cubes. -/
def cubeLoss (s : ℕ) : ℝ := (2 * ((s : ℝ) + 1)) ^ (s + 1)

theorem cubeLoss_pos (s : ℕ) : 0 < cubeLoss s := by
  unfold cubeLoss
  positivity

theorem cover_count (s : ℕ) (ha : a < p) (hM : 0 < M) (hm : N ≤ a + p * M) :
    (N : ℝ) ^ (s + 1) ≤ cubeLoss s * (p : ℝ) ^ (s + 1) * Nat.card (Cube s M) := by
  have hpm : p ≤ p * M := Nat.le_mul_of_pos_right p hM
  have h : N ≤ 2 * p * M := by rw [mul_assoc]; omega
  have hu : N ^ (s + 1) ≤ (2 * (s + 1)) ^ (s + 1) * p ^ (s + 1) * Nat.card (Cube s M) := by
    calc
      _ ≤ (2 * p * M) ^ (s + 1) := Nat.pow_le_pow_left h _
      _ = (2 * p) ^ (s + 1) * M ^ (s + 1) := mul_pow _ _ _
      _ ≤ (2 * p) ^ (s + 1) * ((s + 1) ^ (s + 1) * Nat.card (Cube s M)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hM)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  unfold cubeLoss
  exact_mod_cast hu

variable [NeZero L]

theorem strand_moment (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    (gowersMoment s (placed L (strand p a f))).re =
      (Nat.card (Cube s M) : ℝ) * rowNorm s M f p a ^ (2^s) / (L : ℝ) ^ (s + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hl' : 10 * M ≤ L := by omega
  have he : (window M).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h := (window_fits hl').reflects
  rw [placed_eq (support_strand hf ha hm) hl', gowersMoment_imageExtension_re h, ZMod.card,
      ← finiteSupportGowersNorm_pow_mul_count h he]
  rfl

theorem individual_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    ((N : ℝ) / L) ^ (s + 1) * rowNorm s M f p a ^ (2^s) ≤
      cubeLoss s * (p : ℝ) ^ (s + 1) * (gowersMoment s (placed L (strand p a f))).re := by
  have hrow : 0 ≤ rowNorm s M f p a := window_gowers_nonneg hs _ (strand p a f)
  rw [strand_moment hs hl hf ha hM hMN hm, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
    ← mul_assoc _ (Nat.card (Cube s M) : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cover_count s ha hM hm)
    (pow_nonneg hrow _)) (by positivity)

theorem row_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (hp : 0 < p) (hm : ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) *
      (𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)) ≤ cubeLoss s * rowPower s L p f := by
  rw [Finset.mul_expect]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ 𝔼 a ∈ Finset.range p, cubeLoss s * (p : ℝ) ^ (s + 1) *
          (gowersMoment s (placed L (strand p a f))).re := by
      apply Finset.expect_le_expect
      intro a ha
      obtain ⟨h₀, h₁, h₂⟩ := hm a (Finset.mem_range.mp ha)
      exact individual_lower hs hl hf (Finset.mem_range.mp ha) h₀ h₁ h₂
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_eq_sum_div_card, Finset.card_range, rowPower, pow_succ]
      field_simp

/-- Lower bound for the cyclic mean before choosing the period. -/
theorem mean_lower (hs : 0 < s) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p ∧ p ≤ N)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) * rowEnergy s m S f ≤
      cubeLoss s * ((𝔼 p ∈ S, gridPower s L p f) + leakage s * ((N : ℝ) / L) ^ (s + 2)) := by
  rw [rowEnergy, Finset.mul_expect,
    ← Finset.expect_const hS (leakage s * ((N : ℝ) / L) ^ (s + 2)),
    ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro p hp'
  obtain ⟨hp₀, hpN⟩ := hp p hp'
  refine (row_lower hs hl hf hp₀ (hm p hp')).trans ?_
  apply mul_le_mul_of_nonneg_left _ (cubeLoss_pos _).le
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (by
    rw [abs_sub_comm]; exact power_error hp₀ hpN hl hf hu s))

end Chowla.Witness
end
end

-- Chowla.Witness.Period
/-! # Choosing the period to absorb the boundary error -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

def padding (s : ℕ) : ℝ := 10 + 2 * cubeLoss s * leakage s

def transferLoss (s : ℕ) : ℝ := 2 * cubeLoss s * (padding s + 1) ^ (s + 1)

theorem padding_ge (s : ℕ) : 10 ≤ padding s := by
  have hc := cubeLoss_pos s
  have he := leakage_nonneg s
  unfold padding
  exact le_add_of_nonneg_right (by positivity)

theorem transferLoss_pos (s : ℕ) : 0 < transferLoss s := by
  have hc := cubeLoss_pos s
  have ha := padding_ge s
  unfold transferLoss
  positivity

/-- Choose the period at a fixed multiple of the word length divided by
    the observed row energy. -/
theorem choose_period (s : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ L : ℕ, 10 * N ≤ L ∧
      2 * cubeLoss s * leakage s * ((N : ℝ) / L) ≤ δ ∧
      δ ≤ (padding s + 1) * ((N : ℝ) / L) := by
  let L := ⌈padding s * N / δ⌉₊
  have ha := padding_ge s
  have h₀ : padding s * N ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hl : 10 * N ≤ L := by
    have hh : 10 * (N : ℝ) ≤ L := calc
      _ ≤ padding s * N := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * δ := h₀
      _ ≤ L := mul_le_of_le_one_right (Nat.cast_nonneg _) hδ'
    exact_mod_cast hh
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨L, hl, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hL, mul_comm δ]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold padding; linarith) (Nat.cast_nonneg _)) h₀
  · rw [← mul_div_assoc, le_div_iff₀ hL, mul_comm δ]
    have h₁ : (L : ℝ) < padding s * N / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : ((L : ℝ) - 1) * δ ≤ padding s * N :=
      (le_div_iff₀ hδ).mp (sub_le_iff_le_add.mpr h₁.le)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

theorem absorb (s : ℕ) {δ u g : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hb : 2 * cubeLoss s * leakage s * u ≤ δ) (hc : δ ≤ (padding s + 1) * u)
    (hm : u ^ (s + 1) * δ ≤ cubeLoss s * (g + leakage s * u ^ (s + 2))) :
    δ ^ (s + 2) ≤ transferLoss s * g := by
  have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hu (s+1))
  have hm' : u ^ (s + 1) * δ ≤ 2 * cubeLoss s * g := by
    rw [pow_succ _ (s+1)] at hm
    linarith
  have ha := padding_ge s
  calc
    _ = δ ^ (s + 1) * δ := pow_succ _ _
    _ ≤ ((padding s + 1) * u) ^ (s + 1) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hc _) hδ
    _ = (padding s + 1) ^ (s + 1) * (u ^ (s + 1) * δ) := by rw [mul_pow, mul_assoc]
    _ ≤ (padding s + 1) ^ (s + 1) * (2 * cubeLoss s * g) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by unfold transferLoss; ring

end Chowla.Witness
end
end

-- Chowla.Witness.Join
/-! # Concatenating coprime arithmetic progressions

A quantitative bound valid with exact individual progression lengths
and also when the rows have been padded by zeros to a common length.
The constants and exponents are independent of all scale parameters.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Gowers order after concatenating one repeated block of order s. -/
def joinOrder (s : ℕ) : ℕ := 2 ^ s - 1

def joinPower (s : ℕ) : ℕ := (s + 2) * 2 ^ depth s

def joinLoss (s : ℕ) : ℝ := transferLoss s ^ (2 ^ depth s)

theorem joinOrder_pos (hs : 0 < s) : 0 < joinOrder s :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hs.ne')

theorem joinPower_pos (s : ℕ) : 0 < joinPower s := by unfold joinPower; positivity

theorem joinLoss_pos (s : ℕ) : 0 < joinLoss s := pow_pos (transferLoss_pos s) _

/-- The cyclic box bound after transport back to the integer word. -/
theorem global_upper {L : ℕ} [NeZero L] (hs : 0 < s)
    (hP : 0 < P) (hN : 4 * P ≤ N) (hl : 10 * N ≤ L)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, gridPower s L p f) ^ (2 ^ depth s) ≤
      finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card) := by
  have hL : 4 * P ≤ L := by omega
  have hplaced : ∀ x, ‖placed L f x‖ ≤ 1 := fun _ => hu _
  refine (cyclic_join hP hL hS hband hc hs hplaced).trans (add_le_add ?_ ?_)
  · rw [placed_eq hf hl]
    refine pow_le_pow_left₀ ?_ ((window_fits hl).gowersNorm_le (joinOrder_pos hs) f) _
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (joinOrder_pos hs).ne'
    rw [hj]
    exact gowersNorm_nonneg _ _
  · apply mul_le_mul_of_nonneg_left _ (cost_nonneg _)
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast (by omega : N ≤ L))

/-- Quantitative concatenation, allowing an independent amount of zero
    padding for each progression. -/
theorem join (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    rowEnergy s m S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  have hδ := rowEnergy_nonneg hs m S f
  have hps (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ N := by
    obtain ⟨h, h'⟩ := hband p hp
    omega
  rcases hδ.eq_or_lt with he | hpos
  · rw [← he, zero_pow (joinPower_pos s).ne']
    have h₀ := joinLoss_pos s
    have h₁ := window_gowers_nonneg (joinOrder_pos hs) N f
    have h₂ := cost_nonneg s
    positivity
  obtain ⟨L, hl, hb, hd⟩ := choose_period s (by omega : 0 < N) hpos
    (rowEnergy_le_one hs m hS (fun p hp => (hps p hp).1) hu)
  let : NeZero L := ⟨by omega⟩
  have hh := mean_lower hs hl hf hu hS hps hm
  have ha := absorb s hδ (by positivity) hb hd hh
  rw [joinPower, pow_mul, joinLoss]
  refine (pow_le_pow_left₀ (pow_nonneg hδ _) ha (2 ^ depth s)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (global_upper hs hP hN hl hS hband hc hf hu)
    (pow_nonneg (transferLoss_pos s).le _)

/-- Equal-length zero-padded progressions as used in both extraction cases. -/
theorem join_rows {M : ℕ} (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M) :
    rows s M S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  refine join (m := fun _ _ => M) hs hP hN hS hband hc hf hu ?_
  intro p hp a _
  exact ⟨hM, hMN, (hcover.trans (Nat.mul_le_mul_right _ (hband p hp).1)).trans
    (Nat.le_add_left _ _)⟩

end Chowla.Witness
end
end

-- Chowla.Witness.Exact
/-! # Concatenation on the exact progression intervals -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s p a i : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Exact number of terms in the progression a + p i < N. -/
def rowLength (N p a : ℕ) : ℕ := (N - a + p - 1) / p

theorem lt_rowLength (hp : 0 < p) : i < rowLength N p a ↔ a + p * i < N := by
  rw [rowLength, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.succ_mul,
    Nat.mul_comm i p]
  omega

theorem rowLength_eq_card (hp : 0 < p) (N a : ℕ) :
    rowLength N p a = ((Finset.range N).filter fun i => a + p * i < N).card := by
  have he : (Finset.range N).filter (fun i => a + p * i < N) =
      Finset.range (rowLength N p a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_rowLength hp]
    have h := Nat.le_mul_of_pos_left i hp
    omega
  rw [he, Finset.card_range]

theorem rowLength_spec (hp : 0 < p) (hpn : p ≤ N) (ha : a < p) :
    0 < rowLength N p a ∧ rowLength N p a ≤ N ∧ N ≤ a + p * rowLength N p a := by
  constructor
  · exact (lt_rowLength hp).mpr (by simp; omega)
  constructor
  · exact le_of_not_gt fun h => by
      have := (lt_rowLength hp).mp h
      have := Nat.le_mul_of_pos_left N hp
      omega
  · exact le_of_not_gt fun h => (lt_irrefl _) ((lt_rowLength hp).mpr h)

theorem strand_mem (hp : 0 < p) {x : ℤ} (hx : x ∈ window (rowLength N p a)) :
    (a : ℤ) + p * x ∈ window N := by
  obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp hx
  have h : x.toNat < rowLength N p a := by omega
  have h' : (a : ℤ) + p * (x.toNat : ℤ) < N := by exact_mod_cast (lt_rowLength hp).mp h
  rw [Int.toNat_of_nonneg h₀] at h'
  exact Finset.mem_Ico.mpr ⟨by positivity, h'⟩

/-- The exact-length progression inequality. Only the values on the
    integer interval are constrained. -/
theorem join_exact (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hu : ∀ x ∈ window N, ‖f x‖ ≤ 1) :
    rowEnergy s (rowLength N) S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  let g : ℤ → ℂ := fun x => if x ∈ window N then f x else 0
  have hg : ∀ x ∈ window N, f x = g x := fun x hx => (ite_eq_left hx).symm
  have hgu : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ window N
    · rw [← hg x hx]
      exact hu x hx
    · simp only [g, ite_eq_right hx, norm_zero, zero_le_one]
  have hgs : Supported N g := fun _ hx => ite_eq_right hx
  have hr : rowEnergy s (rowLength N) S f = rowEnergy s (rowLength N) S g := by
    apply Finset.expect_congr rfl
    intro p hp
    apply Finset.expect_congr rfl
    intro a _
    have he : rowNorm s (rowLength N p a) f p a = rowNorm s (rowLength N p a) g p a := by
      apply finiteSupportGowersNorm_congr_on
      intro x hx
      exact hg _ (strand_mem (hP.trans_le (hband p hp).1) hx)
    rw [he]
  rw [hr, finiteSupportGowersNorm_congr_on _ _ _ _ hg]
  refine join hs hP hN hS hband hc hgs hgu ?_
  intro p hp a ha
  obtain ⟨h₀,h₁⟩ := hband p hp
  exact rowLength_spec (hP.trans_le h₀) (by omega) ha

end Chowla.Witness
end
end

-- Chowla.Extract.Prime
/-! # The two dyadic prime intervals at the first scale

All estimates concern individual finite words. Fixing a lower bound for
the mean of the short cubes determines the diagonal cutoff first. The
sieve precision can then be chosen independently of the prime scale. -/

noncomputable section
noncomputable section
open Filter Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {N P J H R s K : ℕ} {B : ℤ → ℂ} {A δ : ℝ}

/-- The least number of positions per residue needed to cover the word. -/
def padded (N J : ℕ) : ℕ := (N + J - 1) / J

theorem padded_cover (N : ℕ) (hJ : 0 < J) :
    N ≤ J * padded N J ∧ J * padded N J < N + J := by
  have hd := Nat.mod_add_div (N + J - 1) J
  have hm := Nat.mod_lt (N + J - 1) hJ
  unfold padded
  omega

theorem padded_band (hJ : 0 < J) (hN : 2*J ≤ N) (j : ℕ) (hj : j ∈ primes J) :
    0 < j ∧ N ≤ j * padded N J ∧ j * padded N J ≤ 3*N := by
  obtain ⟨⟨hl,hu⟩, hprime⟩ := mem_primes.mp hj
  obtain ⟨hx,hy⟩ := padded_cover N hJ
  refine ⟨hprime.pos, hx.trans (Nat.mul_le_mul_right _ hl), ?_⟩
  have hw := Nat.mul_le_mul_right (padded N J) hu.le
  rw [mul_assoc] at hw
  omega

theorem padded_size (hJ : 0 < J) (hP : 0 < P) (hH : 2*K*J ≤ H)
    (hA : (H:ℝ) ≤ A * J) :
    2*P*K ≤ padded (P*H) J ∧
    (padded (P*H) J : ℝ) ≤ (A+1) * P := by
  obtain ⟨hx,hy⟩ := padded_cover (P*H) hJ
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      J * (2 * P * K) = P * (2*K*J) := by ring
      _ ≤ P*H := Nat.mul_le_mul_left _ hH
      _ ≤ _ := hx
  · have hu : (J:ℝ) * padded (P*H) J ≤ (P:ℝ)*H + J := by exact_mod_cast hy.le
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hJ : (0:ℝ) < J)).mp
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) P),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) J)]

theorem displacement (K : ℕ) (p : ℕ) (hp : p ∈ primes P)
    (j : ℕ) (hj : j ∈ primes J) : p*j*K ≤ 4*P*J*K := by
  have hp' := (mem_primes.mp hp).1.2.le
  have hj' := (mem_primes.mp hj).1.2.le
  exact Nat.mul_le_mul_right K ((Nat.mul_le_mul hp' hj').trans_eq (by ring))

theorem band_nonempty (hJ : 200^4 ≤ J) : (primes J).Nonempty := by
  by_contra h
  have hc := prime_count hJ
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
  exact (Nat.cast_pos.mpr (by omega : 0 < J) : (0:ℝ) < J).not_ge hc

/-- Explicit loss in the row moment for a given choice of sieve truncation. -/
def gain (s R : ℕ) (A δ : ℝ) : ℝ :=
  (δ^2 / (2 * patternCost (A+1)) / loss (2^s) R) ^ (2^(2^s))

theorem gain_pos (s : ℕ) (hR : 0 < R) (hA : 0 ≤ A) (hδ : 0 < δ) :
    0 < gain s R A δ := by
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have hl := loss_pos (2^s) hR
  unfold gain
  positivity

theorem band_rows_lower (hs : 0 < s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hH : 2*K*J ≤ H) (ha : 0 ≤ A) (hA : (H:ℝ) ≤ A * J)
    (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost (A+1)))
    (hdiag : ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < δ)
    (hlarge : 2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B) :
    gain s R A δ < rows (2^s) (padded (P*H) J) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hN : 2*J ≤ P*H := by
    have h := Nat.mul_le_mul_right J (show 2 ≤ 2*K by omega)
    exact (h.trans hH).trans (Nat.le_mul_of_pos_left _ hp')
  obtain ⟨hlo,hhi⟩ := padded_size hj' hp' hH hA
  have hS (p : ℕ) (h : p ∈ primes P) : p.Prime ∧ P ≤ p ∧ p < 2*P :=
    ⟨(mem_primes.mp h).2, (mem_primes.mp h).1⟩
  refine rows_lower hs hK (Nat.mul_pos hp' hH') hR hP hS (prime_count hp) hlo
    (by positivity) hhi (band_nonempty hj) (padded_band hj' hN) (displacement K)
    hsup hB hδ herr ?_
  exact lt_of_lt_of_le (by linarith only [hdiag]) hlarge

/-- At each fixed order and energy threshold, first choose a short window
K, then a bound for H/J. The lower bound is uniform in all subsequent
choices of P,H,J and of the original word. -/
theorem prime_rows_lower (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ {H J : ℕ} {B : ℤ → ℂ},
        200^4 ≤ J → 2*K*J ≤ H → (H:ℝ) ≤ A * J →
        Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
        2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
        c < rows (2^s) (padded (P*H) J) (primes J) B := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_diagonals_lt s hδ] with K hK hdiag
  intro A hA
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have he : 0 < δ^2 / (2 * patternCost (A+1)) := by positivity
  obtain ⟨R,hR,herr⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_loss_uniformity (by positivity : 0 < (2:ℕ)^s) he)).exists
  refine ⟨gain s R A δ, gain_pos s hR hA hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (threshold (2^s) R), eventually_ge_atTop (200^4:ℕ)]
    with P hp hP
  intro H J B hj hH hratio hsup hB hlarge
  exact band_rows_lower hs hK hR hp hP hj hH hA hratio hsup hB hδ
    (fun hq => herr hp hq 0 _) hdiag hlarge

end Chowla.Extract
end
end
