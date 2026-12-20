import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.PairRegular
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.PrimeRange
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.StandardPair

/-! Counts in the actual arithmetic progressions used on both
exposed ends of a column. -/

namespace GN06.ColumnGraph.Concrete.Stage
open GN06.Segments GN06.EdgeCorrelation GN06.EdgeFourier Finset
noncomputable section


variable {S : Segment} {s j : ℕ} {u v t Δ : ℤ} {q r : ℕ}

set_option maxRecDepth 16384 in
def densityLoss : ℝ := 9*(((2*(2^1450:ℕ) : ℕ)):ℝ)*(2*((2:ℝ)^160)^2+1)

variable (st : Stage S s j)
include st

set_option maxRecDepth 16384 in
theorem big_index : GridScale.start 5 ≤ j := by
  have he := st.exponent
  have hb : 2^32 ≤ 2^s := Nat.pow_le_pow_right (by decide) he
  exact (by decide : GridScale.start 5 ≤ 239*2^32).trans
    ((Nat.mul_le_mul_left 239 hb).trans st.index)

set_option maxRecDepth 16384 in
theorem advance_room : 2^j ≤ (advance j) := by
  have hj : 10 ≤ j := (by decide : 10 ≤ GridScale.start 5).trans st.big_index
  rw [advance, cost, copies, Nat.le_div_iff_mul_le (by decide : 0 < 10), Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hj

set_option maxRecDepth 16384 in
theorem wide_residues (hq : q ≤ 2^(500*j)) : q ≤ (SizeBudget.length S s j) :=
  hq.trans ((Nat.pow_le_pow_right (by decide) (by omega : 500*j ≤ 3000000*j)).trans
    st.sizes.wideN)

set_option maxRecDepth 16384 in
theorem class_count (hd : Distribution S s j) (hu : u.natAbs.Coprime (baseModulus S (2^s) j))
    (hv : v.natAbs.Coprime (baseModulus S (2^s) j)) (ht : ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).Regular (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) t)
    (hq : 0 < q) (hsmall : q ≤ 2^(20*j)) (hr : r < q) :
    let A := ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).choices (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) t
    ((slice A q r).card:ℝ) * q ≤ A.card * densityLoss := by
  have hX : 4 ≤ (scale (advance j)) :=
    (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      (by have := st.large.min; omega : 2 ≤ 4*(advance j)))
  obtain ⟨w,hw,hf⟩ := PrimeWeights.comparable (SizeBudget.base_pos st.fits) hX
  have hx := st.pair_frame hu hv
  have hg := (st.pair_estimate hd).model
  have hl : ((2*(2^1450:ℕ) : ℕ)) ≤ (advance j) :=
    (Nat.mul_le_mul_right (2^1450) (by decide : 2 ≤ 4*1568)).trans st.large.leaf
  have hl' : (((2*(2^1450:ℕ) : ℕ)):ℝ) ≤ ((advance j):ℝ)^21 := by
    exact_mod_cast hl.trans (Nat.le_self_pow (by decide : 21 ≠ 0) _)
  have hu' : q ≤ (advance j)^20 := hsmall.trans (by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left st.advance_room _)
  have hn := st.wide_residues (hsmall.trans
    (Nat.pow_le_pow_right (by decide) (by omega : 20*j ≤ 500*j)))
  exact ht.count st.large.pos rfl hq hn hu' hr (by positivity : (0:ℝ) < (((2*(2^1450:ℕ) : ℕ)):ℝ)) hl'
    (st.pair_lower hd hu hv ht.1) (fun x hx' => (hg _ (hx.band₁ x hx')).imp_right And.left)
    (fun y hy => (hg _ (hx.band₂ y hy)).imp_right And.left) hw
    (fun x hx' => hf _ (hx.band₁ x hx')) (fun y hy => hf _ (hx.band₂ y hy))

section
variable {ι : Type*} {E : Finset ι} {a b : ι → ℤ}

set_option maxRecDepth 16384 in
theorem excluded_bound (hd : Distribution S s j) (he : E.card ≤ (advance j))
    (ha : ∀ i ∈ E, (a i).natAbs.Coprime (baseModulus S (2^s) j)) (hb : ∀ i ∈ E, (b i).natAbs.Coprime (baseModulus S (2^s) j)) :
    (excluded E (fun i => (Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) (a i) (b i)) (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j)))).card * (advance j)^132 ≤ (SizeBudget.length S s j) :=
  excluded_card ((by decide : 2 ≤ 6002).trans st.pair_width) st.room
    (Rates.budget_ok st.large.pos).le he
    (fun i hi => st.pair_good hd (ha i hi) (hb i hi))

set_option maxRecDepth 16384 in
theorem regular {i : ι} (hi : i ∈ E)
    (hΔ : 8*Δ.natAbs ≤ (scale (advance j))) (hdiv : ((baseModulus S (2^s) j):ℤ) ∣ Δ + a i - b i)
    (hout : Δ ∉ excluded E (fun e => (Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) (a e) (b e)) (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j)))) :
    let T := (Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) (a i) (b i)
    T.Regular (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (T.offset (baseModulus S (2^s) j) Δ) := by
  obtain ⟨hd,ht⟩ := st.pair_allowed (u := a i) (v := b i) hΔ hdiv
  apply regular_of_allowed (T := fun e => (Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) (a e) (b e)) hi ht
  rw [Pair.difference_offset hd]
  exact hout
end
end
end GN06.ColumnGraph.Concrete.Stage
