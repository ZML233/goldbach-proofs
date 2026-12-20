import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeCorrelation
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Concrete

/-!
At a concrete GN06 stage the size budget supplies the two overlapping
windows, and the existing line sieve supplies their model correlation.
The same distribution assumption is used for the column and the pairs.
-/

namespace GN06.ColumnGraph.Concrete.Stage

open GN06.Segments GN06.EdgeCorrelation GN06.EdgeFourier Finset
open Rates
noncomputable section


variable {S : Segment} {s j : ℕ} {u v Δ : ℤ}

variable (st : Stage S s j)

include st

set_option maxRecDepth 16384 in
theorem pair_width : 6002 ≤ (advance j) :=
  (by decide : 6002 ≤ 2^13).trans
    ((Nat.pow_le_pow_right (by decide) (by decide : 13 ≤ 160)).trans st.large.model)

set_option maxRecDepth 16384 in
theorem pair_length : 0 < (SizeBudget.length S s j) :=
  (Nat.pow_pos (by decide : 0 < 2)).trans_le st.sizes.powerN

set_option maxRecDepth 16384 in
theorem room : 2*(advance j)^132 ≤ (SizeBudget.length S s j) :=
  room_for_zero ((by decide : 2 ≤ 6002).trans st.pair_width) st.sizes.window st.sizes.wideN

set_option maxRecDepth 16384 in
theorem pair_frame (hu : u.natAbs.Coprime (baseModulus S (2^s) j)) (hv : v.natAbs.Coprime (baseModulus S (2^s) j)) :
    ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).Frame (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (inBand (scale (advance j))) :=
  Pair.standard_frame (SizeBudget.base_pos st.fits) st.pair_length st.pair_width
    st.sizes.lower hu hv

set_option maxRecDepth 16384 in
theorem pair_allowed (hΔ : 8*Δ.natAbs ≤ (scale (advance j))) (hdiv : ((baseModulus S (2^s) j):ℤ) ∣ Δ + u - v) :
    ((baseModulus S (2^s) j):ℤ) ∣ Δ + ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).r₁ - ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).r₂ ∧ ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).offset (baseModulus S (2^s) j) Δ ∈ ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).H :=
  Pair.standard_allowed (SizeBudget.base_pos st.fits) st.pair_length st.sizes.upper hΔ hdiv

set_option maxRecDepth 16384 in
theorem pair_estimate (hd : Distribution S s j) :
    Estimate (baseModulus S (2^s) j) (scale (advance j)) (primes (baseModulus S (2^s) j) (advance j)) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (top (advance j)) ((2:ℝ)^160) (budget (advance j) (SizeBudget.length S s j)) := by
  have hb := st.band (c := fun _ => 0) (Y := fun _ => ∅)
  exact PrimeWeights.estimate hb.modulus st.large.min st.large.model hb.cutoff hb.primes hd

set_option maxRecDepth 16384 in
theorem pair_sieve :
    (∀ p ∈ primes (baseModulus S (2^s) j) (advance j), p.Prime ∧ ¬p ∣ (baseModulus S (2^s) j)) ∧ LineBound (primes (baseModulus S (2^s) j) (advance j)) (SizeBudget.length S s j) (2^1450) := by
  have hb := st.band (c := fun _ => 0) (Y := fun _ => ∅)
  exact ⟨fun p ht => ⟨(hb.primes p ht).1,hb.coprime p ht⟩,
    fun B hB => LineSieve.lower_bound hb.cutoff st.sizes.wideN _ B hb.primes hB⟩

set_option maxRecDepth 16384 in
theorem pair_good (hd : Distribution S s j) (hu : u.natAbs.Coprime (baseModulus S (2^s) j))
    (hv : v.natAbs.Coprime (baseModulus S (2^s) j)) :
    ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).Good (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (budget (advance j) (SizeBudget.length S s j)) := by
  obtain ⟨hp,hs⟩ := st.pair_sieve
  have he := st.pair_estimate hd
  have hL : 2*2^1450 ≤ (advance j) :=
    (Nat.mul_le_mul_right (2^1450) (by decide : 2 ≤ 4*1568)).trans st.large.leaf
  exact (st.pair_frame hu hv).good st.large.pos hL hp hs he.large he.prime he.model he.frequency

set_option maxRecDepth 16384 in
theorem pair_small (hd : Distribution S s j) (hu : u.natAbs.Coprime (baseModulus S (2^s) j))
    (hv : v.natAbs.Coprime (baseModulus S (2^s) j)) :
    (((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).faulty (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j))).card * (advance j)^134 ≤ (SizeBudget.length S s j) :=
  (st.pair_good hd hu hv).faulty_budget ((by decide : 2 ≤ 6002).trans st.pair_width)
    st.pair_length (budget_ok st.large.pos).le

set_option maxRecDepth 16384 in
omit st in
private theorem lifted_dvd {M X : ℕ} {p r x : ℤ} (he : p = Pair.lift M X r + (M:ℤ)*x) :
    (M:ℤ) ∣ p-r := by
  have h := dvd_sub (dvd_mul_right (M:ℤ) x) (Pair.lift_dvd M X r)
  rw [he]
  convert h using 1
  ring

set_option maxRecDepth 16384 in
/-- For a retained difference, the finite set consists of distinct first
labels p in the narrow window. Both p and p + Δ are primes in the requested
residue classes. The formula for the number of labels is integral. -/
theorem pair_primes (hd : Distribution S s j) (hu : u.natAbs.Coprime (baseModulus S (2^s) j))
    (hv : v.natAbs.Coprime (baseModulus S (2^s) j)) (hΔ : 8*Δ.natAbs ≤ (scale (advance j))) (hdiv : ((baseModulus S (2^s) j):ℤ) ∣ Δ + u - v)
    (hnot : ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).offset (baseModulus S (2^s) j) Δ ∉ ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).faulty (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j))) :
    let A := ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).labels (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).offset (baseModulus S (2^s) j) Δ)
    (SizeBudget.length S s j) ≤ A.card * (advance j)^5 ∧ ∀ p ∈ A,
      ((scale (advance j)):ℤ) < p ∧ 10000 * (p-(scale (advance j))) ≤ ((scale (advance j)):ℤ) ∧ inBand (scale (advance j)) (p+Δ) ∧
      p.toNat.Prime ∧ (p+Δ).toNat.Prime ∧ ((baseModulus S (2^s) j):ℤ) ∣ p-u ∧ ((baseModulus S (2^s) j):ℤ) ∣ p+Δ-v := by
  have hM := SizeBudget.base_pos st.fits
  have hf := st.pair_frame hu hv
  obtain ⟨hdiv',hshift⟩ := st.pair_allowed hΔ hdiv
  constructor
  · rw [Pair.labels_card hM]
    exact (st.pair_good hd hu hv).many st.large.pos hshift hnot
  · intro p hp
    obtain ⟨ha,hb⟩ := Pair.standard_label hM st.sizes.lower hp
    obtain ⟨ha',hb'⟩ := hf.prime_labels (st.pair_estimate hd).prime hdiv' hp
    obtain ⟨_,_,⟨x,_,hx⟩,⟨y,hy,hy'⟩⟩ := Pair.labels_spec hdiv' hp
    exact ⟨ha,hb,hy'.symm ▸ hf.band₂ _ hy,ha',hb',lifted_dvd hx,lifted_dvd hy'⟩

set_option maxRecDepth 16384 in
/-- Model mass before spending any power of the new exponent. For this
bound the frame parameter can be chosen independently of the stage. -/
theorem pair_lower (hd : Distribution S s j) (hu : u.natAbs.Coprime (baseModulus S (2^s) j))
    (hv : v.natAbs.Coprime (baseModulus S (2^s) j)) {t : ℤ} (ht : t ∈ ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).H) :
    2*(((SizeBudget.length S s j):ℝ)/(↑(2*(2^1450:ℕ)):ℝ)) ≤
      corr ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).I ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).J (progression (baseModulus S (2^s) j) ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).r₁ (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))))
        (progression (baseModulus S (2^s) j) ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).r₂ (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j)))) t := by
  obtain ⟨hp,hs⟩ := st.pair_sieve
  have hw : 6002 ≤ 2*(2^1450:ℕ) :=
    (by decide : 6002 ≤ 2^13).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 13 ≤ 1450)).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  have hf := Pair.standard_frame (SizeBudget.base_pos st.fits) st.pair_length hw st.sizes.lower hu hv
  exact hf.lower ((by decide : 0 < 6002).trans_le hw) le_rfl hp hs
    (st.pair_estimate hd).model ht

end
end GN06.ColumnGraph.Concrete.Stage
