import QuarterHead

namespace QuarterFifth.Recovery
open Finset Filter OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- A necessary condition for the previous head-only certificate. -/
theorem head_floor {B U δ : ℝ} (hU : 0 ≤ U) (hd : 0 < δ)
    (h : 0.83 * B ≤ (1-δ)*U) : 0.83 * B ≤ U := by
  nlinarith only [h,mul_nonneg hd.le hU]

/-- On the outer band, m is automatically at most sqrt N. -/
theorem short_row (S : BoundingSieve) (N d : ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hd : N < d*d) :
    row S N d =
      ∑ m ∈ (range (Nat.sqrt N + 1)).filter (fun m =>
        d*m ∈ S.support ∧ (S.prodPrimes/d).Coprime m), S.weights (d*m) := by
  unfold row
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,hm,hc⟩
    have hn := hs _ hm
    have hmd : m ≤ d := by
      by_contra! h
      exact not_le.mpr hd ((Nat.mul_le_mul_left d h.le).trans hn)
    exact ⟨Nat.le_sqrt.mpr ((Nat.mul_le_mul_right m hmd).trans hn),hm,hc⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm.trans (Nat.sqrt_le_self _),h⟩

/-- Disjoint-band sufficient conditions. No distribution estimate is assumed globally. -/
def Bands (T : Finset ℕ) (a b : ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ U V : Finset ℕ, U ∪ V ⊆ T ∧ Disjoint U V ∧
    (∀ d ∈ U ∪ V, 0 < b d) ∧
    0.70 * B ≤ ∑ d ∈ U, b d ∧
    0.90 * B ≤ ∑ d ∈ U ∪ V, b d ∧
    energy U a b ≤ 0.04^2 * ∑ d ∈ U, b d ∧
    energy V a b ≤ 0.14^2 * ∑ d ∈ V, b d ∧
    ∑ d ∈ U ∪ V, b d ≤ B

def TwoBand (S : BoundingSieve) (N D : ℕ) : Prop :=
  let w := lowerRosserWeight S.prodPrimes D
  Bands S.prodPrimes.divisors (fun d => loss w d * row S N d)
    (fun d => loss w d * canonical S d) (canonical S 1 - S.totalMass * S.mainSum w)

theorem bands_head (S : BoundingSieve) (N D : ℕ) (h : TwoBand S N D) :
    HeadBound S N D := by
  let w := lowerRosserWeight S.prodPrimes D
  let a := fun d => loss w d * row S N d
  let b := fun d => loss w d * canonical S d
  let B := canonical S 1 - S.totalMass * S.mainSum w
  change Bands S.prodPrimes.divisors a b B at h
  obtain ⟨U,V,hs,hdis,hp,hu,ht,eu,ev,hb⟩ := h
  have h0 : 0 ≤ B := le_trans (sum_nonneg fun d hd => (hp d hd).le) hb
  have he : energy (U ∪ V) a b = energy U a b + energy V a b := sum_union hdis
  by_cases hsmall : (∑ d ∈ U ∪ V, b d) ≤ 0.92 * B
  · refine ⟨U ∪ V,0.077,hs,by norm_num,hp,?_,?_⟩
    · change energy (U ∪ V) a b ≤ 0.077^2 * ∑ d ∈ U ∪ V, b d
      linarith only [he,hu,hsmall,eu,ev,sum_union (f := b) hdis,h0]
    · change 0.83 * B ≤ (1-0.077) * ∑ d ∈ U ∪ V, b d
      linarith only [ht,h0]
  · refine ⟨U ∪ V,0.09,hs,by norm_num,hp,?_,?_⟩
    · change energy (U ∪ V) a b ≤ 0.09^2 * ∑ d ∈ U ∪ V, b d
      linarith only [he,hu,hb,eu,ev,sum_union (f := b) hdis,h0]
    · change 0.83 * B ≤ (1-0.09) * ∑ d ∈ U ∪ V, b d
      linarith only [hsmall,h0]

open ExplicitRoughFifth
theorem bands_mass :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      TwoBand (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      2.60 * theta N ≤ Signed.mass N := by
  filter_upwards [head_mass] with N hm he h
  exact hm he (bands_head _ _ _ h)

theorem bands_pairs :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      TwoBand (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      Signed.moment N ≤ 1.80 * Signed.mass N → Signed.bias N ≤ 0.04 * theta N →
      0.90 * theta N ≤ ((QuarterFifth.pairs N).card : ℝ) := by
  filter_upwards [bands_mass] with N hm he h
  exact Signed.target N (hm he h)
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.short_row
#print axioms QuarterFifth.Recovery.bands_pairs
