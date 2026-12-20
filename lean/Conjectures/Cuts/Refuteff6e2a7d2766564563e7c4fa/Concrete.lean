import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Rates
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.PrimeWeights

/-! At a fixed amplification parameter, all sizes, weights and
progression classes can be specified before a column is extracted.
Only the Fourier comparison and the two excluded sets are inputs
to this column count. -/

namespace GN06.ColumnGraph.Concrete

open GN06.Segments GN06.GridStep GN06.Intersections Finset
open Rates
noncomputable section

variable {S : Segment} {s j : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s} {Y : Bad}

def primes (M K : ℕ) : Finset ℕ :=
  (range (K^500+1)).filter fun p => p.Prime ∧ ¬ p ∣ M

theorem mem_primes {M K p : ℕ} :
    p ∈ primes M K ↔ p ≤ K^500 ∧ p.Prime ∧ ¬ p ∣ M := by
  simp only [primes, mem_filter, mem_range, Nat.lt_succ_iff]

def spec (S : Segment) (s j : ℕ) (c : coords s) (Y : Bad) : BoxSpec s :=
  let M := baseModulus S (2^s) j
  let K := advance j
  ⟨c,fun _ => SizeBudget.length S s j,primes M K,j,Y,slack s,M,K ^ height s,2^(3*K)⟩

def Distribution (S : Segment) (s j : ℕ) : Prop :=
  let M := baseModulus S (2^s) j
  let K := advance j
  PrimeWeights.Fourier M K (primes M K) (budget K (SizeBudget.length S s j))

def Rare (S : Segment) (s j : ℕ) (Y : Bad) : Prop :=
  ∀ a ∈ all s, size s ≤ a → (Y a).card * (advance j)^132 ≤ SizeBudget.length S s j

structure Stage (S : Segment) (s j : ℕ) : Prop where
  fits : S.Fits (2^s) j
  exponent : 32 ≤ s
  start : cutoff s ≤ j

namespace Stage

variable (h : Stage S s j)

include h

theorem index : 239 * 2^s ≤ j := (Rates.start h.start).1

theorem large : Large s (advance j) := (Rates.start h.start).2

theorem begin_at : 6 ≤ j := by
  have := h.index
  have := Nat.pow_pos (n := s) (by decide : 0 < 2)
  omega

theorem small_primes : 239 ≤ cut (2^s) j :=
  cutoff_at (Nat.pow_pos (by decide)) h.index

theorem sizes :
    SizeBudget.Bounds s j (advance j) (baseModulus S (2^s) j) (scale (advance j))
      (SizeBudget.length S s j) :=
  SizeBudget.bounds h.fits h.exponent h.index

theorem band : Band (spec S s j c Y).P (spec S s j c Y).M j (spec S s j c Y).side := by
  refine ⟨SizeBudget.base_pos h.fits, (show 5 ≤ 6 by decide).trans h.begin_at,
    fun _ => h.sizes.wideN,?_,?_⟩
  · intro p hp
    obtain ⟨hu,hm,hn⟩ := mem_primes.mp hp
    exact ⟨hm,h.sizes.prime p hm hn,hu.trans_lt h.sizes.window⟩
  · intro p hp
    exact (mem_primes.mp hp).2.2

theorem control :
    GridScale.Control s (advance j) (slack s) (baseModulus S (2^s) j) ((advance j)^height s) := by
  have hq : 0 < slack s := lt_of_lt_of_le (by decide) (slack_ge _)
  exact GridScale.Control.polynomial h.fits h.begin_at h.small_primes h.exponent
    hq (SizeBudget.base_pos h.fits) (Nat.pow_pos h.large.pos)
    (Nat.le_self_pow (by decide) _) h.large.growth
    (h.large.gap.trans (Nat.le_self_pow (by unfold height; omega) _)) le_rfl

theorem sizing : (spec S s j c Y).Sizing (advance j) :=
  ⟨h.control.spos, slack_ge s, Nat.le_add_left .., h.control.enough,
    fun _ => h.control.wide.trans h.sizes.powerN,
    ⟨Nat.pow_pos (by decide),fun _ => h.sizes.powerN⟩,h.band⟩

set_option maxRecDepth 16384 in
theorem geometry (hl : Located S s j ρ C c) (hy : Rare S s j Y) :
    (spec S s j c Y).Geometry S (advance j) (top (advance j))
      (budget (advance j) (SizeBudget.length S s j)) (error (advance j)) := by
  have hz := (show 5 ≤ 239 by decide).trans h.small_primes
  exact ⟨h.sizing,fun _ ha => hl.reduced (H := spec S s j c Y) h.fits hz rfl ha,
    fun _ ha => hl.close.covers (H := spec S s j c Y) h.fits rfl h.sizes.modulus
      h.sizes.lower h.sizes.old ha, (error_pos h.large.pos).le,
    error_small h.large.pos h.large.count, fun _ _ => pair h.large.pos _,
    fun a ha hg => sparse h.large.pos (hy a ha hg)⟩

set_option maxRecDepth 16384 in
theorem arithmetic (hl : Located S s j ρ C c) (hy : Rare S s j Y)
    (hd : Distribution S s j) :
    let H := spec S s j c Y
    Arithmetic H S j (PrimeWeights.F H.M) (PrimeWeights.G H.P)
      (top (advance j)) ((2:ℝ)^160) (budget (advance j) (SizeBudget.length S s j))
      (error (advance j)) := by
  have hb := h.band (c := c) (Y := Y)
  exact ⟨rfl,h.sizes.newCut,PrimeWeights.estimate hb.modulus h.large.min h.large.model
    hb.cutoff hb.primes hd,h.geometry hl hy,h.large.loss_ok,
    ⟨SizeBudget.length S s j,h.sizes.wideN,h.sizes.extra,h.large.terminal h.sizes.powerN⟩⟩

end Stage
end
end GN06.ColumnGraph.Concrete
