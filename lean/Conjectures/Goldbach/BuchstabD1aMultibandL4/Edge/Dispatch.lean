import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Expand
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Cell

/- SPDX-License-Identifier: Apache-2.0
Adapted from L2c HybridMark and Geometry, Goldbach-Proofs contributors.
For every cut actually used, the single prime mark and the seed fit in
the first component. Its new lower endpoint pays for the enlarged mark. -/
noncomputable section
namespace L4Edge
open Finset Filter WangSieve Dyadic2k.RI L2cCurve Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length liftSeed block_half mass_nil)
open ChenMass.Pack.Hybrid (Good block_cost)
open ChenMass.Pack.Hybrid.Edge4

variable {m a b η g ν : ℝ} {k N : ℕ}

private theorem fit_edge (hg : g = 0.5709 - b) (hν : b + 0.0002 ≤ ν) (hu : ν ≤ 1/2) :
    FitsAt (cutR g) b (g+0.000002) ν := by
  intro r v p _
  have base : Good v [] b 0.571 ν := by
    refine ⟨[],[],[],[],List.Perm.refl [],?_⟩
    rw [mass_nil]
    exact ⟨by linarith, by linarith [le_max_left 0 (0.49997-ν)], by linarith, by linarith⟩
  have hz : cutR g ≤ 7/100 := min_le_left _ _
  exact L2cAlt.extendGood base (by norm_num) (by norm_num) (by linarith)
    (by rw [mass_nil]; linarith) p.cap p.square

private theorem seed_component (ha : 0.3328 ≤ a) (hab : a < b)
    (hN : 1 < N) (hu : N ≤ 2^k) (hz : η < 7/100)
    {A : Weight} (hs : Seed η N A) :
    let s := ([WangS4.marks N a b].map BB.Mark.tags).prod * A
    Bounded 0 (liftSeed s) ∧ Length k (b+1/100000) (liftSeed s) := by
  let L := [WangS4.marks N a b]
  have ht : MarkFit N L [(a,b)] := List.Forall₂.cons (fun _ h => h) .nil
  have hd : L.Pairwise Disjoint := by simp [L]
  have hdis : Disjoint (tagUnion L) (primeSet η N) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hm : p ∈ WangS4.marks N a b := by simpa [tagUnion,L] using hp
    have hl := (WangS4.mem_marks.mp hm).2.2.2.2.1
    have h₁ : (1:ℝ) < N := by exact_mod_cast hN
    exact (Real.rpow_lt_rpow_of_exponent_lt h₁ (by linarith : η < a)).not_ge
      (hl.trans (primeSet_mem.mp hq).2.2.2)
  refine ⟨lift_bound (mul_bound hdis (tags_support ht) hs.prime (tags_bound ht hd) hs.bounded),?_⟩
  have hsize : Length k b (liftSeed (L.map BB.Mark.tags).prod) := by
    intro n hn
    have hh : (L.map BB.Mark.tags).prod n ≠ 0 := fun h => hn (by simp [liftSeed,h])
    have hv := (tags_length hN ht n hh).2
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hv
    exact hv.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by linarith))
  rw [lift_mul]
  exact hsize.mul (seed_length hu hs)

theorem ready_edge (_hm : 1/3 < m) (hm' : m ≤ 0.361)
    (ha : 0.3328 ≤ a) (hab : a < b) (hb : b+0.0003 ≤ m)
    (hη : 0 < η) (hη' : η < min (cutR (0.5709-b)) (1/10^10)) :
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 1 < N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ A : Weight, Seed η N A →
        Ready m J k (lineW N η (0.5709-b) true [WangS4.marks N a b] A) := by
  let g := 0.5709-b
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J+12,?_⟩
  have hg : 0 < g := by unfold g; linarith
  have hc : g ≤ 0.56 := by unfold g; linarith
  have hz : η < 7/100 := (lt_min_iff.mp hη').1.trans_le (min_le_left _ _)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp
    ((floor_power_tendsto (show 0 < g+0.000002 by positivity)).eventually_ge_atTop 2)
  filter_upwards [hcost,line_rough hη,eventually_ge_atTop ((R+2)*100000),
    ht.eventually_ge_atTop (2*N₀)] with k hcost hr hk hlow N _ hN hl hu A hs
  have hp (p : ℕ) (h : p ∈ WangSieve.band η (cutR g) N) : ((2^k:ℕ) : ℝ)^(η/2) ≤ p :=
    (block_half hN hl hη.le).trans (band_mem.mp h).2.2.2.1.le
  have hr' (p : ℕ) (h : p ∈ WangSieve.band η (cutR g) N) : p ∉ r3Primes (2^k) :=
    hr N hN hl p (band_mem.mp h).2.2.2.1
  obtain ⟨hb₀,hb₁⟩ := seed_component ha hab hN hu hz hs
  unfold Ready
  rw [lineW,mul_left_comm,← mul_assoc]
  intro ν hν hν'
  have f := line_frame hN hu hg hc (h₀ N (by omega)) η ν
  exact raw_edge f (fit_edge (b:=b) rfl (by linarith) hν')
    (by unfold g; linarith) (by linarith) hν' hk (half_pos hη) (le_refl R) hp hr'
    (by omega) (hcost.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (show J ≤ J+12 by omega))) _ hb₀ hb₁

end L4Edge
end
