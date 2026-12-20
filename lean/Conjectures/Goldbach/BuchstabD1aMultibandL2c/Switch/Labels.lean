import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Pack
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Gate

/- SPDX-License-Identifier: Apache-2.0
The single-factor packing and moment transfer use the corresponding arguments
of the Goldbach-Proofs contributors in PortWangRefinedExcludedSemiprimeUpper,
BrickAuxStarOne and BrickAuxStarSum. The unused labels at the capped end of
the dyadic grid are replaced by the true logarithmic positions.
-/

open Finset Filter WangSieve Dyadic2k.RI
open Wang2.Sort (bin)
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star
open High

variable {ν x : ℝ} {k L p : ℕ}

theorem firstCap_ge (ν : ℝ) : 0.1934 ≤ firstCap ν := by
  have h₁ : ν-0.00002 ≤ firstCap ν := le_max_left _ _
  have h₂ : 0.38682-ν ≤ firstCap ν := le_max_right _ _
  linarith

theorem fits_one (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334)
    (hx : x ≤ 0.201) (hc : x ≤ firstCap ν) : Fits ν {x} x := by
  intro y _ hy
  rcases le_max_iff.mp hc with h | h
  · refine ⟨{y},0,{x},by simp,.inl ?_⟩
    simp only [Multiset.sum_singleton,Multiset.sum_zero,State,SwitchPair.State]
    exact ⟨by linarith, by linarith, by linarith, .inl (.inl (by linarith))⟩
  · refine ⟨0,{y},{x},by simp,.inl ?_⟩
    simp only [Multiset.sum_singleton,Multiset.sum_zero,State,SwitchPair.State]
    exact ⟨by linarith, by linarith, by linarith, .inl (.inl (by linarith))⟩

private theorem empty_of_too_large {s : Multiset ℝ} (hx : 0 ≤ x)
    (h : ∀ a ∈ s, a = x) (hs : s.sum < x) : s = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  have hn : ∀ b ∈ s, 0 ≤ b := fun b hb => (h b hb).symm ▸ hx
  have hl := Multiset.single_le_sum hn a ha
  exact hs.not_ge ((h a ha) ▸ hl)

theorem pass_one_cap (hν : 0.0699 ≤ ν) (h : pass ν {x}) : x ≤ firstCap ν := by
  by_contra! hbig
  have hx := (firstCap_ge ν).trans_lt hbig
  have hx' : 0 ≤ x := by linarith
  have hf := h.2 x (Multiset.mem_singleton_self x) (by simp)
    (by rw [Multiset.sum_singleton]; linarith)
  obtain ⟨l,w,d,he,hs⟩ := hf x hx' le_rfl
  have ha (a : ℝ) (h : a ∈ l+w+d) : a = x := by
    rw [← he] at h
    simpa using h
  have hq : ν-0.00002 < x := (le_max_left _ _).trans_lt hbig
  have hw : 0.38682-ν < x := (le_max_right _ _).trans_lt hbig
  obtain ⟨hs₁,hs₂,hs₃⟩ := hs.size
  have hl : l = 0 := empty_of_too_large hx'
    (fun a h => ha a (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))))
    (by linarith)
  have hw' : w = 0 := empty_of_too_large hx'
    (fun a h => ha a (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr h)))))
    (by linarith)
  have hd : d.sum = x + x := by
    rw [hl,hw',zero_add,zero_add] at he
    rw [← he,Multiset.sum_cons,Multiset.sum_singleton]
  linarith only [hs₃,hd,hx]

theorem first_cap {F : Finset ℕ} {D : ℕ} (hν : 0.0699 ≤ ν)
    (ha : Cut.First (Sort.allow k (pass ν)) D F) (hcard : 1 < F.card) (hp : p ∈ F) :
    bin k p ≤ firstCap ν := by
  have hm := ha.before _ (F.max'_mem ha.nonempty)
  rw [max_filter F ha.nonempty] at hm
  have hm' := hm (by norm_num [Nat.odd_iff]) (by
    intro he
    rw [← he,card_singleton] at hcard
    omega)
  refine (JointTenth.Sort.bin_mono k (F.le_max' p hp)).trans (pass_one_cap hν ?_)
  simpa [Sort.allow] using hm'

def label (k L p : ℕ) :=
  if bin k p < 0.200999 then bin k p else Real.log p / Real.log L

theorem label_close (hk : 0 < k) (s : BB.Blocks.Site k L) (hp : 0 < p) :
    |label k L p - Real.log p / Real.log L| ≤ 1/(k:ℝ) := by
  unfold label
  split
  · exact Wang2.Tail.bin_close hk (le_trans (by decide) s.big) s.low s.high hp
      (bin_cap hk (by assumption))
  rw [sub_self,abs_zero]
  positivity

theorem label_top (hk : 1000000 ≤ k) (s : BB.Blocks.Site k L) (hp : 0 < p)
    (hb : ¬ bin k p < 0.200999) : 0.200997 ≤ label k L p := by
  rw [label,ite_eq_right hb]
  have hL : 2 ≤ L := le_trans (by decide) s.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  by_cases hc : (p:ℝ) ≤ (2^k:ℝ)^(201/1000:ℝ)
  · have hh := Wang2.Tail.bin_close (by omega : 0 < k) hL s.low s.high hp hc
    have he : 1/(k:ℝ) ≤ 1/1000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hk
    linarith only [he,hb,(abs_le.mp hh).2]
  rw [le_div_iff₀ (Real.log_pos hL'), ← Real.log_rpow (by positivity)]
  exact Real.log_le_log (by positivity)
    (((Real.rpow_le_rpow_of_exponent_le hL'.le (by norm_num : (0.200997:ℝ) ≤ 201/1000)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast s.high) (by norm_num))).trans
      (le_of_not_ge hc))

theorem measure_star :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L → ∀ η : ℝ,
      Wang2.Tail.Measure (ps η L) (label k L) phiWeight 0.204318 := by
  filter_upwards [eventually_on_block Wang2.Tail.measure_perturbed, eventually_ge_atTop (10^13)]
    with k hm hk L h η
  have hL : 2 ≤ L := le_trans (by decide) h.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hclose (p : ℕ) (hp : p ∈ ps η L) :
      |label k L p - Real.log p / Real.log L| ≤ 1/10^13 :=
    (label_close (by omega) h (band_gt hp).1.pos).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  refine hm L h.low _ _ _ (fun _ hp => band_gt hp) ?_ hclose
  intro p hp
  have hx : Real.log p / Real.log L ≤ z := by
    rw [div_le_iff₀ (Real.log_pos hL'), ← Real.log_rpow (zero_lt_one.trans hL')]
    exact Real.log_le_log (Nat.cast_pos.mpr (band_gt hp).1.pos) (band_mem.mp hp).2.2.2.2
  unfold z at hx
  linarith only [hx,(abs_le.mp (hclose p hp)).2]

end EXBrick.SW613.Star
end
