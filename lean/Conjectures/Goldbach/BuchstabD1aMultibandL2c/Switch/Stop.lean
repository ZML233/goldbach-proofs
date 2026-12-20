import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Labels
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Fee

/- SPDX-License-Identifier: Apache-2.0
The logarithmic error estimates and positivity arguments use
PortWangRefinedExcludedSemiprimeUpper/BrickAuxStarStop and BrickAuxStarSum
of the Goldbach-Proofs contributors, revision aad9fe7. The test is now
local to the short coordinate and includes the initial atom restriction.
-/

open Finset Filter WangSieve Dyadic2k.RI
open Wang2.Sort (bin)
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star
open High

variable {k L : ℕ} {ν η : ℝ} {s : Finset ℕ}

private theorem rejected (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334)
    (hk : 1000000 ≤ k) (hs : BB.Blocks.Site k L) (hp : s ⊆ ps η L)
    (hf : Cut.First (Sort.allow k (pass ν)) (level L) s) :
    let x := label k L
    let p := s.min' hf.nonempty
    (∀ a ∈ s, ∀ b ∈ s, a ≤ b → x a ≤ x b) ∧
      gap x s p < 1.5*x p - 0.02356 ∧
      (s.card = 1 → min 0.200997 (firstCap ν) ≤ x p) ∧
      (1 < s.card → ∀ q ∈ s, x q ≤ min 0.201 (firstCap ν)) ∧
      (1 < s.card → ¬ Fits ν (s.val.map x) (x p)) := by
  let x := label k L
  let p := s.min' hf.nonempty
  have hm : p ∈ s := min'_mem _ _
  by_cases hg : ∀ q ∈ s, bin k q < 0.200999
  · have he (q : ℕ) (hq : q ∈ s) : x q = bin k q := ite_eq_left (hg q hq)
    have hmono (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ s) (hab : a ≤ b) : x a ≤ x b := by
      rw [he a ha,he b hb]
      exact JointTenth.Sort.bin_mono k hab
    have heq : s.val.map x = s.val.map (bin k) :=
      Multiset.map_congr rfl fun q hq => he q (mem_def.mpr hq)
    have hbad : ¬pass ν (s.val.map x) := by
      rw [heq]
      exact hf.bad
    have hc (t : ℝ) (ht : t ∈ s.val.map x) : t < 0.200999 := by
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp ht
      rw [he q (mem_def.mpr hq)]
      exact hg q (mem_def.mpr hq)
    have hfail : ¬ ∀ t ∈ s.val.map x, (∀ a ∈ s.val.map x, t ≤ a) →
        0.613 - (s.val.map x).sum - 2*t < 1.5*t - 0.02356 → Fits ν (s.val.map x) t :=
      fun h => hbad ⟨hc,h⟩
    push Not at hfail
    obtain ⟨t,ht,htmin,hs',hb⟩ := hfail
    have ht' : t = x p := by
      refine le_antisymm (htmin _ (Multiset.mem_map.mpr ⟨p,mem_def.mp hm,rfl⟩)) ?_
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp ht
      exact hmono p hm q (mem_def.mpr hq) (min'_le _ _ (mem_def.mpr hq))
    rw [ht'] at hs' hb
    rw [← sum_eq_multiset_sum] at hs'
    refine ⟨hmono,hs',?_,?_,fun _ => hb⟩
    · intro hj
      have hsp : s = {p} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simp [hj])).symm
      rw [hsp,singleton_val,Multiset.map_singleton] at hb
      exact (min_le_right _ _).trans (le_of_not_ge fun h =>
        hb (fits_one hν hν' (by rw [he p hm]; linarith [hg p hm]) h))
    · intro hj q hq
      change x q ≤ min 0.201 (firstCap ν)
      rw [he q hq]
      exact le_min (by linarith [hg q hq]) (first_cap hν hf hj hq)
  push Not at hg
  obtain ⟨q,hq,hq'⟩ := hg
  have hh : ¬ 1 < s.card := fun hj => hq'.not_gt (first_label_lt (gate ν) hf hj hq)
  have hsp : s = {q} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hq) (by simp; omega)).symm
  have hq₀ : 0.200997 ≤ x q := label_top hk hs (band_gt (hp hq)).1.pos (not_lt.mpr hq')
  have he : p = q := mem_singleton.mp (hsp ▸ hm)
  have hp₀ : 0.200997 ≤ x p := by rw [he];exact hq₀
  refine ⟨?_,?_,fun _ => (min_le_left _ _).trans hp₀,fun h => (hh h).elim,
    fun h => (hh h).elim⟩
  · intro a ha b hb _
    have ha' : a = q := mem_singleton.mp (hsp ▸ ha)
    have hb' : b = q := mem_singleton.mp (hsp ▸ hb)
    rw [ha',hb']
  · change gap x s p < 1.5*x p - 0.02356
    rw [he,gap,hsp,sum_singleton]
    linarith

private theorem log_legal {S : Finset ℕ} {p : ℕ} (hL : (1:ℝ) < L)
    (hsub : S ⊆ ps η L) (hp : p ∈ S)
    (hc : (∏ q ∈ S,q) * p^2 < level L) :
    (∑ q ∈ S, Real.log q / Real.log L) + 2*(Real.log p / Real.log L) ≤ θ := by
  have hpos := zero_lt_one.trans hL
  let y := ∑ q ∈ S, Real.log q / Real.log L
  let t := Real.log p / Real.log L
  have hy : (L:ℝ)^y = ((∏ q ∈ S,q : ℕ):ℝ) := by
    unfold y
    rw [Real.rpow_sum_of_pos hpos,Nat.cast_prod]
    exact prod_congr rfl fun q h => Wang2.Cut.price_pow_log hL (band_gt (hsub h)).1.pos
  have ht : (L:ℝ)^t = p := Wang2.Cut.price_pow_log hL (band_gt (hsub hp)).1.pos
  have hlt : (L:ℝ)^(y+t*(2:ℕ)) ≤ (L:ℝ)^θ := by
    rw [Real.rpow_add hpos,Real.rpow_mul_natCast hpos.le,ht,hy]
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast hc.le
  have hu : y+t*(2:ℕ) ≤ θ := le_of_not_gt fun h =>
    hlt.not_gt (Real.rpow_lt_rpow_of_exponent_lt hL h)
  push_cast at hu
  change y+2*t ≤ θ
  linarith

private theorem positive_density (η : ℝ) (L : ℕ) : 0 < rosserDensityProduct (ps η L) := by
  refine prod_pos fun p h => sub_pos.mpr ?_
  have h2 : (2:ℝ) < p := by exact_mod_cast (band_gt h).2
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem stop (hη : 0 < η) (hη' : η < 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
      ∀ F ∈ stops k L η (pass ν), Bad ν (ps η L) (label k L) phiWeight
        (fun s => Cut.lost (ps η L) (level L) s * densityLimit z /
          rosserDensityProduct (ps η L)) F := by
  filter_upwards [eventually_on_block lost_aligned,eventually_ge_atTop 1000000,
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (100000/η))]
    with k hfee hk hkη L hs ν hν hν' F hstop
  have hL : 2 ≤ L := le_trans (by decide) hs.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hk' : 0 < k := by omega
  have hsub : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  have hf := (mem_filter.mp hstop).2
  let p := F.min' hf.nonempty
  let t := label k L p
  let Δ := gap (label k L) F p
  let x := Real.log p / Real.log L
  let A := θ - (∑ q ∈ F, Real.log q / Real.log L) - 2*x
  have hp : p ∈ F := min'_mem _ _
  obtain ⟨hmono,hnarrow,hsingle,hcap,hblocked⟩ := rejected hν hν' hk hs hsub hf
  have hsmall : Δ < 1.5*t - 0.02356 := hnarrow
  have hA : 0 ≤ A := stop_gap_nonneg hL hstop hf.nonempty
  have hlow (q : ℕ) (hq : q ∈ F) : η ≤ Real.log q / Real.log L := by
    rw [le_div_iff₀ (Real.log_pos hL'), ← Real.log_rpow (zero_lt_one.trans hL')]
    exact Real.log_le_log (by positivity) (band_mem.mp (hsub hq)).2.2.2.1.le
  have hcard : ((F.card:ℝ)+2) * (1/(k:ℝ)) ≤ 1/100000 := by
    have hsum := sum_le_sum hlow
    rw [sum_const,nsmul_eq_mul] at hsum
    have hmul := (div_le_iff₀ hη).mp hkη
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_of_mul_le_mul_right _ hη
    unfold A x θ at hA
    linarith only [hA,hsum,hlow p hp,hmul]
  have hb (q : ℕ) (hq : q ∈ F) : label k L q - Real.log q / Real.log L ≤ 1/(k:ℝ) :=
    (abs_le.mp (label_close hk' hs (band_gt (hsub hq)).1.pos)).2
  have hle (S : Finset ℕ) (hS : S ⊆ F) (q : ℕ) (hq : q ∈ S) :
      θ - (∑ j ∈ S, Real.log j / Real.log L) - 2*(Real.log q / Real.log L) ≤
        gap (label k L) S q := by
    have hsum := sum_le_sum fun j hj => hb j (hS hj)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hsum
    have hc : (S.card:ℝ) ≤ F.card := by exact_mod_cast card_le_card hS
    have hc' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(k:ℝ))
    unfold θ gap
    linarith only [hcard,hc',hsum,hb q (hS hq)]
  have hAΔ : A ≤ Δ := hle F (Subset.refl _) p hp
  have hd := hA.trans hAΔ
  have ht : 0.01 ≤ t := by linarith only [hd,hsmall]
  have hclose : t ≤ x + 1/1000000 := by
    have h' : 1/(k:ℝ) ≤ 1/1000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hk
    exact sub_le_iff_le_add'.mp ((hb p hp).trans h')
  have hx : 0.01 ≤ x := by linarith only [hd,hsmall,hclose]
  refine ⟨hsub,hf.nonempty,hf.odd,hmono,?_,hd,hsmall,hsingle,hcap,hblocked,?_⟩
  · intro q hq hodd
    let S := F.filter (q ≤ ·)
    have hS : S ⊆ F := filter_subset _ _
    have hq' : q ∈ S := mem_filter.mpr ⟨hq,le_rfl⟩
    have hu := log_legal hL' (hS.trans hsub) hq'
      (hf.legal q hq (Nat.not_even_iff_odd.mpr hodd))
    exact le_trans (by linarith only [hu]) (hle S hS q hq')
  rw [div_le_iff₀ (positive_density η L),mul_comm _ (rosserDensityProduct _)]
  exact hfee L hs.low hη'.le hstop hf.nonempty t Δ hx ht hclose hAΔ

theorem feasible (hc : Certificate) : High.Feasible := by
  intro η hη hη'
  filter_upwards [measure_star,stop hη hη'] with k hm hb L hs ν hν hν'
  refine ⟨pass ν,can_pack ν hν hν',gate ν,?_⟩
  have h := hc ν hν hν' (hm L hs η) (hb L hs ν hν hν')
  rw [← sum_div,← sum_mul,div_le_iff₀ (positive_density η L),mul_comm 0.0747] at h
  exact h

end EXBrick.SW613.Star
end
