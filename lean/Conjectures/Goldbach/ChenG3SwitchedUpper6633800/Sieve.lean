import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.Wide
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HBTheta

/- SPDX-License-Identifier: Apache-2.0
Upper sieve, rescaled dyadic labels and the placement invariant.
-/

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/WindowBox.lean, source SHA-256
1ec74a0a9ef6e1ddffb08d5b829a2bbf2ff445a12040fe09c46a73055775b348.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxSortPackDefs.lean, BrickAuxSortPackRank.lean
  BrickAuxBoxPiece.lean
  BrickAuxSortPackCap.lean
  BrickAuxSortExpand.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Finset WangSieve
open scoped Classical
noncomputable section
namespace EXBrick.WSort
open EXBrick.Sort hiding large sift line line_eq highBoxes bundle rank_sift

def CanPack (test : Multiset ℝ → Prop) (θ ν : ℝ) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ), Wang2.Sort.Profile v θ true →
    (∀ i : Fin r, Odd (i.val+1) → test ((Iic i).val.map v)) →
    0.49992 ≤ WangS1.Split.mass v (List.finRange r) →
    ∃ l b d : List (Fin r), (List.finRange r).Perm (l ++ b ++ d) ∧
      BB.WinPack.Limits ν (WangS1.Split.mass v l) (WangS1.Split.mass v b) (WangS1.Split.mass v d)

def large (k n : ℕ) : Prop :=
  0.49992 ≤ (n.primeFactors.val.map (Wang2.Sort.bin k)).sum

def sift (u : Bool) (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if large k n ↔ u = true then outer test k D P n else 0, by simp⟩

def line (u : Bool) (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  seed * sift u test k D P

theorem line_eq (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) :
    line true test k D P seed + line false test k D P seed = seed * outer test k D P := by
  rw [line,line,← mul_add]
  congr 1
  ext n
  rw [add_apply]
  by_cases h : large k n <;> simp [sift,h]

end EXBrick.WSort
end
end

/- BrickAuxSortPackRank -/
section

/-! Dyadic expansion restricted to the large upper weight. Adapted from
Goldbach-Proofs contributors, Apache-2.0, PortWangSieveSbbSameBandPairLowerPremise
/MarkCombineRank.lean, using WeakChenLi2026S2SieveLower/CutBoxes.lean at
af9cab63c3166acd61386b8627e2019becb05e4d. -/

open Finset WangSieve Dyadic2k.RI
open Wang2.Sort (tagWeight)
open scoped Classical
noncomputable section
namespace EXBrick.WSort
open EXBrick.Sort hiding large sift line line_eq highBoxes bundle rank_sift

def highBoxes (test : Multiset ℝ → Prop) (k D r : ℕ) (P : Finset ℕ) : Finset (Fin r → ℕ) :=
  (boxes test k D r P).filter fun j => 0.49992 ≤ ∑ i, tagWeight k (j i)

def bundle (test : Multiset ℝ → Prop) (k D r : ℕ) (P : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ j ∈ highBoxes test k D r P, rosserBoxCount P j D true n

variable {test : Multiset ℝ → Prop} {θ : ℝ} {k D r R : ℕ} {η : ℝ} {P : Finset ℕ}

private theorem large_iff (f : EXBrick.Sort.Frame θ k D P) {j : Fin r → ℕ} {n : ℕ}
    (hn : rosserBoxCount P j D true n ≠ 0) :
    large k n ↔ 0.49992 ≤ ∑ i, tagWeight k (j i) := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : tupleRosserCut D true x ∧ (∏ i, x i) = n := by
    by_contra h
    exact hne (ite_eq_right h)
  have hp (i : Fin r) := f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have he := (tuple_primes_facts hh.1.1 hp).1
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  rw [large,← hh.2,he,tuplePrimes,image_val_of_injOn hh.1.1.injective.injOn,Multiset.map_map]
  change (0.49992 ≤ ∑ i, JointTenth.Sort.bin k (x i)) ↔ _
  rw [hw]

private theorem high_selected (f : EXBrick.Sort.Frame θ k D P) (r n : ℕ) :
    (if large k n then selected test k D r P n else 0) =
      ∑ j ∈ highBoxes test k D r P, rosserBoxCount P j D true n := by
  rw [selected,highBoxes,sum_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D true n = 0
  · simp [hn]
  simp only [large_iff f hn]

theorem rank_sift (f : EXBrick.Sort.Frame θ k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (n : ℕ) :
    sift true test k D P n = ∑ r : Fin (R+1), (-1:ℝ)^r.val *
      (∑ j ∈ highBoxes test k D r.val P, rosserBoxCount P j D true n).re := by
  change (if large k n ↔ true = true then outer test k D P n else 0) = _
  simp only [iff_true,rank_expansion f hη hR hp,← high_selected f]
  by_cases h : large k n <;> simp [h]

end EXBrick.WSort
end
end

section

open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Grid cost)
open scoped Classical
noncomputable section
namespace EXBrick.WBox

open private row row_apply from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Expansion

variable {r k D J : ℕ} {θ ν : ℝ} {P : Finset ℕ} {seed : ArithmeticFunction ℂ}

private theorem pointwise (f : EXBrick.Sort.Frame θ k D P) (j : Fin r → ℕ) :
    let S := fun i => primeBin P (j i)
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (8 * ∑ a, ‖w a‖) ≤ cost k r ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i)) ∧
      ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) =
        if tupleRosserCut D true x then 1 else 0 := by
  intro S
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U true (r := r)
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (f.level₂.trans f.level_cap)
    f.level₂ f.level_cap true
  obtain ⟨w,hw,he⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := row (S i) (c a i)
  refine ⟨w,g,mul_le_mul_of_nonneg_left hw (by norm_num),?_,?_⟩
  · intro a i n
    rw [show g a i = row (S i) (c a i) from rfl,row_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  intro x hx
  have hm := Fintype.mem_piFinset.mp hx
  have hp (i : Fin r) : x i ∈ P := (mem_filter.mp (hm i)).1
  have hb (i : Fin r) : 0 < x i ∧ x i ≤ H := ⟨(f.prime _ (hp i)).pos, f.cap' _ (hp i)⟩
  have hval (a : Grid k r) (i : Fin r) : g a i (x i) = c a i (x i) := by
    rw [show g a i = row (S i) (c a i) from rfl,row_apply,ite_eq_left ⟨hm i,(hb i).1.ne'⟩]
  simp only [hval]
  have hmasks := he (fun t i => v t i (x i)) (hv x hb)
  have hu : (r + 4) * D ≤ U := Nat.mul_le_mul_left _ (f.level_cap.trans (Nat.le_succ _))
  have hiff := rosser_rows_iff (by unfold H; positivity) f.level₂ hu true x hb
  refine hmasks.symm.trans ?_
  split
  · rename_i h
    exact prod_eq_one (fun t _ => ite_eq_left (hiff.mp h t))
  · rename_i h
    obtain ⟨t, ht⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
    exact prod_eq_zero (mem_univ t) (ite_eq_right ht)

private lemma support (f : EXBrick.Sort.Frame θ k D P) (hk : 0 < k)
    {j p : ℕ} (hp : p ∈ primeBin P j) :
    (p:ℝ) ≤ (2^k:ℝ) ^ Wang2.Sort.tagWeight k j ∧
    Wang2.Sort.tagWeight k j * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have hw : Wang2.Sort.tagWeight k j = JointTenth.Sort.bin k p := by
    simp [JointTenth.Sort.bin,Wang2.Sort.tagWeight,JointTenth.Sort.tagWeight,he]
  rw [hw]
  exact ⟨JointTenth.Sort.bin_covers hk (f.cap p hm),JointTenth.Sort.bin_log hk (f.prime _ hm).pos⟩

theorem piece (f : EXBrick.Sort.Frame θ k D P) (hk : (r+2)*100000 ≤ k)
    (hJ : r+1 ≤ J) (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ}
    (hp : let v := fun i => Wang2.Sort.tagWeight k (j i)
          ∃ l b d : List (Fin r), (List.finRange r).Perm (l ++ b ++ d) ∧
            BB.WinPack.Limits ν (WangS1.Split.mass v l) (WangS1.Split.mass v b) (WangS1.Split.mass v d)) :
    BB.WinPack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D true (n/d)).re)
      (cost k r) := by
  obtain ⟨l,b,d,hperm,hz⟩ := hp
  obtain ⟨w,g,hw,hg,hcut⟩ := pointwise f j
  have hS (i p) (h : p ∈ primeBin P (j i)) :=
    And.intro (f.prime p (mem_filter.mp h).1)
      (And.intro (hrough p (mem_filter.mp h).1) (support f (by omega) h))
  refine (BB.WinPack.box_expansion w g (c := rosserBoxCount P j D true) hk hJ
    hperm hz hs hl hS hg ?_ ?_).transfer hw (fun _ => rfl)
  · intro x hx hne
    rw [hcut x hx] at hne
    have h : tupleRosserCut D true x := of_not_not fun h => hne (ite_eq_right h)
    exact h.1.injective
  intro n
  rw [rosserBoxCount]
  refine sum_congr rfl fun x hx => ?_
  rw [hcut x hx]
  simp only [ite_and,ite_mul,one_mul,zero_mul,eq_comm]

end EXBrick.WBox
end

end

section

open Finset WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
open Wang2.Pack (Small Capped mul_item)
open scoped Classical
noncomputable section
namespace EXBrick.WSort
open EXBrick.Sort hiding large sift line line_eq highBoxes bundle rank_sift

variable {test : Multiset ℝ → Prop} {k D N n : ℕ} {θ : ℝ} {P : Finset ℕ}
  {seed : ArithmeticFunction ℝ} {u : Bool}

private lemma sift_data (h : sift u test k D P n ≠ 0) :
    (large k n ↔ u = true) ∧ rosserPermitted P D true n := by
  change (if large k n ↔ u = true then
    outer test k D P n else 0) ≠ 0 at h
  split at h
  · refine ⟨by assumption, ?_⟩
    change Cut.weight (allow k test) P D n ≠ 0 at h
    have h' := (Cut.weight_ne h).2
    change mainRosser P D true n ≠ 0 at h'
    by_contra hh
    exact h' (by rw [rosser_signed_indicator, ite_eq_right hh])
  · exact (h rfl).elim

private lemma sift_sup (hp : ∀ p ∈ P, Nat.Prime p) :
    HasPrimeSupport P (sift u test k D P) := by
  intro n hn
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp (sift_data hn).2.1
  have h := Nat.primeFactors_mono hd hne
  rwa [Nat.primeFactors_prod hp] at h

theorem line_small (f : EXBrick.Sort.Frame θ k D P) (u : Bool)
    (hs : Bounded 0 (liftSeed seed)) :
    Small 1 (line u test k D P seed) := by
  have hseed : Small 0 seed := by
    intro n
    have hi := hs n
    change ‖(seed n : ℂ)‖ ≤ _ at hi
    simpa using hi
  apply hseed.times (J := 0)
  intro n
  rw [pow_zero]
  change |if large k n ↔ u = true then outer test k D P n else 0| ≤ 1
  split
  · exact outer_bound f n
  · norm_num

theorem line_unit (f : EXBrick.Sort.Frame θ k D P) (u : Bool)
    (hs : Wang2.Pack.Unit N seed) (hc : ∀ p ∈ P, ¬ p ∣ N) :
    Wang2.Pack.Unit N (line u test k D P seed) := by
  exact hs.times fun _ hn => prime_support_coprime hc (sift_sup f.prime) hn

private lemma line_cap_of (hl : Length k (1/100000) (liftSeed seed)) {a b : ℝ}
    (hcap : ∀ d, sift u test k D P d ≠ 0 → (d:ℝ) ≤ (2^k:ℝ)^a)
    (hab : 1/100000 + a ≤ b) :
    Capped (2^k) b (line u test k D P seed) := by
  intro n hn
  unfold line at hn
  obtain ⟨z,d,rfl,hz,hd⟩ := mul_item hn
  have hz' := hl z (by simpa [liftSeed] using hz)
  refine ⟨by positivity, ?_⟩
  push_cast
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hab)
  rw [Real.rpow_add (by positivity)]
  exact mul_le_mul hz' (hcap d hd) (by positivity) (by positivity)

theorem line_capped (f : EXBrick.Sort.Frame θ k D P) (u : Bool) (hθ : θ ≤ 0.625)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Capped (2^k) 0.625 (line u test k D P seed) := by
  apply line_cap_of hl (a := θ - 1/100000)
  · intro d hd
    have hd' : (d : ℝ) < D := Nat.cast_lt.mpr (sift_data hd).2.2.1
    exact hd'.le.trans f.cost
  · linarith

theorem line_low_capped (f : EXBrick.Sort.Frame θ k D P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.49993 (line false test k D P seed) := by
  apply line_cap_of hl (a := 0.49992)
  · intro d hd
    have he := sift_data hd
    have hs : ¬large k d := fun h => Bool.false_ne_true (he.1.mp h)
    have hsum : ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p ≤ 0.49992 := by
      change ¬0.49992 ≤ ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p at hs
      linarith
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rw [Nat.primeFactors_prod f.prime] at hsq
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd
      (Nat.mem_divisors.mp he.2.1).1)
    have hpos : (0:ℝ) < 2^k := by positivity
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsum)
    rw [Real.rpow_sum_of_pos hpos]
    nth_rw 1 [← hprod]
    push_cast
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
    intro p hp
    exact JointTenth.Sort.bin_covers hk (f.cap p (sift_sup f.prime d hd hp))
  · linarith

end EXBrick.WSort
end

end

section

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost liftSeed Length Bounded block_half block_cost)
open Wang2.Pack (Weight Small Capped)
open scoped Classical
noncomputable section
namespace EXBrick.WSort
open EXBrick.Sort hiding large sift line line_eq highBoxes bundle rank_sift

variable {k D r R J : ℕ} {θ ν η : ℝ} {test : Multiset ℝ → Prop} {P : Finset ℕ}

private theorem degree {seed : ArithmeticFunction ℂ}
    (f : EXBrick.Sort.Frame θ k D P) (hθ : 0.51 ≤ θ)
    (hk : (r+2)*100000 ≤ k) (hJ : r+1 ≤ J)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hp : CanPack test θ ν)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    BB.WinPack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * bundle test k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := highBoxes test k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D true (n/d)).re
  have hc (j : F) : BB.WinPack.Expansion k J ν (c j) (cost k r) := by
    obtain ⟨hj,hlarge⟩ := mem_filter.mp j.property
    obtain ⟨hj,hpass⟩ := mem_filter.mp hj
    obtain ⟨x,hx,hcut⟩ := (mem_filter.mp hj).2
    have hpr := EXBrick.Sort.frame_profile f (by linarith) hk hx hcut
    apply EXBrick.WBox.piece (j := j.val) f hk hJ hrough hs hl
    apply hp _ hpr hpass
    simpa [WangS1.Split.mass,Fin.sum_univ_def] using hlarge
  apply (BB.WinPack.Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F highBoxes boxes boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_))
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [bundle,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

private theorem raw (f : EXBrick.Sort.Frame θ k D P) (hθ : 0.51 ≤ θ)
    (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hpack : CanPack test θ ν)
    (hJ : R+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (w : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed w))
    (hl : Length k (1/100000) (liftSeed w)) :
    BB.WinPack.Expansion k J ν (↑(line true test k D P w) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed w d * bundle test k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : BB.WinPack.Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree f hθ he (by omega) hrough hpack hs hl).scale _ (by simp [abs_pow])
  apply (BB.WinPack.Expansion.sum c _ hh).transfer
  · rwa [← mul_sum]
  intro n
  rw [line,convolution_apply]
  simp_rw [rank_sift f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,bundle,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [show liftSeed w d = (w d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

theorem both_ready {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {test : Multiset ℝ → Prop} {θ ν : ℝ} {D : ℕ} {P : Finset ℕ}
        {seed : ArithmeticFunction ℝ},
        0.51 ≤ θ → θ ≤ 0.625 → EXBrick.Sort.Frame θ k D P →
        (∀ p ∈ P, p ∉ r3Primes (2^k)) → (∀ p ∈ P, (N:ℝ)^η ≤ p) →
        (∀ p ∈ P, ¬ p ∣ N) → CanPack test θ ν → WangSieve.Seed η N seed →
        let hi := line true test k D P seed
        let lo := line false test k D P seed
        Wang2.Pack.Unit N hi ∧ Wang2.Pack.Small 1 hi ∧ Wang2.Pack.Capped (2^k) 0.625 hi ∧
          BB.WinPack.Expansion k J ν hi ((1+(k:ℝ))^J) ∧
          Wang2.Pack.Unit N lo ∧ Wang2.Pack.Small 1 lo ∧ Wang2.Pack.Capped (2^k) 0.49993 lo := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  filter_upwards [hcost,eventually_ge_atTop ((R+2)*100000)] with
    k hcost' hk N hN hl hu test θ ν D P seed hθ hθ' f hrough hp hc hpack hseed
  have hk' : 0 < k := by omega
  have hs₀ : Bounded 0 (liftSeed seed) := by
    intro n
    change ‖(seed n:ℂ)‖ ≤ _
    simpa using hseed.bounded n
  have hsL : Length k (1/100000) (liftSeed seed) := by
    intro n hn
    have hn' : n ≤ smallLevel N := le_of_not_gt (fun h => hn
      (by simp [liftSeed,hseed.support n (by omega)]))
    exact (Nat.cast_le.mpr hn').trans
      ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hunit : Wang2.Pack.Unit N seed :=
    fun _ h => prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hseed.prime h
  refine ⟨line_unit f true hunit hc,line_small f true hs₀,line_capped f true hθ' hsL,
    ?_,line_unit f false hunit hc,line_small f false hs₀,line_low_capped f hk' hsL⟩
  exact raw f hθ hk (half_pos hη) (le_refl R)
    (fun p hm => (block_half hN hl hη.le).trans (hp p hm))
    hrough hpack (by omega) hcost' seed hs₀ hsL

end EXBrick.WSort
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/WindowPoint.lean, source SHA-256
32aac651961c6203b5fad39cc2fae5dcb9da9422e6821be7875e64b3f476e512.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxHigh.lean
  BrickAuxHighFrame.lean
  BrickAuxHighPoint.lean
  BrickAuxLowCertTest.lean
  BrickAuxHighReady.lean
-/

section

open Finset Filter WangSieve Dyadic2k.RI
open Wang2.Pack (Weight)
open scoped Classical
noncomputable section
namespace EXBrick

namespace WHigh
def θ : ℝ := 0.611028
def z : ℝ := 0.194375
def level (L : ℕ) := ⌊(L:ℝ)^θ⌋₊
def ps (η : ℝ) (L : ℕ) := WangSieve.band η z L
def stops (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) :=
  (ps η L).powerset.filter (Cut.First (Sort.allow k test) (level L))
def FeeOK (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) : Prop :=
  (∑ F ∈ stops k L η test, Cut.lost (ps η L) (level L) F) * densityLimit z ≤
    rosserDensityProduct (ps η L) * 0.05498
end WHigh
end EXBrick
end
end

section

open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut)
noncomputable section
namespace EXBrick.WHigh

theorem frame {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ L : ℕ, BB.Blocks.Site k L →
      EXBrick.Sort.Frame 0.611038 k (level L) (ps η L) ∧
      (∀ p ∈ ps η L, p ∉ Goldbach.Dyadic2k.HighModulus.r3Primes (2^k)) ∧
      (∀ p ∈ ps η L, p < level L) ∧
      WangSieve.smallLevel L * level L ≤ 2^k := by
  filter_upwards [rough_cut (half_pos hη),
    eventually_on_block ((floor_power_tendsto (by unfold θ; norm_num : (0:ℝ) < θ)).eventually_ge_atTop 2),
    eventually_on_block (cut_level (by unfold z; norm_num : (0:ℝ) ≤ z) zero_lt_one
      (by unfold z θ; norm_num : z * 1 < θ))] with k hr hlev hcut L s
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast s.high
  have ht : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hD : (level L : ℝ) ≤ (2^k:ℝ)^θ :=
    (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^θ)).trans
      (Real.rpow_le_rpow (by positivity) hm (by unfold θ; norm_num))
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hp (p : ℕ) (h : p ∈ ps η L) : (p:ℝ) ≤ (2^k:ℝ)^(201/1000 : ℝ) :=
    ((band_mem.mp h).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) hm (by unfold z; norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold z; norm_num))
  refine ⟨⟨hlev L s.low,
    hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by unfold θ; norm_num)),
    Nat.cast_le.mp (hD.trans (hs (by unfold θ; norm_num))),
    fun _ h => (band_mem.mp h).1,
    hp,
    fun p h => Nat.cast_le.mp ((hp p h).trans (hs (by norm_num)))⟩, ?_, ?_, ?_⟩
  · intro p h he
    have h2 : 2 ≤ L := le_trans (by decide) s.big
    have hx := (block_half h2 s.low hη.le).trans_lt (band_mem.mp h).2.2.2.1
    exact (hr.trans_lt hx).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro p h
    have hu := hcut L s.low
    rw [div_one, Real.rpow_one] at hu
    exact (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp h).2.2.2.2.trans_lt hu)
  · have h1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 8) s.big)
    have h0 : (0:ℝ) < (L:ℝ) := zero_lt_one.trans_le h1
    have hmul : ((WangSieve.smallLevel L * level L : ℕ) : ℝ) ≤ (L:ℝ) := by
      rw [Nat.cast_mul]
      calc (WangSieve.smallLevel L : ℝ) * (level L : ℝ)
        _ ≤ (L:ℝ)^(1/100000 : ℝ) * (L:ℝ)^θ :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
        _ = (L:ℝ)^((1/100000 : ℝ) + θ) := (Real.rpow_add h0 _ _).symm
        _ ≤ (L:ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold θ; norm_num)
        _ = (L:ℝ) := Real.rpow_one _
    exact (Nat.cast_le.mp hmul).trans s.high

end EXBrick.WHigh
end

end

section

open Finset WangSieve Dyadic2k.RI
open Wang2.Pack (Small)
open private Dyadic2k.RI.sieveSetIndicator_union from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks

namespace EXBrick.WHigh

private theorem indicator_nonneg (P : Finset ℕ) (n : ℕ) :
    0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem upper_point {L k : ℕ} {η : ℝ} (hs : BB.Blocks.Site k L)
    (hη : 0 < η) (hη' : η < 1/10^10)
    (hf : Sort.Frame 0.611038 k (level L) (ps η L))
    (hL : ∀ p ∈ ps η L, p < level L) {aU aL : ArithmeticFunction ℝ}
    (hp : SeedPair η (1/10^7) L aL aU) (test : Multiset ℝ → Prop) :
    let w := aU * Sort.outer test k (level L) (ps η L)
    (∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) ∧ w 1 = 1 ∧ Small 1 w := by
  let b := Sort.outer test k (level L) (ps η L)
  have hband : η ∈ Set.Ioo 0 z := ⟨hη, hη'.trans (by norm_num [z])⟩
  have hpr : HasPrimeSupport (ps η L) b := by
    intro n hn
    exact (Cut.weight_support (Sort.allow k test) (ps η L) (level L)
      (fun _ h => band_info h) hn).2.2.2
  have hcop (x y : ℕ) : aU x ≠ 0 → b y ≠ 0 → x.Coprime y :=
    coprime_of_disjoint_prime_support (band_disjoint η z L) hp.upper.prime hpr
  have hmajor (n : ℕ) (hn : n ≠ 0) :
      sieveSetIndicator (primeSet z L) n ≤ divisorSum (aU*b : ArithmeticFunction ℝ) n := by
    rw [divisorSum_convolution_of_coprime hcop hn, ← band_union hs.pos hband.2.le,
      ← Dyadic2k.RI.sieveSetIndicator_union]
    exact vector_sieve_upper (indicator_nonneg _ _) (indicator_nonneg _ _)
      (hp.pointwise n hn).2
      (Cut.divisor_sum (Sort.allow k test) _ _ hn hf.prime hL hf.level₂)
  have hsmall : Small 1 (aU*b) := by
    apply Small.times (J := 0)
    · intro n
      rw [pow_zero]
      exact hp.upper.bounded n
    · intro n
      rw [pow_zero]
      exact Sort.outer_bound hf n
  refine ⟨fun n hn => (indicator_nonneg _ _).trans (hmajor n hn), ?_, hsmall⟩
  have h₁ := hmajor 1 one_ne_zero
  rw [sieveSetIndicator, ite_eq_left (fun p h => (primeSet_mem.mp h).1.not_dvd_one),
    divisorSum, Nat.divisors_one, sum_singleton] at h₁
  exact le_antisymm ((le_abs_self _).trans (by simpa using hsmall 1)) h₁

end EXBrick.WHigh

end

section

open Finset Filter Dyadic2k.RI WangSieve
open Wang2.Pack (Weight Capped)
open BB.Blocks (Site)

namespace EXBrick.WHigh

lemma testSum_of_diff {k L m n : ℕ} {w : Weight} (hc : Capped (2^k) 0.625 w)
    (hn : n ≠ 0) (hd : ∀ d, m % d = L % d ↔ d ∣ n) :
    testSum k L m w = divisorSum w n := by
  simp only [testSum, mul_ite, mul_one, mul_zero, ← sum_filter, divisorSum]
  apply sum_subset
  · intro d h
    exact Nat.mem_divisors.mpr ⟨(hd d).mp (mem_filter.mp h).2, hn⟩
  · intro d h hh
    by_contra he
    have h1 : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < (2:ℕ)^k)
    have h2 : d ≤ 2^k := Nat.cast_le.mp (((hc d he).le.trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.625:ℝ) ≤ 1))).trans_eq
        (Real.rpow_one _))
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨Wang2.Pack.pos he,h2⟩,
      (hd d).mpr (Nat.mem_divisors.mp h).1⟩)

lemma testSum_nonneg {k L : ℕ} {w : Weight} (hc : Capped (2^k) 0.625 w)
    (hp : ∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) :
    ∀ m : ℕ, m ≠ L → 0 ≤ testSum k L m w := by
  intro m hm
  rcases hm.lt_or_gt with h | h
  · have hn := (Nat.sub_pos_of_lt h).ne'
    rw [testSum_of_diff hc hn (fun _ => Nat.modEq_iff_dvd' h.le)]
    exact hp _ hn
  · have hn := (Nat.sub_pos_of_lt h).ne'
    rw [testSum_of_diff hc hn (fun _ => eq_comm.trans (Nat.modEq_iff_dvd' h.le))]
    exact hp _ hn

private lemma cap_lt :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ((2^k:ℕ):ℝ)^(0.625:ℝ) < (L:ℝ)^(0.7:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.075)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_on_block (ht.eventually_gt_atTop ((2:ℝ)^(0.625:ℝ)))] with k h L s
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr s.pos
  have ht' : (2:ℝ)^(0.625:ℝ) < (L:ℝ)^(0.075:ℝ) := h L s.low
  calc
    ((2^k:ℕ):ℝ)^(0.625:ℝ) ≤ (2*(L:ℝ))^(0.625:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast s.low) (by norm_num)
    _ = (2:ℝ)^(0.625:ℝ) * (L:ℝ)^(0.625:ℝ) :=
      Real.mul_rpow (by norm_num) hp.le
    _ < (L:ℝ)^(0.075:ℝ) * (L:ℝ)^(0.625:ℝ) :=
      mul_lt_mul_of_pos_right ht' (by positivity)
    _ = (L:ℝ)^(0.7:ℝ) := by rw [← Real.rpow_add hp]; norm_num

theorem point_hit :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ w : Weight, Capped (2^k) 0.625 w →
      (∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) → w 1 = 1 →
      (∀ m : ℕ, m ≠ L → 0 ≤ testSum k L m w) ∧
      (∀ m : ℕ, m < L → (L-m).Prime → (L:ℝ)^(0.7:ℝ) ≤ (L-m:ℕ) →
        1 ≤ testSum k L m w) := by
  filter_upwards [cap_lt] with k hh L s w hc hp h1
  refine ⟨testSum_nonneg hc hp, ?_⟩
  intro m hm hpr hbig
  have hz : w (L-m) = 0 := by
    by_contra he
    exact (hh L s).not_ge (hbig.trans (hc _ he).le)
  rw [testSum_of_diff hc hpr.ne_zero (fun _ => Nat.modEq_iff_dvd' hm.le),
    divisorSum, hpr.divisors, sum_insert (by simpa using hpr.ne_one.symm), sum_singleton,
    h1, hz, add_zero]

end EXBrick.WHigh

end

section

open Filter WangSieve
open Wang2.Pack (Weight Capped)
open private Wang2.Layer.tiny_seed_pair from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates

namespace EXBrick.WHigh

theorem sum_data {k L : ℕ} {hi lo : Weight}
    (hu : Wang2.Pack.Unit L hi) (hb : Capped (2^k) 0.625 hi)
    (hu' : Wang2.Pack.Unit L lo) (hb' : Capped (2^k) 0.49993 lo) :
    Wang2.Pack.Unit L (hi+lo) ∧ Capped (2^k) 0.625 (hi+lo) := by
  have he (d : ℕ) (hd : (hi+lo) d ≠ 0) : hi d ≠ 0 ∨ lo d ≠ 0 := by
    by_contra! h
    exact hd (by rw [add_apply,h.1,h.2,add_zero])
  constructor
  · intro d hd
    exact (he d hd).elim (hu d) (hu' d)
  intro d hd
  rcases he d hd with h|h
  · exact hb d h
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) (n:=k)
  exact ⟨by positivity,(hb' d h).le.trans
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))⟩

end EXBrick.WHigh
end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Loss.lean, source SHA-256
9ecea599abedbd5aa80f8508b756df7e72ff30e5b475c4608a99e7f3af5bac66.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxFeePrice.lean
-/

section

open Finset Filter Dyadic2k.RI WangSieve
open scoped Classical
open Wang2.Cut (price_pow_log price_log_le remain_density)
open private BB.Fee.rest_bounds BB.Fee.price_rate from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum
noncomputable section
namespace EXBrick.WHigh
open EXBrick.Cut

theorem lost_price_wide :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      0.01 ≤ t → 0 ≤ Δ → Δ ≤ 0.6*t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1, remain_density,
    Wang2.Reverse.reverse_bound (by norm_num : (0:ℝ) < 1/10^8)]
    with N hN hden hrev k η test F hη hstop hF t Δ ht hΔ hd
  have hf : F ⊆ WangSieve.band η z N := mem_powerset.mp (mem_filter.mp hstop).1
  have hz : z ≤ 1 := by norm_num [z]
  let P := WangSieve.band η z N
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let D := ⌊(N:ℝ)^θ⌋₊
  let d := (D - 1) / M
  let y := ∑ p ∈ F, Real.log p / Real.log N
  let s := (θ - y + 1/10^8) / t
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  let b := (3.563 * Real.log (s-1) + 0.007) / s
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have ht' : 0 < t := by linarith
  have htz : t ≤ z := price_log_le hN' hm
  have hP : 0 ≤ rosserDensityProduct P :=
    rosserDensityProduct_nonneg P (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ w := prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have hz' : 0 < z := ht'.trans_le htz
  have hdz : 0 ≤ densityLimit z := by unfold densityLimit; positivity
  have hM : 0 < M := prod_pos (fun p hp => (band_gt (hf hp)).1.pos)
  have hy' : (N:ℝ)^y = M := by
    unfold y M
    rw [Real.rpow_sum_of_pos hn, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => price_pow_log hN' (band_gt (hf hp)).1.pos)
  have hm'pow : (N:ℝ)^t = m := price_pow_log hN' hm'
  have hdiff : Δ = θ - y - 2*t := rfl
  obtain ⟨hsq,hdL⟩ := BB.Fee.rest_bounds hN' hM hy' hm'pow (show y + 2*t ≤ θ by linarith)
  have hdpos : 0 < d := lt_of_lt_of_le (show 0 < (1:ℕ)^2 by decide)
    (hsq 1 (by have := (band_gt hm).2; omega))
  have hv : s*t = θ - y + 1/10^8 := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨h₂,h₃,hb,hprice⟩ := BB.Fee.price_rate ht hΔ hd
    (show s*t = 2*t + Δ + 1/10^8 by linarith)
  have hU (p) (hp : p ∈ U) : Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d := by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact ⟨(band_gt hp).1,(band_gt hp).2,hsq p (hu m (F.min'_mem hF))⟩
  have hfull (p) (hp : p ∈ WangSieve.band η t N) (hlt : (p:ℝ) < (N:ℝ)^t) : p ∈ U := by
    rw [hm'pow] at hlt
    obtain ⟨hp,ho,hp',hlo,hup⟩ := band_mem.mp hp
    have hpP : p ∈ P := band_mem.mpr ⟨hp,ho,hp',hlo,hup.trans
      (Real.rpow_le_rpow_of_exponent_le hN'.le htz)⟩
    rw [show U = P.filter (· < m) from remain_eq P hF]
    exact mem_filter.mpr ⟨hpP,by exact_mod_cast hlt⟩
  have hbound : (d:ℝ) ≤ (N:ℝ)^(s*t-1/10^8) := by
    rw [show s*t-1/10^8 = θ - y by linarith]
    exact hdL
  have htotal := hrev (η:=η) (a:=t) (s:=s) (P:=U) (d:=d)
    (by linarith only [hη]) ht' (htz.trans (by norm_num [z])) h₂ h₃ hU hfull hdpos hbound
  change w * oddTotientMass (d+1) (rosserArithmeticWeight U (d+1) false) * densityLimit z ≤
    rosserDensityProduct P * (w * _)
  calc
    _ ≤ w * (rosserDensityProduct U * b) * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hdz
    _ = w * (rosserDensityProduct U * densityLimit z) * b := by ring
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) * b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hden hz hf hF ht) hw) hb
    _ = rosserDensityProduct P * (w * (1.125/t * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hw) hP

theorem lost_price_coarse :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      0.01 ≤ t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) * (1.125/t)) := by
  filter_upwards [remain_density] with L hden k η test F hstop hF t ht
  let P := ps η L
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let d := (level L - 1) / M
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ P := mem_powerset.mp hsub
  have hM : 0 < M := prod_pos fun p hp => (band_gt (hf hp)).1.pos
  have hm : m ∈ F := F.min'_mem hF
  have hu : F.filter (m ≤ ·) = F := filter_true_of_mem fun p h => min'_le _ _ h
  have hsq : m^2 ≤ d := by
    have h := hleg.legal m hm (by rw [hu]; exact Nat.not_even_iff_odd.mpr hleg.odd)
    rw [hu] at h
    change M * m^2 < level L at h
    rw [show d = (level L - 1) / M from rfl, Nat.le_div_iff_mul_le hM, mul_comm]
    omega
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (band_gt (hf hm)).1.pos _) hsq
  have hU (p) (hp : p ∈ U) := band_gt (mem_filter.mp hp).1
  have hq (p) (hp : p ∈ U) : p^2 ≤ d :=
    (Nat.pow_le_pow_left ((mem_filter.mp hp).2 m hm).le _).trans hsq
  have htotal := Wang2.Reverse.lower_le_V hU hd hq
  have hw : 0 ≤ w := prod_nonneg fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1
  have hz : 0 ≤ densityLimit z := by unfold densityLimit z; positivity
  have hden' : rosserDensityProduct U * densityLimit z ≤ rosserDensityProduct P * (1.125/t) :=
    hden (by norm_num [z] : z ≤ 1) hf hF ht
  change w * Wang2.Reverse.mass false d U * densityLimit z ≤
    rosserDensityProduct P * (w * (1.125/t))
  calc
    _ ≤ w * rosserDensityProduct U * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hz
    _ = w * (rosserDensityProduct U * densityLimit z) := mul_assoc _ _ _
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) := mul_le_mul_of_nonneg_left hden' hw
    _ = _ := mul_left_comm _ _ _

theorem stop_gap_nonneg {L k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ}
    (hL : 1 < L) (hstop : F ∈ stops k L η test) (hF : F.Nonempty) :
    0 ≤ θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*(Real.log (F.min' hF) / Real.log L) := by
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans hL'
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ ps η L := mem_powerset.mp hsub
  let m := F.min' hF
  have hm : m ∈ F := F.min'_mem hF
  have hu : F.filter (m ≤ ·) = F := filter_true_of_mem fun p h => min'_le _ _ h
  have h := hleg.legal m hm (by rw [hu]; exact Nat.not_even_iff_odd.mpr hleg.odd)
  rw [hu] at h
  let y := ∑ p ∈ F, Real.log p / Real.log L
  let t := Real.log m / Real.log L
  have hy : (L:ℝ)^y = ((∏ p ∈ F, p : ℕ):ℝ) := by
    unfold y
    rw [Real.rpow_sum_of_pos hp, Nat.cast_prod]
    exact prod_congr rfl fun p h => price_pow_log hL' (band_gt (hf h)).1.pos
  have ht : (L:ℝ)^t = m := price_pow_log hL' (band_gt (hf hm)).1.pos
  have hlt : (L:ℝ)^(y+t*(2:ℕ)) ≤ (L:ℝ)^θ := by
    rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le, ht, hy]
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show (∏ p ∈ F, p) * m^2 ≤ level L from h.le)
  have hs : y+t*(2:ℕ) ≤ θ := le_of_not_gt fun hl =>
    hlt.not_gt (Real.rpow_lt_rpow_of_exponent_lt hL' hl)
  push_cast at hs
  change 0 ≤ θ - y - 2*t
  linarith

theorem lost_price :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      0.01 ≤ t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1,lost_price_wide,lost_price_coarse] with
    L hL hwide hcoarse k η test F hη hstop hF t Δ ht
  rcases le_total Δ (0.6*t) with hd | hd
  · exact hwide hη hstop hF ht (stop_gap_nonneg hL hstop hF) hd
  have ht' : 0 < t := by linarith
  have hf : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  refine le_trans (hcoarse hstop hF ht) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h =>
      (phiWeight_bounds (band_gt (hf h)).2).1))
    (rosserDensityProduct_nonneg _ fun p h => (band_gt h).2))
  rw [show (1.125:ℝ)/t = 2.25/(2*t) by ring]
  exact div_le_div_of_nonneg_right
    (by linarith only [(le_div_iff₀ ht').mpr hd]) (by positivity)

end EXBrick.WHigh
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Motion.lean, source SHA-256
a80cc51a9856bb0e3c4449d85f07ed45a4f895f92f8a64a178b946b26b81c9ba.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxStar.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.Motion

def slack (B T : ℝ) : ℝ := min B (min (0.613-T) ((0.626734-T)*(4/7)))

def State (B T A q w d : ℝ) : Prop :=
  q ≤ A ∧
    ((A+w+d ≥ T ∧ A+w+d ≤ 0.62688 ∧ 2*(A+w)+d ≤ 1.003 ∧ A+w+3*d ≤ T+0.500936) ∨
     (A+w+d ≤ T ∧ A+w ≤ 1.003-T-slack B T ∧
      (d+slack B T/2 ≤ 0.250468 ∨ d+(A-q)/2 ≤ 0.250468)))

def Placed (B T A : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ l w d : Multiset ℝ, s = l+w+d ∧ State B T A l.sum w.sum d.sum

def Plan (T A : ℝ) (s : Multiset ℝ) : Prop := Placed 1 T A s

def Fits (s : Multiset ℝ) (t : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → A ≤ 0.33556 → ∀ y : ℝ, 0 ≤ y → y ≤ t →
    ∀ T : ℝ, 0.50152 ≤ T → T ≤ 0.613 → y+s.sum ≤ T →
    Plan T A (y ::ₘ s)

end EXBrick.Motion
end

end

namespace EXBrick.Motion
variable {B A q w d T x : ℝ}

lemma slack_le : slack B T ≤ 0.613-T := (min_le_right ..).trans (min_le_left ..)
lemma slack_le' : slack B T ≤ (0.626734-T)*(4/7) :=
  (min_le_right ..).trans (min_le_right ..)

lemma Plan.unity {s : Multiset ℝ} (h : Placed 1 T A s) : Plan T A s :=
  h

lemma State.last {ν : ℝ} (hb₀ : 0 ≤ B)
    (h : State B T (1.00321*(ν-0.00002)) q w d) (hu : T ≤ 0.613) (ht : q+w+d = T) :
    BB.WinPack.Limits ν (q/1.00321) (w/1.00321) (d/1.00321) := by
  rw [show (1.00321:ℝ) = 100321/100000 by norm_num,div_div_eq_mul_div,div_div_eq_mul_div,div_div_eq_mul_div]
  rcases h with ⟨ha,⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃⟩⟩
  · constructor <;> linarith
  · have hb : 0 ≤ slack B T := by unfold slack; exact le_min hb₀ (le_min (by linarith) (by linarith))
    rcases h₃ with h₃|h₃ <;> constructor <;> linarith

lemma State.after (hB : x ≤ B) (h : State B T A q w d) (hx : 0 ≤ x)
    (ht : q+w+d+x ≤ T) (hs : q+w+d+2*x ≤ 0.613)
    (hb : q+w+d+2.75*x ≤ 0.626734)
    (hc : q+w+d+3*x ≤ 0.631312 ∨ q+w+d+4*x ≤ 0.667936) :
    State B T A (x+q) w d ∨ State B T A q (x+w) d ∨ State B T A q w (x+d) := by
  have e₁ : slack B T ≤ 0.613-T := slack_le
  have e₂ : slack B T ≤ (0.626734-T)*(4/7) := slack_le'
  obtain ⟨ha,h⟩ := h
  by_cases hl : x+q ≤ A
  · refine Or.inl ⟨hl,h.imp_right ?_⟩
    exact fun h' => ⟨h'.1,h'.2.1,h'.2.2.imp_right fun hz => by linarith⟩
  right
  have e₃ : A+w+d+x ≤ T+slack B T := by
    unfold slack
    rw [← min_add_add_left,← min_add_add_left]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  rcases h with ⟨h,_,_,_⟩ | ⟨h,hw,hd⟩
  · exfalso; linarith
  by_cases he : T ≤ A+w+d+x
  · by_cases hp : A+w+3*(x+d) ≤ T+0.500936
    · exact Or.inr ⟨ha,Or.inl ⟨by linarith,by linarith,by linarith,hp⟩⟩
    left
    refine ⟨ha,Or.inl ⟨by linarith,by linarith,?_,?_⟩⟩
    · rcases hc with hc|hc <;> linarith
    · rcases hd with hd|hd <;> linarith
  by_cases hp : x+d+slack B T/2 ≤ 0.250468
  · exact Or.inr ⟨ha,Or.inr ⟨by linarith,hw,Or.inl hp⟩⟩
  left
  refine ⟨ha,Or.inr ⟨by linarith,?_,hd⟩⟩
  rcases hc with hc|hc <;> linarith
end EXBrick.Motion

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Packing.lean, source SHA-256
9539b823f209edaa55ef99910f095b085e2cfdb7cf685ea696d65fd1881d871f.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxStarPackParts.lean
  BrickAuxStarLift.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Finset
open WangS1.Split (acc term initial initial_succ mem_initial acc_fin term_fin Room)
open scoped Classical
noncomputable section
namespace EXBrick.Motion

variable {r i : ℕ} {v : Fin r → ℝ}

def part (v : Fin r → ℝ) (n : ℕ) : Multiset ℝ := (initial r n).val.map v

theorem part_all (v : Fin r → ℝ) (hi : r ≤ i) : part v i = univ.val.map v := by
  have h : initial r i = univ := by ext t; simp [mem_initial,t.isLt.trans_le hi]
  rw [part,h]

theorem part_next (v : Fin r → ℝ) (hi : i < r) :
    part v (i+1) = v ⟨i,hi⟩ ::ₘ part v i := by
  rw [part,part,initial_succ hi,insert_val_of_notMem (by simp [mem_initial]),Multiset.map_cons]

theorem part_sum (v : Fin r → ℝ) (hi : i ≤ r) :
    (part v i).sum = acc v (List.finRange r) i := by
  rw [part,← sum_eq_multiset_sum,acc_fin hi]

theorem part_take (v : Fin r → ℝ) (hi : i ≤ r) :
    part v i = ↑(((List.finRange r).take i).map v) := by
  induction i with
  | zero => simp [part,initial]
  | succ i ih =>
    rw [part_next v (show i < r by omega),ih (by omega),
      List.take_succ_eq_append_getElem (by simpa),List.getElem_finRange,
      List.map_append,List.map_singleton,← Multiset.coe_add,add_comm]
    rfl

theorem part_end (v : Fin r → ℝ) :
    univ.val.map v = (↑((List.finRange r).map v) : Multiset ℝ) := by
  rw [← part_all v (le_refl r),part_take v (le_refl r),List.take_of_length_le (by simp)]

theorem part_Iic (v : Fin r → ℝ) (hi : i < r) :
    part v (i+1) = (Iic (⟨i,hi⟩ : Fin r)).val.map v := by
  have h : initial r (i+1) = Iic (⟨i,hi⟩ : Fin r) := by
    ext x
    rw [mem_initial,mem_Iic,Fin.le_def]
    exact Nat.lt_succ_iff
  rw [part,h]

theorem part_cube (p : Wang2.Sort.Profile v 0.611038 true) (hi : i < r)
    (ho : Odd (i+1)) : (part v i).sum + 3*v ⟨i,hi⟩ ≤ 0.611038 := by
  rw [part_sum v hi.le]
  exact p.cube ⟨i,hi⟩ (by
    change JointTenth.Sort.marked true i
    simp [JointTenth.Sort.marked,Nat.not_even_iff_odd,ho])

end EXBrick.Motion
end
end

section

open Finset
open private Wang2.Sort.split_labels from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutLimits

namespace EXBrick.Motion

theorem lift_labels {ι : Type*} (v : ι → ℝ) (xs : List ι) {l w d : Multiset ℝ}
    (he : (xs.map v : Multiset ℝ) = l + w + d) :
    ∃ L W D : List ι, xs.Perm (L ++ W ++ D) ∧
      (L.map v : Multiset ℝ) = l ∧ (W.map v : Multiset ℝ) = w ∧ (D.map v : Multiset ℝ) = d := by
  rw [← Multiset.map_coe] at he
  obtain ⟨lw,D,es,ew,rfl⟩ := Wang2.Sort.split_labels he
  obtain ⟨L,W,el,rfl,rfl⟩ := Wang2.Sort.split_labels ew
  refine ⟨L.toList,W.toList,D.toList,?_,?_⟩
  · apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add,Multiset.coe_toList]
    rw [es,el]
  · simp only [← Multiset.map_coe,Multiset.coe_toList,and_self]

theorem scaled_mass {r : ℕ} (v : Fin r → ℝ) (l : List (Fin r)) :
    (l.map (fun i => 1.00321*v i)).sum = 1.00321 * WangS1.Split.mass v l := by
  unfold WangS1.Split.mass
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,mul_add]

theorem scaled_sum {ι : Type*} (v : ι → ℝ) (u : Finset ι) :
    (u.val.map (fun i => 1.00321*v i)).sum = 1.00321 * (u.val.map v).sum := by
  rw [← sum_eq_multiset_sum,← sum_eq_multiset_sum,mul_sum]

theorem lift_limits {ν : ℝ} {r : ℕ} (v : Fin r → ℝ) {l w d : Multiset ℝ}
    (he : univ.val.map (fun i => 1.00321*v i) = l + w + d)
    (hl : BB.WinPack.Limits ν (l.sum/1.00321) (w.sum/1.00321) (d.sum/1.00321)) :
    ∃ L W D : List (Fin r), (List.finRange r).Perm (L ++ W ++ D) ∧
      BB.WinPack.Limits ν (WangS1.Split.mass v L) (WangS1.Split.mass v W) (WangS1.Split.mass v D) := by
  rw [part_end] at he
  obtain ⟨L,W,D,hs,rfl,rfl,rfl⟩ := lift_labels _ _ he
  refine ⟨L,W,D,hs,?_⟩
  simpa only [Multiset.sum_coe,scaled_mass,
    mul_div_cancel_left₀ _ (by norm_num : (1.00321:ℝ) ≠ 0)] using hl

theorem erase_zero {B T ν : ℝ} {s l w d : Multiset ℝ}
    (he : (0:ℝ) ::ₘ s = l+w+d) (hl : State B T ν l.sum w.sum d.sum) :
    ∃ L W D : Multiset ℝ, s = L+W+D ∧ State B T ν L.sum W.sum D.sum := by
  have h : (0:ℝ) ∈ l+w+d := he ▸ Multiset.mem_cons_self 0 s
  rw [Multiset.mem_add, Multiset.mem_add] at h
  rcases h with (h | h) | h
  · obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_inj_right] at he
    exact ⟨L,w,d,he,by simpa using hl⟩
  · obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.add_cons,Multiset.cons_add,Multiset.cons_inj_right] at he
    exact ⟨l,W,d,he,by simpa using hl⟩
  · obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.add_cons,Multiset.cons_inj_right] at he
    exact ⟨l,w,D,he,by simpa using hl⟩

end EXBrick.Motion

end

open Finset
namespace EXBrick.Motion

variable {B ν T A x y : ℝ} {s : Multiset ℝ} {r i : ℕ} {v : Fin r → ℝ}

lemma insert_one (hB : x ≤ B) (h : Placed B T A s) (hx : 0 ≤ x) (ht : s.sum+x ≤ T)
    (hs : s.sum+2*x ≤ 0.613) (hb : s.sum+2.75*x ≤ 0.626734)
    (hc : s.sum+3*x ≤ 0.631312 ∨ s.sum+4*x ≤ 0.667936) :
    Placed B T A (x ::ₘ s) := by
  obtain ⟨l,w,d,rfl,h⟩ := h
  rw [Multiset.sum_add,Multiset.sum_add] at ht hs hb hc
  rcases h.after hB hx ht hs hb hc with g | g | g
  · exact ⟨x ::ₘ l,w,d,by simp [Multiset.cons_add],by simpa⟩
  · exact ⟨l,x ::ₘ w,d,by simp [Multiset.add_cons,Multiset.cons_add],by simpa⟩
  · exact ⟨l,w,x ::ₘ d,by simp [Multiset.add_cons],by simpa⟩

lemma part_lower (p : Wang2.Sort.Profile v 0.611038 true) (i : ℕ) :
    (part v i).sum ≤ (univ.val.map v).sum := by
  rw [part,← sum_eq_multiset_sum,← sum_eq_multiset_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => p.pos j)

lemma part_upper (p : Wang2.Sort.Profile v 0.611038 true) (i : ℕ) :
    (part v i).sum ≤ 0.611038 := by
  induction i with
  | zero => norm_num [part,WangS1.Split.initial]
  | succ i ih =>
    by_cases hi : i < r
    · rw [part_next v hi,Multiset.sum_cons,part_sum v hi.le]
      have h := p.square ⟨i,hi⟩
      change WangS1.Split.acc v (List.finRange r) i + 2*v ⟨i,hi⟩ ≤ _ at h
      linarith [p.pos ⟨i,hi⟩]
    · rwa [part_all v (by omega : r ≤ i+1),← part_all v (by omega : r ≤ i)]

end EXBrick.Motion

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/LogRate.lean, source SHA-256
ad21240e8a16c31d8ee7326e13d5f553f294ea007f963b2f9eaf23c2c9069ab2.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxFeePrice.lean
-/

section

open Finset Filter Dyadic2k.RI WangSieve
open scoped Classical
open Wang2.Cut (price_pow_log price_log_le remain_density)
open private BB.Fee.rest_bounds BB.Fee.price_rate from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum
noncomputable section
namespace EXBrick.WHigh
open EXBrick.Cut

def logCharge (t Δ : ℝ) : ℝ :=
  let s := 2+(Δ+1/10^8)/(t-1/10^6)
  1.125 / (t-1/10^6) * ((3.563 * Real.log (s-1) + 0.007) / s)

theorem log_lost :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      ∀ t₀ Δ₀ : ℝ, 0.01 ≤ t → 0 ≤ Δ → 0.01 ≤ t₀ → t₀ ≤ t + 1/10^6 →
      Δ ≤ Δ₀ → Δ₀ ≤ 0.99*t₀ →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          logCharge t₀ Δ₀) := by
  filter_upwards [eventually_gt_atTop 1, remain_density,
    Wang2.Reverse.reverse_bound (by norm_num : (0:ℝ) < 1/10^8)]
    with N hN hden hrev k η test F hη hstop hF t Δ t₀ Δ₀ ht hΔ h₀ h₁ h₂₀ h₃₀
  have hf : F ⊆ WangSieve.band η z N := mem_powerset.mp (mem_filter.mp hstop).1
  have hz : z ≤ 1 := by norm_num [z]
  let P := WangSieve.band η z N
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let D := ⌊(N:ℝ)^θ⌋₊
  let d := (D - 1) / M
  let y := ∑ p ∈ F, Real.log p / Real.log N
  let s := 2+(Δ₀+1/10^8)/(t₀-1/10^6)
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  let b := (3.563 * Real.log (s-1) + 0.007) / s
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have ht' : 0 < t := by linarith
  have htz : t ≤ z := price_log_le hN' hm
  have hP : 0 ≤ rosserDensityProduct P :=
    rosserDensityProduct_nonneg P (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ w := prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have hz' : 0 < z := ht'.trans_le htz
  have hdz : 0 ≤ densityLimit z := by unfold densityLimit; positivity
  have hM : 0 < M := prod_pos (fun p hp => (band_gt (hf hp)).1.pos)
  have hy' : (N:ℝ)^y = M := by
    unfold y M
    rw [Real.rpow_sum_of_pos hn, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => price_pow_log hN' (band_gt (hf hp)).1.pos)
  have hm'pow : (N:ℝ)^t = m := price_pow_log hN' hm'
  have hdiff : Δ = θ - y - 2*t := rfl
  obtain ⟨hsq,hdL⟩ := BB.Fee.rest_bounds hN' hM hy' hm'pow (show y + 2*t ≤ θ by linarith)
  have hdpos : 0 < d := lt_of_lt_of_le (show 0 < (1:ℕ)^2 by decide)
    (hsq 1 (by have := (band_gt hm).2; omega))

  have hl : 0 < t₀-1/10^6 := by linarith
  have hn' : 0 ≤ Δ₀+1/10^8 := by linarith
  have h₂ : 2 ≤ s := le_add_of_nonneg_right (div_nonneg hn' hl.le)
  have h₃ : s ≤ 3 := by
    have h := (div_le_iff₀ hl).mpr (show Δ₀+1/10^8 ≤ 1*(t₀-1/10^6) by linarith)
    unfold s
    linarith
  have hb : 0 ≤ b := by
    have hlog : 0 ≤ Real.log (s-1) := Real.log_nonneg (by linarith)
    have hsp : 0 < s := by linarith
    unfold b
    positivity
  have hprice : 1.125/t*b ≤ logCharge t₀ Δ₀ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hl (by linarith)) hb
  have hU (p) (hp : p ∈ U) : Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d := by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact ⟨(band_gt hp).1,(band_gt hp).2,hsq p (hu m (F.min'_mem hF))⟩
  have hfull (p) (hp : p ∈ WangSieve.band η t N) (hlt : (p:ℝ) < (N:ℝ)^t) : p ∈ U := by
    rw [hm'pow] at hlt
    obtain ⟨hp,ho,hp',hlo,hup⟩ := band_mem.mp hp
    have hpP : p ∈ P := band_mem.mpr ⟨hp,ho,hp',hlo,hup.trans
      (Real.rpow_le_rpow_of_exponent_le hN'.le htz)⟩
    rw [show U = P.filter (· < m) from remain_eq P hF]
    exact mem_filter.mpr ⟨hpP,by exact_mod_cast hlt⟩
  have hbound : (d:ℝ) ≤ (N:ℝ)^(s*t-1/10^8) := by
    apply hdL.trans
    apply Real.rpow_le_rpow_of_exponent_le hN'.le
    have h := mul_le_mul_of_nonneg_left (show t₀-1/10^6 ≤ t by linarith)
      (div_nonneg hn' hl.le)
    rw [div_mul_cancel₀ _ hl.ne'] at h
    unfold s
    linarith
  have htotal := hrev (η:=η) (a:=t) (s:=s) (P:=U) (d:=d)
    (by linarith only [hη]) ht' (htz.trans (by norm_num [z])) h₂ h₃ hU hfull hdpos hbound
  change w * oddTotientMass (d+1) (rosserArithmeticWeight U (d+1) false) * densityLimit z ≤
    rosserDensityProduct P * (w * _)
  calc
    _ ≤ w * (rosserDensityProduct U * b) * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hdz
    _ = w * (rosserDensityProduct U * densityLimit z) * b := by ring
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) * b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hden hz hf hF ht) hw) hb
    _ = rosserDensityProduct P * (w * (1.125/t * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hw) hP

end EXBrick.WHigh
end
end

end

section

/- Rational envelope for the rounded lower-sieve term.  The difference
between t and t - 10^(-6) is paid here once and absorbed into the slope.
-/
noncomputable section
namespace EXBrick.Motion

def curved (u : ℝ) : ℝ := 2.005 * (u / (1+u)) + 0.004
def affine (u : ℝ) : ℝ := 2.005*u + 0.0045

private theorem upper_log {v : ℝ} (hv : 0 ≤ v) :
    (3.563 * Real.log (2+v-1) + 0.007) / (2+v) ≤ 1.7815 * (v/(1+v)) + 0.0035 := by
  rw [show 2+v-1 = 1+v by ring]
  have hp : 0 < 1+v := by linarith
  have hl := Real.self_le_sinh_iff.mpr (Real.log_nonneg (show 1 ≤ 1+v by linarith))
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log hp] at hl
  have he : (1+v-(1+v)⁻¹)/2 = (2+v)*(v/(1+v))/2 := by field_simp; ring
  rw [he] at hl
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl,hv]

theorem log_majorant {t Δ : ℝ} (ht : 0.01001 ≤ t) (hd : 0 ≤ Δ) :
    WHigh.logCharge t Δ ≤ curved (Δ/t) / t := by
  let r := t-1/10^6
  let v := (Δ+1/10^8)/r
  let u := Δ/t
  have ht' : 0 < t := by linarith
  have hr : 0.01 ≤ r := by unfold r; linarith
  have hr' : 0 < r := by linarith
  have he : t ≤ 1.0001*r := by unfold r; linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hev : v = u*(t/r)+(1/10^8)/r := by unfold v u; field_simp
  have huv : u ≤ v := by
    apply div_le_div₀ (by positivity) (by linarith) hr' (by unfold r; linarith)
  have hu' : 0 ≤ u/(1+u) := by positivity
  have hvu : v/(1+v) ≤ 1.0001*(u/(1+u)) + 1/10^6 := by
    have hv' : v ≤ 1.0001*u+1/10^6 := by
      rw [hev,mul_comm u]
      exact add_le_add (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr').mpr he) hu)
        ((div_le_iff₀ hr').mpr (by linarith))
    refine (div_le_div_of_nonneg_left hv (by positivity) (by linarith : 1+u ≤ 1+v)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [hv',hu]
  have hpre : 1.125 / r ≤ (1.125*1.0001)/t :=
    (div_le_div_iff₀ hr' ht').mpr (by linarith)
  change 1.125 / r * ((3.563 * Real.log (2+v-1) + 0.007) / (2+v)) ≤ curved u / t
  calc
    _ ≤ 1.125/r * (1.7815 * (v/(1+v)) + 0.0035) :=
      mul_le_mul_of_nonneg_left (upper_log hv) (by positivity)
    _ ≤ (1.125*1.0001)/t * (1.7815 * (v/(1+v)) + 0.0035) :=
      mul_le_mul_of_nonneg_right hpre (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ ht'.le
      unfold curved
      linarith only [hvu,hu']

theorem affine_eq (t Δ : ℝ) : Wang2.Tail.fee t Δ = affine (Δ/t) / t := by
  unfold Wang2.Tail.fee affine
  ring

end EXBrick.Motion
end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/FeeBound.lean, source SHA-256
29a91baa7346cc6289fda068826b751db4da9637ea299473d7cb7e2b5e86f9b8.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  BrickAuxStarStop.lean
  BrickAuxStarLong.lean
  BrickAuxStarSum.lean
-/

/- Adapted from Goldbach-Proofs contributors, Apache-2.0,
WeakChenLi2026S2SieveLower/TailBin.lean, for the rescaled intervals. -/
noncomputable section
namespace Wang2.Tail
open Finset Filter WangSieve

open private Wang2.Tail.first_window Wang2.Tail.log_price from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens

private lemma scaled_enlarge {a b : ℝ} (ha : 0.0099 ≤ a) (hab : a ≤ b) :
    Real.log ((b+1/10^13)/(a-1/10^13)) + 1/10^12 ≤ Real.log (b/a) + 1/10^10 := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have h₁ : 0 < a-1/10^13 := by linarith
  have h₂ : 0 < b+1/10^13 := by linarith
  have hu : Real.log (b+1/10^13) - Real.log b ≤ 102/10^13 := by
    rw [← Real.log_div h₂.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h₂ hb0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb0]
    linarith
  have hl : Real.log a - Real.log (a-1/10^13) ≤ 102/10^13 := by
    rw [← Real.log_div ha0.ne' h₁.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 h₁)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h₁]
    linarith
  rw [Real.log_div h₂.ne' h₁.ne', Real.log_div hb0.ne' ha0.ne']
  linarith only [hu,hl]

theorem scaled_measure :
    ∀ᶠ N : ℕ in atTop, ∀ (x : ℕ → ℝ) (P : Finset ℕ) (Z : ℝ),
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, 1.00321*x p ≤ Z) →
      (∀ p ∈ P, |x p - Real.log p / Real.log N| ≤ 1/10^13) →
      Measure P (fun p => 1.00321*x p) phiWeight Z := by
  obtain ⟨C,hC⟩ := Wang2.Tail.first_window
  have hlen := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [harmonic (by norm_num : (0 : ℝ) < 1/10^12) (by norm_num : (0:ℝ) < 0.009),
    hlen.eventually_ge_atTop ((C+101)*10^12),eventually_gt_atTop 1]
    with N hw hbig hN x P Z hp hz hx
  have ht : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hedge (a b : ℝ) (p : ℕ) (h : p ∈ P.filter (fun p => a ≤ 1.00321*x p ∧ 1.00321*x p ≤ b)) :
      a*100000/100321 - 1/10^13 ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ b*100000/100321 + 1/10^13 := by
    obtain ⟨hp',hl,hu⟩ := mem_filter.mp h
    obtain ⟨hl',hu'⟩ := abs_le.mp (hx p hp')
    constructor <;> linarith only [hl,hu,hl',hu']
  have hwindow (a b : ℝ) (ha : 0.01 ≤ a) (hab : a ≤ b) :
      (∑ p ∈ P with a ≤ 1.00321*x p ∧ 1.00321*x p ≤ b, phiWeight p) ≤ Real.log (b/a) + 1/10^10 :=
    by
    have he : b/a = (b*100000/100321)/(a*100000/100321) := by
      have : 0 < a := by linarith
      field_simp
    rw [he]
    exact (hw _ (fun p h => hp p (mem_filter.mp h).1) (a*100000/100321-1/10^13) (b*100000/100321+1/10^13)
      (by linarith) (by linarith) (hedge a b)).trans (scaled_enlarge (by linarith) (by linarith))
  refine ⟨fun p h => (phiWeight_bounds (hp p h).2).1, hz, fun a b ha hab _ => hwindow a b ha hab, ?_⟩
  intro a b ha hab hb
  let Q := P.filter fun p : ℕ => a ≤ 1.00321*x p ∧ 1.00321*x p ≤ b
  have hpr : ∀ p ∈ Q, p.Prime ∧ 2 < p := fun p h => hp p (mem_filter.mp h).1
  have h₁ : (∑ p ∈ Q, phiWeight p) ≤ 101 := by
    have ha0 : 0 < a := by linarith
    have hratio : b/a ≤ 100 := (div_le_iff₀ ha0).mpr (by linarith)
    have he : (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + 1/10^10 := hwindow a b ha hab
    linarith only [he,hratio,Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)]
  have h₂ := hC Q hpr ((a*100000/100321-1/10^13)*Real.log N) ((b*100000/100321+1/10^13)*Real.log N)
    (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    (fun p h => ⟨(le_div_iff₀ ht).mp (hedge a b p h).1,
      (div_le_iff₀ ht).mp (hedge a b p h).2⟩)
  have h₃ := sum_le_sum (s := Q) (fun p h => Wang2.Tail.log_price p (hpr p h).2)
  rw [sum_add_distrib] at h₃
  change (C+101)*10^12 ≤ Real.log N at hbig
  have hm : (∑ p ∈ Q, phiWeight p * (Real.log p / Real.log N)) ≤
      b*100000/100321 - a*100000/100321 + 2/10^13 + 1/10^12 := by
    simp only [← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ ht]
    linarith only [h₁,h₂,h₃,hbig]
  calc
    _ ≤ ∑ p ∈ Q, 1.00321*(phiWeight p * (Real.log p / Real.log N) + phiWeight p * (1/10^13)) := by
      apply sum_le_sum
      intro p h
      rw [← mul_add,mul_left_comm (1.00321:ℝ)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [(abs_le.mp (hx p (mem_filter.mp h).1)).2]) (by norm_num))
        (phiWeight_bounds (hpr p h).2).1
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib, ← sum_mul]
      linarith only [hm,h₁]

end Wang2.Tail
end

section

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Motion
open WHigh
open Wang2.Sort (bin)

theorem measure_star :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L → ∀ η : ℝ,
      Wang2.Tail.Measure (ps η L) (fun p => 1.00321*Wang2.Sort.bin k p) phiWeight 0.195 := by
  filter_upwards [eventually_on_block Wang2.Tail.scaled_measure, eventually_ge_atTop (10^13)]
    with k hm hk L h η
  have hL : 2 ≤ L := le_trans (by decide) h.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hclose (p : ℕ) (hp : p ∈ ps η L) :
      |Wang2.Sort.bin k p - Real.log p / Real.log L| ≤ 1/10^13 := by
    refine le_trans (Wang2.Tail.bin_close (by omega : 0 < k) hL h.low h.high
      (band_gt hp).1.pos ?_) (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
    exact (band_mem.mp hp).2.2.2.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hL'.le (by norm_num [z] : z ≤ 201/1000)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.high) (by norm_num)))
  refine hm L h.low _ _ _ (fun _ hp => band_gt hp) ?_ hclose
  intro p hp
  have hx : Real.log p / Real.log L ≤ z := by
    rw [div_le_iff₀ (Real.log_pos hL'), ← Real.log_rpow (zero_lt_one.trans hL')]
    exact Real.log_le_log (Nat.cast_pos.mpr (band_gt hp).1.pos) (band_mem.mp hp).2.2.2.2
  unfold z at hx
  linarith only [hx, (abs_le.mp (hclose p hp)).2]

end EXBrick.Motion
end
end

end

section

/-
Retain all earlier odd Rosser inequalities, including when rounding
makes several labels equal. The final power comparison adapts Loss.lean
from the local work by astra_gb_sniper_1797493070_10_r2 and the Apache-2.0
source by gfhdhytghd, Goldbach-Proofs 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b,
Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxFeePrice.lean.
-/
open Finset WangSieve Dyadic2k.RI
open scoped Classical
open Wang2.Cut (price_pow_log)
open Wang2.Sort (bin)
namespace EXBrick.Motion
open WHigh

/- r is the multiset of labels already removed from the top. -/
def Cubes (x : ℕ → ℝ) (s : Finset ℕ) (r : Multiset ℝ) : Prop :=
  ∀ U ⊆ s, Odd (U.card+r.card) → ∀ z : ℝ,
    (∀ p ∈ U, z ≤ x p) → (∀ a ∈ r, z ≤ a) →
    (∑ p ∈ U, x p) + r.sum + 2*z ≤ 0.613

variable {s : Finset ℕ} {r : Multiset ℝ} {x : ℕ → ℝ}

theorem Cubes.peel (h : Cubes x s r) {p : ℕ} (hp : p ∈ s) :
    Cubes x (s.erase p) (x p ::ₘ r) := by
  intro U hu ho z hz hr
  have hU : p ∉ U := fun h => (notMem_erase _ _) (hu h)
  have hi : insert p U ⊆ s := insert_subset hp (hu.trans (erase_subset ..))
  have hodd : Odd ((insert p U).card+r.card) := by
    rw [Multiset.card_cons] at ho
    rwa [card_insert_of_notMem hU,add_right_comm,add_assoc]
  have hb := h _ hi hodd z (by
    intro q hq
    rcases mem_insert.mp hq with rfl|h'
    · exact hr _ (Multiset.mem_cons_self ..)
    exact hz _ h') (fun a ha => hr _ (Multiset.mem_cons_of_mem ha))
  rw [sum_insert hU] at hb
  rw [Multiset.sum_cons]
  linarith

theorem Cubes.past (h : Cubes x s r) (ho : Odd r.card) {z : ℝ}
    (hz : ∀ a ∈ r, z ≤ a) : r.sum+2*z ≤ 0.613 := by
  simpa using h ∅ (empty_subset _) (by simpa) z (by simp) hz

private theorem upper_segment {F : Finset ℕ} {n : ℕ} (hn : 0 < n) (h : n ≤ F.card) :
    ∃ p ∈ F, (F.filter (p ≤ ·)).card = n := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    let a := F.min' (card_pos.mp (hn.trans_le h))
    have ha : a ∈ F := min'_mem _ _
    rcases h.eq_or_lt with rfl|hl
    · exact ⟨a,ha,by rw [filter_true_of_mem (fun _ hp => min'_le _ _ hp)]⟩
    obtain ⟨p,hp,he⟩ := ih (F.erase a) (erase_ssubset ha)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have hlt : a < p := lt_of_le_of_ne (min'_le _ _ hp) hne.symm
    have hna : a ∉ F.filter (p ≤ ·) := fun h => hlt.not_ge (mem_filter.mp h).2
    rw [filter_erase,erase_eq_of_notMem hna] at he
    exact ⟨p,hp,he⟩

private theorem segment_max {F U : Finset ℕ} {p : ℕ} (hp : p ∈ F)
    (hu : U ⊆ F) (hc : (F.filter (p ≤ ·)).card = U.card)
    (hx : Monotone x) {z : ℝ} (hz : ∀ i ∈ U, z ≤ x i) :
    (∑ i ∈ U, x i) ≤ ∑ i ∈ F.filter (p ≤ ·), x i ∧ z ≤ x p := by
  let R := F.filter (p ≤ ·)
  have hr : p ∈ R := mem_filter.mpr ⟨hp,le_rfl⟩
  have hl (i : ℕ) (hi : i ∈ U \ R) : x i ≤ x p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact hx (le_of_not_ge fun h => h₂ (mem_filter.mpr ⟨hu h₁,h⟩))
  have hh (i : ℕ) (hi : i ∈ R \ U) : x p ≤ x i :=
    hx (mem_filter.mp (mem_sdiff.mp hi).1).2
  have he : (U \ R).card = (R \ U).card := card_sdiff_comm hc.symm
  constructor
  · have h₁ := sum_le_sum hl
    have h₂ := sum_le_sum hh
    rw [sum_const,he] at h₁
    rw [sum_const] at h₂
    have h₃ := sum_inter_add_sum_sdiff U R x
    have h₄ := sum_inter_add_sum_sdiff R U x
    rw [inter_comm R U] at h₄
    change (∑ i ∈ U, x i) ≤ ∑ i ∈ R, x i
    linarith only [h₁,h₂,h₃,h₄]
  by_cases he' : U ⊆ R
  · have heq := eq_of_subset_of_card_le he' hc.le
    exact hz p (heq.symm ▸ hr)
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr he'
  exact (hz i (mem_sdiff.mp hi).1).trans (hl i hi)

private theorem segment_log {L k p : ℕ} {η : ℝ} {F : Finset ℕ}
    {test : Multiset ℝ → Prop} (hL : 1 < L) (hstop : F ∈ stops k L η test) (hp : p ∈ F)
    (ho : Odd (F.filter (p ≤ ·)).card) :
    (∑ i ∈ F.filter (p ≤ ·), Real.log i / Real.log L) + 2*(Real.log p / Real.log L) ≤ θ := by
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hl := zero_lt_one.trans hL'
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ ps η L := mem_powerset.mp hsub
  let R := F.filter (p ≤ ·)
  have h := hleg.legal p hp (Nat.not_even_iff_odd.mpr ho)
  let y := ∑ q ∈ R, Real.log q / Real.log L
  let t := Real.log p / Real.log L
  have hy : (L:ℝ)^y = ((∏ q ∈ R, q : ℕ):ℝ) := by
    unfold y
    rw [Real.rpow_sum_of_pos hl,Nat.cast_prod]
    exact prod_congr rfl fun q hq => price_pow_log hL' (band_gt (hf (mem_filter.mp hq).1)).1.pos
  have ht : (L:ℝ)^t = p := price_pow_log hL' (band_gt (hf hp)).1.pos
  have hlt : (L:ℝ)^(y+t*(2:ℕ)) ≤ (L:ℝ)^θ := by
    rw [Real.rpow_add hl, Real.rpow_mul_natCast hl.le, ht, hy]
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show (∏ q ∈ R, q) * p^2 ≤ level L from h.le)
  have hs : y+t*(2:ℕ) ≤ θ := le_of_not_gt fun h₁ =>
    hlt.not_gt (Real.rpow_lt_rpow_of_exponent_lt hL' h₁)
  push_cast at hs
  change y + 2*t ≤ θ
  linarith

theorem stop_cubes {L k : ℕ} {η : ℝ} {F : Finset ℕ}
    {test : Multiset ℝ → Prop} (hL : 1 < L) (hstop : F ∈ stops k L η test)
    (hc : ((F.card:ℝ)+2)*(1/(k:ℝ)) ≤ 1/100000)
    (hb : ∀ q ∈ F, bin k q - Real.log q / Real.log L ≤ 1/(k:ℝ)) :
    Cubes (fun p => 1.00321 * bin k p) F 0 := by
  intro U hu ho z hz _
  rw [Multiset.card_zero,add_zero] at ho
  obtain ⟨p,hp,hc'⟩ := upper_segment (by have := Nat.odd_iff.mp ho; omega) (card_le_card hu)
  have hm : Monotone (fun p => 1.00321 * bin k p) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (JointTenth.Sort.bin_mono k h) (by norm_num)
  obtain ⟨hs,hz'⟩ := segment_max hp hu hc' hm hz
  have hlog := segment_log hL hstop hp (by rwa [hc'])
  let R := F.filter (p ≤ ·)
  have he : (R.card:ℝ) ≤ (F.card:ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hr := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/(k:ℝ))
  have ha := sum_le_sum (s:=R) fun q hq => hb q (mem_filter.mp hq).1
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ha
  rw [Multiset.sum_zero, ← mul_sum]
  rw [← mul_sum, ← mul_sum] at hs
  unfold R at ha hr
  unfold θ at hlog
  linarith only [ha,hr,hc,hb p hp,hs,hz',hlog]

end EXBrick.Motion

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Assemble.lean, source SHA-256
0be53669773114fbcb2b6d164637f3a769a43c0845bebd99ef7d906342e946ea.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Wide.lean
  BrickAuxStarSum.lean
-/

open Finset
namespace EXBrick.Motion
theorem fits_single {x : ℝ} (hx : x ≤ 0.195) : Fits {x} x := by
  intro ν hν hν' y hy₀ hy T hl hu ht
  have h₁ : slack 1 T ≤ 0.613-T := slack_le
  have h₂ : slack 1 T ≤ (0.626734-T)*(4/7) := slack_le'
  have h₃ : x+slack 1 T/2 ≤ 0.250468 := by linarith
  have h₄ : ∀ w : ℝ, ν+w ≤ 0.39 → ∀ q : ℝ, q ≤ ν →
      State 1 T (ν) q w x := by
    intro w hw q hq
    refine ⟨hq,?_⟩
    rcases le_total T (ν+w+x) with h|h
    · exact .inl ⟨h,by linarith,by linarith,by linarith⟩
    exact .inr ⟨h,by linarith,.inl h₃⟩
  apply Plan.unity
  by_cases h : y ≤ ν
  · refine ⟨{y},0,{x},by simp,?_⟩
    simp only [Multiset.sum_singleton, Multiset.sum_zero]
    exact h₄ _ (by linarith) _ h
  · refine ⟨0,{y},{x},by simp,?_⟩
    simp only [Multiset.sum_singleton, Multiset.sum_zero]
    exact h₄ _ (by linarith) _ (by linarith)

end EXBrick.Motion

end

section

/- A two-bin packing criterion uniform in the position of the cut.
Insert the largest label into the first bin if it fits. Otherwise
reserve space for it in the second bin and continue with the same cut. The third bin can be chosen separately for each T. -/
namespace EXBrick.Motion

def SplitAt (s : Multiset ℝ) (X : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → A ≤ X → ∃ l w : Multiset ℝ,
    s = l+w ∧ l.sum ≤ A ∧ A+w.sum ≤ X

variable {s r d : Multiset ℝ} {t X Y D T A : ℝ}

theorem SplitAt.zero (X : ℝ) : SplitAt 0 X := by
  intro A h₀ h
  exact ⟨0,0,by simp,by simpa,by simpa⟩

theorem SplitAt.cons (h : SplitAt s (X-t)) (_ht : 0 ≤ t) (hx : 2*t ≤ X) :
    SplitAt (t ::ₘ s) X := by
  intro A ha ha'
  by_cases he : t ≤ A
  · obtain ⟨l,w,rfl,hl,hw⟩ := h (A-t) (by linarith) (by linarith)
    exact ⟨t ::ₘ l,w,by rw [Multiset.cons_add],by rw [Multiset.sum_cons]; linarith,by linarith⟩
  · obtain ⟨l,w,rfl,hl,hw⟩ := h A ha (by linarith)
    exact ⟨l,t ::ₘ w,by rw [Multiset.add_cons],hl,by rw [Multiset.sum_cons]; linarith⟩

theorem SplitAt.raise (h : SplitAt s X) (hs : 0 ≤ X) (hxy : X ≤ Y) :
    SplitAt s Y := by
  intro A ha ha'
  by_cases hx : A ≤ X
  · obtain ⟨l,w,he,hl,hw⟩ := h A ha hx
    exact ⟨l,w,he,hl,hw.trans hxy⟩
  obtain ⟨l,w,he,hl,hw⟩ := h 0 le_rfl hs
  have hs' : s.sum ≤ X := by rw [he,Multiset.sum_add]; linarith
  exact ⟨s,0,by simp,by linarith,by simpa⟩

def Margin (T X D : ℝ) : Prop :=
  0.33556 ≤ X ∧ X + T + slack 1 T ≤ 1.003 ∧ D + slack 1 T / 2 ≤ 0.250468 ∧
    (X + D ≤ T ∨ (X + D ≤ 0.62688 ∧ 2*X + D ≤ 1.003 ∧ X + 3*D ≤ T + 0.500936))

theorem Margin.uniform (h : 0.50152 ≤ T) (hd : D ≤ 0.20248) : Margin T 0.39 D := by
  have h₁ : slack 1 T ≤ 0.613-T := slack_le
  have h₂ : slack 1 T ≤ (0.626734-T)*(4/7) := slack_le'
  exact ⟨by norm_num,by linarith,by linarith,.inr ⟨by linarith,by linarith,by linarith⟩⟩

theorem Margin.plan (h : Margin T X D) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hs : s = r+d) (hr : SplitAt r X) (hd : d.sum ≤ D) : Plan T A s := by
  obtain ⟨hx,h₁,h₂,h₃⟩ := h
  obtain ⟨l,w,he,hl,hw⟩ := hr A ha (ha'.trans hx)
  apply Plan.unity
  refine ⟨l,w,d,by rw [hs,he],hl,?_⟩
  by_cases ht : A+w.sum+d.sum ≤ T
  · exact Or.inr ⟨ht,by linarith,.inl (by linarith)⟩
  rcases h₃ with hh|⟨hh,h₄,h₅⟩
  · linarith
  exact Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem SplitAt.extend (h : SplitAt s X) (_ht : 0 ≤ t) (hx : s.sum + 2*t ≤ X) :
    SplitAt (t ::ₘ s) X := by
  intro A ha ha'
  obtain ⟨l,w,he,hl,hw⟩ := h A ha ha'
  rw [he,Multiset.sum_add] at hx
  by_cases hh : t+l.sum ≤ A
  · exact ⟨t ::ₘ l,w,by rw [he,Multiset.cons_add],by rw [Multiset.sum_cons]; exact hh,hw⟩
  exact ⟨l,t ::ₘ w,by rw [he,Multiset.add_cons],hl,by rw [Multiset.sum_cons]; linarith⟩

theorem fits_of_split (hs : s = r+d) (hr : SplitAt r 0.39)
    (hd : d.sum ≤ 0.20248) (ht : r.sum + 2*t ≤ 0.39) : Fits s t := by
  intro ν hν hν' y hy hy' T hl _ _
  refine (Margin.uniform hl hd).plan (by linarith) (by linarith)
    (d:=d) (r:=y ::ₘ r) ?_ (hr.extend hy (by linarith)) le_rfl
  rw [hs,Multiset.cons_add]

theorem fits_of_margins (h : ∀ T : ℝ, 0.50152 ≤ T → T ≤ 0.613 →
    ∃ (X : ℝ) (r d : Multiset ℝ), s = r+d ∧ SplitAt r X ∧ r.sum+2*t ≤ X ∧
      Margin T X d.sum) : Fits s t := by
  intro ν hν hν' y hy hy' T hl hu _
  obtain ⟨X,r,d,hs,hr,ht,hd⟩ := h T hl hu
  refine hd.plan (by linarith) (by linarith)
    (d:=d) (r:=y ::ₘ r) ?_ (hr.extend hy (by linarith)) le_rfl
  rw [hs,Multiset.cons_add]

end EXBrick.Motion

end

section

/-
Based on the local three-label exchange of astra_gb_sniper_1797493070
and Goldbach-Proofs, PortWangRefinedExcludedSemiprimeUpper/BrickAuxStar.lean.
For a placement with reserve B the next pair is allowed without any
further check when its leading label is at most B.
-/
namespace EXBrick.Motion.Lane

def lowA (a b t : ℝ) : Prop :=
  2*(b+3*t)+a ≤ 1.003 ∧ b+3*t+3*a ≤ 1.002456

def lowPair (a b t : ℝ) : Prop :=
  2*(a+b+t)+2*t ≤ 1.003 ∧ a+b+t+6*t ≤ 1.002456 ∧ 6*t ≤ 0.666896

def late (a b t X : ℝ) : Prop :=
  2*(b+t) ≤ 0.490886 ∧ a+2*t ≤ 0.39 ∧
    a+2*t+(b+t) ≤ 0.62688 ∧ 2*(a+2*t)+(b+t) ≤ 1.003 ∧
    X+0.33556+(b+t) ≤ 1.003

def high (a b t X : ℝ) : Prop :=
  a+2*t ≤ 0.39 ∧ 21*(b+t)+14*X ≤ 10.527552 ∧
  a+2*t+(b+t) ≤ 0.62688 ∧ 2*(a+2*t)+(b+t) ≤ 1.003 ∧
  3*(a+2*t)+9*(b+t)+7*X ≤ 6.016872 ∧
  0.33556+(b+t) ≤ 0.62688 ∧ 2*0.33556+(b+t) ≤ 1.003 ∧
  3*0.33556+9*(b+t)+7*X ≤ 6.016872

def Permit (a b t : ℝ) : Prop :=
  b+3*t ≤ 0.39 ∨
  (lowA a b t ∧ late a b t (b+3*t)) ∨
  (lowPair a b t ∧ late a b t (a+b+t)) ∨
  (lowA a b t ∧ high a b t (b+3*t)) ∨
  (lowPair a b t ∧ high a b t (a+b+t)) ∨
  (lowPair a b t ∧ a+b+t ≤ 0.39)

def FirstChoice (a b t X : ℝ) : Prop :=
  (X = b+3*t ∧ lowA a b t) ∨ (X = a+b+t ∧ lowPair a b t)

def Watch (a b t y p : ℝ) : Prop :=
  ∃ X, FirstChoice a b t X ∧ late a b t X ∧
    0.39 < b+t+2*y ∧ 3*(0.500936-2*b-2*y) < 4*(b+t+2*y-0.376266) ∧
    3*(0.500936-2*b-2*y) < 4*(X-0.376266) ∧ 0.500936-2*b-2*y < p

def Ban (s : Multiset ℝ) (p : ℝ) : Prop :=
  ∃ a b t y : ℝ, s = y ::ₘ t ::ₘ a ::ₘ b ::ₘ 0 ∧
    p ≤ y ∧ y ≤ t ∧ t ≤ b ∧ b ≤ a ∧ Watch a b t y p

def Route (T A : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ Placed B T A s ∧
    ∀ x y : ℝ, B < x → x ≤ 0.202 → (∀ a ∈ s, x ≤ a) → 0 ≤ y → y ≤ x →
      (s.card ≠ 6 → s.sum + 4*x ≤ 0.631312) → y+x+s.sum ≤ T → ¬ Ban s x → Placed 1 T A (y ::ₘ x ::ₘ s)

def test (s : Multiset ℝ) : Prop :=
  ∀ x : ℝ, ∀ r : Multiset ℝ, s = x ::ₘ r → (∀ a ∈ r, x ≤ a) →
    (0.613 - s.sum - 2*x < x - 0.018312 →
      (s.card = 3 → ∃ a b : ℝ, r = a ::ₘ b ::ₘ 0 ∧ x ≤ b ∧ b ≤ a ∧
        a ≤ 0.195 ∧ Permit a b x) ∧ (s.card ≠ 3 →
          (s.card = 7 → 0.613 - s.sum - 2*x < 0.75*x - 0.013734 ∨
             0.613 - s.sum - 2*x < 2*x - 0.054936) → Fits s x)) ∧
    (s.sum+3*x ≤ 0.631312 → ¬Ban r x)

variable {a b t y T A X D B : ℝ} {s l w d : Multiset ℝ}

theorem route (h : Plan T A s) : Route T A s := by
  exact ⟨1,by norm_num,h,by intros; linarith⟩

def Room (B T X D : ℝ) : Prop :=
  0.33556 ≤ X ∧ X + T + slack B T ≤ 1.003 ∧ D + slack B T / 2 ≤ 0.250468 ∧
  X+D ≤ 0.62688 ∧ 2*X+D ≤ 1.003 ∧ X+3*D ≤ T+0.500936

theorem Room.arrange (h : Room B T X D)
    (he : s = l+w+d) (hl : l.sum ≤ A) (hw : A+w.sum ≤ X) (hd : d.sum ≤ D) :
    Placed B T A s := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨l,w,d,he,hl,?_⟩
  rcases le_total T (A+w.sum+d.sum) with ht|ht
  · exact Or.inl ⟨ht,by linarith,by linarith,by linarith⟩
  exact Or.inr ⟨ht,by linarith,.inl (by linarith)⟩

theorem Room.uniform (h : 0.50152 ≤ T) (hd : D ≤ 0.195) : Room B T 0.39 D := by
  have h₁ : slack B T ≤ 0.613-T := slack_le
  have h₂ : slack B T ≤ (0.626734-T)*(4/7) := slack_le'
  exact ⟨by norm_num,by linarith,by linarith,by linarith,by linarith,by linarith⟩

def Pl (a b t y B T A : ℝ) : Prop :=
  Placed B T A (y ::ₘ t ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℝ))

theorem placeA (hb : b ≤ a) (hc : a ≤ 0.195) (ht : 0 ≤ t) (hbt : t ≤ b)
    (hy : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556) (hx : 0.39 ≤ X)
    (h₁ : b+2*t ≤ X) (h₂ : b+t+2*y ≤ X) (hm : Room B T X a) : Pl a b t y B T A := by
  have hh : SplitAt ({b} : Multiset ℝ) X :=
    SplitAt.cons (SplitAt.zero _) (ht.trans hbt) (by linarith)
  have hg := hh.extend ht (by rw [Multiset.sum_singleton]; exact h₁)
  have hp := hg.extend hy (by rw [Multiset.sum_cons,Multiset.sum_singleton]; linarith)
  obtain ⟨l,w,he,hl,hw⟩ := hp A ha (ha'.trans hm.1)
  apply hm.arrange (d:={a}) _ hl hw (by simp)
  rw [← he,add_comm,Multiset.singleton_add,Multiset.cons_swap a y,Multiset.cons_swap a t]
  rfl

theorem exchangeY (hb : b ≤ a) (hc : a ≤ 0.195) (hy : y ≤ t) (_ht : 0 ≤ y)
    (ha : 0 ≤ A) (ha' : A ≤ 0.33556) (hl : 0.50152 ≤ T)
    (hx : a+2*t ≤ X) (hm : Room B T X (b+y)) : Pl a b t y B T A := by
  have h₀ := hm.1
  unfold Pl
  rcases le_total A t with h|h
  · apply hm.arrange (l:=0) (w:={a,t}) (d:={b,y})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero,zero_add]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton,
      Multiset.sum_zero]; linarith
  rcases le_total A a with k|k
  · rcases le_total A (t+y) with j|j
    · apply hm.arrange (l:={t}) (w:={a}) (d:={b,y})
      · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
      all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]; linarith
    apply (Room.uniform (B:=B) hl (hb.trans hc)).arrange (l:={t,y}) (w:={a}) (d:={b})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]; linarith
  rcases le_total A (a+t) with j|j
  · apply hm.arrange (l:={a}) (w:={t}) (d:={b,y})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]; linarith
  apply hm.arrange (l:={a,t}) (w:=0) (d:={b,y})
  · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
  all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton,
    Multiset.sum_zero]; linarith

theorem exchange (hb : b ≤ a) (_ht : t ≤ b) (hy : y ≤ t)
    (ha : 0 ≤ A) (ha' : A ≤ 0.33556) (hx : a+b+t ≤ X)
    (hd : a ≤ D) (hd' : t+y ≤ D) (hm : Room B T X D) : Pl a b t y B T A := by
  unfold Pl
  have h₀ := hm.1
  rcases le_total A t with h|h
  · apply hm.arrange (l:=0) (w:={a,b}) (d:={t,y})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero,zero_add]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton,
      Multiset.sum_zero]; linarith
  rcases le_total A b with g|g
  · apply hm.arrange (l:={t}) (w:={b,y}) (d:={a})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]; linarith
  rcases le_total A (b+t) with k|k
  · apply hm.arrange (l:={b}) (w:={a}) (d:={t,y})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]; linarith
  rcases le_total A (a+b) with h₁|h₁
  · apply hm.arrange (l:={b,t}) (w:={y}) (d:={a})
    · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
    all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]; linarith
  apply hm.arrange (l:={a,b}) (w:=0) (d:={t,y})
  · simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_zero]; ac_rfl
  all_goals simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton,
    Multiset.sum_zero]; linarith

end EXBrick.Motion.Lane

end

section

/-
The two interval choices are joined at the point where the initial
width bound ceases to cover the remaining labels.
-/
namespace EXBrick.Motion.Lane

variable {a b t y T A X D B : ℝ}

theorem lowRoom (hc : a ≤ 0.195) (hl : 0.50152 ≤ T)
    (hx : 0.39 ≤ X) (hs : X+T+slack B T ≤ 1.003) (hq : 2*X+a ≤ 1.003) :
    Room B T X a := by
  have h : slack B T ≤ (0.626734-T)*(4/7) := slack_le'
  exact ⟨by linarith,hs,by linarith,by linarith,hq,by linarith⟩

theorem lowA.place (h : lowA a b t) (hb : b ≤ a) (hc : a ≤ 0.195)
    (ht : t ≤ b) (hy : y ≤ t) (hy' : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hl : 0.50152 ≤ T) (hs : b+3*t+T+slack B T ≤ 1.003) :
    Pl a b t y B T A := by
  rcases le_total (b+3*t) 0.39 with h'|h'
  · exact placeA hb hc (hy'.trans hy) ht hy' ha ha' le_rfl (by linarith)
      (by linarith) (Room.uniform hl hc)
  exact placeA hb hc (hy'.trans hy) ht hy' ha ha' h' (by linarith)
    (by linarith) (lowRoom hc hl h' hs h.1)

theorem lowPair.place (h : lowPair a b t) (hb : b ≤ a) (hc : a ≤ 0.195)
    (ht : t ≤ b) (hy : y ≤ t) (hy' : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hl : 0.50152 ≤ T) (hB : a+b+t+y+4*B ≤ 0.631312)
    (hs : a+b+t+T+slack B T ≤ 1.003) :
    Pl a b t y B T A := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases le_total (2*t) a with h|h
  · have hg : lowA a b t := ⟨by linarith,by linarith⟩
    exact hg.place hb hc ht hy hy' ha ha' hl (by linarith)
  let D := max a (t+y)
  have hd : D ≤ 2*t := max_le h (by linarith)
  have hσ : D+slack B T/2 ≤ 0.250468 := by
    have g : slack B T ≤ (0.626734-T)*(4/7) := slack_le'
    have g₀ : slack B T ≤ B := min_le_left ..
    unfold D
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  refine exchange hb ht hy ha ha' (le_max_right 0.33556 (a+b+t))
    (le_max_left ..) (le_max_right ..) ?_
  have g' : slack B T ≤ 0.613-T := slack_le
  rcases le_total (a+b+t) 0.33556 with k|k
  · rw [max_eq_left k]
    exact ⟨le_rfl,by linarith,hσ,by linarith,by linarith,by linarith⟩
  rw [max_eq_right k]
  exact ⟨k,hs,hσ,by linarith,by linarith,by linarith⟩

theorem high.place (h : high a b t X) (hb : b ≤ a) (hc : a ≤ 0.195)
    (hy : y ≤ t) (hy' : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hl : 0.50152 ≤ T) (hs : 1.003 ≤ X+T+slack B T) :
    Pl a b t y B T A := by
  have g : slack B T ≤ (0.626734-T)*(4/7) := slack_le'
  have g' : slack B T ≤ 0.613-T := slack_le
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have hd : b+y+slack B T/2 ≤ 0.250468 := by linarith only [g,hs,h₂,hy]
  rcases le_total (a+2*t) 0.33556 with k|k
  · exact exchangeY hb hc hy hy' ha ha' hl k ⟨le_rfl,by linarith only [g'],hd,
      by linarith only [h₆,hy],by linarith only [h₇,hy],by linarith only [hs,g,h₈,hy]⟩
  exact exchangeY hb hc hy hy' ha ha' hl le_rfl ⟨k,by linarith only [g',h₁],hd,
    by linarith only [h₃,hy],by linarith only [h₄,hy],by linarith only [hs,g,h₅,hy]⟩

theorem late.place (h : late a b t X) (hf : FirstChoice a b t X)
    (hb : b ≤ a) (hc : a ≤ 0.195)
    (ht : t ≤ b) (hy : y ≤ t) (hy' : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hl : 0.50152 ≤ T) (hB : a+b+t+y+4*B ≤ 0.631312)
    (hg : 3*(0.500936-2*b-2*y) ≥ 4*(min (b+t+2*y) X-0.376266) ∨
        B ≤ 0.500936-2*b-2*y) : Pl a b t y B T A := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hx : X+(a+2*t)+(b+t) ≤ 1.003 := by
    rcases hf with ⟨rfl,h,_⟩|⟨rfl,h,_⟩ <;> linarith
  rcases le_total (min (b+t+2*y) X+T+slack B T) 1.003 with k|k
  · rcases le_total (b+t+2*y) X with hv|hv
    · rw [min_eq_left hv] at k
      rcases le_total (b+t+2*y) 0.39 with j|j
      · exact placeA hb hc (hy'.trans hy) ht hy' ha ha' le_rfl
          (by linarith) j (Room.uniform hl hc)
      exact placeA hb hc (hy'.trans hy) ht hy' ha ha' j (by linarith) le_rfl
        (lowRoom hc hl j k (by linarith))
    rw [min_eq_right hv] at k
    rcases hf with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact h.place hb hc ht hy hy' ha ha' hl k
    exact h.place hb hc ht hy hy' ha ha' hl hB k
  have g' : slack B T ≤ 0.613-T := slack_le
  have hd : b+y+slack B T/2 ≤ 0.250468 := by
    rcases hg with hg|hg
    · have g : slack B T ≤ (0.626734-T)*(4/7) := slack_le'
      linarith only [hg,k,g]
    have g : slack B T ≤ B := min_le_left ..
    linarith only [hg,g]
  have kk : 1.003 ≤ X+T+slack B T := by linarith only [k,min_le_right (b+t+2*y) X]
  rcases le_total (a+2*t) 0.33556 with j|j
  · exact exchangeY hb hc hy hy' ha ha' hl j ⟨le_rfl,by linarith only [g'],hd,
      by linarith only [h₁,hy],by linarith only [h₁,hy],by linarith only [kk,hd,h₅,hy]⟩
  exact exchangeY hb hc hy hy' ha ha' hl le_rfl ⟨j,by linarith only [g',h₂],hd,
    by linarith only [h₃,hy],by linarith only [h₄,hy],by linarith only [kk,hd,hx,hy]⟩

theorem bounded_route (h : Pl a b t y B T A) (hb : 0 ≤ B)
    (hB : 0.631312 ≤ a+b+t+y+4*B) : Route T A (y ::ₘ t ::ₘ a ::ₘ b ::ₘ 0) := by
  refine ⟨B,hb,h,?_⟩
  intro p _ hp _ _ _ _ hn
  have k := hn (by simp)
  simp only [Multiset.sum_cons,Multiset.sum_zero] at k
  exfalso; linarith

theorem late.route (h : late a b t X) (hf : FirstChoice a b t X)
    (hb : b ≤ a) (hc : a ≤ 0.195)
    (ht : t ≤ b) (hy : y ≤ t) (hy' : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hl : 0.50152 ≤ T) (hu : a+b+t+y ≤ 0.613) :
    Route T A (y ::ₘ t ::ₘ a ::ₘ b ::ₘ 0) := by
  by_cases hv : b+t+2*y ≤ 0.39
  · refine Lane.route (Plan.unity (placeA hb hc (hy'.trans hy) ht hy' ha ha' le_rfl
      ?_ hv (Room.uniform hl hc)))
    linarith only [hb,h.2.1]
  let B := (0.631312-a-b-t-y)/4
  have he : a+b+t+y+4*B = 0.631312 := by unfold B; ring
  have hn : 0 ≤ B := by linarith
  by_cases hg : 3*(0.500936-2*b-2*y) ≥ 4*(min (b+t+2*y) X-0.376266)
  · exact bounded_route (h.place hf hb hc ht hy hy' ha ha' hl he.le (.inl hg)) hn he.ge
  by_cases hs : B ≤ 0.500936-2*b-2*y
  · exact bounded_route (h.place hf hb hc ht hy hy' ha ha' hl he.le (.inr hs)) hn he.ge
  refine ⟨0.500936-2*b-2*y,by linarith only [h.1,hy],
    h.place hf hb hc ht hy hy' ha ha' hl (by linarith) (.inr le_rfl),?_⟩
  intro p _ hp _ hm _ _ _ _ hv'
  exact (hv' ⟨a,b,t,y,rfl,hm y (Multiset.mem_cons_self ..),hy,ht,hb,
    X,hf,h,lt_of_not_ge hv,by linarith only [hg,min_le_left (b+t+2*y) X],
    by linarith only [hg,min_le_right (b+t+2*y) X],hp⟩).elim

theorem Permit.route (h : Permit a b t) (hb : b ≤ a) (hc : a ≤ 0.195)
    (ht : t ≤ b) (hy : y ≤ t) (hy' : 0 ≤ y) (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hl : 0.50152 ≤ T) (hu : a+b+t+y ≤ 0.613) :
    Route T A (y ::ₘ t ::ₘ a ::ₘ b ::ₘ 0) := by
  let B := (0.631312-a-b-t-y)/4
  have he : a+b+t+y+4*B = 0.631312 := by unfold B; ring
  have hn : 0 ≤ B := by linarith
  have g : slack B T ≤ 0.613-T := slack_le
  rcases h with h|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
  · exact Lane.route (Plan.unity (placeA hb hc (hy'.trans hy) ht hy' ha ha' le_rfl
      (by linarith) (by linarith) (Room.uniform hl hc)))
  · exact h'.route (.inl ⟨rfl,h⟩) hb hc ht hy hy' ha ha' hl hu
  · exact h'.route (.inr ⟨rfl,h⟩) hb hc ht hy hy' ha ha' hl hu
  · refine bounded_route ?_ hn he.ge
    rcases le_total (b+3*t+T+slack B T) 1.003 with k|k
    · exact h.place hb hc ht hy hy' ha ha' hl k
    exact h'.place hb hc hy hy' ha ha' hl k
  · refine bounded_route ?_ hn he.ge
    rcases le_total (a+b+t+T+slack B T) 1.003 with k|k
    · exact h.place hb hc ht hy hy' ha ha' hl he.le k
    exact h'.place hb hc hy hy' ha ha' hl k
  exact bounded_route (h.place hb hc ht hy hy' ha ha' hl he.le (by linarith)) hn he.ge

end EXBrick.Motion.Lane

end
