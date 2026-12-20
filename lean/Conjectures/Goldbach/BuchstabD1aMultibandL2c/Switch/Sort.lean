import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bricks

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper.
Source modules: BrickAuxBoxPiece, BrickAuxSortPackCap, BrickAuxSortExpand, BrickAuxLowCertTest.
-/

section
/- BrickAuxBoxPiece -/
section

/-!
A single unmarked upper Rosser box. The pointwise Fourier expansion
is adapted from BB.Mark.fourier in PortWangSieveSbbSameBandPairLowerPremise
and WangS1.Split.fourier_tuple in PortWangSieveS1BaseCountLowerPremise
(goldbach-proofs contributors, d4e785c37e7733e64e175f86b07156eb324f7f0f,
Apache-2.0). The support bounds follow WeakChenLi2026S2SieveLower
(goldbach-proofs, af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
-/

open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Grid cost)
open scoped Classical
noncomputable section
namespace EXBrick.Box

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

theorem piece613 (f : EXBrick.Sort.Frame θ k D P) (hk : (r+2)*100000 ≤ k)
    (hJ : r+1 ≤ J) (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ}
    (hp : let v := fun i => Wang2.Sort.tagWeight k (j i)
          ∃ l b d : List (Fin r), (List.finRange r).Perm (l ++ b ++ d) ∧
            BB.SW613.Pack.Limits ν (WangS1.Split.mass v l) (WangS1.Split.mass v b) (WangS1.Split.mass v d)) :
    BB.SW613.Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D true (n/d)).re)
      (cost k r) := by
  obtain ⟨l,b,d,hperm,hz⟩ := hp
  obtain ⟨w,g,hw,hg,hcut⟩ := pointwise f j
  have hS (i p) (h : p ∈ primeBin P (j i)) :=
    And.intro (f.prime p (mem_filter.mp h).1)
      (And.intro (hrough p (mem_filter.mp h).1) (support f (by omega) h))
  refine (BB.SW613.Pack.box_expansion w g (c := rosserBoxCount P j D true) hk hJ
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

end EXBrick.Box
end

end
end

section
/- BrickAuxSortPackCap -/
section

/-! Coefficient and support bounds for the high and low parts of the upper
sieve. Adapted from Goldbach-Proofs contributors (Apache-2.0),
PortWangSieveSbbSameBandPairLowerPremise/MarkCap.lean, using
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean at
535756d182695a46dcc52db63def774131db933d. -/

open Finset WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
open Wang2.Pack (Small Capped mul_item)
open scoped Classical
noncomputable section
namespace EXBrick.Sort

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

theorem line_small613 (f : EXBrick.Sort.Frame θ k D P) (u : Bool)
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

theorem line_unit613 (f : EXBrick.Sort.Frame θ k D P) (u : Bool)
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

theorem line_capped613 (f : EXBrick.Sort.Frame θ k D P) (u : Bool) (hθ : θ ≤ 0.613)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Capped (2^k) 0.613 (line u test k D P seed) := by
  apply line_cap_of hl (a := θ - 1/100000)
  · intro d hd
    have hd' : (d : ℝ) < D := Nat.cast_lt.mpr (sift_data hd).2.2.1
    exact hd'.le.trans f.cost
  · linarith

theorem line_low_capped613 (f : EXBrick.Sort.Frame θ k D P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.49501 (line false test k D P seed) := by
  apply line_cap_of hl (a := 0.495)
  · intro d hd
    have he := sift_data hd
    have hs : ¬large k d := fun h => Bool.false_ne_true (he.1.mp h)
    have hsum : ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p ≤ 0.495 := by
      change ¬0.495 ≤ ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p at hs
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

end EXBrick.Sort
end

end
end

section
/- BrickAuxSortExpand -/
section

/-!
Summing the high-modulus packets at a single frequency. Adapted from
Goldbach-Proofs contributors, PortWangSieveSbbSameBandPairLowerPremise/
MarkCombine.lean and MarkReady.lean (Apache-2.0).
Adapted from WeakChenLi2026S2SieveLower/CutExpansion.lean and CutReady.lean,
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0).
Based on logtrusoul's RoughSemiprimeJointTenth/WeightedDistribution.lean
at 535756d182695a46dcc52db63def774131db933d (Apache-2.0), and on
WangS1.Split and WangS1.Split565 in PortWangSieveS1BaseCountLowerPremise
and WeakChenLi2026S1SieveLower at d4e785c37e7733e64e175f86b07156eb324f7f0f
(Apache-2.0).
-/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost liftSeed Length Bounded block_half block_cost)
open Wang2.Pack (Weight Small Capped)
open scoped Classical
noncomputable section
namespace EXBrick.Sort

variable {k D r R J : ℕ} {θ ν η : ℝ} {test : Multiset ℝ → Prop} {P : Finset ℕ}

private theorem degree {seed : ArithmeticFunction ℂ}
    (f : EXBrick.Sort.Frame θ k D P) (hθ : 0.51 ≤ θ)
    (hk : (r+2)*100000 ≤ k) (hJ : r+1 ≤ J)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hp : CanPack613 test θ ν)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    BB.SW613.Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * bundle test k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := highBoxes test k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D true (n/d)).re
  have hc (j : F) : BB.SW613.Pack.Expansion k J ν (c j) (cost k r) := by
    obtain ⟨hj,hlarge⟩ := mem_filter.mp j.property
    obtain ⟨hj,hpass⟩ := mem_filter.mp hj
    obtain ⟨x,hx,hcut⟩ := (mem_filter.mp hj).2
    have hpr := EXBrick.Sort.frame_profile f (by linarith) hk hx hcut
    apply EXBrick.Box.piece613 (j := j.val) f hk hJ hrough hs hl
    apply hp _ hpr hpass
    simpa [WangS1.Split.mass,Fin.sum_univ_def] using hlarge
  apply (BB.SW613.Pack.Expansion.sum c (fun _ => cost k r) hc).transfer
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
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hpack : CanPack613 test θ ν)
    (hJ : R+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (w : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed w))
    (hl : Length k (1/100000) (liftSeed w)) :
    BB.SW613.Pack.Expansion k J ν (↑(line true test k D P w) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed w d * bundle test k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : BB.SW613.Pack.Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree f hθ he (by omega) hrough hpack hs hl).scale _ (by simp [abs_pow])
  apply (BB.SW613.Pack.Expansion.sum c _ hh).transfer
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

theorem both_ready613 {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {test : Multiset ℝ → Prop} {θ ν : ℝ} {D : ℕ} {P : Finset ℕ}
        {seed : ArithmeticFunction ℝ},
        0.51 ≤ θ → θ ≤ 0.613 → EXBrick.Sort.Frame θ k D P →
        (∀ p ∈ P, p ∉ r3Primes (2^k)) → (∀ p ∈ P, (N:ℝ)^η ≤ p) →
        (∀ p ∈ P, ¬ p ∣ N) → CanPack613 test θ ν → WangSieve.Seed η N seed →
        let hi := line true test k D P seed
        let lo := line false test k D P seed
        Wang2.Pack.Unit N hi ∧ Wang2.Pack.Small 1 hi ∧ Wang2.Pack.Capped (2^k) 0.613 hi ∧
          BB.SW613.Pack.Expansion k J ν hi ((1+(k:ℝ))^J) ∧
          Wang2.Pack.Unit N lo ∧ Wang2.Pack.Small 1 lo ∧ Wang2.Pack.Capped (2^k) 0.49501 lo := by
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
  refine ⟨line_unit613 f true hunit hc,line_small613 f true hs₀,line_capped613 f true hθ' hsL,
    ?_,line_unit613 f false hunit hc,line_small613 f false hs₀,line_low_capped613 f hk' hsL⟩
  exact raw f hθ hk (half_pos hη) (le_refl R)
    (fun p hm => (block_half hN hl hη.le).trans (hp p hm))
    hrough hpack (by omega) hcost' seed hs₀ hsL

end EXBrick.Sort
end

end
end

section
/- BrickAuxLowCertTest -/
section

/-! Passing from positive divisor sums to the congruence test on either side
of the centre. Adapted from Wang2.Count.residue in WeakChenLi2026S2SieveLower/
CentralCount.lean (Goldbach-Proofs 64cc7901, Apache-2.0), based on logtrusoul's
RoughSemiprimeJointTenth/CentralCount.lean (535756d1, Apache-2.0). -/

open Finset Filter Dyadic2k.RI WangSieve
open Wang2.Pack (Weight Capped)
open BB.Blocks (Site)

namespace EXBrick.SW613

lemma testSum_of_diff {k L m n : ℕ} {w : Weight} (hc : Capped (2^k) 0.613 w)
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
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.613:ℝ) ≤ 1))).trans_eq
        (Real.rpow_one _))
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨Wang2.Pack.pos he,h2⟩,
      (hd d).mpr (Nat.mem_divisors.mp h).1⟩)

lemma testSum_nonneg {k L : ℕ} {w : Weight} (hc : Capped (2^k) 0.613 w)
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
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ((2^k:ℕ):ℝ)^(0.613:ℝ) < (L:ℝ)^(0.7:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.087)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_on_block (ht.eventually_gt_atTop ((2:ℝ)^(0.613:ℝ)))] with k h L s
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr s.pos
  have ht' : (2:ℝ)^(0.613:ℝ) < (L:ℝ)^(0.087:ℝ) := h L s.low
  calc
    ((2^k:ℕ):ℝ)^(0.613:ℝ) ≤ (2*(L:ℝ))^(0.613:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast s.low) (by norm_num)
    _ = (2:ℝ)^(0.613:ℝ) * (L:ℝ)^(0.613:ℝ) :=
      Real.mul_rpow (by norm_num) hp.le
    _ < (L:ℝ)^(0.087:ℝ) * (L:ℝ)^(0.613:ℝ) :=
      mul_lt_mul_of_pos_right ht' (by positivity)
    _ = (L:ℝ)^(0.7:ℝ) := by rw [← Real.rpow_add hp]; norm_num

theorem point_hit :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ w : Weight, Capped (2^k) 0.613 w →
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

end EXBrick.SW613

end
end
