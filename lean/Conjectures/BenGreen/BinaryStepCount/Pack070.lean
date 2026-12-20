import Conjectures.BenGreen.BinaryStepCount.Pack069

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/LocalToProductWitness.lean
section
open scoped BigOperators
namespace Green17
open Classical
set_option maxHeartbeats 1800000 in
theorem optionExpectedSwap_productWitness (τ a : ℝ) (hτ : 0 < τ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hinv : SwapBandInverse (√(τ/2))) :
    ∃ l d μ : ℝ, 0 < l ∧ l ≤ a ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
        (w : I → S → ℝ) (f : (I → S) → ℂ),
        (∀ i x, 0 < w i x) → (∀ i, ∑ x, w i x = 1) → (∀ x, ‖f x‖ ≤ 1) →
        τ ≤ optionExpectedSwap a w f →
        μ ≤ ∑ b : BernoulliRestriction I S,
          if hasWordProductOverlap (fun i : {i : I // b.1 i = true} => w i.val)
            (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l w b else 0 := by
  classical
  let q := √(τ/2)
  have hq : 0 < q := by dsimp [q]; positivity
  let B := (√q)⁻¹
  have hB : 0 < B := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  obtain ⟨p,L,hp,hp1,hL,H⟩ := hinv B hB
  let K := (τ/2)*(q*L)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨a*p,√(K/4),K/2,mul_pos ha hp,mul_le_of_le_one_right ha.le hp1,
    by positivity,by positivity,?_⟩
  intro I S _ _ _ _ w f hw hw1 hf hswap
  let W (o : I → Option S) (i : HalfActive o) := w i.val
  let F (o : I → Option S) := halfActiveSlice o f
  let E (o : I → Option S) := wordL2Energy (W o) (F o)
  let X (o : I → Option S) := wordSwapEnergy (W o) (F o) (F o)
  let P (o : I → Option S) := bernoulliMaskOverlapSq p (W o) (F o)
  let μ (o : I → Option S) := ∏ i, halfOutputMass (w i) a (o i)
  have hw0 i x : 0 ≤ w i x := (hw i x).le
  have hμ (o : I → Option S) : 0 ≤ μ o := by
    apply Finset.prod_nonneg
    intro i _
    cases o i with
    | none => exact ha.le
    | some x => exact mul_nonneg (sub_nonneg.mpr ha1) (hw0 i x)
  have hμ1 : ∑ o, μ o = 1 :=
    wordProductMass_total (fun i => halfOutputMass (w i) a) (fun i => halfOutputMass_total _ _ (hw1 i))
  have hE1 (o : I → Option S) : E o ≤ 1 := by
    have h := wordL2Energy_bound (W o) (F o) (fun i => hw0 i.val) (fun i => hw1 i.val) 1
      (fun _ => hf _)
    simpa only [one_pow] using h
  have hX (o : I → Option S) : X o ≤ 1 := by
    have he : 0 ≤ E o := wordL2Energy_nonneg (W o) (F o) (fun i => hw0 i.val)
    exact (wordSwapEnergy_le_norm_products (W o) (F o) (F o) (fun i => hw0 i.val)).trans
      (by calc E o * E o ≤ 1*1 := mul_le_mul (hE1 o) (hE1 o) he zero_le_one; norm_num)
  have hmass : τ/2 ≤ ∑ o, if τ/2 ≤ X o then μ o else 0 := by
    have h := finite_mass_of_large_score μ X 1 τ hμ hμ1 hX (by norm_num) hτ.le hswap
    simpa using h
  have hnon (o : I → Option S) : 0 ≤ P o := by
    rw [show P o = bernoulliMaskOverlapSq p (W o) (F o) from rfl,bernoulliMaskOverlapSq_eq_restrictionSum]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (bernoulliRestrictionMass_nonneg p hp.le hp1 _ (fun i => hw0 i.val) r)
        (wordProductOverlapSq_nonneg _ _ (fun i => hw0 i.val.val) (fun i => hw1 i.val.val))
  have hsection (o : I → Option S) (hx : τ/2 ≤ X o) : q*L ≤ P o := by
    have hXn : 0 ≤ X o := wordSwapEnergy_nonneg _ _ _ (fun i => hw0 i.val)
    have hqrt : q ≤ √(X o) := Real.sqrt_le_sqrt hx
    have hqe : q ≤ E o := hqrt.trans (sqrt_wordSwapEnergy_le_L2 (W o) (F o) (fun i => hw0 i.val))
    have he : 0 < E o := hq.trans_le hqe
    let k := (√(E o))⁻¹
    let G (x : HalfActive o → S) := (k : ℂ)*F o x
    have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr he)
    have hkB : k ≤ B := inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hqe)
    have hG (x : HalfActive o → S) : ‖G x‖ ≤ B := by
      dsimp only [G]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
      exact (mul_le_of_le_one_right hk.le (hf _)).trans hkB
    have hu := normalizedSwap_scale_unit (W o) (F o) (fun i => hw0 i.val) he
    have hs : q ≤ HalfSwapState.normalizedSwap (W o) (F o) := by
      unfold HalfSwapState.normalizedSwap
      apply (le_div_iff₀ he).2
      exact (mul_le_of_le_one_right hq.le (hE1 o)).trans hqrt
    have hGs : q ≤ HalfSwapState.normalizedSwap (W o) G := by
      unfold HalfSwapState.normalizedSwap at ⊢
      rw [show wordL2Energy (W o) G = 1 from hu.1,div_one,
        show wordSwapEnergy (W o) G G = (HalfSwapState.normalizedSwap (W o) (F o))^2 from hu.2]
      rwa [Real.sqrt_sq (normalizedSwap_nonneg (W o) (F o) (fun i => hw0 i.val))]
    have hh := H (HalfActive o) S (W o) G (fun i => hw i.val) (fun i => hw1 i.val) hG hu.1 hGs
    change L ≤ bernoulliMaskOverlapSq p (W o) (fun x => (k:ℂ)*F o x) at hh
    rw [bernoulliMaskOverlapSq_scale (W o) (F o) k p hk.ne'
      (fun i => hw0 i.val) (fun i => hw1 i.val)] at hh
    have hke : k^2 = (E o)⁻¹ := by dsimp [k]; rw [inv_pow,Real.sq_sqrt he.le]
    rw [hke,inv_mul_eq_div] at hh
    exact (mul_le_mul_of_nonneg_right hqe hL.le).trans
      (by simpa only [mul_comm] using (le_div_iff₀ he).mp hh)
  have hav : K ≤ ∑ o, μ o * P o := by
    calc
      _ ≤ (∑ o, if τ/2 ≤ X o then μ o else 0)*(q*L) :=
        mul_le_mul_of_nonneg_right hmass (mul_nonneg hq.le hL.le)
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro o _
        by_cases hx : τ/2 ≤ X o
        · rw [ite_eq_left hx]
          exact mul_le_mul_of_nonneg_left (hsection o hx) (hμ o)
        · rw [ite_eq_right hx,zero_mul]
          exact mul_nonneg (hμ o) (hnon o)
  have hmerge :
      (∑ o, μ o * P o) = bernoulliMaskOverlapSq (a*p) w f := by
    simp_rw [show ∀ o, P o = ∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
      optionWordOverlapSq w f (fun i => (o i).or (b i)) from
        fun o => (optionMerge_expectedOverlapSq p w f o hw1).symm]
    rw [bernoulliMaskOverlapSq_eq_optionSum]
    exact uncoloredTailWord_expectation w hw1 a p (optionWordOverlapSq w f)
  rw [hmerge] at hav
  have hap : a*p ≤ 1 := (mul_le_of_le_one_right ha.le hp1).trans ha1
  have HH := bernoulliOverlap_witness_mass_of_le_density (a*p) (a*p) 1 K (by positivity)
    le_rfl hap w f hw0 hw1 (by norm_num) hf hK hav
  simpa using HH

end Green17
end
