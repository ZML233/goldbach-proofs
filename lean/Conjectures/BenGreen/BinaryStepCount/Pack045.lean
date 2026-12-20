import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack009
import Conjectures.BenGreen.BinaryStepCount.Pack022
import Conjectures.BenGreen.BinaryStepCount.Pack027
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack044

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/BiasedNearPairGood.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

theorem qualitative_biased_near_pair_transfer_on
    (p ℓ D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Bool) → E) (G : (Fin n → Bool) → Prop),
        ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentWordPairMass p)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨C,hC,hsmall⟩ := exists_biasedBit_bucket_bound p ℓ r hp hp1 hℓ hℓ1 hr
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  let X := Fin n → Bool
  let μ (x : X) := if G x then bernoulliWordMass p x else 0
  let ν (z : X × X) := if G z.1 ∧ G z.2 then biasedWordPairMass p ℓ z else 0
  have hμ (x : X) : 0 ≤ μ x := by
    dsimp only [μ]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
  have hμ1 : ∑ x, μ x ≤ 1 := by
    rw [← bernoulliWordMass_total (I := Fin n) p]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [μ]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
  have hν (z : X × X) : 0 ≤ ν z := by
    dsimp only [ν]
    split <;> simp [biasedWordPairMass_nonneg p ℓ hp.le hp1.le hℓ hℓ1.le]
  have hlocal (A : Finset X) :
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A := by
    have hh := hsmall n (fun x => x ∈ A ∧ G x)
    dsimp only at hh
    have hwd : ∀ x : X, tensorWordMass (bernoulliBitMass p) x = bernoulliWordMass p x :=
      fun _ => rfl
    simp only [hwd] at hh
    have hm : (∑ x, if x ∈ A ∧ G x then bernoulliWordMass p x else 0) =
        finiteSubsetMass μ A := by
      unfold finiteSubsetMass
      have hs := Finset.sum_subset (f := fun x : X =>
        if x ∈ A ∧ G x then bernoulliWordMass p x else 0) (Finset.subset_univ A)
        (fun x _ hx => by simp [hx])
      rw [← hs]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : G x <;> simp [μ, hx, hg]
    rw [hm] at hh
    convert hh using 1
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      by_cases hgx : G x <;> by_cases hgy : G y <;> simp [hx,hy,hgx,hgy,ν,biasedWordPairMass]
  have hne : ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) := by
    apply hnear.trans_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : G z.1 ∧ G z.2 <;> by_cases hd : ‖f z.1 - f z.2‖ ≤ D <;>
      simp [ν,hg,hd]
  apply (H f μ ν r hμ hμ1 hν hr.le le_rfl hlocal hne).trans_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases hgx : G z.1 <;> by_cases hgy : G z.2 <;>
    by_cases hd : ‖f z.1-f z.2‖ ≤ R <;> simp [μ,hgx,hgy,hd,independentWordPairMass]

end Green17
end

-- Green17/GlobalVoteCenter.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

private theorem voteTriangle_sq {L : Type*} [NormedAddCommGroup L] (a b c : L) :
    ‖a-c‖^2 ≤ 2*(‖a-b‖^2 + ‖b-c‖^2) := by
  have h : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
    rw [show a-c=(a-b)+(b-c) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a-b‖-‖b-c‖)]

 
theorem qualitative_global_vote_center
    (p ell D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hell : 0 ≤ ell) (hell1 : ell < 1) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
        [FiniteDimensional ℝ L]
        (n : ℕ) (F V : (Fin n → Bool) → Fin n → L) (G : (Fin n → Bool) → Prop) (H : ℝ),
        (∀ b, G b → (∑ i ∈ Finset.univ.filter (fun i => b i = true),
          ‖V b i - F b i‖^2) ≤ H) →
        ε ≤ finitePairEventMass (biasedWordPairMass p ell)
          (fun q => G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i - V q.2 i‖^2) ≤ D) →
        ∃ a, G a ∧ δ ≤ ∑ b : Fin n → Bool,
          if G b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true),
            ‖V a i - F b i‖^2) ≤ 2*(R^2+H)
          then bernoulliWordMass p b else 0 := by
  obtain ⟨R,hR,δ,hδ,transfer⟩ :=
    qualitative_biased_near_pair_transfer_on p ell (√D) ε hp hp1 hell hell1 hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro L _ _ _ n F V G H hV hnear
  let W := PiLp 2 (fun _ : Fin n => L)
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let v (b : Fin n → Bool) : W := WithLp.toLp 2 (V b)
  have he (a b : Fin n → Bool) : ‖v a - v b‖^2 = ∑ i, ‖V a i - V b i‖^2 := by
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => L) (v a-v b)
  have hnoisy : ε ≤ finitePairEventMass (biasedWordPairMass p ell)
      (fun q => G q.1 ∧ G q.2 ∧ ‖v q.1-v q.2‖ ≤ √D) := by
    apply hnear.trans
    apply Finset.sum_le_sum
    intro q _
    by_cases hx : G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i-V q.2 i‖^2) ≤ D
    · have hr : ‖v q.1-v q.2‖ ≤ √D := (Real.le_sqrt (norm_nonneg _) hD).2
        ((he q.1 q.2).trans_le hx.2.2)
      simp [hx,hr]
    · simp only [ite_eq_right hx]
      split
      · exact biasedWordPairMass_nonneg p ell hp.le hp1.le hell hell1.le q
      · rfl
  have hind := transfer n v G hnoisy
  obtain ⟨a,ha,haClose⟩ := exists_center_of_independent_close (bernoulliWordMass p) G
    (fun a b => ‖v a-v b‖ ≤ R) δ (bernoulliWordMass_nonneg p hp.le hp1.le)
    (bernoulliWordMass_total p).le hδ hind
  refine ⟨a,ha,haClose.trans ?_⟩
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : G b ∧ ‖v a-v b‖ ≤ R
  · have hv := hV b hb.1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb.2 2
    rw [he] at hsq
    have hsub : (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-V b i‖^2) ≤ R^2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg ‖V a i-V b i‖)).trans hsq
    have hl : (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-F b i‖^2) ≤ 2*(R^2+H) := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => b i = true),
              2*(‖V a i-V b i‖^2 + ‖V b i-F b i‖^2) :=
          Finset.sum_le_sum fun i _ => voteTriangle_sq _ _ _
        _ ≤ _ := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (add_le_add hsub hv) (by norm_num)
    simp only [ite_eq_left hb,ite_eq_left (And.intro hb.1 hl),le_refl]
  · rw [ite_eq_right hb]
    split
    · exact bernoulliWordMass_nonneg p hp.le hp1.le b
    · rfl

end Green17
end

-- Green17/DirectProductMaskLaw.lean
section
open scoped BigOperators
namespace Green17

 
noncomputable def directMaskOutside (p s : ℝ) : ℝ := (p-s)/(1-s)

 
noncomputable def directMaskNoise (p s : ℝ) : ℝ := s*(1-p)/(p*(1-s))

 
noncomputable def directMaskReverseRetain (p s : ℝ) : ℝ :=
  s/(s+(1-s)*(directMaskOutside p s)^2)

noncomputable def directMaskForward (p s : ℝ) (c a b : Bool) : ℝ :=
  bernoulliBitMass s c *
    (if c then (if a && b then 1 else 0)
      else bernoulliBitMass (directMaskOutside p s) a * bernoulliBitMass (directMaskOutside p s) b)

noncomputable def directMaskReverse (p s : ℝ) (a b c : Bool) : ℝ :=
  bernoulliBitMass (if a && b then directMaskReverseRetain p s else 0) c

theorem directMaskOutside_mem (p s : ℝ) (_hs : 0 < s) (hsp : s < p) (hp1 : p < 1) :
    0 < directMaskOutside p s ∧ directMaskOutside p s < 1 := by
  unfold directMaskOutside
  have hden : 0 < 1-s := sub_pos.mpr (hsp.trans hp1)
  exact ⟨div_pos (sub_pos.mpr hsp) hden, (div_lt_one hden).mpr (by linarith)⟩

theorem directMaskNoise_mem (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) :
    0 < directMaskNoise p s ∧ directMaskNoise p s < 1 := by
  unfold directMaskNoise
  have hden : 0 < p*(1-s) := mul_pos (hs.trans hsp) (sub_pos.mpr (hsp.trans hp1))
  refine ⟨div_pos (mul_pos hs (sub_pos.mpr hp1)) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith

theorem directMaskReverseRetain_mem (p s : ℝ) (hs : 0 < s) (hsp : s < p)
    (hp1 : p < 1) : 0 < directMaskReverseRetain p s ∧ directMaskReverseRetain p s < 1 := by
  unfold directMaskReverseRetain
  have hpos := mul_pos (sub_pos.mpr (hsp.trans hp1))
    (sq_pos_of_pos (directMaskOutside_mem p s hs hsp hp1).1)
  have hden : 0 < s+(1-s)*(directMaskOutside p s)^2 := add_pos hs hpos
  exact ⟨div_pos hs hden, (div_lt_one hden).mpr (by linarith)⟩

 
theorem directMaskEndpointLaw (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (a b : Bool) :
    (∑ c : Bool, directMaskForward p s c a b) =
      bernoulliBitMass p a * bitNoiseKernel p (directMaskNoise p s) a b := by
  have hp : p ≠ 0 := (hs.trans hsp).ne'
  have hs1 : 1-s ≠ 0 := (sub_pos.mpr (hsp.trans hp1)).ne'
  cases a <;> cases b <;>
    simp [directMaskForward,bitNoiseKernel,directMaskOutside,directMaskNoise,bernoulliBitMass] <;>
    field_simp [hp,hs1] <;> ring

 
theorem directMaskBayesLaw (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (a b c : Bool) :
    directMaskForward p s c a b =
      (bernoulliBitMass p a * bitNoiseKernel p (directMaskNoise p s) a b) *
        directMaskReverse p s a b c := by
  rw [← directMaskEndpointLaw p s hs hsp hp1 a b]
  have hden : 0 < s+(1-s)*(directMaskOutside p s)^2 := add_pos_of_pos_of_nonneg hs (mul_nonneg (sub_nonneg.mpr (hsp.trans hp1).le) (sq_nonneg _))
  cases a <;> cases b <;> cases c <;>
    simp [directMaskForward,directMaskReverse,bernoulliBitMass,directMaskReverseRetain] <;>
    field_simp [pow_two, show s+(1-s)*(directMaskOutside p s)*(directMaskOutside p s) ≠ 0 by
      convert hden.ne' using 2; ring] ; ring

 
theorem directMaskEndpointWordLaw {I : Type*} [Fintype I] [DecidableEq I]
    (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (a b : I → Bool) :
    (∑ c : I → Bool, ∏ i, directMaskForward p s (c i) (a i) (b i)) =
      (∏ i, bernoulliBitMass p (a i)) * ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i) := by
  rw [← Fintype.prod_sum (fun i c => directMaskForward p s c (a i) (b i))]
  simp only [directMaskEndpointLaw p s hs hsp hp1,Finset.prod_mul_distrib]

 
theorem directMaskBayesWordLaw {I : Type*} [Fintype I]
    (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (a b c : I → Bool) :
    (∏ i, directMaskForward p s (c i) (a i) (b i)) =
      ((∏ i, bernoulliBitMass p (a i)) * ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i)) *
        ∏ i, directMaskReverse p s (a i) (b i) (c i) := by
  simp only [directMaskBayesLaw p s hs hsp hp1,Finset.prod_mul_distrib]

theorem directMaskReverse_total (p s : ℝ) (a b : Bool) :
    (∑ c : Bool, directMaskReverse p s a b c) = 1 := by
  simp [directMaskReverse,bernoulliBitMass]

theorem directMaskReverse_word_total {I : Type*} [Fintype I] [DecidableEq I]
    (p s : ℝ) (a b : I → Bool) :
    (∑ c : I → Bool, ∏ i, directMaskReverse p s (a i) (b i) (c i)) = 1 := by
  rw [← Fintype.prod_sum (fun i c => directMaskReverse p s (a i) (b i) c)]
  simp only [directMaskReverse_total,Finset.prod_const_one]

theorem directMaskReverse_forced_off (p s : ℝ) {a b : Bool} (h : (a && b) = false) :
    directMaskReverse p s a b true = 0 ∧ directMaskReverse p s a b false = 1 := by
  simp [directMaskReverse,bernoulliBitMass,h]

theorem bitNoiseKernel_total (p ell : ℝ) (a : Bool) :
    ∑ b : Bool, bitNoiseKernel p ell a b = 1 := by
  cases a <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring

theorem bitNoiseKernel_stationary (p ell : ℝ) (b : Bool) :
    (∑ a : Bool, bernoulliBitMass p a * bitNoiseKernel p ell a b) = bernoulliBitMass p b := by
  cases b <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring

end Green17
end

-- Green17/DirectProductMismatch.lean
section
open scoped BigOperators
namespace Green17
open Classical

private theorem directMaskReverse_project_mass (p s : ℝ) (a b c : Bool) :
    (∑ d : Bool, if ((a && b) && d) = c then
      bernoulliBitMass (directMaskReverseRetain p s) d else 0) =
        directMaskReverse p s a b c := by
  cases a <;> cases b <;> cases c <;> simp [directMaskReverse,bernoulliBitMass]

 
theorem directMaskReverse_mismatch_mul_mass {I : Type*} [Fintype I] [DecidableEq I]
    (p s M T : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (a b : I → Bool) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M)
    (hsupp : ∀ i, (a i && b i) = false → w i = 0) :
    let k := directMaskReverseRetain p s
    (∑ i, w i) * (∑ c : I → Bool,
      if (∑ i, w i*realBit (c i)) ≤ T then ∏ i, directMaskReverse p s (a i) (b i) (c i) else 0) ≤
        2*T/k+4*M/k := by
  dsimp only
  let k := directMaskReverseRetain p s
  let F (c : I → Bool) : ℝ := if (∑ i, w i*realBit (c i)) ≤ T then 1 else 0
  have hk := directMaskReverseRetain_mem p s hs hsp hp1
  have hinv (c : I → Bool) : F (fun i => (a i && b i) && c i) = F c := by
    have he : (∑ i, w i*realBit ((a i && b i) && c i)) = ∑ i, w i*realBit (c i) := by
      apply Finset.sum_congr rfl
      intro i _
      cases hi : a i && b i with
      | false => simp [hsupp i hi]
      | true => simp
    unfold F
    rw [he]
  have H := productWord_sum_pushforward (fun i (d : Bool) => (a i && b i) && d)
    (fun _ => bernoulliBitMass k) F
  simp only [hinv, k, directMaskReverse_project_mass] at H
  have hEq :
      (∑ c : I → Bool, if (∑ i, w i*realBit (c i)) ≤ T then
        bernoulliWordMass k c else 0) =
        ∑ c : I → Bool, if (∑ i, w i*realBit (c i)) ≤ T then
          ∏ i, directMaskReverse p s (a i) (b i) (c i) else 0 := by
    simpa [F,bernoulliWordMass,k,mul_ite] using H
  rw [← hEq]
  exact bernoulli_reverse_subsample k M T hk.1 hk.2.le hM hT w hw

 
theorem directMask_success_to_noisy_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (p s M T ε : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (w : (I → Bool) → (I → Bool) → I → ℝ)
    (hw : ∀ a b i, 0 ≤ w a b i ∧ w a b i ≤ M)
    (hsupp : ∀ a b i, (a i && b i) = false → w a b i = 0)
    (hgood : ε ≤ ∑ a : I → Bool, ∑ b : I → Bool, ∑ c : I → Bool,
      if (∑ i, w a b i * realBit (c i)) ≤ T then
        ∏ i, directMaskForward p s (c i) (a i) (b i) else 0) :
    let k := directMaskReverseRetain p s
    let K := 2*T/k+4*M/k
    let D := 2*(K+1)/ε
    ε/2 ≤ ∑ a : I → Bool, ∑ b : I → Bool,
      if (∑ i, w a b i) ≤ D then
        (∏ i, bernoulliBitMass p (a i)) * ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i)
      else 0 := by
  dsimp only
  let k := directMaskReverseRetain p s
  let K := 2*T/k+4*M/k
  let D := 2*(K+1)/ε
  let U (a : I → Bool) := ∏ i, bernoulliBitMass p (a i)
  let V (a b : I → Bool) := ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i)
  let Q (a b : I → Bool) := U a * V a b
  let S (a b : I → Bool) := ∑ i, w a b i
  let P (a b : I → Bool) := ∑ c : I → Bool, if (∑ i, w a b i * realBit (c i)) ≤ T
    then ∏ i, directMaskReverse p s (a i) (b i) (c i) else 0
  let kcond (a b : Bool) := if a && b then k else 0
  have hk := directMaskReverseRetain_mem p s hs hsp hp1
  have hkp : 0 < k := hk.1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ (a b : I → Bool) : 0 ≤ Q a b := by
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i _
      cases a i
      · exact sub_nonneg.mpr hp1.le
      · exact (hs.trans hsp).le
    · apply Finset.prod_nonneg
      intro i _
      have hell := directMaskNoise_mem p s hs hsp hp1
      apply add_nonneg
      · split <;> first | exact hell.1.le | exact le_rfl
      · apply mul_nonneg (sub_nonneg.mpr hell.2.le)
        cases b i
        · exact sub_nonneg.mpr hp1.le
        · exact (hs.trans hsp).le
  have hQV (a : I → Bool) : ∑ b, V a b = 1 := by
    unfold V
    rw [← Fintype.prod_sum (fun i b => bitNoiseKernel p (directMaskNoise p s) (a i) b)]
    simp only [bitNoiseKernel_total,Finset.prod_const_one]
  have hQsum : ∑ a, ∑ b, Q a b = 1 := by
    simp only [Q,← Finset.mul_sum,hQV,mul_one]
    exact bernoulliWordMass_total p
  have hr (a b c : I → Bool) : 0 ≤ ∏ i, directMaskReverse p s (a i) (b i) (c i) := by
    apply Finset.prod_nonneg
    intro i _
    have hcond : 0 ≤ kcond (a i) (b i) ∧ kcond (a i) (b i) ≤ 1 := by
      unfold kcond
      split
      · exact ⟨hk.1.le,hk.2.le⟩
      · exact ⟨le_rfl,zero_le_one⟩
    cases c i
    · exact sub_nonneg.mpr hcond.2
    · exact hcond.1
  have hP0 (a b : I → Bool) : 0 ≤ P a b := by
    exact Finset.sum_nonneg fun c _ => by split <;> first | exact hr a b c | exact le_rfl
  have hP1 (a b : I → Bool) : P a b ≤ 1 := by
    rw [← directMaskReverse_word_total p s a b]
    exact Finset.sum_le_sum fun c _ => by split <;> first | exact hr a b c | exact le_rfl
  have hbound (a b : I → Bool) : S a b*P a b ≤ K :=
    directMaskReverse_mismatch_mul_mass p s M T hs hsp hp1 hM hT a b (w a b) (hw a b) (hsupp a b)
  have hlarge (a b : I → Bool) (hab : ¬S a b ≤ D) : P a b ≤ ε/2 := by
    have hx := (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hab)) (hP0 a b)).trans (hbound a b)
    have hDε : D*(ε/2) = K+1 := by dsimp [D]; field_simp
    apply (mul_le_mul_iff_left₀ hD).mp
    rw [mul_comm (P a b) D,mul_comm (ε/2) D,hDε]
    linarith
  have hmean : ε ≤ ∑ a, ∑ b, Q a b*P a b := by
    refine hgood.trans_eq ?_
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [directMaskBayesWordLaw p s hs hsp hp1]
    split <;> simp [Q,U,V]
  change ε/2 ≤ ∑ a, ∑ b, if S a b ≤ D then Q a b else 0
  have hPt (a b : I → Bool) : Q a b*P a b ≤ (if S a b ≤ D then Q a b else 0)+Q a b*(ε/2) := by
    by_cases hab : S a b ≤ D
    · rw [ite_eq_left hab]
      have hx := mul_le_of_le_one_right (hQ a b) (hP1 a b)
      linarith [mul_nonneg (hQ a b) (by positivity : 0 ≤ ε/2)]
    · rw [ite_eq_right hab,zero_add]
      exact mul_le_mul_of_nonneg_left (hlarge a b hab) (hQ a b)
  have H := hmean.trans (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hPt a b)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,hQsum,one_mul] at H
  linarith

end Green17
end

-- Green17/FairChildMaskLaw.lean
section
open scoped BigOperators
namespace Green17
namespace FairChildMaskLaw
open Classical

noncomputable def childBias (r : ℝ) : ℝ := r/2

noncomputable def childNoise (r : ℝ) : ℝ :=
  (1/2-childBias r)/(1-childBias r)

noncomputable def childRow (parent child : Bool) : ℝ :=
  if parent then 1/2 else if child then 0 else 1

noncomputable def localMass (r : ℝ) (parent a b : Bool) : ℝ :=
  bernoulliBitMass r parent * (childRow parent a * childRow parent b)

theorem childParameters (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    0 < childBias r ∧ childBias r < 1 ∧ 0 < childNoise r ∧ childNoise r < 1 := by
  have hp : 0 < childBias r := by unfold childBias; linarith
  have hp1 : childBias r < 1/2 := by unfold childBias; linarith
  have hd : 0 < 1-childBias r := by linarith
  refine ⟨hp,by linarith,div_pos (by linarith) hd,?_⟩
  apply (div_lt_one hd).mpr
  norm_num

theorem localMass_nonneg (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (parent a b : Bool) :
    0 ≤ localMass r parent a b := by
  cases parent <;> cases a <;> cases b <;>
    simp [localMass,childRow,bernoulliBitMass,hr,hr1]

theorem childRow_total (parent : Bool) : ∑ a : Bool, childRow parent a = 1 := by
  cases parent <;> norm_num [childRow]

theorem localMass_total (r : ℝ) : ∑ parent : Bool, ∑ a : Bool, ∑ b : Bool, localMass r parent a b = 1 := by
  simp only [localMass,← Finset.mul_sum,childRow_total,mul_one]
  simp [bernoulliBitMass]

theorem local_endpoint (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a b : Bool) :
    (∑ parent : Bool, localMass r parent a b) =
      bernoulliBitMass (childBias r) a * bitNoiseKernel (childBias r) (childNoise r) a b := by
  have hden : 2-r ≠ 0 := ne_of_gt (by linarith)
  cases a <;> cases b <;>
    norm_num [localMass,childRow,bernoulliBitMass,bitNoiseKernel,childNoise,childBias] <;>
    field_simp [hden] <;> ring

 
theorem tensor_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a b : I → Bool) :
    (∑ parent : I → Bool, ∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass (childBias r) a * ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i) := by
  rw [← Fintype.prod_sum (fun i parent => localMass r parent (a i) (b i))]
  simp only [local_endpoint r hr hr1, Finset.prod_mul_distrib,bernoulliWordMass]

 
theorem tensor_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (F : (I → Bool) → (I → Bool) → ℝ) :
    (∑ parent : I → Bool, ∑ a : I → Bool, ∑ b : I → Bool,
      (∏ i, localMass r (parent i) (a i) (b i))* F a b) =
      ∑ a : I → Bool, ∑ b : I → Bool,
        (bernoulliWordMass (childBias r) a * ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i)) *
          F a b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul,tensor_endpoint r hr hr1]

theorem tensor_total {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∑ parent : I → Bool, ∑ a : I → Bool, ∑ b : I → Bool,
      ∏ i, localMass r (parent i) (a i) (b i)) = 1 := by
  have H := tensor_expectation r hr hr1 (fun (_ _ : I → Bool) => 1)
  simp only [mul_one] at H
  rw [H]
  have hrow (a : I → Bool) : (∑ b : I → Bool,
      ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [bitNoiseKernel_total,Finset.prod_const_one]
  simp only [← Finset.mul_sum,hrow,mul_one]
  exact bernoulliWordMass_total _

 
theorem tensor_conditional_factor {I : Type*} [Fintype I]
    (r : ℝ) (parent a b : I → Bool) :
    (∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass r parent * ((∏ i, childRow (parent i) (a i)) *
        ∏ i, childRow (parent i) (b i)) := by
  simp only [localMass,bernoulliWordMass,Finset.prod_mul_distrib]

theorem tensor_child_row_total {I : Type*} [Fintype I] [DecidableEq I] (parent : I → Bool) :
    (∑ a : I → Bool, ∏ i, childRow (parent i) (a i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a => childRow (parent i) a)]
  simp only [childRow_total,Finset.prod_const_one]

theorem tensor_child_support {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent a b : I → Bool) (i : I) (hp : parent i = false)
    (h : a i = true ∨ b i = true) :
    (∏ i, localMass r (parent i) (a i) (b i)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases h with h | h <;> simp [localMass,childRow,hp,h]

end FairChildMaskLaw
end Green17
end

-- Green17/QualitativeDirectProduct.lean
section
open scoped BigOperators
namespace Green17
open Classical VoteBridge VoteMismatchGeometry NoisyVoteStability NoisyVoteMoments
open EdgeVoteError VotingBessel

private theorem dg_eq {n : ℕ} (p ℓ : ℝ) (E : Word n → Word n → Prop) (a : Word n) :
    Dg p ℓ E a = VoteGoodEdges.degree (tensorWordNoise (bitNoiseKernel p ℓ)) E a := by
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : E a b <;> simp [indicator,h,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass]

private theorem twoPath_eq {n : ℕ} {L : Type*} (p ℓ : ℝ) (F : Fin n → Word n → L)
    (d : L → L → ℝ) (E : Word n → Word n → Prop) (a : Word n) :
    twoPathCost p ℓ F d E a =
      twoVoteLoss (tensorWordNoise (bitNoiseKernel p ℓ)) E (mismatch (fun i x => x i) F d) a := by
  simp only [twoPathCost, avg, twoVoteLoss]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hb : E a b <;> by_cases hc : E a c <;> simp [indicator,hb,hc,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass,mul_assoc]

private theorem crossPath_eq {n : ℕ} {L : Type*} (p ℓ : ℝ) (F : Fin n → Word n → L)
    (d : L → L → ℝ) (E : Word n → Word n → Prop) (a c : Word n) (h : E a c) :
    crossPathCost p ℓ F d E a c =
      threeVoteLoss (tensorWordNoise (bitNoiseKernel p ℓ)) E (mismatch (fun i x => x i) F d) (a,c) := by
  simp only [crossPathCost, avg, threeVoteLoss, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : E a x <;> by_cases hy : E c y <;> simp [indicator,h,hx,hy,noisyIntersectionMass,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass]

private theorem squared_triangle {L : Type*} [NormedAddCommGroup L] (x y z : L) :
    ‖x-z‖^2 ≤ 2*(‖x-y‖^2+‖z-y‖^2) := by
  rw [norm_sub_rev z y]
  have h : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    rw [show x-z=(x-y)+(y-z) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)]

 
theorem qualitative_direct_product_of_noisy_on
    (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ ℓ) (he1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L) (Good : Word n → Prop)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
        (fun q => Good q.1 ∧ Good q.2 ∧ (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ T) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if Good b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  let γ₂ := localCond (localTwo p ℓ) true true true
  let γ₃ := localCond (localThree p ℓ) true (true,true) true
  have hγ₂ : 0 < γ₂ := localTwo_on_pos p ℓ hp hp1 he he1
  have hγ₃ : 0 < γ₃ := localThree_on_pos p ℓ hp hp1 he he1
  let a₀ := ε/8
  have ha₀ : 0 < a₀ := by positivity
  let U₀ := (2*(4*T)/γ₂+4*M/γ₂+1)/a₀
  let V₀ := (2*(12*T)/γ₃+4*M/γ₃+1)/a₀
  have hU₀ : 0 ≤ U₀ := by positivity
  have hV₀ : 0 ≤ V₀ := by positivity
  let k := (1-ℓ)*p
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  let S := (8*U₀+4*M)/(k*a₀)
  let H := 4*(2*S+V₀)/a₀^2
  let D := H/(k^2/2)+(4*(1/a₀^2)/k^2)*M
  have hD : 0 ≤ D := by positivity
  let J := (8*T+4*M)/(k*a₀)
  obtain ⟨R,hR,δ,hδ,center⟩ := qualitative_global_vote_center p ℓ D (3*ε/8) hp hp1 he he1 hD (by positivity)
  refine ⟨2*(R^2+J),δ,hδ,?_⟩
  intro L _ _ _ n F Good hb hcons
  let F' : Fin n → Word n → L := fun i a => F a i
  let d (x y : L) := min M (‖x-y‖^2)
  let B (i : Fin n) (x : Word n) := x i
  let Δ := mismatch B F' d
  let E (a b : Word n) := Good a ∧ Good b ∧ Δ a b ≤ T
  have h0 (x y : L) : 0 ≤ d x y := le_min hM (sq_nonneg _)
  have hu (x y : L) : d x y ≤ M := min_le_left _ _
  have hs (x y : L) : d x y = d y x := by dsimp [d]; rw [norm_sub_rev]
  have ht (x y z : L) : d x z ≤ 2*(d x y+d z y) := by
    by_cases hx : M ≤ ‖x-y‖^2
    · have hx' : d x y = M := min_eq_left hx
      rw [hx']
      linarith [hu x z,h0 z y]
    · by_cases hz : M ≤ ‖z-y‖^2
      · have hz' : d z y = M := min_eq_left hz
        rw [hz']
        linarith [hu x z,h0 x y]
      · have hx' : d x y = ‖x-y‖^2 := min_eq_right (le_of_not_ge hx)
        have hz' : d z y = ‖z-y‖^2 := min_eq_right (le_of_not_ge hz)
        rw [hx',hz']
        exact (min_le_right _ _).trans (squared_triangle x y z)
  have hsym (a b : Word n) : E a b ↔ E b a := by
    unfold E Δ
    rw [mismatch_symm B F' d hs a b]
    tauto
  have heq (a b : Word n) : Δ a b =
      ∑ i, if a i = true ∧ b i = true then ‖F a i - F b i‖^2 else 0 := by
    unfold Δ mismatch observedLoss
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : a i = true ∧ b i = true <;> simp [d,B,F',hh,min_eq_right (hb i a b)]
  have hcons' : ε ≤ finitePairEventMass (biasedWordPairMass p ℓ) (fun q => E q.1 q.2) := by
    simpa only [E,heq] using hcons
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let G (a : Word n) := a₀ ≤ VoteGoodEdges.degree K E a ∧ twoVoteLoss K E Δ a ≤ U₀
  have hGood (a : Word n) (h : G a) : Good a := by
    by_contra hn
    have he0 : VoteGoodEdges.degree K E a = 0 := by
      simp [VoteGoodEdges.degree,E,hn]
    have hh := h.1
    rw [he0] at hh
    exact ha₀.not_ge hh
  let V (a : Word n) := noisyVote p ℓ F' d E a
  have hv (a : Word n) (i : Fin n) : ∃ x : Word n, V a i = F x i :=
    ⟨FiniteVote.source (noisyMaskMass p ℓ a) B (E a) F' d i, rfl⟩
  have hdval (i : Fin n) (a b : Word n) : d (V a i) (V b i) = ‖V a i-V b i‖^2 := by
    obtain ⟨x,hx⟩ := hv a i
    obtain ⟨y,hy⟩ := hv b i
    rw [hx,hy]
    exact min_eq_right (hb i x y)
  have hself (a : Word n) (ha : G a) :
      (∑ i ∈ Finset.univ.filter (fun i => a i = true), ‖V a i-F a i‖^2) ≤ J := by
    have hh := selfError_le_of_consistency p ℓ M T a₀ F' d E a hp hp1 he he1 ha₀
      ((dg_eq p ℓ E a).symm ▸ ha.1) hT hM (fun x y => ⟨h0 x y,hu x y⟩) ht (fun _ h => h.2.2)
    apply le_trans (le_of_eq ?_) hh
    simp only [selfError,observedLoss,and_self,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨x,hx⟩ := hv a i
    by_cases hi : a i = true
    · simp only [hi,ite_true,F']
      rw [hs]
      change ‖V a i-F a i‖^2 = d (V a i) (F a i)
      rw [hx]
      exact (min_eq_right (hb i x a)).symm
    · simp [hi]
  have hmass := biased_vote_select_good_edges p ℓ M T ε hp hp1 he he1 hM hT hε
    F' d E h0 hu hs ht (fun _ _ h => h.2.2) hsym hcons'
  change (3*ε)/8 ≤ finitePairEventMass (biasedWordPairMass p ℓ)
    (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ threeVoteLoss K E Δ q ≤ V₀) at hmass
  have hnear : (3*ε)/8 ≤ finitePairEventMass (biasedWordPairMass p ℓ)
      (fun q => G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i-V q.2 i‖^2) ≤ D) := by
    apply hmass.trans
    apply VoteGoodEdges.edgeMass_mono _ _ _ _
      (bernoulliWordMass_nonneg p hp.le hp1.le)
      (fun a b => noisyMaskMass_nonneg p ℓ a b hp hp1 he he1)
    intro q hh
    refine ⟨hh.2.1,hh.2.2.1,?_⟩
    simp_rw [← hdval]
    exact good_edge_vote_bound p ℓ M U₀ V₀ a₀ F' d E q.1 q.2 hp hp1 he he1
      ha₀ ((dg_eq p ℓ E q.1).symm ▸ hh.2.1.1)
      ((dg_eq p ℓ E q.2).symm ▸ hh.2.2.1.1) hU₀ hV₀ hM (fun x y => ⟨h0 x y,hu x y⟩)
      hs ht ((twoPath_eq p ℓ F' d E q.1).symm ▸ hh.2.1.2)
      ((twoPath_eq p ℓ F' d E q.2).symm ▸ hh.2.2.1.2)
      ((crossPath_eq p ℓ F' d E q.1 q.2 hh.1).symm ▸ hh.2.2.2)
  obtain ⟨a,ha,hA⟩ := center n F V G J hself hnear
  refine ⟨V a,hv a,hA.trans ?_⟩
  apply Finset.sum_le_sum
  intro b _
  by_cases h : G b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-F b i‖^2) ≤ 2*(R^2+J)
  · simp [h,hGood b h.1]
  · simp only [ite_eq_right h]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]

theorem qualitative_direct_product_of_noisy
    (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ ℓ) (he1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
        (fun q => (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ T) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  obtain ⟨C,δ,hδ,H⟩ := qualitative_direct_product_of_noisy_on p ℓ M T ε hp hp1 he he1 hM hT hε
  refine ⟨C,δ,hδ,?_⟩
  intro L _ _ _ n F hb hcons
  simpa only [true_and] using H n F (fun _ => True) hb (by simpa only [true_and] using hcons)

 
theorem qualitative_direct_product
    (p s M T ε : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ (∑ a : Word n, ∑ b : Word n, ∑ c : Word n,
        if (∑ i, if a i = true ∧ b i = true ∧ c i = true then ‖F a i-F b i‖^2 else 0) ≤ T
        then ∏ i, directMaskForward p s (c i) (a i) (b i) else 0) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  let ℓ := directMaskNoise p s
  let k := directMaskReverseRetain p s
  let K := 2*T/k+4*M/k
  let D := 2*(K+1)/ε
  have hk : 0 < k := (directMaskReverseRetain_mem p s hs hsp hp1).1
  obtain ⟨hℓ,hℓ1⟩ := directMaskNoise_mem p s hs hsp hp1
  obtain ⟨C,δ,hδ,HH⟩ := qualitative_direct_product_of_noisy p ℓ M D (ε/2) (hs.trans hsp) hp1
    hℓ.le hℓ1 hM (by positivity) (by positivity : 0 < ε/2)
  refine ⟨C,δ,hδ,?_⟩
  intro L _ _ _ n F hb hsuccess
  let w (a b : Word n) (i : Fin n) := if a i = true ∧ b i = true then ‖F a i-F b i‖^2 else 0
  have hw (a b : Word n) (i : Fin n) : 0 ≤ w a b i ∧ w a b i ≤ M := by
    dsimp only [w]
    split
    · exact ⟨sq_nonneg _,hb i a b⟩
    · exact ⟨le_rfl,hM⟩
  have hsupp (a b : Word n) (i : Fin n) (h : (a i && b i) = false) : w a b i = 0 := by
    cases ha : a i <;> cases hbb : b i <;> simp_all [w]
  have heq (a b c : Word n) :
      (∑ i, w a b i * realBit (c i)) =
      ∑ i, if a i = true ∧ b i = true ∧ c i = true then ‖F a i-F b i‖^2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    cases ha : a i <;> cases hbb : b i <;> cases hc : c i <;> simp [w,realBit,ha,hbb]
  have hN := directMask_success_to_noisy_endpoint p s M T ε hs hsp hp1 hM hT hε w hw hsupp
    (by simpa only [heq] using hsuccess)
  apply HH n F hb
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  exact hN

end Green17
end

-- Green17/FairChildListSelection.lean
section
open scoped BigOperators
namespace Green17
namespace FairChildMaskLaw
open Classical

def childOf {I : Type*} (parent a : I → Bool) : Prop :=
  ∀ i, a i = true → parent i = true

private theorem wordMass_zero_of_not_child {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent a b : I → Bool) (h : ¬(childOf parent a ∧ childOf parent b)) :
    (∏ i, localMass r (parent i) (a i) (b i)) = 0 := by
  have hsome : (∃ i, a i = true ∧ parent i = false) ∨
      (∃ i, b i = true ∧ parent i = false) := by
    by_contra! hn
    apply h
    constructor
    · intro i ha
      cases hi : parent i
      · exact (hn.1 i ha hi).elim
      · rfl
    · intro i hb
      cases hi : parent i
      · exact (hn.2 i hb hi).elim
      · rfl
  rcases hsome with ⟨i,ha,hi⟩ | ⟨i,hb,hi⟩
  · exact tensor_child_support r parent a b i hi (Or.inl ha)
  · exact tensor_child_support r parent a b i hi (Or.inr hb)

private theorem tensor_parent_mass {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent : I → Bool) :
    (∑ a : I → Bool, ∑ b : I → Bool, ∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass r parent := by
  simp_rw [tensor_conditional_factor,mul_left_comm (bernoulliWordMass r parent),
    ← Finset.mul_sum,tensor_child_row_total,mul_one]
  rw [← Finset.sum_mul,tensor_child_row_total,one_mul]

 
theorem exists_fairChildListSelection (n N : ℕ) (hN : 0 < N)
    (r ε : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (GoodParent GoodChild : (Fin n → Bool) → Prop)
    (Compatible : (Fin n → Bool) → (Fin n → Bool) → Fin N → Fin N → Prop)
    (hParent : ε ≤ ∑ p : Fin n → Bool, if GoodParent p then bernoulliWordMass r p else 0)
    (hChild : ∀ p a, GoodParent p → childOf p a → GoodChild a)
    (hdiag : ∀ a, GoodChild a → ∀ j, Compatible a a j j)
    (hPair : ∀ p a b, GoodParent p → childOf p a → childOf p b → ∃ i j, Compatible a b i j) :
    ∃ pick : (Fin n → Bool) → Fin N,
      ε/(N:ℝ)^2 ≤ finitePairEventMass (biasedWordPairMass (childBias r) (childNoise r))
        (fun q => GoodChild q.1 ∧ GoodChild q.2 ∧ Compatible q.1 q.2 (pick q.1) (pick q.2)) := by
  let X := Fin n → Bool
  let Z := X × X × X
  let w (z : Z) := ∏ i, localMass r (z.1 i) (z.2.1 i) (z.2.2 i)
  let A (z : Z) := GoodParent z.1 ∧ childOf z.1 z.2.1 ∧ childOf z.1 z.2.2
  let C (z : Z) := Compatible z.2.1 z.2.2
  have hw (z : Z) : 0 ≤ w z :=
    Finset.prod_nonneg fun i _ => localMass_nonneg r hr.le hr1.le (z.1 i) (z.2.1 i) (z.2.2 i)
  have hA : (∑ z : Z, if A z then w z else 0) =
      ∑ p : X, if GoodParent p then bernoulliWordMass r p else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    by_cases hp : GoodParent p
    · rw [ite_eq_left hp,← tensor_parent_mass]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : childOf p a ∧ childOf p b
      · exact ite_eq_left (show A (p,a,b) from ⟨hp,h⟩)
      · rw [ite_eq_right (show ¬A (p,a,b) from fun ha => h ha.2),
          wordMass_zero_of_not_child r p a b h]
    · rw [ite_eq_right hp]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        ite_eq_right (show ¬A (p,a,b) from fun h => hp h.1)
  obtain ⟨pick,hpick⟩ := FiniteListChoice.exists_choice_average w (fun z => z.2.1) (fun z => z.2.2)
    A N hN C hw
    (fun z hz he j => by
      change Compatible z.2.1 z.2.2 j j
      rw [← he]
      exact hdiag _ (hChild _ _ hz.1 hz.2.1) j)
    (fun z hz => hPair _ _ _ hz.1 hz.2.1 hz.2.2)
  refine ⟨pick,?_⟩
  have hA' : (∑ z : Z, @ite ℝ (A z) (Classical.propDecidable _) (w z) 0) =
      ∑ p : X, if GoodParent p then bernoulliWordMass r p else 0 := by
    rw [← hA]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : A z <;> simp [hz]
  have h0 := (div_le_div_of_nonneg_right (hParent.trans_eq hA'.symm) (sq_nonneg (N:ℝ))).trans hpick
  let F (a b : X) : ℝ := if GoodChild a ∧ GoodChild b ∧ Compatible a b (pick a) (pick b) then 1 else 0
  have hbound : (∑ z : Z, @ite ℝ (A z ∧ C z (pick z.2.1) (pick z.2.2))
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) (w z) 0) ≤
      ∑ z : Z, w z * F z.2.1 z.2.2 := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ∧ C z (pick z.2.1) (pick z.2.2)
    · have hF : F z.2.1 z.2.2 = 1 :=
        ite_eq_left ⟨hChild _ _ hz.1.1 hz.1.2.1,hChild _ _ hz.1.1 hz.1.2.2,hz.2⟩
      rw [ite_eq_left hz,hF,mul_one]
    · rw [ite_eq_right hz]
      exact mul_nonneg (hw z) (by unfold F; split <;> norm_num)
  have H := tensor_expectation r hr hr1 F
  apply h0.trans (hbound.trans_eq ?_)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ p : X, ∑ a : X, ∑ b : X, (∏ i, localMass r (p i) (a i) (b i))*F a b) = _
  rw [H,finitePairEventMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : GoodChild a ∧ GoodChild b ∧ Compatible a b (pick a) (pick b) <;>
    simp [F,hab,biasedWordPairMass,tensorWordNoise]

end FairChildMaskLaw
end Green17
end

-- Green17/GlobalPhaseChoice.lean
section
open scoped BigOperators
namespace Green17
open Classical FairChildMaskLaw

abbrev PhaseVector (S : Type*) := PiLp 2 (fun _ : S => ℂ)

noncomputable def canonicalVector {I S : Type*} (σ : S)
    (P : UnitPhaseWord I S) (i : I) : PhaseVector S :=
  WithLp.toLp 2 (canonicalPhase σ (P.val i))

theorem canonicalVector_dist_sq {I S : Type*} [Fintype S]
    (σ : S) (P Q : UnitPhaseWord I S) (i : I) :
    ‖canonicalVector σ P i - canonicalVector σ Q i‖^2 =
      ∑ a : S, ‖canonicalPhase σ (P.val i) a - canonicalPhase σ (Q.val i) a‖^2 := by
  exact PiLp.norm_sq_eq_of_L2 (fun _ : S => ℂ) _

theorem canonicalVector_dist_bound {I S : Type*} [Fintype S]
    (σ : S) (P Q : UnitPhaseWord I S) (i : I) :
    ‖canonicalVector σ P i - canonicalVector σ Q i‖^2 ≤ 4*(Fintype.card S:ℝ) := by
  rw [canonicalVector_dist_sq]
  calc
    _ ≤ ∑ _ : S, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h := norm_sub_le (canonicalPhase σ (P.val i) a) (canonicalPhase σ (Q.val i) a)
      rw [canonicalPhase_norm σ _ (P.property i),canonicalPhase_norm σ _ (Q.property i)] at h
      have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
      norm_num at hh
      exact hh
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

noncomputable def maskFinset {I : Type*} [Fintype I] (a : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => a i = true)

theorem maskFinset_subset_of_child {n : ℕ} {p a : Fin n → Bool} (h : childOf p a) :
    maskFinset a ⊆ maskFinset p := by
  intro i hi
  simp only [maskFinset,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact h i hi

 
theorem global_phase_choice_of_parent_lists {S : Type} [Fintype S]
    (σ : S) (N : ℕ) (hN : 0 < N) (r ε D : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ)
      (GoodParent GoodChild : (Fin n → Bool) → Prop)
      (L : (Fin n → Bool) → Fin N → UnitPhaseWord (Fin n) S),
      (ε ≤ ∑ p : Fin n → Bool, if GoodParent p then bernoulliWordMass r p else 0) →
      (∀ p, GoodParent p → ∃ P : UnitPhaseWord (Fin n) S,
        ∀ a, childOf p a → GoodChild a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ P.val (L a j).val ≤ D) →
      ∃ G : UnitPhaseWord (Fin n) S,
        (∀ i, G.val i σ = 1) ∧ δ ≤ ∑ a : Fin n → Bool,
          if GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G.val (L a j).val ≤ C)
          then bernoulliWordMass (childBias r) a else 0 := by
  have hpar := childParameters r hr hr1
  have he : 0 < ε/(N:ℝ)^2 := div_pos hε (by exact_mod_cast pow_pos hN 2)
  obtain ⟨C,δ,hδ,H⟩ := qualitative_direct_product_of_noisy_on
    (childBias r) (childNoise r) (4*(Fintype.card S:ℝ)) (4*D) (ε/(N:ℝ)^2)
    hpar.1 hpar.2.1 hpar.2.2.1.le hpar.2.2.2 (by positivity) (by positivity) he
  refine ⟨C,δ,hδ,?_⟩
  intro n GoodParent GoodChild L hParent hW
  let Compat (a b : Fin n → Bool) (i j : Fin N) :=
    maskedPhaseDistance (maskFinset a ∩ maskFinset b) σ (L a i).val (L b j).val ≤ 4*D
  obtain ⟨pick,hpick⟩ := exists_fairChildListSelection n N hN r ε hr hr1 GoodParent GoodChild Compat hParent
    (fun p a hp ha => by
      obtain ⟨P,hP⟩ := hW p hp
      exact (hP a ha).1)
    (fun a _ i => by
      have h : maskedPhaseDistance (maskFinset a ∩ maskFinset a) σ (L a i).val (L a i).val = 0 := by
        simp [maskedPhaseDistance]
      change maskedPhaseDistance (maskFinset a ∩ maskFinset a) σ (L a i).val (L a i).val ≤ 4*D
      rw [h]
      positivity)
    (fun p a b hp ha hb => by
      obtain ⟨P,hP⟩ := hW p hp
      obtain ⟨_,i,hi⟩ := hP a ha
      obtain ⟨_,j,hj⟩ := hP b hb
      refine ⟨i,j,?_⟩
      have H₀ := maskedPhaseDistance_triangle (maskFinset a ∩ maskFinset b) σ (L a i).val (L b j).val P.val
      rw [maskedPhaseDistance_symm _ σ (L a i).val P.val,
        maskedPhaseDistance_symm _ σ (L b j).val P.val] at H₀
      have h₁ := (maskedPhaseDistance_mono (Finset.inter_subset_left (s₁ := maskFinset a) (s₂ := maskFinset b))
        σ P.val (L a i).val).trans hi
      have h₂ := (maskedPhaseDistance_mono (Finset.inter_subset_right (s₁ := maskFinset a) (s₂ := maskFinset b))
        σ P.val (L b j).val).trans hj
      exact H₀.trans (by linarith))
  let F (a : Fin n → Bool) := canonicalVector σ (L a (pick a))
  have heq (a b : Fin n → Bool) :
      (∑ i, if a i = true ∧ b i = true then ‖F a i-F b i‖^2 else 0) =
        maskedPhaseDistance (maskFinset a ∩ maskFinset b) σ (L a (pick a)).val (L b (pick b)).val := by
    unfold maskedPhaseDistance
    simp_rw [F, canonicalVector_dist_sq]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [maskFinset]
  have hnear := show ε/(N:ℝ)^2 ≤ finitePairEventMass
      (biasedWordPairMass (childBias r) (childNoise r))
      (fun q => GoodChild q.1 ∧ GoodChild q.2 ∧
        (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ 4*D) from by
    simpa only [heq,Compat] using hpick
  obtain ⟨g,hg,hgMass⟩ := H n F GoodChild
    (fun i a b => canonicalVector_dist_bound σ _ _ i) hnear
  let G (i : Fin n) (s : S) := (WithLp.ofLp (g i)) s
  have hG (i : Fin n) (s : S) : ‖G i s‖ = 1 := by
    obtain ⟨a,ha⟩ := hg i
    simp only [G,ha,F,canonicalVector,WithLp.ofLp_toLp]
    exact canonicalPhase_norm σ _ ((L a (pick a)).property i) s
  have hc (i : Fin n) : G i σ = 1 := by
    obtain ⟨a,ha⟩ := hg i
    simp only [G,ha,F,canonicalVector,WithLp.ofLp_toLp]
    exact canonicalPhase_reference σ _ ((L a (pick a)).property i σ)
  refine ⟨⟨G,hG⟩,hc,hgMass.trans ?_⟩
  apply Finset.sum_le_sum
  intro a _
  change (if GoodChild a ∧ (∑ i ∈ maskFinset a, ‖g i-F a i‖^2) ≤ C
    then bernoulliWordMass (childBias r) a else 0) ≤
    (if GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G (L a j).val ≤ C)
    then bernoulliWordMass (childBias r) a else 0)
  by_cases ha : GoodChild a ∧ (∑ i ∈ maskFinset a, ‖g i-F a i‖^2) ≤ C
  · have heq' : maskedPhaseDistance (maskFinset a) σ G (L a (pick a)).val =
        ∑ i ∈ maskFinset a, ‖g i-F a i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro s _
      simp [G,F,canonicalVector,canonicalPhase,hc]
    have hwit : GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G (L a j).val ≤ C) :=
      ⟨ha.1,pick a,heq'.trans_le ha.2⟩
    rw [ite_eq_left ha,ite_eq_left hwit]
  · rw [ite_eq_right ha]
    split
    · exact bernoulliWordMass_nonneg _ hpar.1.le hpar.2.1.le a
    · exact le_rfl

end Green17
end
