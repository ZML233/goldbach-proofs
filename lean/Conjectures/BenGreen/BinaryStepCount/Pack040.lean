import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack030
import Conjectures.BenGreen.BinaryStepCount.Pack033
import Conjectures.BenGreen.BinaryStepCount.Pack036
import Conjectures.BenGreen.BinaryStepCount.Pack037

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/SwapBoostNumerics.lean
section
namespace Green17

theorem sqrt_mul_boost_le {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) :
    1+ξ/4 ≤ √(1+ξ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith)]
  have h := mul_nonneg hξ (sub_nonneg.mpr hξ₁)
  nlinarith

theorem normalized_score_uniform_boost {a s t y ξ e : ℝ}
    (ha : 0 < a) (has : a ≤ s) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (he : 0 ≤ e) (heb : e ≤ a*ξ/16)
    (ht : s-e ≤ t) (hy : 0 ≤ y) (hboost : (1+ξ)*t^2 ≤ y^2) :
    s+e ≤ y := by
  have he₂ : e ≤ a/2 := by
    have H := mul_le_mul_of_nonneg_left hξ₁ ha.le
    linarith
  have ht₂ : a/2 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hroot : √(1+ξ)*t ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hy
    rwa [mul_pow,Real.sq_sqrt (by linarith)]
  have hmul := mul_le_mul_of_nonneg_right (sqrt_mul_boost_le hξ.le hξ₁) ht₀
  have hgood : s+e ≤ (1+ξ/4)*t := by
    have hh := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ ξ/4 by positivity)
    nlinarith only [hh,ht,heb]
  exact hgood.trans (hmul.trans hroot)

theorem positive_score_band_descent (P : ℝ → Prop)
    (a endScore d : ℝ) (hd : 0 < d)
    (hbase : ∀ s, endScore ≤ s → P s)
    (hstep : ∀ s, a ≤ s → s < endScore → P (s+d) → P s) : P a := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((endScore-a)/d)
  have h0 : endScore ≤ a + (N:ℝ)*d := by
    have h := (div_lt_iff₀ hd).mp hN
    linarith
  have fall (k : ℕ) : ∀ s, a ≤ s → endScore ≤ s+(k:ℝ)*d → P s := by
    induction k with
    | zero =>
      intro s _ hs
      apply hbase
      simpa using hs
    | succ k ih =>
      intro s hs hS
      by_cases ht : endScore ≤ s
      · exact hbase s ht
      · apply hstep s hs (lt_of_not_ge ht)
        apply ih (s+d) (by linarith)
        push_cast at hS
        linarith
  exact fall N a le_rfl h0

end Green17
end

-- Green17/SwapInductionParameters.lean
section
namespace Green17

theorem exists_swap_induction_parameters (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ ρ C γ : ℝ, ∃ N : ℕ,
      0 < ρ ∧ ρ ≤ 1 ∧ ρ^2 = a/2 ∧ 0 < C ∧ 0 < γ ∧ γ ≤ a ∧
      √γ ≤ ((ρ/1000)^2/48)*ρ ∧ 2 ≤ (N:ℝ)*(γ^2/4) ∧
      0 < 1/C ∧ 1/C ≤ a*((ρ/1000)^2/6)/16 ∧ 1/C ≤ 1/1000 := by
  let ρ := √(a/2)
  let ξ := (ρ/1000)^2/6
  let e := a*ξ/32
  let v := ((ρ/1000)^2/96)*ρ
  let γ := v^2
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ₂ : ρ^2 = a/2 := Real.sq_sqrt (by linarith)
  have hρ₁ : ρ ≤ 1 := by nlinarith
  have hξ : 0 < ξ := by positivity
  have hξ₁ : ξ ≤ 1/1000000 := by
    dsimp only [ξ]
    have hh := pow_le_pow_left₀ (by positivity : 0≤ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ)≤1000)) 2
    norm_num at hh ⊢
    linarith
  have he : 0 < e := by positivity
  have hv : 0 < v := by positivity
  have hγ : 0 < γ := by positivity
  have hvr : v ≤ ρ := by
    have H : (ρ/1000)^2/96 ≤ 1 := by
      have hh := pow_le_pow_left₀ (by positivity : 0≤ρ/1000)
        (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ)≤1000)) 2
      norm_num at hh ⊢
      linarith
    exact mul_le_of_le_one_left hρ.le H
  have hγa : γ ≤ a := by
    change v^2 ≤ a
    have hh := pow_le_pow_left₀ hv.le hvr 2
    rw [hρ₂] at hh
    linarith
  have hcut : √γ ≤ ((ρ/1000)^2/48)*ρ := by
    change √(v^2) ≤ _
    rw [Real.sqrt_sq hv.le]
    dsimp only [v]
    nlinarith [sq_nonneg (ρ/1000),mul_nonneg (sq_nonneg (ρ/1000)) hρ.le]
  obtain ⟨N,hN⟩ := exists_nat_ge ((8:ℝ)/(γ^2))
  have hN' := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hN
  have he₁ : e ≤ (1:ℝ)/1000 := by
    have h := mul_le_mul_of_nonneg_right ha₁ hξ.le
    dsimp only [e]
    nlinarith
  refine ⟨ρ,e⁻¹,γ,N,hρ,hρ₁,hρ₂,inv_pos.mpr he,hγ,hγa,hcut,by linarith,?_,?_,?_⟩
  · simpa [one_div] using he
  · simpa [one_div,e,ξ] using (show a*ξ/32 ≤ a*ξ/16 by linarith [mul_pos ha hξ])
  · simpa [one_div] using he₁

end Green17
end

-- Green17/AveragedFirstStop.lean
section
open scoped BigOperators
namespace Green17

theorem exists_averaged_firstStopMass_ge {State Z C : Type*}
    [Fintype Z] [Fintype C]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (initial : C → State) (μ : C → ℝ)
    (hμ : ∀ c, 0 ≤ μ c) (hμ₁ : ∑ c, μ c = 1)
    (N : ℕ) (hstop : ∀ c, stopsBy step stop good N (initial c)) (B : ℝ)
    (hb : ∀ c, B ≤ adaptiveSuccessMass p step stop good N (initial c)) :
    ∃ t ≤ N, B/(N+1 : ℝ) ≤ ∑ c, μ c * firstStopMass p step stop good t (initial c) := by
  let F (c : C) (t : ℕ) := firstStopMass p step stop good t (initial c)
  have H (c : C) : B ≤ ∑ t ∈ Finset.range (N+1), F c t := by
    rw [← adaptiveSuccessMass_eq_sum_firstStopMass p step stop good N (initial c) (hstop c)]
    exact hb c
  have hg : B ≤ ∑ t ∈ Finset.range (N+1), ∑ c, μ c * F c t := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have ha : B = ∑ c, μ c * B := by rw [← Finset.sum_mul,hμ₁,one_mul]
    exact ha.le.trans (Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (H c) (hμ c))
  by_contra! bad
  have ht : (∑ t ∈ Finset.range (N+1), ∑ c, μ c * F c t) <
      ∑ _t ∈ Finset.range (N+1), B/(N+1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one
      (fun t ht => bad t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
  have hN : (N+1 : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_add,hN,mul_comm (N+1 : ℝ)] at ht
  exact (not_lt_of_ge hg) ht

end Green17
end

-- Green17/MaskSchmidtSplit.lean
section
open scoped BigOperators
namespace Green17
open Classical

def maskSumEquiv {I : Type*} [DecidableEq I] (m : Finset I) :
    {i : I // i ∉ m} ⊕ ↥m ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ m))

@[simp] theorem maskSumEquiv_inl {I : Type*} [DecidableEq I] (m : Finset I)
    (i : {i : I // i ∉ m}) : maskSumEquiv m (.inl i) = i.val := rfl

@[simp] theorem maskSumEquiv_inr {I : Type*} [DecidableEq I] (m : Finset I)
    (i : ↥m) : maskSumEquiv m (.inr i) = i.val := rfl

theorem wordReindex_maskSumEquiv {I S : Type*} [DecidableEq I] (m : Finset I)
    (z : ({i : I // i ∉ m} ⊕ ↥m) → S) :
    wordReindex (maskSumEquiv m) z =
      (maskWords m).symm ((fun i => z (.inr i)),fun i => z (.inl i)) := by
  funext i
  by_cases h : i ∈ m
  · have he : (maskSumEquiv m).symm i = .inr ⟨i,h⟩ := by
      apply (maskSumEquiv m).injective
      simp
    simp [he,maskWords,h]
  · have he : (maskSumEquiv m).symm i = .inl ⟨i,h⟩ := by
      apply (maskSumEquiv m).injective
      simp
    simp [he,maskWords,h]

theorem wordSwapFourthNorm_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordSwapFourthNorm (fun j => w (e.symm j)) (fun z => f ((wordReindex e).symm z)) =
      wordSwapFourthNorm w f := by
  unfold wordSwapFourthNorm
  rw [wordSwapEnergy_reindex]

theorem maskSchmidt_split_scale {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (r : ℕ) (k : ℝ) (hk : 0 < k)
    (h : IsTopMaskSchmidt m w f g r) :
    let E := maskSumEquiv m
    let W (i : {i : I // i ∉ m} ⊕ ↥m) := w (E i)
    let F (y : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*f (wordReindex E y)
    let G (y : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*g (wordReindex E y)
    ∃ (eig : ({i : I // i ∉ m} → S) → ℝ) (c : {i // 0 < eig i} → ℝ)
      (a : {i // 0 < eig i} → ({i : I // i ∉ m} → S) → ℂ)
      (b : {i // 0 < eig i} → (↥m → S) → ℂ)
      (T : Finset {i // 0 < eig i}),
      T.card ≤ r ∧ (∀ i, 0 < c i) ∧
      (∀ i j, finiteWeightedInner (outsideWeight m w) (a i) (a j) = if i=j then 1 else 0) ∧
      (∀ i j, finiteWeightedInner (maskWeight m w) (b i) (b j) = if i=j then 1 else 0) ∧
      (∀ x y, F (Sum.elim x y) = ∑ i, (c i:ℂ)*(a i x*b i y)) ∧
      (∀ z, G z = ∑ i : ↥T, (c i.val:ℂ)*a i.val (fun i => z (.inl i))*b i.val (fun i => z (.inr i))) ∧
      wordL2Energy W F = k^2 * wordL2Energy w f := by
  obtain ⟨eig,c,a,b,T,hT,hc,ha,hb,hF,_,hG⟩ := h
  refine ⟨eig,fun i => k*c i,a,b,T,hT,fun i => mul_pos hk (hc i),ha,hb,?_,?_,?_⟩
  · intro x y
    simp only [wordReindex_maskSumEquiv, Sum.elim_inr, Sum.elim_inl, hF, Finset.mul_sum,
      Complex.ofReal_mul, mul_assoc]
  · intro z
    dsimp only
    rw [wordReindex_maskSumEquiv, hG, Equiv.apply_symm_apply]
    unfold schmidtTruncation
    rw [Finset.sum_coe_sort T (fun i => ((k*c i : ℝ):ℂ)*a i (fun j => z (.inl j))*b i (fun j => z (.inr j)))]
    simp only [Finset.mul_sum, Complex.ofReal_mul,mul_assoc]
  · rw [wordL2Energy_scale]
    congr 1
    let e := maskSumEquiv m
    have hei (x : ({i : I // i ∉ m} ⊕ ↥m) → S) :
        (wordReindex (S := S) e.symm).symm x = wordReindex e x := by funext i; rfl
    simpa only [Equiv.symm_symm,hei] using (wordL2Energy_reindex e.symm w f)

end Green17
end

-- Green17/SwapStateReindex.lean
section
open scoped BigOperators
namespace Green17

theorem mem_equiv_finsetCongr_iff {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : Finset I) (j : J) :
    j ∈ e.finsetCongr m ↔ e.symm j ∈ m := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa using hi
  · intro h
    exact ⟨e.symm j,h,e.apply_symm_apply j⟩

theorem maskRankLE_reindex {I J S : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : Finset I) (r : ℕ) (f : (I → S) → ℂ)
    (hf : MaskRankLE r m f) :
    MaskRankLE r (e.finsetCongr m) (fun x => f ((wordReindex e).symm x)) := by
  obtain ⟨d,hd,a,b,h⟩ := hf
  let eL (i : ↥m) : ↥(e.finsetCongr m) :=
    ⟨e i.val, (mem_equiv_finsetCongr_iff e m _).2 (by simpa using i.property)⟩
  let eR (i : {i : I // i ∉ m}) : {j : J // j ∉ e.finsetCongr m} :=
    ⟨e i.val, fun hj => i.property (by simpa using (mem_equiv_finsetCongr_iff e m _).1 hj)⟩
  refine ⟨d,hd,fun k x => a k (fun i => x (eL i)),fun k x => b k (fun i => x (eR i)),?_⟩
  intro x
  exact h ((wordReindex e).symm x)

theorem swapResidualPotential_reindex {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S] (e : I ≃ J) (w : I → S → ℝ)
    (f G : (I → S) → ℂ) (C : ℝ) :
    swapResidualPotential (fun j => w (e.symm j))
      (fun x => f ((wordReindex e).symm x)) (fun x => G ((wordReindex e).symm x)) C =
      swapResidualPotential w f G C := by
  unfold swapResidualPotential
  rw [wordSwapEnergy_reindex, wordL2Energy_reindex e w (fun x => f x-G x),
    wordL2Energy_reindex]

end Green17
end

-- Green17/HalfSwapState.lean
section
open scoped BigOperators
namespace Green17
open Classical

structure HalfSwapState (I S : Type) where
  memory : I → Option S
  split : Finset (HalfActive memory)
  approx : (HalfActive memory → S) → ℂ
  rankBudget : ℕ

namespace HalfSwapState

def weights {I S : Type} (w : I → S → ℝ) (s : HalfSwapState I S) :
    HalfActive s.memory → S → ℝ := fun i => w i.val

def target {I S : Type} (f : (I → S) → ℂ) (s : HalfSwapState I S) :
    (HalfActive s.memory → S) → ℂ := halfActiveSlice s.memory f

def IsGood {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ)
    (s : HalfSwapState I S) (a : HalfAction I S) : Prop :=
  isGoodKeptHalfStep s.split (s.weights w) (s.target f) s.approx s.rankBudget C γ
    (halfActiveOutcome s.memory a)

 
noncomputable def next {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) : HalfSwapState I S :=
  if IsGood w f C γ s a then
    let o := halfRemember s.memory a
    let R := halfActiveOutcome s.memory a
    let e := halfActiveStepEquiv s.memory a
    let m := e.finsetCongr (pullMask R.1 s.split)
    let G := Classical.choose (optimalMaskRank_certified m (fun i => w i.val)
      (halfActiveSlice o f) (fun i => hw i.val) (s.rankBudget+1))
    ⟨o,m,G,s.rankBudget+1⟩
  else s

theorem next_memory {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    (next w f C γ hw s a).memory = halfRemember s.memory a := by
  rw [next,ite_eq_left h]

theorem next_rankBudget {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    (next w f C γ hw s a).rankBudget = s.rankBudget+1 := by
  rw [next,ite_eq_left h]

theorem next_inequalities {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    let s' := next w f C γ hw s a
    MaskRankLE (s.rankBudget+1) s'.split s'.approx ∧
    (γ^2/8)*wordL2Energy (s.weights w) (s.target f)/(C+γ^2/4+1) ≤
      wordL2Energy (s'.weights w) (s'.target f) ∧
    swapResidualPotential (s.weights w) (s.target f) s.approx C + γ^2/4 ≤
      swapResidualPotential (s'.weights w) (s'.target f) s'.approx C ∧
    wordL2Energy (s'.weights w) (fun x => s'.target f x-s'.approx x) ≤
      wordL2Energy (s'.weights w) (s'.target f) := by
  classical
  dsimp only
  rw [next,ite_eq_left h]
  let o := halfRemember s.memory a
  let R := halfActiveOutcome s.memory a
  let e := halfActiveStepEquiv s.memory a
  let H := Classical.choose h
  let v (i : ↥R.1) := w i.val.val
  let V (i : HalfActive o) := w i.val
  let F := sliceMask R.1 R.2 (s.target f)
  let F' := halfActiveSlice o f
  let H' (x : HalfActive o → S) := H ((wordReindex e).symm x)
  let m := e.finsetCongr (pullMask R.1 s.split)
  let opt := optimalMaskRank_certified m V F' (fun i => hw i.val) (s.rankBudget+1)
  let G := Classical.choose opt
  obtain ⟨hr,hE,hV,hD⟩ := Classical.choose_spec h
  obtain ⟨_,hGr,hGopt,hGe⟩ := Classical.choose_spec opt
  have hf : F' = fun x => F ((wordReindex e).symm x) :=
    funext fun x => (halfActiveSlice_step s.memory a f x).symm
  have hW : V = fun j => v (e.symm j) := rfl
  have hEnergy : wordL2Energy V F' = wordL2Energy v F := by
    rw [hW,hf,wordL2Energy_reindex e v F]
  have hPotential : swapResidualPotential V F' H' C = swapResidualPotential v F H C := by
    rw [hW,hf]
    exact swapResidualPotential_reindex e v F H C
  have hHr : MaskRankLE (s.rankBudget+1) m H' := maskRankLE_reindex e _ _ H hr
  have hGp : swapResidualPotential V F' H' C ≤ swapResidualPotential V F' G C := by
    unfold swapResidualPotential
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hGopt H' hHr) _)
      (wordL2Energy_nonneg V F' (fun i x => (hw i.val x).le))
  exact ⟨hGr,hE.trans_eq hEnergy.symm,hV.trans (hPotential.symm.le.trans hGp),hGe⟩

theorem next_certified {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    let s' := next w f C γ hw s a
    IsTopMaskSchmidt s'.split (s'.weights w) (s'.target f) s'.approx s'.rankBudget := by
  dsimp only
  rw [next,ite_eq_left h]
  let o := halfRemember s.memory a
  let R := halfActiveOutcome s.memory a
  let e := halfActiveStepEquiv s.memory a
  let m := e.finsetCongr (pullMask R.1 s.split)
  exact (Classical.choose_spec (optimalMaskRank_certified m (fun i : HalfActive o => w i.val)
    (halfActiveSlice o f) (fun i => hw i.val) (s.rankBudget+1))).1

theorem good_mass {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ B : ℝ) (s : HalfSwapState I S)
    (hw : ∀ i a, 0 < w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hE : 0 < wordL2Energy (s.weights w) (s.target f))
    (hr : MaskRankLE s.rankBudget s.split s.approx)
    (hD : wordL2Energy (s.weights w) (fun x => s.target f x-s.approx x) ≤
      wordL2Energy (s.weights w) (s.target f))
    (hbig : γ*wordL2Energy (s.weights w) (s.target f) ≤
      √(wordSwapEnergy (s.weights w) (fun x => s.target f x-s.approx x)
        (fun x => s.target f x-s.approx x))) :
    (γ^2/2)*((γ^2/8)*wordL2Energy (s.weights w) (s.target f)/((C+γ^2/4+1)*B^2)) ≤
    ∑ a : HalfAction I S, if s.IsGood w f C γ a then halfActionMass w a else 0 := by
  let Q (a : HalfAction (HalfActive s.memory) S) :=
    isGoodKeptHalfStep s.split (s.weights w) (s.target f) s.approx s.rankBudget C γ
      (asFinsetRestriction (oneHalfRestriction a))
  change _ ≤ ∑ a : HalfAction I S, if Q (fun i => a i.val) then halfActionMass w a else 0
  rw [halfAction_good_active_mass (fun i => (s.memory i).isNone = true) w h1 Q]
  exact swap_good_halfAction_mass s.split (s.weights w) (s.target f) s.approx s.rankBudget
    C γ B (fun i => hw i.val) (fun i => h1 i.val) hC hγ hB (fun _ => hf _) hE hr hD hbig

end HalfSwapState
end Green17
end

-- Green17/HalfSwapTrajectory.lean
section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

theorem walk_bounds {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ)
    (hC : 0 < C) (hw : ∀ i x, 0 < w i x) (stop : HalfSwapState I S → Prop)
    (t : ℕ) (s : HalfSwapState I S) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord (next w f C γ hw) stop (IsGood w f C γ) t s a) :
    let s' := actionWalk (next w f C γ hw) t s a
    let κ := (γ^2/8)/(C+γ^2/4+1)
    s'.rankBudget = s.rankBudget+t ∧
    swapResidualPotential (s.weights w) (s.target f) s.approx C + t*(γ^2/4) ≤
      swapResidualPotential (s'.weights w) (s'.target f) s'.approx C ∧
    κ^t * wordL2Energy (s.weights w) (s.target f) ≤ wordL2Energy (s'.weights w) (s'.target f) := by
  dsimp only
  let κ := (γ^2/8)/(C+γ^2/4+1)
  have hk : 0 ≤ κ := by
    have hd : 0 < C+γ^2/4+1 := by nlinarith [sq_nonneg γ]
    exact div_nonneg (div_nonneg (sq_nonneg γ) (by norm_num)) hd.le
  induction t generalizing s with
  | zero => simp [actionWalk]; exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨_,hgood,ht⟩ := ha
    let s₁ := next w f C γ hw s (a 0)
    have hR : s₁.rankBudget = s.rankBudget+1 := next_rankBudget w f C γ hw s (a 0) hgood
    obtain ⟨_,hE,hV,_⟩ := next_inequalities w f C γ hw s (a 0) hgood
    obtain ⟨hr,hv,he⟩ := ih s₁ (fun j => a j.succ) ht
    rw [actionWalk]
    refine ⟨?_,?_,?_⟩
    · rw [hr,hR]; omega
    · push_cast
      exact le_trans (by linarith) hv
    · have hE' : κ * wordL2Energy (s.weights w) (s.target f) ≤
          wordL2Energy (s₁.weights w) (s₁.target f) := by
        simpa only [κ, div_mul_eq_mul_div] using hE
      change κ^(t+1) * _ ≤ _
      rw [pow_succ, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hE' (pow_nonneg hk _)) he

end HalfSwapState
end Green17
end

-- Green17/HalfSwapColors.lean
section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

def initial {I S : Type} [Fintype I] (color : I → Bool) : HalfSwapState I S where
  memory := fun _ => none
  split := boolKeptFinset (fun i => color i.val)
  approx := fun _ => 0
  rankBudget := 0

def TracksColors {I S : Type} [DecidableEq I] (color : I → Bool)
    (s : HalfSwapState I S) : Prop :=
  ∀ i : HalfActive s.memory, i ∈ s.split ↔ color i.val = true

theorem initial_tracksColors {I S : Type} [Fintype I] [DecidableEq I] (color : I → Bool) :
    TracksColors color (initial (S := S) color) := by
  intro i
  exact mem_boolKeptFinset _ i

theorem next_tracksColors {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a)
    (color : I → Bool) (hs : s.TracksColors color) :
    (next w f C γ hw s a).TracksColors color := by
  rw [next,ite_eq_left h]
  intro j
  let e := halfActiveStepEquiv s.memory a
  change j ∈ e.finsetCongr (pullMask (halfActiveOutcome s.memory a).1 s.split) ↔ _
  rw [mem_equiv_finsetCongr_iff, mem_pullMask]
  exact hs (e.symm j).val

def initialActiveEquiv {I : Type*} {S : Type*} :
    I ≃ HalfActive (fun _ : I => (none : Option S)) where
  toFun i := ⟨i,rfl⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem initial_target {I S : Type} [Fintype I]
    (f : (I → S) → ℂ) (color : I → Bool)
    (x : HalfActive (initial (S := S) color).memory → S) :
    (initial color).target f x = f ((wordReindex initialActiveEquiv).symm x) := by
  unfold target halfActiveSlice maskSlice
  rfl

theorem initial_energy {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (color : I → Bool) :
    wordL2Energy ((initial color).weights w) ((initial color).target f) = wordL2Energy w f := by
  rw [funext (initial_target f color)]
  exact wordL2Energy_reindex initialActiveEquiv w f

theorem initial_swap {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (color : I → Bool) :
    wordSwapEnergy ((initial color).weights w) ((initial color).target f) ((initial color).target f) =
      wordSwapEnergy w f f := by
  rw [funext (initial_target f color)]
  exact wordSwapEnergy_reindex initialActiveEquiv w f f

end HalfSwapState
end Green17
end

-- Green17/HalfSwapStopping.lean
section
open scoped BigOperators
namespace Green17
namespace HalfSwapState
open Classical

noncomputable def residualSwap {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (s : HalfSwapState I S) : ℝ :=
  √(wordSwapEnergy (s.weights w) (fun x => s.target f x-s.approx x)
    (fun x => s.target f x-s.approx x))

def Stop {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (γ : ℝ) (N : ℕ)
    (s : HalfSwapState I S) : Prop :=
  N ≤ s.rankBudget ∨ s.residualSwap w f < γ*wordL2Energy (s.weights w) (s.target f)

def GoodInvariant {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ E₀ : ℝ) (N : ℕ)
    (s : HalfSwapState I S) : Prop :=
  s.rankBudget ≤ N ∧
  ((γ^2/8)/(C+γ^2/4+1))^s.rankBudget * E₀ ≤ wordL2Energy (s.weights w) (s.target f) ∧
  MaskRankLE s.rankBudget s.split s.approx ∧
  wordL2Energy (s.weights w) (fun x => s.target f x-s.approx x) ≤
    wordL2Energy (s.weights w) (s.target f)

theorem initial_goodInvariant {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (N : ℕ) (color : I → Bool) :
    (initial color).GoodInvariant w f C γ (wordL2Energy w f) N := by
  refine ⟨Nat.zero_le _,?_,maskRankLE_zero _ _,?_⟩
  · simpa [initial] using (initial_energy w f color).ge
  · change wordL2Energy _ (fun x => (initial color).target f x-0) ≤ _
    simp only [sub_zero,le_refl]

theorem next_goodInvariant {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ E₀ : ℝ) (N : ℕ)
    (hw : ∀ i x, 0 < w i x) (hC : 0 < C)
    (s : HalfSwapState I S) (a : HalfAction I S) (hs : s.GoodInvariant w f C γ E₀ N)
    (hst : ¬s.Stop w f γ N) (ha : s.IsGood w f C γ a) :
    (next w f C γ hw s a).GoodInvariant w f C γ E₀ N := by
  let κ := (γ^2/8)/(C+γ^2/4+1)
  have hκ : 0 ≤ κ := div_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (by linarith [sq_nonneg γ])
  have hr := next_rankBudget w f C γ hw s a ha
  have hNotRank : s.rankBudget < N := lt_of_not_ge fun h => hst (Or.inl h)
  obtain ⟨hm,hE,_,hD⟩ := next_inequalities w f C γ hw s a ha
  refine ⟨by simpa [hr] using Nat.succ_le_of_lt hNotRank,?_,by simpa [hr] using hm,hD⟩
  have he := mul_le_mul_of_nonneg_left hs.2.1 hκ
  have hE' : κ * wordL2Energy (s.weights w) (s.target f) ≤
      wordL2Energy ((next w f C γ hw s a).weights w) ((next w f C γ hw s a).target f) := by
    simpa only [κ,div_mul_eq_mul_div] using hE
  change κ^((next w f C γ hw s a).rankBudget) * E₀ ≤ _
  rw [hr,pow_succ',mul_assoc]
  exact he.trans hE'

theorem stopsBy_rank {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (N : ℕ)
    (hw : ∀ i x, 0 < w i x) (t : ℕ) (s : HalfSwapState I S)
    (h : N ≤ s.rankBudget+t) :
    stopsBy (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t s := by
  induction t generalizing s with
  | zero =>
    change s.Stop w f γ N
    exact Or.inl (by simpa using h)
  | succ t ih =>
    intro _ a ha
    apply ih
    rw [next_rankBudget w f C γ hw s a ha]
    omega

 
theorem exists_averaged_good_stop {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ B : ℝ) (N : ℕ)
    (hw : ∀ i x, 0 < w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hE₀ : 0 < wordL2Energy w f) :
    let κ := (γ^2/8)/(C+γ^2/4+1)
    let b := min 1 ((γ^2/2)*((γ^2/8)*(κ^N*wordL2Energy w f)/((C+γ^2/4+1)*B^2)))
    ∃ t ≤ N, b^N/(N+1 : ℝ) ≤ ∑ color : I → Bool, ((1/2 : ℝ)^Fintype.card I) *
      firstStopMass (fun _ => halfActionMass w) (next w f C γ hw)
        (Stop w f γ N) (IsGood w f C γ) t (initial color) := by
  classical
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let L := κ^N*wordL2Energy w f
  let b := min 1 ((γ^2/2)*((γ^2/8)*L/((C+γ^2/4+1)*B^2)))
  let Inv := GoodInvariant w f C γ (wordL2Energy w f) N
  have hden : 0 < C+γ^2/4+1 := by linarith [sq_nonneg γ]
  have hκ : 0 < κ := div_pos (by positivity) hden
  have hκ₁ : κ ≤ 1 := (div_le_one hden).2 (by linarith [sq_nonneg γ])
  have hL : 0 < L := mul_pos (pow_pos hκ _) hE₀
  have hb : 0 ≤ b := by
    exact le_min zero_le_one (by positivity)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hstep (s : HalfSwapState I S) (hi : Inv s) (hs : ¬s.Stop w f γ N) :
      b ≤ ∑ a, if s.IsGood w f C γ a then halfActionMass w a else 0 := by
    have hle : L ≤ wordL2Energy (s.weights w) (s.target f) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ₁ hi.1) hE₀.le).trans hi.2.1
    have hbig : γ*wordL2Energy (s.weights w) (s.target f) ≤ s.residualSwap w f :=
      le_of_not_gt (fun h => hs (Or.inr h))
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (mul_nonneg hden.le (sq_nonneg B))) (by positivity)).trans ?_)
    exact good_mass w f C γ B s hw h1 hC hγ hB hf (hL.trans_le hle) hi.2.2.1 hi.2.2.2 hbig
  have hμ : ∑ _c : I → Bool, (1/2 : ℝ)^Fintype.card I = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  apply exists_averaged_firstStopMass_ge (fun _ => halfActionMass w) (next w f C γ hw)
    (Stop w f γ N) (IsGood w f C γ) initial (fun _ : I → Bool => (1/2)^Fintype.card I)
    (fun _ => by positivity) hμ N
    (fun color => stopsBy_rank w f C γ N hw N (initial color) (by simp [initial])) (b^N)
  intro color
  exact adaptiveSuccessMass_ge_pow (fun _ => halfActionMass w) (next w f C γ hw)
    (Stop w f γ N) (IsGood w f C γ) Inv b hb hb₁ (fun _ => halfActionMass_nonneg w
      (fun i x => (hw i x).le)) hstep (next_goodInvariant w f C γ _ N hw hC) N
    (initial color) (initial_goodInvariant w f C γ N color)

end HalfSwapState
end Green17
end

-- Green17/HalfSwapTerminalScores.lean
section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

noncomputable def normalizedSwap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  √(wordSwapEnergy w f f) / wordL2Energy w f

theorem walk_certified_of_pos {I S : Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (stop : HalfSwapState I S → Prop) (t : ℕ) (ht : 0 < t)
    (s : HalfSwapState I S) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord (next w f C γ hw) stop (IsGood w f C γ) t s a) :
    let e := actionWalk (next w f C γ hw) t s a
    IsTopMaskSchmidt e.split (e.weights w) (e.target f) e.approx e.rankBudget := by
  induction t generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,hg,hrest⟩ := ha
    rw [actionWalk]
    cases n with
    | zero =>
      rw [actionWalk]
      exact next_certified w f C γ hw s (a 0) hg
    | succ n =>
      exact ih (Nat.succ_pos _) _ _ hrest

theorem initial_potential {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C : ℝ) (color : I → Bool)
    (hE : 0 < wordL2Energy w f) :
    swapResidualPotential ((initial color).weights w) ((initial color).target f)
      (initial color).approx C = C*normalizedSwap w f-1 := by
  unfold swapResidualPotential normalizedSwap
  simp only [show (initial (S := S) color).approx = (fun _ => 0) by rfl, sub_zero]
  rw [initial_energy,initial_swap]
  field_simp

theorem successful_terminal_scores {I S : Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (N t : ℕ)
    (hw : ∀ i x, 0 < w i x) (hC : 0 < C) (hγ : 0 < γ)
    (hE : 0 < wordL2Energy w f) (hNt : t ≤ N) (hN : 2 ≤ (N:ℝ)*(γ^2/4))
    (hγscore : γ ≤ normalizedSwap w f)
    (color : I → Bool) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t
      (initial color) a) :
    let e := actionWalk (next w f C γ hw) t (initial color) a
    let κ := (γ^2/8)/(C+γ^2/4+1)
    let v := e.weights w
    let g := e.target f
    e.rankBudget = t ∧ 0 < t ∧
    IsTopMaskSchmidt e.split v g e.approx t ∧
    κ^N * wordL2Energy w f ≤ wordL2Energy v g ∧
    0 < wordL2Energy v g ∧
    normalizedSwap w f - 1/C ≤ normalizedSwap v g ∧
    ((t = N ∧ normalizedSwap w f + 1/C ≤ normalizedSwap v g) ∨
      (t < N ∧ √(wordSwapEnergy v (fun x => g x-e.approx x) (fun x => g x-e.approx x)) <
        γ*wordL2Energy v g)) := by
  dsimp only
  let e := actionWalk (next w f C γ hw) t (initial color) a
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let v := e.weights w
  let g := e.target f
  let E := wordL2Energy v g
  let D := wordL2Energy v (fun x => g x-e.approx x)
  obtain ⟨hr,hv,hen⟩ := walk_bounds w f C γ hC hw (Stop w f γ N) t (initial color) a ha
  have hr' : e.rankBudget = t := by simpa [initial,e] using hr
  rw [initial_potential w f C color hE] at hv
  rw [initial_energy] at hen
  have hden : 0 < C+γ^2/4+1 := by linarith [sq_nonneg γ]
  have hκ : 0 < κ := div_pos (by positivity) hden
  have hκ₁ : κ ≤ 1 := (div_le_one hden).2 (by linarith [sq_nonneg γ])
  have hFloor : κ^N*wordL2Energy w f ≤ E :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ₁ hNt) hE.le).trans hen
  have hEp : 0 < E := (mul_pos (pow_pos hκ _) hE).trans_le hFloor
  have hD : 0 ≤ D := wordL2Energy_nonneg v _ (fun i x => (hw i.val x).le)
  have hv' : C*normalizedSwap w f-1+(t:ℝ)*(γ^2/4) ≤
      C*normalizedSwap v g-D/E := by
    have heq : swapResidualPotential v g e.approx C = C*normalizedSwap v g-D/E := by
      unfold swapResidualPotential normalizedSwap
      change (C*√(wordSwapEnergy v g g)-D)/E = C*(√(wordSwapEnergy v g g)/E)-D/E
      rw [sub_div, mul_div_assoc]
    exact hv.trans_eq heq
  have hscore := swap_terminal_score t hC (div_nonneg hD hEp.le) hv'
  have hInv := actionWalk_terminal_of_firstStop (next w f C γ hw) (Stop w f γ N)
    (IsGood w f C γ) (GoodInvariant w f C γ (wordL2Energy w f) N)
    (next_goodInvariant w f C γ _ N hw hC) t (initial color)
    (initial_goodInvariant w f C γ N color) a ha
  have hNo : ∀ (tt : ℕ), tt = 0 → ∀ aa : Fin tt → HalfAction I S,
      ¬isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) tt (initial color) aa := by
    intro tt h0t aa hf
    subst tt
    have H : Stop w f γ N (initial color) := hf
    rcases H with h | h
    · have h0 : N = 0 := by simpa [initial] using h
      norm_num [h0] at hN
    · unfold residualSwap at h
      simp only [show (initial (S := S) color).approx = (fun _ => 0) by rfl,sub_zero] at h
      rw [initial_energy,initial_swap] at h
      exact (not_lt_of_ge ((le_div_iff₀ hE).mp hγscore)) h
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hNo t h a ha)
  have hcert := walk_certified_of_pos w f C γ hw (Stop w f γ N) t ht (initial color) a ha
  change IsTopMaskSchmidt e.split v g e.approx e.rankBudget at hcert
  rw [hr'] at hcert
  refine ⟨hr',ht,hcert,hFloor,hEp,hscore.1,?_⟩
  by_cases he : t=N
  · exact Or.inl ⟨he,hscore.2 (by simpa [he] using hN)⟩
  · have hlt := lt_of_le_of_ne hNt he
    rcases hInv.2 with h | h
    · exact False.elim (Nat.not_le_of_lt hlt (h.trans hr'.le))
    · exact Or.inr ⟨hlt,h⟩

end HalfSwapState
end Green17
end

-- Green17/SwapUnitNormalization.lean
section
open scoped BigOperators
namespace Green17

theorem wordSchmidt_square_sum {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    [Fintype K] [DecidableEq K] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hF : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ)*(a i x*b i y)) :
    (∑ i, c i^2) = wordL2Energy w f := by
  rw [wordL2Energy_split]
  have H := truncated_schmidt_residual_energy
    (fun x : I → S => ∏ k, w (Sum.inl k) (x k))
    (fun y : J → S => ∏ k, w (Sum.inr k) (y k))
    (fun x y => f (Sum.elim x y)) a b c ha hb hF ∅
  simpa only [schmidtTruncation,Finset.sum_empty,sub_zero,rectL2Energy] using H.symm

theorem normalizedSwap_scale_unit {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (he : 0 < wordL2Energy w f) :
    let k := (√(wordL2Energy w f))⁻¹
    let F := fun x => (k:ℂ)*f x
    wordL2Energy w F = 1 ∧
    wordSwapEnergy w F F = (HalfSwapState.normalizedSwap w f)^2 := by
  dsimp only
  let E := wordL2Energy w f
  let A := wordSwapEnergy w f f
  let s := √E
  have hs : 0 < s := Real.sqrt_pos.mpr he
  have hs₂ : s^2 = E := Real.sq_sqrt he.le
  have hA : 0 ≤ A := wordSwapEnergy_nonneg w f f hw
  constructor
  · rw [wordL2Energy_scale]
    change s⁻¹^2 * E = 1
    rw [← hs₂,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · rw [wordSwapEnergy_scale]
    unfold HalfSwapState.normalizedSwap
    change s⁻¹^4*A = (√A / E)^2
    rw [div_pow, Real.sq_sqrt hA, ← hs₂, inv_pow, ← pow_mul]
    ring

theorem normalizedSwap_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x) :
    0 ≤ HalfSwapState.normalizedSwap w f :=
  div_nonneg (Real.sqrt_nonneg _) (wordL2Energy_nonneg w f hw)

theorem normalizedSwap_unit_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (he : 0 < wordL2Energy w f) : HalfSwapState.normalizedSwap w f ≤ 1 := by
  unfold HalfSwapState.normalizedSwap
  exact (div_le_one he).mpr (sqrt_wordSwapEnergy_le_L2 w f hw)

theorem scaled_terminal_fourthNorm {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f g : (I → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) (he : 0 < wordL2Energy w f) (γ : ℝ) (hγ : 0 ≤ γ)
    (h : √(wordSwapEnergy w (f-g) (f-g)) ≤ γ*wordL2Energy w f) :
    let k := (√(wordL2Energy w f))⁻¹
    wordSwapFourthNorm w (fun x => (k:ℂ)*f x-(k:ℂ)*g x) ≤ √γ := by
  dsimp only
  let E := wordL2Energy w f
  let k := (√E)⁻¹
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr he)
  have hf : (fun x => (k:ℂ)*f x-(k:ℂ)*g x) = (k:ℂ) • (f-g) := by
    funext x
    change (k:ℂ)*f x-(k:ℂ)*g x = (k:ℂ)*(f x-g x)
    ring
  change wordSwapFourthNorm w (fun x => (k:ℂ)*f x-(k:ℂ)*g x) ≤ _
  rw [hf,wordSwapFourthNorm_smul _ _ _ hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  have hn := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hγ] at hn
  refine (mul_le_mul_of_nonneg_left hn hk.le).trans_eq ?_
  change (√E)⁻¹ * (√γ * √E) = √γ
  calc
    _ = √γ * ((√E)⁻¹ * √E) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr he).ne',mul_one]

end Green17
end

-- Green17/CertifiedTerminalBoost.lean
section
open scoped BigOperators
namespace Green17

theorem certified_terminal_boost {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (r : ℕ)
    (ρ M γ : ℝ) (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (he : 0 < wordL2Energy w f)
    (hcert : IsTopMaskSchmidt m w f g r)
    (hQ : ρ^4 ≤ (HalfSwapState.normalizedSwap w f)^2)
    (hQ₁ : (HalfSwapState.normalizedSwap w f)^2 ≤ (981:ℝ)/1000)
    (hres : √(wordSwapEnergy w (f-g) (f-g)) ≤ γ*wordL2Energy w f)
    (hcut : √γ ≤ ((ρ/1000)^2/48)*ρ)
    (hbound : ∀ x, ‖f x‖ ≤ M*√(wordL2Energy w f)) :
    let E := wordL2Energy w f
    let k := (√E)⁻¹
    let δ := (ρ/1000)^2
    let l := √(δ*ρ^4/10)
    let M' := 2*M + (M/l + r*M/ρ)
    let d₀ := min (1/2) (min l (ρ/√(r:ℝ)))
    let q := (1+δ/6)*(HalfSwapState.normalizedSwap w f)^2
    HasBoostedFactor (maskWeight m w) (fun (i : {i : I // i ∉ m}) => w i.val)
      (fun y x => (k:ℂ)*f ((maskWords m).symm (y,x))) q M' d₀ ∨
    HasBoostedFactor (outsideWeight m w) (fun (i : ↥m) => w i.val)
      (fun x y => (k:ℂ)*f ((maskWords m).symm (y,x))) q M' d₀ := by
  classical
  dsimp only
  let E := wordL2Energy w f
  let k := (√E)⁻¹
  let δ := (ρ/1000)^2
  let l := √(δ*ρ^4/10)
  let e := maskSumEquiv m
  let W (i : {i : I // i ∉ m} ⊕ ↥m) := w (e i)
  let F (x : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*f (wordReindex e x)
  let G (x : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*g (wordReindex e x)
  have hs : 0 < √E := Real.sqrt_pos.mpr he
  have hk : 0 < k := inv_pos.mpr hs
  have hW i x : 0 ≤ W i x := hw (e i) x
  have hRI (x : ({i : I // i ∉ m} ⊕ ↥m) → S) :
      (wordReindex (S := S) e.symm).symm x = wordReindex e x := by funext i; rfl
  have hu := normalizedSwap_scale_unit w f hw he
  obtain ⟨eig,c,a,b,T,hr,hc,ha,hb,hF,hG,hE⟩ :=
    maskSchmidt_split_scale m w f g r k hk hcert
  have hUnit : wordL2Energy W F = 1 := by
    have H := wordL2Energy_reindex e.symm w (fun y => (k:ℂ)*f y)
    simpa only [W,F,hRI,Equiv.symm_symm,hu.1] using H.trans hu.1
  have hQe : wordSwapEnergy W F F = (HalfSwapState.normalizedSwap w f)^2 := by
    have H := wordSwapEnergy_reindex e.symm w (fun y => (k:ℂ)*f y) (fun y => (k:ℂ)*f y)
    simpa only [W,F,hRI,Equiv.symm_symm,hu.2] using H.trans hu.2
  have hnorm : ρ ≤ wordSwapFourthNorm W F := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (wordSwapFourthNorm_nonneg W F)
    rw [wordSwapFourthNorm_pow_four _ _ hW,hQe]
    exact hQ
  have hsmall : wordSwapFourthNorm W (F-G) ≤ δ/48*wordSwapFourthNorm W F := by
    have H := wordSwapFourthNorm_reindex e.symm w (fun y => (k:ℂ)*f y-(k:ℂ)*g y)
    have hp : wordSwapFourthNorm W (F-G) ≤ √γ := by
      change wordSwapFourthNorm W (fun x => (k:ℂ)*f (wordReindex e x) -
        (k:ℂ)*g (wordReindex e x)) ≤ _
      rw [show wordSwapFourthNorm W (fun x => (k:ℂ)*f (wordReindex e x) -
        (k:ℂ)*g (wordReindex e x)) = _ by simpa only [W,hRI,Equiv.symm_symm] using H]
      exact scaled_terminal_fourthNorm w f g hw he γ hγ hres
    exact hp.trans (hcut.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have hB (x) : ‖F x‖ ≤ M := by
    change ‖(k:ℂ)*f (wordReindex e x)‖ ≤ M
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    apply (mul_le_mul_of_nonneg_left (hbound _) hk.le).trans_eq
    change (√E)⁻¹*(M*√E) = M
    calc
      _ = M*((√E)⁻¹*√E) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hs.ne',mul_one]
  have hcs : ∑ i, c i^2 ≤ 1 := (wordSchmidt_square_sum W F a b c ha hb hF).le.trans_eq hUnit
  have hT : T.Nonempty := by
    by_contra! hn
    have hZ : G = 0 := by
      have hT' : T = ∅ := hn
      have : IsEmpty (↥T) := ⟨fun x => by have := x.property; simp [hT'] at this⟩
      funext x
      change ((k:ℂ)*g (wordReindex (maskSumEquiv m) x)) = 0
      have Hz := hG x
      dsimp only at Hz
      exact Hz.trans (by simp)
    rw [hZ, sub_zero] at hsmall
    have hδ : δ/48 < 1 := by
      dsimp [δ]
      have := pow_le_pow_left₀ (by positivity : 0 ≤ ρ/1000)
        (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ) ≤ 1000)) 2
      norm_num at *
      linarith
    exact (not_le_of_gt (mul_lt_of_lt_one_left (hρ.trans_le hnorm) hδ)) hsmall
  have hn : 0 < (Fintype.card (↥T) : ℝ) := by
    let : Nonempty (↥T) := ⟨⟨hT.choose,hT.choose_spec⟩⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (↥T))
  have hnr : (Fintype.card (↥T) : ℝ) ≤ r := by exact_mod_cast (Fintype.card_coe T).le.trans hr
  have hQW : ρ^4 ≤ wordSwapEnergy W F F := by rwa [hQe]
  have hQW₁ : wordSwapEnergy W F F ≤ (981:ℝ)/1000 := by rwa [hQe]
  have H := low_residual_schmidt_boost W F G a b c T ρ M hW (fun i => h1 (e i))
    hρ hρ₁ hM hB ha hb hF hG hc hcs hQW hQW₁ hsmall
  have hd : min (1/2) (min l (ρ/√(r:ℝ))) ≤
      min (1/2) (min l (ρ/√(Fintype.card (↥T) : ℝ))) :=
    min_le_min le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_left hρ.le
      (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hnr)))
  have hm : 2*M+(M/l+(Fintype.card (↥T) : ℝ)*M/ρ) ≤ 2*M+(M/l+r*M/ρ) := add_le_add le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnr hM) hρ.le))
  dsimp only at H
  rw [hQe] at H
  have hfxy (x : {i : I // i ∉ m} → S) (y : ↥m → S) :
      F (Sum.elim x y) = (k:ℂ)*f ((maskWords m).symm (y,x)) := by
    change (k:ℂ)*f (wordReindex (maskSumEquiv m) (Sum.elim x y)) = _
    rw [wordReindex_maskSumEquiv]
    rfl
  rcases H with ⟨b',a',d,hb',ha',hQ',hM',hd',hpos,hh⟩ | ⟨a',b',d,ha',hb',hQ',hM',hd',hpos,hh⟩
  · refine Or.inl ⟨b',a',d,hb',ha',hQ',fun x => (hM' x).trans hm,hd.trans hd',hpos,?_⟩
    intro x
    have hx := hh x
    change finiteWeightedInner (maskWeight m w) (fun y => F (Sum.elim x y)) b' = _ at hx
    rw [show (fun y => F (Sum.elim x y)) = (fun y => (k:ℂ)*f ((maskWords m).symm (y,x)))
      from funext (hfxy x)] at hx
    exact hx
  · refine Or.inr ⟨a',b',d,ha',hb',hQ',fun x => (hM' x).trans hm,hd.trans hd',hpos,?_⟩
    intro y
    have hx := hh y
    change finiteWeightedInner (outsideWeight m w) (fun x => F (Sum.elim x y)) a' = _ at hx
    rw [show (fun x => F (Sum.elim x y)) = (fun x => (k:ℂ)*f ((maskWords m).symm (y,x)))
      from funext (fun x => hfxy x y)] at hx
    exact hx

end Green17
end

-- Green17/OverlapNormalization.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem wordProductOverlapSq_scale_le {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    wordProductOverlapSq w (fun x => (c:ℂ)*f x) ≤ c^2*wordProductOverlapSq w f := by
  unfold wordProductOverlapSq at ⊢
  apply csSup_le
  · exact ⟨_,fun _ _ => 1,wordProductOverlapSq_factor_one w h1,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [finiteWeightedInner_scale_left, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (wordProductOverlapSq_test_le w f hw p hp) (sq_nonneg _)

theorem wordProductOverlapSq_scale {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ) (hc : c ≠ 0)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    wordProductOverlapSq w (fun x => (c:ℂ)*f x) = c^2*wordProductOverlapSq w f := by
  apply le_antisymm (wordProductOverlapSq_scale_le w f c hw h1)
  have he : (fun x => ((c⁻¹ : ℝ):ℂ)*((c:ℂ)*f x)) = f := by
    funext x
    rw [← mul_assoc, ← Complex.ofReal_mul,inv_mul_cancel₀ hc,Complex.ofReal_one,one_mul]
  have H := wordProductOverlapSq_scale_le w (fun x => (c:ℂ)*f x) c⁻¹ hw h1
  rw [he] at H
  have HH := mul_le_mul_of_nonneg_left H (sq_nonneg c)
  rwa [← mul_assoc, inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc),one_mul] at HH

theorem bernoulliMaskOverlapSq_scale {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c k : ℝ) (hc : c ≠ 0)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    bernoulliMaskOverlapSq k w (fun x => (c:ℂ)*f x) = c^2*bernoulliMaskOverlapSq k w f := by
  simp only [bernoulliMaskOverlapSq_eq_restrictionSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h (x : {i : I // a.1 i = true} → S) :
      maskSlice (fun i => a.1 i = true) (fun y => (c:ℂ)*f y) a.2 x =
        (c:ℂ)*maskSlice (fun i => a.1 i = true) f a.2 x := rfl
  rw [funext h, wordProductOverlapSq_scale (fun i : {i : I // a.1 i = true} => w i.val)
    (maskSlice (fun i => a.1 i = true) f a.2) c hc (fun i => hw i.val) (fun i => h1 i.val)]
  ring

theorem nearMaximalSwap_inverse_any {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f ≤ 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  let e := Fintype.equivFin I
  let W (j : Fin (Fintype.card I)) := w (e.symm j)
  let F (x : Fin (Fintype.card I) → S) := f ((wordReindex e).symm x)
  have hu := wordL2Energy_reindex e w f
  have he := wordSwapEnergy_reindex e w f f
  have H := nearMaximalSwap_inverse (Fintype.card I) W F (fun i => hw (e.symm i))
    (hu.trans_le hn) (hnear.trans_eq he.symm)
  change hasWordProductOverlap W F _ at H
  rw [he] at H
  have HB := hasWordProductOverlap_reindex e.symm W F _ H
  have hF (x : I → S) : F ((wordReindex e.symm).symm x) = f x := by
    apply congrArg f
    funext i
    simp
  simpa only [W,hF,Equiv.symm_symm,Equiv.symm_apply_apply] using HB

end Green17
end

-- Green17/ActualTerminalDichotomy.lean
section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

theorem successful_terminal_improvement {I S : Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ ρ a s B : ℝ) (N t : ℕ)
    (hw : ∀ i x, 0 < w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hγa : γ ≤ a) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hρ₂ : ρ^2 = a/2) (hcut : √γ ≤ ((ρ/1000)^2/48)*ρ)
    (ha : 0 < a) (has : a ≤ s) (hband : s < 98/100)
    (hsc : s ≤ normalizedSwap w f)
    (heboost : 1/C ≤ a*((ρ/1000)^2/6)/16) (hesmall : 1/C ≤ 1/1000)
    (hE : wordL2Energy w f = 1) (hB : 0 ≤ B) (hbound : ∀ x, ‖f x‖ ≤ B)
    (htN : t ≤ N) (hN : 2 ≤ (N:ℝ)*(γ^2/4))
    (color : I → Bool) (steps : Fin t → HalfAction I S)
    (hsteps : isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t
      (initial color) steps) :
    let z := actionWalk (next w f C γ hw) t (initial color) steps
    let κ := (γ^2/8)/(C+γ^2/4+1)
    let v := z.weights w
    let g := z.target f
    let E := wordL2Energy v g
    let k := (√E)⁻¹
    let M := B / √(κ^N)
    let l := √((ρ/1000)^2*ρ^4/10)
    let M' := 2*M + (M/l + N*M/ρ)
    let d₀ := min (1/2) (min l (ρ/√(N:ℝ)))
    let Q := (s+1/C)^2
    let F := fun x => (k:ℂ)*g x
    κ^N ≤ E ∧ 0 < E ∧ 0 < d₀ ∧
    wordL2Energy v F = 1 ∧ (∀ x, ‖F x‖ ≤ M') ∧
    (s+1/C ≤ normalizedSwap v g ∨
      HasBoostedFactor (maskWeight z.split v) (fun (i : {i // i ∉ z.split}) => v i.val)
        (fun y x => F ((maskWords z.split).symm (y,x))) Q M' d₀ ∨
      HasBoostedFactor (outsideWeight z.split v) (fun (i : ↥z.split) => v i.val)
        (fun x y => F ((maskWords z.split).symm (y,x))) Q M' d₀) := by
  classical
  dsimp only
  let z := actionWalk (next w f C γ hw) t (initial color) steps
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let v := z.weights w
  let g := z.target f
  let E := wordL2Energy v g
  let k := (√E)⁻¹
  let M := B / √(κ^N)
  let l := √((ρ/1000)^2*ρ^4/10)
  let M' := 2*M + (M/l + N*M/ρ)
  let d₀ := min (1/2) (min l (ρ/√(N:ℝ)))
  let F := fun x => (k:ℂ)*g x
  let Q := (s+1/C)^2
  let T := normalizedSwap v g
  let ξ := (ρ/1000)^2/6
  have hv i x : 0 ≤ v i x := (hw i.val x).le
  have hv1 i : ∑ x, v i x = 1 := hw1 i.val
  have hEp0 : 0 < wordL2Energy w f := by rw [hE]; norm_num
  have ⟨_,ht,hcert,hfloor,hEp,hscore,hstop⟩ :=
    successful_terminal_scores w f C γ N t hw hC hγ hEp0 htN hN (hγa.trans (has.trans hsc))
      color steps hsteps
  rw [hE,mul_one] at hfloor
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hM : 0 ≤ M := div_nonneg hB (Real.sqrt_nonneg _)
  have hl : 0 < l := by dsimp [l]; positivity
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast ht.trans_le htN
  have hd₀ : 0 < d₀ := by dsimp [d₀]; exact lt_min (by norm_num) (lt_min hl (by positivity))
  have hleM : M ≤ M' := by
    dsimp [M']
    linarith [div_nonneg hM hl.le, div_nonneg (mul_nonneg hNpos.le hM) hρ.le]
  have hgB (x : HalfActive z.memory → S) : ‖g x‖ ≤ B := hbound _
  have hmb (x : HalfActive z.memory → S) : ‖g x‖ ≤ M * √E := by
    have hroot : √(κ^N) ≤ √E := Real.sqrt_le_sqrt hfloor
    have hpos : 0 < √(κ^N) := Real.sqrt_pos.mpr (pow_pos hκ _)
    have heq : M*√(κ^N) = B := div_mul_cancel₀ _ hpos.ne'
    exact (hgB x).trans (heq ▸ mul_le_mul_of_nonneg_left hroot hM)
  have hFunit : wordL2Energy v F = 1 := (normalizedSwap_scale_unit v g hv hEp).1
  have hFB (x : HalfActive z.memory → S) : ‖F x‖ ≤ M' := by
    have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr hEp)
    change ‖(k:ℂ)*g x‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    refine ((mul_le_mul_of_nonneg_left (hmb x) hk.le).trans_eq ?_).trans hleM
    change (√E)⁻¹*(M*√E) = M
    calc
      _ = M*((√E)⁻¹*√E) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hEp).ne',mul_one]
  refine ⟨hfloor,hEp,hd₀,hFunit,hFB,?_⟩
  by_cases hraw : s+1/C ≤ T
  · exact Or.inl hraw
  right
  have hres : √(wordSwapEnergy v (g-z.approx) (g-z.approx)) ≤ γ*E := by
    rcases hstop with h | h
    · exact (hraw ((add_le_add hsc (le_refl (1/C))).trans h.2)).elim
    · exact h.2.le
  have hlow : s-1/C ≤ T := (sub_le_sub_right hsc _).trans hscore
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξ₁ : ξ ≤ 1 := by
    dsimp [ξ]
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ) ≤ 1000)) 2
    norm_num at H ⊢
    linarith
  have he : 0 ≤ 1/C := one_div_nonneg.mpr hC.le
  have hhalf : ρ^2 ≤ T := by
    rw [hρ₂]
    have H := mul_le_mul_of_nonneg_left hξ₁ ha.le
    change 1/C ≤ a*ξ/16 at heboost
    linarith
  have hQ : ρ^4 ≤ T^2 := by
    rw [show ρ^4 = (ρ^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hhalf 2
  have hQ₁ : T^2 ≤ (981:ℝ)/1000 := by
    have ht0 : 0 ≤ T := normalizedSwap_nonneg v g hv
    have hlt : T ≤ (981:ℝ)/1000 := by linarith [lt_of_not_ge hraw]
    have H := pow_le_pow_left₀ ht0 hlt 2
    exact H.trans (by norm_num)
  have hboost := certified_terminal_boost z.split v g z.approx t ρ M γ hv hv1 hρ hρ₁
    hM hγ.le hEp hcert hQ hQ₁ hres hcut hmb
  have hMt : 2*M + (M/l+t*M/ρ) ≤ M' := by
    dsimp [M']
    have htn : (t:ℝ) ≤ N := by exact_mod_cast htN
    exact add_le_add le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htn hM) hρ.le))
  have hdt : d₀ ≤ min (1/2) (min l (ρ/√(t:ℝ))) := by
    have htpos : 0 < (t:ℝ) := by exact_mod_cast ht
    have htn : (t:ℝ) ≤ N := by exact_mod_cast htN
    exact min_le_min le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_left hρ.le (Real.sqrt_pos.mpr htpos) (Real.sqrt_le_sqrt htn)))
  have hm (y : ℝ) (hy : 0 ≤ y) (hh : (1+ξ)*T^2 ≤ y^2) : Q ≤ y^2 := by
    have hy' := normalized_score_uniform_boost ha has hξ hξ₁ he heboost hlow hy hh
    exact pow_le_pow_left₀ (by linarith) hy' 2
  rcases hboost with ⟨P,H,d,hP,hH,hS,hHm,hd,hp,hh⟩ | ⟨P,H,d,hP,hH,hS,hHm,hd,hp,hh⟩
  · left
    refine ⟨P,H,d,hP,hH,?_,fun x => (hHm x).trans hMt,hdt.trans hd,hp,hh⟩
    let W := fun (i : {i // i ∉ z.split}) => v i.val
    have hnon := wordSwapEnergy_nonneg W H H (fun i x => hv i.val x)
    rw [← Real.sq_sqrt hnon]
    exact hm _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hnon]; exact hS)
  · right
    refine ⟨P,H,d,hP,hH,?_,fun x => (hHm x).trans hMt,hdt.trans hd,hp,hh⟩
    let W := fun (i : ↥z.split) => v i.val
    have hnon := wordSwapEnergy_nonneg W H H (fun i x => hv i.val x)
    rw [← Real.sq_sqrt hnon]
    exact hm _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hnon]; exact hS)

end HalfSwapState
end Green17
end

-- Green17/SwapInverseBase.lean
section
open scoped BigOperators
namespace Green17

theorem bernoulliMaskOverlapSq_one {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) :
    bernoulliMaskOverlapSq 1 w f = wordProductOverlapSq w f := by
  classical
  let b₀ : I → Bool := fun _ => true
  unfold bernoulliMaskOverlapSq
  rw [Finset.sum_eq_single b₀]
  · have hprod : (∏ i, if b₀ i then (1:ℝ) else 1-1) = 1 := by simp [b₀]
    rw [hprod,one_mul]
    unfold maskExpectedOverlapSq
    let u : Unique ({i : I // ¬b₀ i = true} → S) :=
      ⟨⟨fun i => (i.property rfl).elim⟩,fun z => funext fun i => (i.property rfl).elim⟩
    letI := u
    rw [Fintype.sum_unique]
    have hw : (∏ i : {i : I // ¬b₀ i = true}, w i.val ((default : _ → S) i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact False.elim (i.property rfl)
    rw [hw,one_mul]
    let e : I ≃ {i : I // b₀ i = true} :=
      ⟨fun i => ⟨i,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    exact wordProductOverlapSq_reindex e w f
  · intro b _ hb
    have h : ∃ i, b i = false := by
      by_contra! h'
      apply hb
      funext i
      cases hi : b i
      · exact (h' i hi).elim
      · rfl
    obtain ⟨i,hi⟩ := h
    have hprod : (∏ j, if b j then (1:ℝ) else 1-1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod,zero_mul]
  · simp

theorem wordProductOverlapSq_of_overlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hw : ∀ i x, 0 ≤ w i x) (h : hasWordProductOverlap w f d) :
    d^2 ≤ wordProductOverlapSq w f := by
  obtain ⟨p,hp,hp'⟩ := h
  exact (pow_le_pow_left₀ hd hp' 2).trans (wordProductOverlapSq_test_le w f hw p hp)

 
def SwapBandInverse (q₀ : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ p L : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 < L ∧
    ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S]
      (w : I → S → ℝ) (f : (I → S) → ℂ),
      (∀ i x, 0 < w i x) → (∀ i, ∑ x, w i x = 1) →
      (∀ x, ‖f x‖ ≤ B) → wordL2Energy w f = 1 →
      q₀ ≤ HalfSwapState.normalizedSwap w f →
      L ≤ bernoulliMaskOverlapSq p w f

theorem SwapBandInverse_near_base {q₀ : ℝ} (hq₀ : (98:ℝ)/100 ≤ q₀) :
    SwapBandInverse q₀ := by
  intro B _
  refine ⟨1, (9/10)^2, by norm_num,le_rfl,by norm_num,?_⟩
  intro I S _ _ _ w f hw _ _ he hq
  have hsq : (19:ℝ)/20 ≤ wordSwapEnergy w f f := by
    unfold HalfSwapState.normalizedSwap at hq
    rw [he,div_one] at hq
    have h := hq₀.trans hq
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 98/100) h 2
    rw [Real.sq_sqrt (wordSwapEnergy_nonneg w f f (fun i x => (hw i x).le))] at h2
    norm_num at h2
    exact (by norm_num : (19:ℝ)/20 ≤ 2401/2500).trans h2
  have hA := nearMaximalSwap_inverse_any w f hw he.le hsq
  have hB := hasWordProductOverlap_mono w f (show (9:ℝ)/10 ≤
    1-2*(1-wordSwapEnergy w f f) from by linarith) hA
  rw [bernoulliMaskOverlapSq_one]
  exact wordProductOverlapSq_of_overlap w f _ (by norm_num) (fun i x => (hw i x).le) hB

end Green17
end
