import Conjectures.Goldbach.FcxSquareSmall.Profile

/-
SPDX-License-Identifier: Apache-2.0
Local quotes and stability for the isolated interval.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include FourthRoots, Stability.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {k : CoverIso}

def QuoteIso (k : CoverIso) (y : Fin 2 → K) (v : FinPlace K) (r : ℝ) : Prop :=
  ∃ (F : Flag) (c d : ℝ), 0 ≤ c ∧ d ≤ c ∧ F.pivot y ≠ 0 ∧
    JBound (v.embedding (F.slope y)) c d ∧
    OfferIso (Shape.hex.penalty F) c d k v.resPrime.val (r/lp v)

lemma ae_freeIso (k : CoverIso) {y : Fin 2 → K} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, QuoteIso k y v 0 := by
  let F := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (F.slope y)] with v hv
  refine ⟨F,0,0,le_rfl,le_rfl,?_,hv,?_⟩
  · simpa [F,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [zero_div]
  exact OfferIso.trivial _ _ _

namespace Height
open Shape
variable {a b w z : K}
lemma quote_adjIso (v : FinPlace K) (hz : z^3 = a/b) {d : ℝ}
    (hl : LocalIso k (v.embedding w) (v.embedding a) (v.embedding b) d) :
    QuoteIso k (hex.row w z) v (d * lp v - adj w z a b v) := by
  obtain ⟨F,c,t,r,hc,ht,hne,hj,ho,hr⟩ :=
    hl (v.embedding z) (by rw [← map_pow,hz,map_div₀])
  have he : (fun j => v.embedding (hex.row w z j)) = hex.row (v.embedding w) (v.embedding z) :=
    funext (hex.map_row _ _ _)
  refine ⟨F,c,t,hc,ht,?_,?_,ho.mono ?_⟩
  · rw [← he,← Flag.map_pivot] at hne
    exact (map_ne_zero _).mp hne
  · rwa [Flag.map_slope,he]
  rw [adj,corr,sub_div,add_div, mul_div_cancel_right₀ _ (lp_pos v).ne',
    mul_div_cancel_right₀ _ (lp_pos v).ne']
  unfold lp
  linarith only [hr]

end Height
end OrderTriple
end

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column

variable {E : Type} [Field E] [NumberField E] {k : CoverIso}

def ReadIso (k : CoverIso) (y : Fin 2 → E) (v : FinPlace E) (w r : ℝ) : Prop :=
  ∃ A : Flag, 0 ≤ w ∧ A.pivot y ≠ 0 ∧
    VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayIso F (v.embedding (A.slope y)) k w
      ((r + contactIso k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

end OrderTriple
end

noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : CoverIso} {v : FinPlace K} {w r : ℝ} {A : Flag}

def AcceptIso (k : CoverIso) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayIso F (v.embedding (A.slope y)) k w
      ((r + contactIso k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

lemma val_slopeIso (hn : A.cross y ≠ 0) (hh : AcceptIso k y v w r A) :
    VExact v.resPrime.val (v.embedding (A.slope y)) (depth A y v/lp v) := by
  obtain ⟨_,hp,hv,_⟩ := hh
  have he : ‖v.embedding (A.slope y)‖ ≤ 1 := by simpa [VBound] using hv
  rw [v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos hp),one_mul] at he
  have hn' : v.embedding (A.slope y) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hn hp)
  have hl : -log ‖v.embedding (A.slope y)‖ = depth A y v := by
    rw [depth,delta,v.norm_embedding,Flag.slope,map_div₀,log_div (v.abv.pos hn).ne'
      (v.abv.pos hp).ne',A.max_abv_eq,max_eq_left he]
    ring
  rw [← hl]
  exact VExact.of_log hn'

lemma local_capsIso (hn : A.cross y ≠ 0) (h : AcceptIso k y v w r A) :
    r ≤ contactIso k v.resPrime/2 + Column.BIso k/2*(w*lp v) - Shape.hex.penalty A*(w*lp v) ∧
    r ≤ contactIso k v.resPrime/2 + RIso k*depth A y v - Column.BIso k/2*(w*lp v) -
      Shape.hex.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slopeIso hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelopeIso hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contactIso k v.resPrime = lp v*scalarIso k v.resPrime := by
    rw [contactIso_zero,scalarIso,mul_zero]
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (RIso k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonnegIso (k : CoverIso) : 0 ≤ BIso k :=
  mul_nonneg (by norm_num) (log_nonneg (by norm_num))

lemma scalar_boundIso (k : CoverIso) : CIso k - BIso k*RIso k ≤ archIso k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [archIso_eq,CIso,BIso,RIso]
  linarith only [hΓ,log_two_gt_d9,log_three_lt_d9]

end OrderTriple.Mass
end

noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Energy Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : CoverIso} {v : FinPlace K}

def BalancedIso (k : CoverIso) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < RIso k

lemma column_boundIso (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : AcceptIso k y v (w v) r (f v)) :
    r ≤ contactIso k v.resPrime/2 + RIso k*depth A y v -
      (Column.BIso k/2+Shape.hex.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_capsIso (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eq h y v).1,(aligned_eq h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_posIso k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonneg A) hw, mul_nonneg (penalty_nonneg (f v)) hw]

lemma unbalancedIso (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, AcceptIso k y v (w v) (r v) (f v))
    (hu : ¬BalancedIso k f w) : T ≤ RIso k * (ht .hex y/2) + archIso k/2 := by
  unfold BalancedIso at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .hex A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contactIso K k).div 2).add (hD.mul (RIso k))).sub
    (hx.mul (Column.BIso k/2 + Shape.hex.penalty A))) (fun v => column_boundIso A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_posIso k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonnegIso k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonneg A))
  linarith only [scalar_boundIso k,hs,hm,hp]

end OrderTriple.Mass
end
