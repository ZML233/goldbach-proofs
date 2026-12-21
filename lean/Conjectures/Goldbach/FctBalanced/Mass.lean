import Conjectures.Goldbach.FctBalanced.Pay

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Quadratic
open NumberField OAI.NumberTheory.Beal.Cyclic
variable {K : Type} [Field K] [NumberField K]

structure ReadyGP (y : Fin 2 → K) : Prop where
  cube : ∃ w : K, Shape.hex.Root w
  two : ∃ a : K, a^2 = 2
  split : ∀ [IsGalois ℚ K], Nonempty (Split (y 1 / y 0))

end OrderTriple.Quadratic

namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
variable {K : Type} [Field K] [NumberField K]

lemma penalty_nonnegGP (A : Flag) : 0 ≤ Shape.square.penalty A := by
  rw [Shape.penalty_eq,Shape.Q_alpha]
  apply div_nonneg _ (by norm_num)
  apply log_nonneg
  rw [one_le_div Shape.square.D_pos]
  have hq : (0:ℤ) < (A.α 0)^2 + (A.α 1)^2 := by
    by_cases h : A.α 0 = 0
    · have h₁ : A.α 1 ≠ 0 := by
        intro hh
        exact A.α_ne_zero (R:=ℤ) (by ext i; fin_cases i <;> simp [h,hh])
      rw [h]; simpa using sq_pos_of_ne_zero h₁
    nlinarith [sq_pos_of_ne_zero h,sq_nonneg (A.α 1)]
  have h₁ : (1:ℝ) ≤ (A.α 0:ℝ)^2 + (A.α 1:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (A.α 0)^2 + (A.α 1)^2 by omega)
  have h₂ := Shape.square.D_sq
  norm_num [Shape.e] at h₂ ⊢
  nlinarith

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K} {w r : ℝ} {A : Flag}

lemma aligned_eqGP {A A' : Flag} (h : Aligned A A') (y : Fin 2 → K) (v : FinPlace K) :
    depth A y v = depth A' y v ∧ Shape.square.penalty A = Shape.square.penalty A' := by
  rcases h with h|h
  · simp only [depth,Flag.cross,Shape.penalty,h,and_self]
  have he : A.cross y = -(A'.cross y) := by
    simp only [Flag.cross,h,Pi.neg_apply,Int.cast_neg]
    ring
  rw [depth,depth,he,v.abv.map_neg]
  exact ⟨rfl,by simp [Shape.penalty,h]⟩

def AcceptGP (k : Cover) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayGP F (v.embedding (A.slope y)) k w
      ((r + contactGP k v.resPrime/2)/lp v + Shape.square.penalty A*w)

lemma val_slopeGP (hn : A.cross y ≠ 0) (hh : AcceptGP k y v w r A) :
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

lemma local_capsGP (hn : A.cross y ≠ 0) (h : AcceptGP k y v w r A) :
    r ≤ contactGP k v.resPrime/2 + Column.BGP k/2*(w*lp v) - Shape.square.penalty A*(w*lp v) ∧
    r ≤ contactGP k v.resPrime/2 + RGP k*depth A y v - Column.BGP k/2*(w*lp v) -
      Shape.square.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slopeGP hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelopeGP hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contactGP k v.resPrime = lp v*scalarGP k v.resPrime := contact_eqGP k _
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (RGP k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end

noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonnegGP (k : Cover) : 0 ≤ BGP k := by
  rw [BGP]
  exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))

lemma scalar_boundGP (k : Cover) : CGP k - BGP k*RGP k ≤ archGP k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [C_val,R_val,BGP,arch_val]
  linarith only [hΓ,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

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
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K}

def BalancedGP (k : Cover) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < RGP k

lemma column_boundGP (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : AcceptGP k y v (w v) r (f v)) :
    r ≤ contactGP k v.resPrime/2 + RGP k*depth A y v -
      (Column.BGP k/2+Shape.square.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_capsGP (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eqGP h y v).1,(aligned_eqGP h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_posGP k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonnegGP A) hw, mul_nonneg (penalty_nonnegGP (f v)) hw]

lemma unbalancedGP (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, AcceptGP k y v (w v) (r v) (f v))
    (hu : ¬BalancedGP k f w) : T ≤ RGP k * (ht .square y/2) + archGP k/2 := by
  unfold BalancedGP at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .square A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contactGP K k).div 2).add (hD.mul (RGP k))).sub
    (hx.mul (Column.BGP k/2 + Shape.square.penalty A))) (fun v => column_boundGP A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_posGP k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonnegGP k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonnegGP A))
  linarith only [scalar_boundGP k,hs,hm,hp]

end OrderTriple.Mass
end
