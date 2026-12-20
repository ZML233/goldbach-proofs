import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.PairAP

open private ωS_bounds ωS_mono from Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

abbrev Ind := ℕ ⊕ (ℕ × ℕ)

structure Frame (W d lo hi : ℕ) (r : Bool) (x Y U : ℝ) : Prop where
  hw : 2 ≤ W
  hd : d % W = res W r
  hd2 : d.Coprime 2
  hl : 2 ≤ lo
  hlh : lo ≤ hi
  hy : (hi:ℝ) ≤ Y
  hx : 3 ≤ x
  hu : 1 ≤ U
  huy : U ≤ Y
  rows : ∀ q : ℕ, lo < q → q ≤ hi → Y ≤ (d:ℝ)*q-2 ∧ (d:ℝ)*q+2 ≤ x

variable {W d lo hi M : ℕ} {r : Bool} {x Y U : ℝ} {i : Ind} {N : ℤ}

lemma Frame.pos (F : Frame W d lo hi r x Y U) : 0 < Y := by
  linarith [F.hu,F.huy]

lemma Frame.cast (F : Frame W d lo hi r x Y U) (hN : N = -2 ∨ N = 2)
    (q : ℕ) (hl : lo < q) (hh : q ≤ hi) :
    (nq N d q : ℤ) = (d:ℤ)*q+N := by
  apply Int.toNat_of_nonneg
  have hr : 0 ≤ (d:ℝ)*q+(N:ℝ) := by
    rcases hN with h|h <;> rw [h] <;> push_cast <;> linarith [(F.rows q hl hh).1,F.pos]
  exact_mod_cast hr

lemma Frame.real (F : Frame W d lo hi r x Y U) (hN : N = -2 ∨ N = 2)
    {q : ℕ} (hl : lo < q) (hh : q ≤ hi) :
    (nq N d q:ℝ) = (d:ℝ)*q+N := by
  exact_mod_cast F.cast hN q hl hh

lemma Frame.bounds (F : Frame W d lo hi r x Y U) (hN : N = -2 ∨ N = 2)
    {q : ℕ} (hl : lo < q) (hh : q ≤ hi) :
    Y ≤ (nq N d q:ℝ) ∧ (nq N d q:ℝ) ≤ x := by
  rw [F.real hN hl hh]
  rcases hN with h|h <;> rw [h] <;> push_cast <;> constructor <;> linarith [F.rows q hl hh]

lemma Frame.weights (F : Frame W d lo hi r x Y U) (hN : N = -2 ∨ N = 2)
    (hi' : i ∈ I12 U) (q : ℕ) (hl : lo < q) (hh : q ≤ hi) :
    0 ≤ ωS i (nq N d q) ∧ ωS i (nq N d q) ≤ Real.log x :=
  ωS_bounds U x F.hx F.hu hi' (F.huy.trans (F.bounds hN hl hh).1) (F.bounds hN hl hh).2

lemma Frame.mono (F : Frame W d lo hi r x Y U)
    (hi' : i ∈ I12 U) (q : ℕ) (hl : lo < q) (hh : q < hi) :
    ωS i (nq (-2) d q) ≤ ωS i (nq (-2) d (q+1)) := by
  apply ωS_mono U F.hu hi' (F.huy.trans (F.bounds (Or.inl rfl) hl hh.le).1)
  apply Int.toNat_le_toNat
  push_cast
  linarith [Int.natCast_nonneg d]

lemma log_step {a b : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : b = a+4) :
    |Real.log a - Real.log b| ≤ 4/Y := by
  have hp := hY.trans_le ha
  have hb0 : 0 < b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hb0 hp)
  rw [Real.log_div hb0.ne' hp.ne'] at h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp (by linarith)))]
  refine h.trans ?_
  rw [hb]
  field_simp
  linarith

lemma Frame.gap (F : Frame W d lo hi r x Y U)
    (i : Ind) {q : ℕ} (hl : lo < q) (hh : q ≤ hi) :
    |ωS i (nq (-2) d q) - ωS i (nq 2 d q)| ≤ 4/Y := by
  cases i with
  | inl t =>
    simp only [ωS,Sum.elim_inl,sub_sub_sub_cancel_right]
    apply log_step F.pos (F.bounds (Or.inl rfl) hl hh).1
    rw [F.real (Or.inr rfl) hl hh,F.real (Or.inl rfl) hl hh]
    push_cast
    ring
  | inr p =>
    have := F.pos
    simp only [ωS,Sum.elim_inr,sub_self,abs_zero]
    positivity

def row (W d lo hi M : ℕ) (s : Bool) (N : ℤ) (i : Ind) : ℝ :=
  ∑ q ∈ qBand W s lo hi, if M ∣ nq N d q then ωS i (nq N d q) else 0

lemma Frame.rep (F : Frame W d lo hi r x Y U) (i : Ind) (M : ℕ) :
    |(∑ q ∈ qBand W (!r) lo hi, if M ∣ nq 2 d q then ωS i (nq (-2) d q) else 0)
      - row W d lo hi M (!r) 2 i| ≤ 4 := by
  rw [row,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _q ∈ qBand W (!r) lo hi, 4/Y)
  · apply sum_le_sum
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    by_cases hh : M ∣ nq 2 d q
    · simp only [hh,ite_true]
      exact F.gap i h₁ h₂
    · have := F.pos
      simp only [hh,ite_false,sub_self,abs_zero]
      positivity
  · have hcard : (qBand W (!r) lo hi).card ≤ hi := by
      unfold qBand
      refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
      rw [Nat.card_Ioc]
      omega
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ F.pos]
    have h : ((qBand W (!r) lo hi).card:ℝ) ≤ Y := (by exact_mod_cast hcard : _ ≤ (hi:ℝ)).trans F.hy
    linarith

lemma pair_point (F : Frame W d lo hi r x Y U) (hM : 1 ≤ M) (hd : d.Coprime M)
    (hN : (2:ℤ).gcd M = 1) (hi' : i ∈ I12 U) :
    |row W d lo hi M r (-2) i - row W d lo hi M (!r) 2 i| ≤
      8 * Real.log x * ChenCore.maxPrimeAPError Y (W*M) + 4 := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith [F.hx])
  by_cases hc : W.Coprime M
  · have hn' : Int.gcd (-2) M = 1 := by simpa using hN
    obtain ⟨c,hc₁,hc₂,Ac⟩ := ap_residue F.hw hM hc r d hd (-2) hn' (F.cast (Or.inl rfl))
    obtain ⟨b,hb₁,hb₂,Ab⟩ := ap_residue F.hw hM hc (!r) d hd 2 hN (F.cast (Or.inr rfl))
    let w : ℕ → ℝ := fun q => ωS i (nq (-2) d q)
    have h := ap_sub F.hlh F.hy hc₁ hc₂ hb₁ hb₂ w hL
      (F.weights (Or.inl rfl) hi') (F.mono hi')
    rw [← Ac w,← Ab w] at h
    refine (abs_sub_le _ _ _).trans (add_le_add h (F.rep i M))
  · have h1 := ap_zero F.hw hc r r d F.hd (-2) (by simp) (F.cast (Or.inl rfl))
    have h2 := ap_zero F.hw hc r (!r) d F.hd 2 (by cases r <;> simp) (F.cast (Or.inr rfl))
    rw [row,row,h1,h2,sub_self,abs_zero]
    have := PrimeBV.maxPrimeAPError_nonneg Y (W*M)
    positivity

end OppositeT75
