import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Interface
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

/- SPDX-License-Identifier: Apache-2.0
The Mertens limit and half-open interval comparison are adapted from the
Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold.OccHarmonic.
Here every prime is included, even if it divides the ambient integer.
An equal subdivision bounds the first moment by the right endpoint sum.
-/
noncomputable section
namespace L4Edge
open Finset Filter ChenMertens
open scoped Topology

def band (N : ℕ) (a b : ℝ) :=
  (Finset.range N).filter fun q => q.Prime ∧ a ≤ expo N q ∧ expo N q < b

private theorem lower_sum_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => primeRecipSumLt ((N:ℝ)^a) -
      (Real.log (Real.log N) + mertensM))
      atTop (𝓝 (Real.log a)) := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (tendsto_const_nhds (x:=mertensC + 1)).div_atTop
    (Real.tendsto_log_atTop.comp ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually_ge_atTop 2,eventually_gt_atTop 1] with N hn hN
  have h : 1 < (N:ℝ) := by exact_mod_cast hN
  have he := mertens_reciprocal_sum_lt (x:=(N:ℝ)^a) hn
  rw [Real.log_rpow (by linarith : 0 < (N:ℝ)),
    Real.log_mul ha.ne' (Real.log_pos h).ne'] at he
  rw [Real.norm_eq_abs,sub_sub,add_comm _ (Real.log a),← add_assoc]
  simp only [Function.comp_apply,Real.log_rpow (by linarith : 0 < (N:ℝ))]
  exact he

private theorem interval_le {N : ℕ} {a b : ℝ} (hN : 1 < N) (hab : a < b) :
    (∑ q ∈ band N a b, 1 / (q:ℝ)) ≤
      primeRecipSumLt ((N:ℝ)^b) - primeRecipSumLt ((N:ℝ)^a) := by
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have h₀ : (0:ℝ) < N := zero_lt_one.trans h₁
  let S (t : ℝ) : Finset ℕ := (range ⌈(N:ℝ)^t⌉₊).filter Nat.Prime
  have hm {p : ℕ} {t : ℝ} : p ∈ S t ↔ (p:ℝ) < (N:ℝ)^t ∧ p.Prime := by
    simp only [S, mem_filter, mem_range, Nat.lt_ceil]
  have hsub : S a ⊆ S b := fun _ hp =>
    hm.mpr ⟨(hm.mp hp).1.trans_le (Real.rpow_le_rpow_of_exponent_le h₁.le hab.le),
      (hm.mp hp).2⟩
  have hband : band N a b ⊆ S b \ S a := by
    intro p hp
    obtain ⟨_,hprime,hl,hr⟩ := mem_filter.mp hp
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hprime.pos
    unfold expo at hl hr
    have hlow : (N:ℝ)^a ≤ p := by
      rw [← Real.log_le_log_iff (by positivity) hp₀, Real.log_rpow h₀]
      exact (le_div_iff₀ (Real.log_pos h₁)).mp hl
    have hupp : (p:ℝ) < (N:ℝ)^b := by
      rw [← Real.log_lt_log_iff hp₀ (by positivity), Real.log_rpow h₀]
      exact (div_lt_iff₀ (Real.log_pos h₁)).mp hr
    exact mem_sdiff.mpr ⟨hm.mpr ⟨hupp,hprime⟩,fun h => hlow.not_gt (hm.mp h).1⟩
  change _ ≤ (∑ p ∈ S b, 1 / (p:ℝ)) - (∑ p ∈ S a, 1 / (p:ℝ))
  rw [← sum_sdiff_eq_sub hsub]
  exact sum_le_sum_of_subset_of_nonneg hband (fun _ _ _ => by positivity)

theorem recip {a b e : ℝ} (ha : 0 < a) (hab : a < b) (_hb : b ≤ 1) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ band N a b, 1 / (q:ℝ)) ≤ (b-a)/a + e := by
  have hpos := ha.trans hab
  have hlog : Real.log b - Real.log a < (b-a) / a + e := by
    rw [← Real.log_div hpos.ne' ha.ne', sub_div, div_self ha.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hpos ha)).trans_lt (lt_add_of_pos_right _ he)
  have ht := (lower_sum_limit hpos).sub (lower_sum_limit ha)
  filter_upwards [ht.eventually_le_const hlog, eventually_gt_atTop 1] with N h hN
  exact (interval_le hN hab).trans (by simpa only [sub_sub_sub_cancel_right] using h)

private theorem sum_split {a b c : ℝ} (N : ℕ) (f : ℕ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ q ∈ band N a c, f q) =
      (∑ q ∈ band N a b, f q) + ∑ q ∈ band N b c, f q := by
  have hu : band N a c = band N a b ∪ band N b c := by
    ext q
    simp only [band,mem_filter,mem_union]
    constructor
    · rintro ⟨h,hq,h₁,h₂⟩
      rcases lt_or_ge (expo N q) b with hl|hr
      · exact .inl ⟨h,hq,h₁,hl⟩
      · exact .inr ⟨h,hq,hr,h₂⟩
    · rintro (⟨h,hq,h₁,h₂⟩|⟨h,hq,h₁,h₂⟩)
      · exact ⟨h,hq,h₁,h₂.trans_le hbc⟩
      · exact ⟨h,hq,hab.trans h₁,h₂⟩
  have hd : Disjoint (band N a b) (band N b c) := by
    refine disjoint_left.mpr fun q h k => ?_
    exact (mem_filter.mp h).2.2.2.not_ge (mem_filter.mp k).2.2.1
  rw [hu,sum_union hd]

private theorem staircase {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (j : ℕ)
    (hb : a + (j:ℝ)*d ≤ 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ band N a (a + (j:ℝ)*d), (expo N q-a)/(q:ℝ)) ≤
      (j:ℝ)*((j:ℝ)+1)/2 * d * (d/a) + e := by
  induction j generalizing e with
  | zero =>
    refine Eventually.of_forall fun N => ?_
    have h : band N a a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      exact (mem_filter.mp hq).2.2.2.not_ge (mem_filter.mp hq).2.2.1
    simpa [h] using he.le
  | succ j ih =>
    rw [Nat.cast_succ] at hb ⊢
    have hja : a ≤ a + (j:ℝ)*d := le_add_of_nonneg_right (by positivity)
    have hj : a + (j:ℝ)*d < a + ((j:ℝ)+1)*d := by linarith
    have hd' : 0 < ((j:ℝ)+1)*d := by positivity
    have hu := recip (ha.trans_le hja) hj hb (show 0 < e/2 / (((j:ℝ)+1)*d) by positivity)
    filter_upwards [ih (hj.le.trans hb) (half_pos he),hu] with N hi h
    rw [sum_split N (fun q => (expo N q-a)/(q:ℝ)) hja hj.le]
    refine le_trans (b := (j:ℝ)*((j:ℝ)+1)/2 * d * (d/a) + e/2 +
      ((((j:ℝ)+1)*d) * (d/a) + e/2)) (add_le_add hi ?_) ?_
    swap
    · linarith
    calc
      _ ≤ ((j:ℝ)+1)*d * ∑ q ∈ band N (a+(j:ℝ)*d) (a+((j:ℝ)+1)*d), 1/(q:ℝ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro q hq
        rw [← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (by linarith only [(mem_filter.mp hq).2.2.2])
          (Nat.cast_nonneg q)
      _ ≤ ((j:ℝ)+1)*d * (d/a + e/2 / (((j:ℝ)+1)*d)) := by
        apply mul_le_mul_of_nonneg_left _ hd'.le
        refine h.trans (add_le_add_left ?_ _)
        rw [show a + ((j:ℝ)+1)*d - (a + (j:ℝ)*d) = d by ring]
        exact div_le_div_of_nonneg_left hd.le ha hja
      _ = _ := by rw [mul_add,mul_div_cancel₀ _ hd'.ne']

theorem weighted {m e : ℝ} (hm : 1/3 < m) (hm' : m ≤ 0.361) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ band N (pivot m) m, rate m (expo N q) / (q:ℝ)) ≤
        4 * span m / (9 * pivot m) + e := by
  have hs : 0 < span m := by unfold span delta; linarith
  have hp : 0 < pivot m := by unfold pivot span delta; linarith
  have hf : 0 < 4 * span m / (9 * pivot m) := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (4 * span m / (9 * pivot m) / (e/2))
  have hj' : (0:ℝ) < j := lt_trans (by positivity) hj
  let d := (2*span m/3)/(j:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hend : pivot m + (j:ℝ)*d = m := by
    rw [show (j:ℝ)*d = 2*span m/3 from mul_div_cancel₀ _ hj'.ne', pivot]
    ring
  have hu := staircase hp hd j (by rw [hend];linarith) (show 0 < e*span m/4 by positivity)
  rw [hend] at hu
  have rem : 4 * span m / (9 * pivot m) / (j:ℝ) < e/2 := by
    rw [div_lt_iff₀ hj',mul_comm (e/2)]
    exact (div_lt_iff₀ (half_pos he)).mp hj
  filter_upwards [hu] with N h
  calc
    _ = (2/span m) * ∑ q ∈ band N (pivot m) m, (expo N q-pivot m)/(q:ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have hq' := (mem_filter.mp hq).2.2.1
      rw [rate,max_eq_right (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hq')) hs.le)]
      ring
    _ ≤ (2/span m) * ((j:ℝ)*((j:ℝ)+1)/2 * d * (d / pivot m) + e*span m/4) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4 * span m / (9 * pivot m) + 4 * span m / (9 * pivot m) / (j:ℝ) + e/2 := by
      unfold d
      field_simp
      ring
    _ ≤ _ := by linarith

end L4Edge
end
