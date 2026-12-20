import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq

noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem packing {d k : ℕ} (S : Finset ℕ)
    (hs : ∀ i ∈ S, d ≤ i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j → d ≤ j - i)
    (hk : ∀ i ∈ S, i ≤ k) :
    S.card * d ≤ k := by
  induction S using Finset.induction_on_max generalizing k with
  | empty => simp
  | insert a S ha ih =>
    have hnot : a ∉ S := fun h => (lt_irrefl a) (ha a h)
    have has : d ≤ a := hs a (mem_insert_self _ _)
    have hak : a ≤ k := hk a (mem_insert_self _ _)
    have sub : S ⊆ insert a S := subset_insert _ _
    have bound : S.card * d ≤ a - d := by
      refine ih (fun i hi => hs i (sub hi))
        (fun i hi j hj => hg i (sub hi) j (sub hj)) ?_
      intro i hi
      have hia := ha i hi
      have gap := hg i (sub hi) a (mem_insert_self _ _) hia
      omega
    rw [card_insert_of_notMem hnot, Nat.add_mul, one_mul]
    omega

private theorem smallGap {Y J : ℕ} {t : ℝ} (S : Finset ℕ) (hS : S.Nonempty)
    (hs : ∀ i ∈ S, 0 < i ∧ hit Y J t i) {k : ℕ} (hk : ∀ i ∈ S, i ≤ k) :
    ∃ d : ℕ, 0 < d ∧ S.card * d ≤ k ∧
      ∃ c : ℤ, |d*t - c| ≤ 2 * ((Y:ℝ)^224 / J) := by
  let P := fun n : ℕ => 0 < n ∧ ∃ c : ℤ, |n*t - c| ≤ 2 * ((Y:ℝ)^224 / J)
  have single : ∀ i ∈ S, P i := by
    intro i hi
    obtain ⟨hip, c, hc⟩ := hs i hi
    refine ⟨hip, c, hc.trans ?_⟩
    rw [two_mul]
    exact le_add_of_nonneg_right ((abs_nonneg _).trans hc)
  obtain ⟨a, ha⟩ := hS
  have hex : ∃ n, P n := ⟨a, single a ha⟩
  have hd := Nat.find_spec hex
  refine ⟨Nat.find hex, hd.1, packing S (fun i hi => Nat.find_min' hex (single i hi)) ?_ hk, hd.2⟩
  intro i hi j hj hij
  obtain ⟨_, b, hb⟩ := hs i hi
  obtain ⟨_, c, hc⟩ := hs j hj
  apply Nat.find_min' hex
  refine ⟨Nat.sub_pos_of_lt hij, c - b, ?_⟩
  rw [Nat.cast_sub hij.le, Int.cast_sub, sub_mul, sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add hc hb)

private theorem integralRelation {d k : ℕ} {b c : ℤ} {t ε : ℝ}
    (hk : |k*t - b| ≤ ε) (hd : |d*t - c| ≤ 2 * ε)
    (hsmall : (2 * (k:ℝ) + d) * ε < 1) :
    (k:ℝ) * (d*t - c) = d * (k*t - b) := by
  have hint : |((d:ℤ) * b - k * c : ℤ)| < 1 := by
    have hreal : |(d:ℝ) * b - k * c| < 1 := by
      calc
        _ = |(k:ℝ) * (d*t - c) - d * (k*t - b)| := by
          congr 1
          ring
        _ ≤ |(k:ℝ) * (d*t - c)| + |(d:ℝ) * (k*t - b)| := abs_sub _ _
        _ = (k:ℝ) * |d*t - c| + d * |k*t - b| := by
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        _ ≤ (k:ℝ) * (2 * ε) + d * ε := by gcongr
        _ = (2 * (k:ℝ) + d) * ε := by ring
        _ < 1 := hsmall
    exact_mod_cast hreal
  have hz : (d:ℤ) * b - k * c = 0 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hint
    omega
  have hz' : (d:ℝ) * b - k * c = 0 := by exact_mod_cast hz
  linear_combination hz'

set_option maxRecDepth 8192 in
private theorem smallError {Y H J d k : ℕ} (s : Hsmall Y H J)
    (hdk : d ≤ k) (hk : k ≤ 4*H) :
    (2 * (k:ℝ) + d) * ((Y:ℝ)^224 / J) < 1 := by
  have hsum : 2*k + d ≤ 12*H := by omega
  have hy12 : 12 < Y := lt_of_lt_of_le (by decide : 12 < 10^10) s.1
  have hy : 0 < Y := Nat.zero_lt_of_lt hy12
  have hjp : 0 < J := lt_of_lt_of_le (pow_pos hy 3201) s.2.2.2.1
  have h : (2*k + d) * Y^224 < J := by
    apply lt_of_lt_of_le _ s.2.2.2.1
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (show 1 ≤ Y from hy) (by decide : 1824 ≤ 3201))
    calc
      _ ≤ (12 * H) * Y^224 := Nat.mul_le_mul_right _ hsum
      _ ≤ (12 * Y^1599) * Y^224 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.2.2.1)
      _ < (Y^1 * Y^1599) * Y^224 := by
        rw [pow_one]
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right hy12 (pow_pos hy 1599)) (pow_pos hy 224)
      _ = Y^1824 := by rw [← pow_add, ← pow_add]
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hjp : (0:ℝ) < J), one_mul]
  have cast : (((2*k + d) * Y^224 : ℕ) : ℝ) < J := Nat.cast_lt.mpr h
  push_cast at cast
  exact cast

private theorem manyHitsError {Y H J n : ℕ} (s : Hsmall Y H J)
    (hn : 10 * H < n * Y^224) :
    (Y:ℝ)^224 / J ≤ (n:ℝ) * (1 / (Y:ℝ)^4347) := by
  have hy : 0 < Y := lt_of_lt_of_le (by decide : 0 < 10^10) s.1
  have hjp : 0 < J := lt_of_lt_of_le (pow_pos hy 3201) s.2.2.2.1
  have hn' : H ≤ n * Y^224 := (Nat.le_mul_of_pos_left H (by decide : 0 < 10)).trans hn.le
  have h : Y^224 * Y^4347 ≤ n * J := by
    apply le_of_mul_le_mul_right _ (pow_pos hy 224)
    rw [← pow_add, ← pow_add, mul_right_comm n J]
    apply le_trans _ (Nat.mul_le_mul_right J hn')
    rw [s.2.2.2.2.2]
    exact pow_le_pow_right₀ (show 1 ≤ Y from hy) (by decide)
  have hyp : 0 < (Y:ℝ) := by exact_mod_cast hy
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by exact_mod_cast hjp : (0:ℝ) < J)
    (pow_pos hyp _)]
  exact_mod_cast h

private theorem improveGap {n d k : ℕ} {b c : ℤ} {t ε : ℝ}
    (hd : 0 < d) (hnd : n * d ≤ k)
    (hb : |k*t - b| ≤ ε)
    (heq : (k:ℝ) * (d*t - c) = d * (k*t - b)) :
    (n:ℝ) * |d*t - c| ≤ ε := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ) < d)
  calc
    _ = ((n:ℝ) * d) * |d*t - c| := by rw [← mul_assoc, mul_comm (d:ℝ)]
    _ ≤ (k:ℝ) * |d*t - c| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnd) (abs_nonneg _)
    _ = (d:ℝ) * |k*t - b| := by
      have h := congrArg abs heq
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h
      exact h
    _ ≤ (d:ℝ) * ε := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
theorem fewHits {Y H J : ℕ} (s : Hsmall Y H J) {t : ℝ} (hm : ¬ major Y t) :
    ((Icc 1 (4*H)).filter (hit Y J t)).card * Y^224 ≤ 10*H := by
  let S := (Icc 1 (4*H)).filter (hit Y J t)
  change S.card * Y^224 ≤ 10*H
  by_contra! hmany
  have hn : 0 < S.card := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hmany)
  have hS : S.Nonempty := card_pos.mp hn
  let k := S.max' hS
  have hkm : k ∈ S := max'_mem S hS
  have hk : k ≤ 4*H := (mem_Icc.mp (mem_filter.mp hkm).1).2
  obtain ⟨b, hb⟩ := (mem_filter.mp hkm).2
  have hs : ∀ i ∈ S, 0 < i ∧ hit Y J t i := by
    intro i hi
    obtain ⟨hi', hhit⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hi').1, hhit⟩
  obtain ⟨d, hd, hnd, c, hc⟩ :=
    smallGap S hS hs (k := k) (fun i hi => le_max' _ _ hi)
  have hdk : d ≤ k := (Nat.le_mul_of_pos_left d hn).trans hnd
  have hdY : d ≤ Y^224 := by
    apply le_of_mul_le_mul_left _ hn
    exact hnd.trans (hk.trans (by omega))
  have hy : 1 ≤ Y := le_trans (by decide : 1 ≤ 10^10) s.1
  apply hm
  refine ⟨d, hd, hdY.trans (Nat.pow_le_pow_right hy (by decide)), c, ?_⟩
  have herr := smallError (d := d) (k := k) s hdk hk
  have hrel := integralRelation (k := k) (d := d) (b := b) (c := c) (t := t) hb hc herr
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0:ℝ) < S.card)
  exact (improveGap hd hnd hb hrel).trans (manyHitsError s hmany)

end Mx

