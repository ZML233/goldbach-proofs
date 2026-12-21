import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Rect
import Conjectures.TwinPrimes.OddtwinHatLayerDensity

namespace SubCompress
open Finset TPLowSq HatLayers
open scoped Classical

noncomputable section

private def selected (I : Set ℝ) (n : ℕ) (s : M) : ℝ :=
  if (∀ j ∈ s, 1 / 10 ≤ (j : ℝ) / n) ∧ (s.sum : ℝ) / n ∈ I then 1 else 0

private def layer (n : ℕ) := funRamp n (1 / 100) (fun _ : Fin 1 => 1)

private def lengthOf (s : M) (x : ↥(EightSecondProof.mLabels s)) := x.1.1

private lemma ramp_eq (n : ℕ) (s : M) (U : Finset ↥(EightSecondProof.mLabels s)) :
    Hat.P (1 / 100) (1 / 100) n s U = A (Uᶜ.val.map (lengthOf s)) (layer n) := by
  unfold layer
  rw [← peel_id, Fin.sum_univ_one, one_mul]
  unfold Hat.P HatLayers.peel
  refine sum_congr rfl fun V _ => ?_
  by_cases h : Disjoint V U
  · simp only [ite_eq_left h, HatLayers.ramp, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
      Hat.ramp, Hat.mass, HatLayers.mass, lengthOf]
  · simp only [ite_eq_right h]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private lemma major_factor (I : Set ℝ) (n : ℕ) (s : M) :
    major I n s = mark s (fun x y => selected I n x * (A y (layer n)) ^ 2) := by
  have h := as_fin (lengthOf s) univ (fun x y => selected I n x * (A y (layer n)) ^ 2)
  have hstore : (univ : Finset ↥(EightSecondProof.mLabels s)).val.map (lengthOf s) = s :=
    stored s
  rw [hstore, show (univ : Finset ↥(EightSecondProof.mLabels s)).powerset = univ by
    ext
    simp only [mem_powerset, subset_univ, mem_univ]] at h
  rw [← h]
  unfold major
  refine sum_congr rfl fun U _ => ?_
  have he : (∀ j ∈ U.val.map (lengthOf s), 1 / 10 ≤ (j : ℝ) / n) ↔
      (∀ x ∈ U, 1 / 10 ≤ (lengthOf s x : ℝ) / n) := by
    constructor
    · exact fun H x hx => H _ (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro H j hj
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hj
      exact H x hx
  have hm : Hat.mass n s U = ((U.val.map (lengthOf s)).sum : ℝ) / n := mass_map n (lengthOf s) U
  rw [sdiff_eq_inter_compl, univ_inter, ramp_eq, hm, selected]
  simp only [he, ite_mul, zero_mul, one_mul]
  exact if_congr Iff.rfl rfl rfl

private lemma major_nn (I : Set ℝ) (n : ℕ) (s : M) : 0 ≤ major I n s := by
  unfold major
  refine sum_nonneg fun U _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma bound_full (I : Set ℝ) (n : ℕ) (κ : ℝ) :
    |Hat.model κ n (major I n)| ≤ (n : ℝ) * P n (major I n) := by
  have hnn (p : Nat.Partition n) : 0 ≤ ((n : ℝ) * weight p.parts) * major I n p.parts :=
    mul_nonneg (mul_nonneg (by positivity) (weight_nonneg _)) (major_nn _ _ _)
  have hmodel : 0 ≤ Hat.model κ n (major I n) := by
    unfold Hat.model
    exact sum_nonneg fun p _ => hnn p
  rw [abs_of_nonneg hmodel]
  unfold Hat.model
  unfold P
  rw [mul_sum]
  simp_rw [← mul_assoc]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hnn p

set_option maxHeartbeats 800000 in
private lemma selected_cap {I : Set ℝ} {n v : ℕ} (hI : Inside I)
    (hn : 40 ≤ (n : ℝ)) (hv : (v : ℝ) / n ∈ I) :
    P v (selected I n) ≤ 40 / n := by
  let l := ⌊(n : ℝ) / 20⌋₊
  have hn' : 0 < (n : ℝ) := by linarith only [hn]
  have hlu : (l : ℝ) ≤ (n : ℝ) / 20 := Nat.floor_le (by positivity)
  have hll : (n : ℝ) / 20 < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : 0 < (l : ℝ) := by linarith only [hll, hn]
  have hva := (le_div_iff₀ hn').mp (hI _ hv).1
  have hlv : 2 * l ≤ v := by
    exact_mod_cast (show 2 * (l : ℝ) ≤ (v : ℝ) by linarith only [hlu, hva, hn])
  calc
    _ ≤ HatDensity.R l v := by
      unfold HatDensity.R P
      refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _)
      unfold selected HatDensity.rgh
      split
      next ht =>
        have hcut : ∀ j ∈ p.parts, l < j := by
          intro j hj
          have hj' := (le_div_iff₀ hn').mp (ht.1 j hj)
          exact_mod_cast (show (l : ℝ) < (j : ℝ) by linarith only [hlu, hj', hn])
        rw [ite_eq_left hcut]
      next => split <;> norm_num
    _ ≤ HatDensity.C / l := HatDensity.cap (Nat.cast_pos.mp hl) hlv
    _ ≤ 40 / n := by
      rw [div_le_div_iff₀ hl hn', HatDensity.C]
      linarith only [hll, hn]

private lemma pair_factor (I : Set ℝ) (n v : ℕ) :
    HatLayers.pair v (n-v) (fun x y => selected I n x * (A y (layer n)) ^ 2) =
      P v (selected I n) * E (n-v) (layer n) := by
  unfold HatLayers.pair P E
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 800000 in
private lemma contribution {I : Set ℝ} {n : ℕ} (hI : Inside I) (hn : 40 ≤ (n : ℝ)) :
    (n : ℝ) * P n (major I n) ≤
      ∑ v ∈ range (n+1), if (v : ℝ) / n ∈ I then 40 / (n : ℝ) * 100 else 0 := by
  have hn' : 0 < (n : ℝ) := by linarith only [hn]
  rw [show major I n = _ from funext (major_factor I n), factor, HatLayers.conv, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [pair_factor, mul_left_comm]
  by_cases hv : (v : ℝ) / n ∈ I
  · rw [ite_eq_left hv]
    have hvn : v < n := by
      have hv' := (div_le_iff₀ hn').mp (hI _ hv).2
      exact_mod_cast (show (v : ℝ) < (n : ℝ) by linarith only [hv', hn])
    have he : (n : ℝ) * E (n-v) (layer n) ≤ 100 := by
      have h := energy (Nat.cast_pos.mp hn') (by norm_num : (0 : ℝ) < 1 / 100)
        (fun _ : Fin 1 => 1) (n-v) (Nat.sub_pos_of_lt hvn)
      norm_num [Fin.sum_univ_one] at h
      exact h
    have hs : 0 ≤ P v (selected I n) := by
      unfold P
      refine sum_nonneg fun p _ => mul_nonneg (weight_nonneg _) ?_
      unfold selected
      split <;> norm_num
    exact (mul_le_mul_of_nonneg_left he hs).trans
      (mul_le_mul_of_nonneg_right (selected_cap hI hn hv) (by norm_num))
  · have hzero : P v (selected I n) = 0 := by
      unfold P selected
      simp only [Nat.Partition.parts_sum, hv, and_false, ↓reduceIte, mul_zero, sum_const_zero]
    rw [ite_eq_right hv, hzero, zero_mul]

set_option maxHeartbeats 800000 in
private lemma window_card {I : Set ℝ} {n : ℕ} {a δ : ℝ} (hn : 0 < (n : ℝ))
    (hd : 0 < δ) (hwide : 2 ≤ δ * n) (hb : ∀ t ∈ I, a ≤ t ∧ t ≤ a + δ) :
    (((range (n + 1)).filter (fun v : ℕ => (v : ℝ) / n ∈ I)).card : ℝ) ≤ 2 * δ * n := by
  let T := (range (n + 1)).filter (fun v : ℕ => (v : ℝ) / n ∈ I)
  change (T.card : ℝ) ≤ _
  by_cases ht : T.Nonempty
  · obtain ⟨v, hv⟩ := ht
    have hu : 0 ≤ (a + δ) * n :=
      (Nat.cast_nonneg v).trans ((div_le_iff₀ hn).mp (hb _ (mem_filter.mp hv).2).2)
    have hsub : T ⊆ Icc ⌊a * (n : ℝ)⌋₊ ⌊(a + δ) * (n : ℝ)⌋₊ := by
      intro j hj
      obtain ⟨hl, hr⟩ := hb _ (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨Nat.floor_le_of_le ((le_div_iff₀ hn).mp hl),
        (Nat.le_floor_iff hu).mpr ((div_le_iff₀ hn).mp hr)⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    have hm : ⌊a * (n : ℝ)⌋₊ ≤ ⌊(a + δ) * (n : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) hn.le)
    rw [Nat.card_Icc, Nat.cast_sub (hm.trans (Nat.le_succ _)), Nat.cast_succ]
    linarith only [Nat.floor_le hu, Nat.lt_floor_add_one (a * (n : ℝ)), hwide]
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero]
    positivity

set_option maxHeartbeats 800000 in
lemma cost : ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (a δ : ℝ), Inside I → 0 < δ →
    (∀ t ∈ I, a ≤ t ∧ t ≤ a + δ) → ∀ κ : ℝ, 0 < κ → ∀ᶠ n in Filter.atTop,
      |Hat.model κ n (major I n)| ≤ C * δ := by
  refine ⟨8000, by norm_num, fun I a δ hI hd hb κ _ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ⌈max 40 (2 / δ)⌉₊] with n hn
  have hn0 : max 40 (2 / δ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨h40, hδ⟩ := max_le_iff.mp hn0
  have hn' : 0 < (n : ℝ) := by linarith only [h40]
  have hc := window_card hn' hd ((div_le_iff₀' hd).mp hδ) hb
  refine (bound_full I n κ).trans ((contribution hI h40).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 40 / (n : ℝ) * 100)).trans_eq ?_
  field_simp
  ring

end
end SubCompress
