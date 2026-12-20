import Conjectures.BrownianBuriedPoints.FiniteContact.Comparison

/-
SPDX-License-Identifier: Apache-2.0
-/

namespace Conjectures.BrownianBuriedPoints.FiniteContactAux.Walk
open Finset Filter Topology
noncomputable section

def success (p : ℝ) (n : ℕ) (x : ℝ) := value p n (range n) x 0

variable {p x : ℝ}

lemma recurrence (p : ℝ) (n : ℕ) (x : ℝ) :
    success p (n+1) x = success p n (x+1) - weight p x * success p n (height p x) := by
  unfold success
  rw [val_le p _ _ (Nat.zero_le _), range_add_one]
  simp [belowTop]

lemma succ_lower (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x) (n : ℕ) :
    p * success p n (x+1) ≤ success p (n+1) x := by
  have hw : weight p x ≤ 1-p := div_le_self (sub_nonneg.mpr hp') (denom_ge hp hx)
  have hsm : success p n (height p x) ≤ success p n (x+1) :=
    height_mono hp hp' (height_ge hp hx) (height_le hp hx) Subset.rfl (Nat.zero_le _)
  have hsn : 0 ≤ success p n (height p x) :=
    lower hp hp' (height_ge hp hx) Subset.rfl (Nat.zero_le _)
  rw [recurrence]
  linarith only [mul_le_mul hw hsm hsn (sub_nonneg.mpr hp')]

lemma extend (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x) (n d : ℕ) :
    p ^ d * success p n (x+d) ≤ success p (n+d) x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, show x + (d+1 : ℝ) = x + 1 + d by ring,
      pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by linarith : 1 ≤ x+1)) hp.le).trans
      (succ_lower hp hp' hx _)

lemma renewal (hp : 0 < p) (hp' : p ≤ 1) (n : ℕ) :
    1 - success p n 1 ≤ ∑ j ∈ range n,
      (1 / ((n-j : ℕ) : ℝ)) * (success p j (1 + 1/p) / p) := by
  let v (j : ℕ) := success p j (1 + ((n-j : ℕ) : ℝ))
  have hz : v 0 = 1 := by simp [v,success,value,delta]
  have hn : v n = success p n 1 := by simp [v]
  conv_lhs => rw [← hn, ← hz, ← sum_range_sub' v]
  refine sum_le_sum fun j hj => ?_
  have hjn := mem_range.mp hj
  let y : ℝ := ((n-j : ℕ) : ℝ)
  have hy : 1 ≤ y := by unfold y; exact_mod_cast (show 1 ≤ n - j by omega)
  have he : 1 + ((n - (j+1) : ℕ) : ℝ) = y := by
    unfold y
    rw [Nat.cast_sub (by omega : j+1 ≤ n), Nat.cast_sub hjn.le, Nat.cast_succ]
    ring
  dsimp only [v]
  rw [he, add_comm 1 (((n-j) : ℕ) : ℝ), recurrence, sub_sub_cancel]
  have hw : weight p y ≤ 1 / (y*p) := by
    have hd : 0 < p*y + (1-p) := zero_lt_one.trans_le (denom_ge hp hy)
    have hy' : 0 < y := zero_lt_one.trans_le hy
    rw [weight, div_le_div_iff₀ hd (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hy'.le hp.le) hp.le]
  have hm : success p j (height p y) ≤ success p j (1+1/p) :=
    height_mono hp hp' (height_ge hp hy) (height_bound hp hp' hy) Subset.rfl (Nat.zero_le _)
  have hpos : 0 ≤ success p j (height p y) :=
    lower hp hp' (height_ge hp hy) Subset.rfl (Nat.zero_le _)
  change weight p y * _ ≤ 1 / y * _
  refine (mul_le_mul hw hm hpos (by positivity)).trans_eq ?_
  ring

private lemma harmonic_inv (n : ℕ) :
    ∑ j ∈ range n, 1 / ((n-j : ℕ) : ℝ) ≤ 1 + Real.log n := by
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← sum_range_reflect (fun j : ℕ => (↑(j+1) : ℝ)⁻¹) n]
  exact le_of_eq (sum_congr rfl fun j hj => by
    rw [show n - 1 - j + 1 = n - j by have := mem_range.mp hj; omega])

private lemma small_indices (hp : 0 < p) (hp' : p ≤ 1) {k : ℕ}
    (hk : 2 ≤ k) (hkp : 8/p ≤ k) :
    ∑ j ∈ range k, (1 / ((k^2-j : ℕ) : ℝ)) * (success p j (1 + 1/p) / p) ≤ 1/4 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hK : (0:ℝ) < (k:ℝ)^2 - k := by nlinarith
  have hx : (1:ℝ) ≤ 1 + 1/p := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∑ _j ∈ range k, (1 / ((k:ℝ)^2 - k)) * (1 / p) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have hjle : j ≤ k^2 := by nlinarith
      have hnk : (k:ℝ)^2 - k ≤ ((k^2-j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjle,Nat.cast_pow]
        gcongr
      exact mul_le_mul (one_div_le_one_div_of_le hK hnk)
        (div_le_div_of_nonneg_right (upper hp hp' hx Subset.rfl (Nat.zero_le j)) hp.le)
        (div_nonneg (lower hp hp' hx Subset.rfl (Nat.zero_le j)) hp.le) (by positivity)
    _ ≤ 1/4 := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have ht := (div_le_iff₀ hp).mp hkp
      field_simp
      rw [div_le_iff₀ (by linarith : (0:ℝ) < k - 1)]
      nlinarith

/-- The chance of collecting all marks cannot be little-o of 1/log n. -/
theorem not_small (hp : 0 < p) (hp' : p ≤ 1)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 + Real.log n) * success p n 1 < ε) : False := by
  obtain ⟨d,hd⟩ := exists_nat_ge (1/p)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs (p^d*p/8) (by positivity))
  obtain ⟨M,hM⟩ := exists_nat_ge (8/p)
  let k := N + M + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hN' : N ≤ k := by unfold k; omega
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkm : 8 / p ≤ k := hM.trans (by exact_mod_cast (show M ≤ k by unfold k; omega))
  have hkn : k ≤ k^2 := by nlinarith
  have hlog := Real.log_nonneg hk'
  have h1 : 0 < 1 + Real.log k := by linarith
  have hlate : ∀ j : ℕ, k ≤ j → success p j (1+1/p) / p ≤ 1 / (8*(1+Real.log k)) := by
    intro j hj
    have hm : success p j (1+1/p) ≤ success p j (1+(d:ℝ)) :=
      height_mono hp hp' (le_add_of_nonneg_right (by positivity))
        (by gcongr) Subset.rfl (Nat.zero_le j)
    have he := (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le d)).trans
      (extend hp hp' le_rfl j d)
    have hl : Real.log k ≤ Real.log ((j+d : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast (show k ≤ j+d by omega))
    have hh : 0 ≤ success p j (1+1/p) :=
      lower hp hp' (le_add_of_nonneg_right (by positivity)) Subset.rfl (Nat.zero_le j)
    have hmul := mul_le_mul (add_le_add_right hl 1) he (by positivity) (by linarith)
    have hsmall := hN (j+d) (by omega)
    rw [div_le_div_iff₀ hp (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos hp d)
    linarith only [hmul,hsmall]
  have htail : ∑ j ∈ Ico k (k^2), (1 / ((k^2-j : ℕ) : ℝ)) *
      (success p j (1+1/p) / p) ≤ 1/4 := by
    calc
      _ ≤ ∑ j ∈ Ico k (k^2), (1 / ((k^2-j : ℕ) : ℝ)) * (1 / (8*(1+Real.log k))) := by
        exact sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hlate j (mem_Ico.mp hj).1) (by positivity)
      _ ≤ ∑ j ∈ range (k^2), (1 / ((k^2-j : ℕ) : ℝ)) * (1 / (8*(1+Real.log k))) :=
        sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
          (fun _ _ _ => by positivity)
      _ ≤ 1 / 4 := by
        rw [← sum_mul, mul_one_div, div_le_iff₀ (by positivity)]
        have h := harmonic_inv (k^2)
        rw [Nat.cast_pow,Real.log_pow] at h
        norm_num only [Nat.cast_ofNat] at h
        linarith
  have hrenew := renewal hp hp' (k^2)
  rw [← sum_range_add_sum_Ico _ hkn] at hrenew
  have hs1 := small_indices hp hp' hk hkm
  have hk2 := hN (k^2) (hN'.trans hkn)
  have hpw : p^d ≤ 1 := pow_le_one₀ hp.le hp'
  have hv : 0 ≤ success p (k^2) 1 := lower hp hp' le_rfl Subset.rfl (Nat.zero_le _)
  have hl2 : 0 ≤ Real.log ((k^2 : ℕ) : ℝ) :=
    Real.log_nonneg (hk'.trans (by exact_mod_cast hkn))
  linarith only [hrenew, htail, hs1, hk2, mul_nonneg hl2 hv, (mul_le_mul_of_nonneg_right hpw hp.le).trans (show 1 * p ≤ 1 by simpa using hp')]

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux.Walk
