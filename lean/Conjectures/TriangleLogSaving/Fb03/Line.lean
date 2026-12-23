import Conjectures.TriangleLogSaving.Fb03.Layers

noncomputable section
namespace Rect
open scoped Classical BigOperators
open Finset Filter Real

private lemma atom_right {q d : ℕ} (h : q ∣ d) (n a m : ℕ) :
    atom q n a (m % d) = atom q n a m := by
  unfold atom
  split
  · refine prod_congr rfl fun p hp => ?_
    have hd := (Nat.dvd_of_mem_primeFactors hp).trans h
    have he : (a*(m % d)) % p = (a*m) % p := by
      rw [Nat.mul_mod a, Nat.mod_mod_of_dvd m hd, ← Nat.mul_mod]
    rw [loc, loc, he]
  · rfl

private lemma atom_small (q n a m : ℕ) : |atom q n a m| ≤ 1 := by
  unfold atom
  split
  · rw [abs_prod]
    calc
      _ ≤ ∏ _p ∈ q.primeFactors, (1:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
        have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpos : 0 < (p:ℝ) - 1 := by linarith
        unfold loc
        split
        · simp
        · rw [abs_div, abs_one, abs_of_pos hpos]
          exact (div_le_one hpos).mpr (by linarith)
      _ = _ := prod_const_one
  · simp

private lemma card_red (d : ℕ) : (reduced d).card = d.totient := by
  unfold reduced Nat.totient
  congr 1
  ext i
  simp only [mem_filter, Nat.coprime_comm]

private lemma mass_group {X d : ℕ} (hd : 1 ≤ d) (hpool : ∀ m ∈ pool X, d < m)
    (z : ℕ → ℝ) (hz : ∀ m, z (m % d) = z m) :
    (∑ m ∈ pool X, log m * z m) = ∑ j ∈ reduced d, unitMass X d j * z j := by
  have hred (m : ℕ) (hm : m ∈ pool X) : m % d ∈ reduced d := by
    have hp := (mem_filter.mp hm).2
    have hcop : m.Coprime d := hp.coprime_iff_not_dvd.mpr fun h =>
      (hpool m hm).not_ge (Nat.le_of_dvd hd h)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact hcop.symm
  rw [← sum_fiberwise_of_maps_to (g := fun m => m % d) hred]
  refine sum_congr rfl fun j _ => ?_
  rw [unitMass, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [← (mem_filter.mp hm).2, hz]

private lemma total_error {X d : ℕ} (hL : 1 ≤ log X) (hd : (d:ℝ) ≤ (log X)^1000) :
    ((reduced d).card:ℝ) * ((Y X:ℝ) / (log X)^3000) ≤ (Y X:ℝ)/(log X)^2000 := by
  have hl := zero_lt_one.trans_le hL
  have hcard : ((reduced d).card:ℝ) ≤ (log X)^1000 := by
    rw [card_red]
    exact (Nat.cast_le.mpr (Nat.totient_le d)).trans hd
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, show (log X)^3000 = (log X)^1000 * (log X)^2000 from
    pow_add (log X) 1000 2000, mul_div_mul_left _ _ (by positivity)]

private lemma line_average {X d : ℕ} (h : Prepared X) (hd : 1 ≤ d)
    (hdq : d ≤ (limitQ X)^2) (z : ℕ → ℝ) (hz : ∀ m, z (m % d) = z m)
    (hb : ∀ m, |z m| ≤ 1) :
    |∑ m ∈ pool X, log m * z m| ≤
      (Y X:ℝ) * |𝔼 j ∈ reduced d, z j| + (Y X:ℝ)/(log X)^2000 := by
  obtain ⟨hL,_,hQ,_,_,_,hpool,_,hs⟩ := h
  have hred (m : ℕ) (hm : m ∈ pool X) : d < m := hdq.trans_lt (hpool m hm).1
  rw [mass_group hd hred z hz]
  have hd' : (d:ℝ) ≤ (log X)^1000 := by
    exact (show (d:ℝ) ≤ (limitQ X:ℝ)^2 by exact_mod_cast hdq).trans hQ
  let A := ((Y X - Y X/8:ℕ):ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hA' : A ≤ (Y X:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have he : |(∑ j ∈ reduced d, unitMass X d j * z j) - A * (𝔼 j ∈ reduced d, z j)|
      ≤ (Y X:ℝ)/(log X)^2000 := by
    rw [expect_eq_sum_div_card, card_red, ← mul_div_assoc, mul_div_right_comm,
      mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (total_error hL hd'))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb j)).trans (hs d hd hdq j hj).1
  have hmain : |A * (𝔼 j ∈ reduced d, z j)| ≤ (Y X:ℝ) * |𝔼 j ∈ reduced d, z j| := by
    rw [abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_right hA' (abs_nonneg _)
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans
    (add_le_add_left hmain _)

theorem line_bound : LineBound := by
  intro X h q r hq hQ hr hR n a b
  have hd : 1 ≤ Nat.lcm q r := Nat.lcm_pos hq hr
  have hdq : Nat.lcm q r ≤ (limitQ X)^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul hq hr).trans (Nat.mul_le_mul hQ hR)
  refine line_average h hd hdq (fun m => atom q n a m * atom r n b m) ?_ ?_
  · intro m
    rw [atom_right (Nat.dvd_lcm_left q r), atom_right (Nat.dvd_lcm_right q r)]
  · intro m
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (atom_small r n b m)).trans (atom_small q n a m)

end Rect
end
