import Conjectures.TriangleLogSaving.Fb03.Shift

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

variable {X : ℕ}

/-- The distribution of products of differences has total mass one. -/
private theorem law_total (X : ℕ) : (𝔼 s, law X s) = 1 := by
  have hy : 0 < Y X := Nat.succ_pos _
  have hr : (range (Y X)).Nonempty := ⟨0,mem_range.mpr hy⟩
  have hd : (dirs X).Nonempty := by
    refine ⟨0,mem_Ico.mpr ⟨?_,?_⟩⟩ <;> omega
  have hc : Fintype.card (Z X) = 4*X+1 := ZMod.card _
  rw [Fintype.expect_eq_sum_div_card, hc]
  simp only [law, ← mul_sum, ← expect_sum_comm, sum_ite_eq, mem_univ, ite_true,
    expect_const hr, expect_const hd, mul_one, div_self (by positivity : ((4*X+1:ℕ):ℝ) ≠ 0)]

private theorem law_positive (s : Z X) : 0 ≤ law X s := by
  unfold law
  refine mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun a _ =>
    expect_nonneg fun i _ => expect_nonneg fun j _ => ?_)
  split <;> norm_num

private def energy (f : Z X → ℝ) (k : Z X) : ℝ :=
  𝔼 s, law X s * ‖tf (diff f s) k‖^2

private theorem energy_nonneg (f : Z X → ℝ) (k : Z X) : 0 ≤ energy f k :=
  expect_nonneg fun s _ => mul_nonneg (law_positive s) (sq_nonneg _)

private theorem box_expansion (h : Spectral X) (f : Z X → ℝ) :
    boxMean f = ∑ k, (tf (law X) k).re * energy f k := by
  have hbox (s t : Z X) : box f s t = 𝔼 z, diff f s z * diff f s (z+t) := by
    refine expect_congr rfl fun z _ => ?_
    unfold diff
    rw [add_right_comm z t s]
    ring
  calc
    boxMean f = 𝔼 s, law X s * (∑ k, (tf (law X) k).re * ‖tf (diff f s) k‖^2) := by
      refine expect_congr rfl fun s _ => ?_
      rw [← h.2.1, mul_expect]
      refine expect_congr rfl fun t _ => ?_
      rw [hbox, mul_assoc]
    _ = _ := by
      simp only [mul_sum, expect_sum_comm, energy, mul_expect]
      refine sum_congr rfl fun k _ => expect_congr rfl fun s _ => ?_
      ring

private theorem paired_fourth (f : Z X → ℝ) (s : Z X) :
    (𝔼 z, (diff f s z)^2) ≤ fourth f := by
  have hmove : (𝔼 z, (f (z+s))^4) = fourth f :=
    Fintype.expect_equiv (Equiv.addRight s) _ _ fun _ => rfl
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ 𝔼 z, ((f z)^4 + (f (z+s))^4) := by
      rw [mul_expect]
      refine expect_le_expect fun z _ => ?_
      unfold diff
      nlinarith only [sq_nonneg ((f z)^2 - (f (z+s))^2)]
    _ = _ := by rw [expect_add_distrib, hmove, two_mul]; rfl

private theorem total_energy (h : Spectral X) (f : Z X → ℝ) :
    (∑ k, energy f k) ≤ fourth f := by
  calc
    _ = 𝔼 s, law X s * (𝔼 z, (diff f s z)^2) := by
      simp only [energy, ← expect_sum_comm, ← mul_sum, h.1]
    _ ≤ 𝔼 s, law X s * fourth f :=
      expect_le_expect fun s _ => mul_le_mul_of_nonneg_left (paired_fourth f s) (law_positive s)
    _ = _ := by rw [← expect_mul, law_total, one_mul]

private theorem second_le_fourth (f : Z X → ℝ) :
    (𝔼 z, (f z)^2)^2 ≤ fourth f := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun z => (f z)^2) (fun _ => (1:ℝ))
  simpa only [mul_one, one_pow, Fintype.expect_const, ← pow_mul, fourth] using h

/-- Cauchy on the shift variable, then the two bounds for the transform
of a product of translates. -/
private theorem individual_energy (h : Spectral X) (f : Z X → ℝ) (S : ℝ)
    (hs : ∀ k, ‖tf f k‖ ≤ S) (k : Z X) :
    (energy f k)^4 ≤ (𝔼 s, (law X s)^2)^2 * S^4 * (fourth f)^3 := by
  let T := 𝔼 s, (law X s)^2
  let M := 𝔼 z, (f z)^2
  let g (s : Z X) := ‖tf (diff f s) k‖^2
  have ht : 0 ≤ T := expect_nonneg fun _ _ => sq_nonneg _
  have hg : (𝔼 s, (g s)^2) ≤ M^2 * (S^2 * M) := by
    calc
      _ ≤ 𝔼 s, M^2 * g s := by
        refine expect_le_expect fun s _ => ?_
        have hsg : g s ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (h.2.2.2 f s k) _
        rw [sq (g s)]
        exact mul_le_mul_of_nonneg_right hsg (sq_nonneg _)
      _ = M^2 * (𝔼 s, g s) := (mul_expect _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.2.2.1 f k S hs) (sq_nonneg _)
  have hc : (energy f k)^2 ≤ T * (M^2 * (S^2 * M)) :=
    (expect_mul_sq_le_sq_mul_sq univ (law X) g).trans (mul_le_mul_of_nonneg_left hg ht)
  calc
    _ = ((energy f k)^2)^2 := by ring
    _ ≤ (T * (M^2 * (S^2 * M)))^2 := pow_le_pow_left₀ (sq_nonneg _) hc _
    _ = T^2 * S^4 * (M^2)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg M) (second_le_fourth f) 3) (by positivity)

private theorem law_spectral (h : Spectral X) :
    (∑ k, ((tf (law X) k).re)^2) ≤ 𝔼 s, (law X s)^2 := by
  rw [← h.1 (law X)]
  refine sum_le_sum fun k _ => ?_
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))

theorem box_fourier {X : ℕ} (h : Spectral X) (f : Z X → ℝ) (S : ℝ)
    (hs : ∀ k, ‖tf f k‖ ≤ S) :
    (boxMean f)^8 ≤ (𝔼 s, (law X s)^2)^6 * S^4 * (fourth f)^7 := by
  let T := 𝔼 s, (law X s)^2
  have ht : 0 ≤ T := expect_nonneg fun _ _ => sq_nonneg _
  obtain ⟨j,_,hmax⟩ := exists_max_image univ (energy f) univ_nonempty
  have hsum : (∑ k, (energy f k)^2) ≤ energy f j * fourth f := by
    calc
      _ ≤ ∑ k, energy f j * energy f k := by
        refine sum_le_sum fun k hk => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax k hk) (energy_nonneg f k)
      _ = energy f j * (∑ k, energy f k) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (total_energy h f) (energy_nonneg f j)
  have hb : (boxMean f)^2 ≤ T * (energy f j * fourth f) := by
    rw [box_expansion h]
    exact (sum_mul_sq_le_sq_mul_sq univ (fun k => (tf (law X) k).re) (energy f)).trans
      (mul_le_mul (law_spectral h) hsum (sum_nonneg fun _ _ => sq_nonneg _) ht)
  calc
    _ = ((boxMean f)^2)^4 := by ring
    _ ≤ (T * (energy f j * fourth f))^4 := pow_le_pow_left₀ (sq_nonneg _) hb _
    _ = (T^4 * (fourth f)^4) * (energy f j)^4 := by ring
    _ ≤ (T^4 * (fourth f)^4) * (T^2 * S^4 * (fourth f)^3) :=
      mul_le_mul_of_nonneg_left (individual_energy h f S hs j) (by positivity)
    _ = T^6 * S^4 * (fourth f)^7 := by ring

end Rect
end
