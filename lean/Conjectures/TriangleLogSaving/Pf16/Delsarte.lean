import Conjectures.TriangleLogSaving.Pf16.Setup
import Conjectures.TriangleLogSaving.Pf16.Evaluation

-- DMass16
noncomputable section
namespace Six
open scoped Classical symmDiff

private theorem normG_cap {X : ℕ} {T : Finset ℕ} {γ : ℕ → ℝ} (hX : 1 < X)
    (hγ : ∀ n, |γ n| ≤ 1) (y z : ℕ) : normG X T γ y z ≤ 1 := by
  have hvec (i x : ℕ) : |vec T γ i x| ≤ 1 := by
    unfold vec
    split
    · simpa [signT, abs_mul, abs_pow] using hγ (x+i)
    · simp
  have hg : |gram X T γ y z| ≤ 2 * (X:ℝ) := by
    unfold gram PF.ip
    calc
      _ ≤ ∑ x ∈ PF.window X, |vec T γ y x * vec T γ z x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ PF.window X, (1:ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact (mul_le_mul (hvec y x) (hvec z x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [PF.window]
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  unfold normG
  rw [← sq_abs, abs_div, abs_of_pos (show 0 < 2 * (X:ℝ) by positivity)]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hg)

private theorem normG_small {X : ℕ} {T : Finset ℕ} {γ : ℕ → ℝ} {y z : ℕ}
    (hX : 1 < X) (hd : ((diff T y z).card:ℝ) ≤ (1/2 - 2*eta X) * T.card)
    (hn : ¬hit X T γ y z) :
    normG X T γ y z ≤ (1 / (Real.log X)^60)^2 := by
  have h : |gram X T γ y z| < (X:ℝ)/(Real.log X)^60 := by
    by_contra! hf
    exact hn ⟨hd,hf⟩
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  unfold normG
  rw [← sq_abs, abs_div, abs_of_pos (show 0 < 2 * (X:ℝ) by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  refine (div_le_iff₀ (by positivity)).mpr (h.le.trans ?_)
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (by linarith only [hx]) (by positivity)

private theorem margin_scalar {k d e R K G B : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hR : 0 ≤ R) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hbig : K * G ≤ B) (p : Prop) [Decidable p]
    (hcase : d ≤ (1/2 - 2*e)*k → ¬p → G ≤ 2*e*R) :
    (k - 2*d - 8*e*k) * (K*G) + k * (4*e) * (K*G) ≤
      k * ((if p then B else 0) + 2*e*R*K) := by
  have ha : 0 ≤ 2*e*R*K := by positivity
  have hb : 0 ≤ K*G := by positivity
  have hcap : (k-2*d-4*e*k) * (K*G) ≤ k * (K*G) :=
    mul_le_mul_of_nonneg_right (by linarith only [hd, mul_nonneg he hk.le]) hb
  rw [show (k - 2*d - 8*e*k) * (K*G) + k * (4*e) * (K*G) =
      (k-2*d-4*e*k) * (K*G) by ring]
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact hcap.trans (mul_le_mul_of_nonneg_left
      (hbig.trans (le_add_of_nonneg_right ha)) hk.le)
  rw [ite_eq_right hp, zero_add]
  by_cases h : d ≤ (1/2 - 2*e)*k
  · apply hcap.trans
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [mul_comm K G]
    exact mul_le_mul_of_nonneg_right (hcase h hp) hK
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hb).trans
      (mul_nonneg hk.le ha)

private theorem margin_sum {X : ℕ} {T Y : Finset ℕ} {γ : ℕ → ℝ}
    (hX : 1 < X) (hk : 0 < (T.card:ℝ)) (he : 0 < eta X) (he' : 16*eta X ≤ 1)
    (hρ : (1 / (Real.log X)^60)^2 ≤ 2 * eta X * (1/(Real.log X)^14)^4)
    (hγ : ∀ n, |γ n| ≤ 1)
    (hp : 0 ≤ ∑ y ∈ Y, ∑ z ∈ Y, ((T.card:ℝ) - 2 * (diff T y z).card -
      8 * eta X * T.card) * (kern X T y z * normG X T γ y z)) :
    4 * eta X * (∑ y ∈ Y, ∑ z ∈ Y, kern X T y z * normG X T γ y z) ≤
      (many X T γ Y).card * ((ball T (smallR X T)).card:ℝ)^2 +
      2 * eta X * (1/(Real.log X)^14)^4 * (∑ y ∈ Y, ∑ z ∈ Y, kern X T y z) := by
  let B := ((ball T (smallR X T)).card:ℝ)^2
  have hcount : ((many X T γ Y).card:ℝ) * B =
      ∑ y ∈ Y, ∑ z ∈ Y, if hit X T γ y z then B else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp only [many, Finset.sum_const, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hk
  rw [hcount, ← mul_assoc (T.card:ℝ) (4 * eta X)]
  apply (le_add_of_nonneg_left hp).trans
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
  have hK : 0 ≤ kern X T y z := sq_nonneg _
  have hG : 0 ≤ normG X T γ y z := sq_nonneg _
  have hcap : kern X T y z * normG X T γ y z ≤ B :=
    (mul_le_of_le_one_right hK (normG_cap hX hγ y z)).trans (kern_cap T he he' y z)
  refine margin_scalar hk (Nat.cast_nonneg _) he.le (by positivity)
    hK hG hcap (hit X T γ y z) ?_
  intro hd hn
  exact (normG_small hX hd hn).trans hρ

theorem heavy_mass {X : ℕ} {T Y : Finset ℕ} {γ : ℕ → ℝ}
    (hX : 1 < X) (hk : 0 < (T.card:ℝ)) (he : 0 < eta X) (he' : 16*eta X ≤ 1)
    (hρ : (1 / (Real.log X)^60)^2 ≤ 2 * eta X * (1/(Real.log X)^14)^4)
    (hγ : ∀ n, |γ n| ≤ 1)
    (hp : 0 ≤ ∑ y ∈ Y, ∑ z ∈ Y, ((T.card:ℝ) - 2 * (diff T y z).card -
      8 * eta X * T.card) * (kern X T y z * normG X T γ y z))
    (hproj : (1 / (Real.log X)^14)^4 * (∑ y ∈ Y, ∑ z ∈ Y, kern X T y z) ≤
      ∑ y ∈ Y, ∑ z ∈ Y, kern X T y z * normG X T γ y z) :
    2 * eta X * (1/(Real.log X)^14)^4 * (Y.card:ℝ)^2 ≤
      (many X T γ Y).card * ((ball T (smallR X T)).card:ℝ)^2 := by
  have hs := margin_sum hX hk he he' hρ hγ hp
  have h₁ := mul_le_mul_of_nonneg_left hproj (by positivity : 0 ≤ 4 * eta X)
  have h₂ := mul_le_mul_of_nonneg_left (kern_base T Y he).2
    (by positivity : 0 ≤ 2 * eta X * (1/(Real.log X)^14)^4)
  linarith only [hs, h₁, h₂]

end Six
end

-- Heavy16
noncomputable section
namespace Six
open Filter

theorem heavy_bound : HeavyBound := by
  unfold HeavyBound
  filter_upwards [ball16_range, ball16_final] with X hrange hlast
  intro T _ hs γ α hγ hα Y hY
  obtain ⟨hX, he, he', hr, hρ⟩ := hrange T hs
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hk : 0 < (T.card:ℝ) := lt_of_lt_of_le (by positivity) hs.1
  have hp := dpos he hr (normG X T γ) (pos_normG X T γ Y)
  have hproj := gram_proj hX hα hY (kern X T) (fun _ _ => sq_nonneg _) (kern_base T Y he).1
  exact hlast T hs Y.card (many X T γ Y).card hY.2.1 (heavy_mass hX hk he he' hρ hγ hp hproj)

end Six
end
