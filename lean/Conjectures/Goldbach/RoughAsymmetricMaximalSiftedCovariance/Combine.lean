import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Budget

noncomputable section
open Finset
open scoped Classical
namespace QCov

variable {N d q U V l r : ℕ} {η C P : ℝ}

def Bc (C : ℝ) := 2*C*(1+C)
def ratio (N l r : ℕ) := ((r-l:ℕ):ℝ)/N
def off (N : ℕ) (η P : ℝ) (d q : ℕ) :=
  P * A N^2 / z N η * ((d:ℝ)⁻¹ * (q:ℝ)⁻¹) + A N^2 * conflict d q

private theorem tri (a k t y u b f g e o : ℝ)
    (hb : 0 ≤ b) (hf : 0 ≤ f) (hfg : f ≤ 1) (hg : 0 ≤ g)
    (hk : |k - t| ≤ b * t + e)
    (ht : |g*t - f*y| ≤ o) (hy : 0 ≤ y) :
    |g*a - f*u| ≤ g*|a-k| + (b*y + ((1+b)*o + (g*e + |u-y|))) := by
  have hx := mul_le_mul_of_nonneg_left hk hg
  have ht' : g*t ≤ y + o := by
    linarith only [(abs_le.mp ht).2,mul_le_of_le_one_left hy hfg]
  have hk' : g * |k-t| ≤ b*(y+o) + g*e := by
    linarith only [hx, mul_le_mul_of_nonneg_left ht' hb]
  have ha := abs_le.mp (le_refl |a-k|)
  have hkt := abs_le.mp (le_refl |k-t|)
  have hfy := abs_le.mp (le_refl |u-y|)
  have hfin := mul_le_of_le_one_left (abs_nonneg (u-y)) hfg
  have hlo := mul_le_mul_of_nonneg_left ha.1 hg
  have hhi := mul_le_mul_of_nonneg_left ha.2 hg
  have hklo := mul_le_mul_of_nonneg_left hkt.1 hg
  have hkhi := mul_le_mul_of_nonneg_left hkt.2 hg
  have hylo := mul_le_mul_of_nonneg_left hfy.1 hf
  have hyhi := mul_le_mul_of_nonneg_left hfy.2 hf
  exact abs_le.mpr ⟨by linarith only [hk',hfin,hlo,hklo,hyhi,(abs_le.mp ht).1],
    by linarith only [hk',hfin,hhi,hkhi,hylo,(abs_le.mp ht).2]⟩

theorem combine (h : B N η) (hd : d ∈ D N η U) (hq : q ∈ D N η V)
    (hl : l ≤ r) (hr : r ≤ N) {b e : ℕ → ℝ}
    (hc : 1 ≤ C) (hb : masks N η C b e) (hg : 0 ≤ gain N)
    (ht : |gain N * density N η l r d q -
      ratio N l r * F N η d * F N η q| ≤ off N η P d q) :
    |gain N * H N η l r d q - ratio N l r * M N η d * M N η q| ≤
      gain N * |H N η l r d q - K N η l r d q| +
      (Bc C * δ η * (F N η d * F N η q) +
      ((1+Bc C) * off N η P d q +
      (gain N * rem₂ N η C + |M N η d * M N η q - F N η d * F N η q|))) := by
  have hc0 := zero_lt_one.trans_le hc
  have hδ := dp η
  have hB : 0 < Bc C := by unfold Bc; positivity
  have hf : 0 ≤ ratio N l r := by unfold ratio; positivity
  have hf' : ratio N l r ≤ 1 := (div_le_one (nr h)).mpr
    (by exact_mod_cast (Nat.sub_le r l).trans hr)
  have hv : 0 ≤ density N η l r d q := by
    have hv' := (TS.wp (m N η) (mo N η)).2.2.1
    unfold density TS.L
    split <;> positivity
  have hs : |K N η l r d q - density N η l r d q| ≤ Bc C * δ η * density N η l r d q +
      rem₂ N η C := by
    refine (pair_main h hd hq hl hr hc hb).trans (add_le_add
      (mul_le_mul_of_nonneg_right ?_ hv) le_rfl)
    unfold Bc
    have ha := mul_le_of_le_one_right hc0.le (d1 η)
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ha)
      (by positivity : 0 ≤ 2*(C*δ η))) (le_of_eq (by ring))
  rw [mul_assoc (ratio N l r)] at ht ⊢
  refine (tri _ _ _ _ _ _ _ _ _ _ (mul_nonneg hB.le hδ.le) hf hf' hg hs ht
    (mul_nonneg (frange h d).1 (frange h q).1)).trans ?_
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_right hB.le (d1 η)))
      ((abs_nonneg _).trans ht)) le_rfl))

theorem sum_off (h : B N η) (hu : U ≤ N) (hv : V ≤ N) (hp : 1 ≤ P) :
    (∑ d ∈ D N η U, ∑ q ∈ D N η V, off N η P d q) ≤ (P+4)*err₂ N η := by
  have ht := ap h
  have hz := zp h
  have hp0 := zero_lt_one.trans_le hp
  have hr : (∑ d ∈ D N η U, ∑ q ∈ D N η V, (d:ℝ)⁻¹ * (q:ℝ)⁻¹) ≤ A N^2 := by
    simp only [← mul_sum, ← sum_mul]
    rw [sq]
    exact mul_le_mul (recD h hu) (recD h hv) (sum_nonneg fun _ _ => by positivity) ht.le
  simp only [← mul_sum] at hr
  unfold off
  simp only [sum_add_distrib, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ P*A N^2 / z N η))
    (mul_le_mul_of_nonneg_left (collides h hu hv) (sq_nonneg (A N)))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (err2Bounds h).2.2.2.2
    (by positivity : 0 ≤ P + 4))
  ring

end QCov
