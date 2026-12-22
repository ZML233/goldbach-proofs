import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Grid
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Transfer
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Marginal
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.SignedSquare

noncomputable section
open Finset Filter
open scoped Classical
namespace QSgn

open QCov

variable {N U : ℕ} {η ξ : ℝ} {w : ℕ → ℕ → ℝ} {l r : ℕ → ℕ}

private lemma tax_aux {x : ℝ} (hx : 1 ≤ x) :
    (1+x) / x^6 ≤ 2 / x^2 := by
  have hx' : 0 < x := by linarith
  have hb := pow_le_pow_right₀ hx (show 1 ≤ (4:ℕ) by decide)
  rw [pow_one] at hb
  field_simp
  linarith

private lemma pay_sq {c p Y : ℝ} (h : B N η) (hs : 0 < S N) (hc : 0 ≤ c)
    (hp : 1 / S N ≤ p) (hz : L N^7 ≤ z N η) (hl : 1 ≤ L N)
    (hy : L N / N * Y ≤ c * A N^4 / z N η) :
    gain N * Y ≤ 16 * c * p * (1/L N^2) := by
  have hn := nr h
  have hx := lp h
  have ha := ap h
  have h1 := pow_le_pow_left₀ ha.le (show A N ≤ 2 * L N by unfold A; linarith) 4
  calc
    _ = (1 / S N) * (L N * (L N / N * Y)) := by unfold gain; ring
    _ ≤ (1 / S N) * (L N * (c * A N^4 / z N η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hx.le) (by positivity)
    _ ≤ (1 / S N) * (L N * (c * (2 * L N)^4 / L N^7)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hc) (by positivity) hz)
          hx.le) (by positivity)
    _ = 16 * c * (1 / S N) * (1/L N^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)

private lemma pay_sieve {c p Y : ℝ} (h : B N η) (hw : rows N ξ w) (hs : 0 < S N)
    (hc : 0 ≤ c) (hp : 1 / S N ≤ p) (hl : 1 ≤ L N)
    (hm : (∑ d ∈ D N η U, coeff N η d) ≤ p / η^2)
    (hy : Y ≤ c * δ η * (∑ d ∈ D N η U, base N η d) * pref N N ξ (pos w) +
       c * A N * ((N:ℝ)/L N^8)) :
    gain N * Y ≤ c*p * (δ η * wt N ξ w / η^2) + 2*c*p * (1/L N^2) := by
  have hn := nr h
  have hx := lp h
  have hd : 0 < δ η := Real.exp_pos _
  have hwt : 0 ≤ wt N ξ w := by
    rw [← pref_wt hw]
    exact mul_nonneg (div_nonneg hx.le hn.le) (sum_nonneg fun _ _ => zpos _ _ _ _)
  have he : (∑ d ∈ D N η U, coeff N η d) =
      L N / S N * (∑ d ∈ D N η U, base N η d) := by simp only [coeff,mul_sum]
  apply (mul_le_mul_of_nonneg_left hy (show 0 ≤ gain N by unfold gain; positivity)).trans
  rw [mul_add]
  apply add_le_add
  · calc
      _ = c * δ η * (∑ d ∈ D N η U, coeff N η d) * wt N ξ w := by
        rw [he,← pref_wt hw]
        unfold gain L
        ring
      _ ≤ c * δ η * (p / η^2) * wt N ξ w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hwt
      _ = _ := by ring
  · calc
      _ = c * (1 / S N) * (A N / L N ^ 6) := by unfold gain; field_simp
      _ ≤ c * (1 / S N) * (2 / L N^2) := mul_le_mul_of_nonneg_left (tax_aux hl) (by positivity)
      _ ≤ c * p * (2 / L N^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc) (by positivity)
      _ = _ := by ring

private lemma pay_point (h : B N η) (hw : rows N ξ w) (hs : 0 < S N)
    (hb : bounds N U η l r) {d : ℕ} (hd : d ∈ D N η U) :
    |L N^2 * tgt N η (l d) (r d) d ξ w / (S N * N) -
      M N η d * (L N / N * Zsum N (l d) (r d) ξ w)| ≤
    gain N * |tgt N η (l d) (r d) d ξ w - smooth N η (l d) (r d) d ξ w| +
      gain N * |smooth N η (l d) (r d) d ξ w - base N η d * Zsum N (l d) (r d) ξ w| +
      |M N η d - coeff N η d| * wt N ξ w := by
  have hn := nr h
  have hx := lp h
  have hg : 0 ≤ gain N := by unfold gain; positivity
  have hi : |L N / N * Zsum N (l d) (r d) ξ w| ≤ wt N ξ w := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ L N / N by positivity),← pref_wt hw]
    exact mul_le_mul_of_nonneg_left (sum_sub ξ w (hb d hd).1 (hb d hd).2.2) (by positivity)
  have eq : L N^2 * tgt N η (l d) (r d) d ξ w / (S N * N) -
      M N η d * (L N / N * Zsum N (l d) (r d) ξ w) =
    gain N * (tgt N η (l d) (r d) d ξ w - smooth N η (l d) (r d) d ξ w) +
      gain N * (smooth N η (l d) (r d) d ξ w - base N η d * Zsum N (l d) (r d) ξ w) -
      (M N η d - coeff N η d) * (L N / N * Zsum N (l d) (r d) ξ w) := by
    unfold gain coeff
    ring
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg hg]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
theorem total : ∃ C : ℝ, 0 < C ∧
    ∀ η ξ : ℝ, 0 < η → η ≤ 1/10000 → 0 < ξ → ξ ≤ 1 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ U : ℕ, B N η → Rng N U η →
    ∀ (w : ℕ → ℕ → ℝ), rows N ξ w →
    ∀ l r : ℕ → ℕ, bounds N U η l r →
    (∑ d ∈ D N η U, |L N^2 * tgt N η (l d) (r d) d ξ w / (S N * N) -
      M N η d * (L N / N * Zsum N (l d) (r d) ξ w)|) ≤
      C * (δ η * wt N ξ w / η^2 + 1/L N^2) := by
  obtain ⟨a,ha,hma⟩ := marginal
  obtain ⟨b,hb,hsq⟩ := sq_sign
  obtain ⟨c,hc,ht⟩ := transfer
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hcp : 0 < c := by linarith
  refine ⟨(c*a+a)+(16*b*a+2*c*a),by positivity,?_⟩
  intro η ξ he he' hx _
  apply eventually_atTop.1
  filter_upwards [hma η he he', obtain_control he he' hx,
    log_lim.eventually (eventually_ge_atTop 1),log_small 7 he] with N hm hg hl hz
  intro U h hu w hw l r hr
  obtain ⟨hs,hp,hc₁,hc₂⟩ := hm U h hu
  obtain ⟨e,hd⟩ := hg w hw
  have hi := pay_sq h hs hbp.le hp hz hl (hsq N U η ξ w l r h hw hr)
  have hj := pay_sieve h hw hs hcp.le hp hl hc₁ (ht N U η ξ w l r e h hu hw hr hd)
  have hwt : 0 ≤ wt N ξ w := by
    rw [← pref_wt hw]
    exact mul_nonneg (div_nonneg (lp h).le (nr h).le) (sum_nonneg fun _ _ => zpos _ _ _ _)
  have hk := mul_le_mul_of_nonneg_right hc₂ hwt
  have hv : 0 ≤ δ η * wt N ξ w / η^2 := by unfold δ; positivity
  refine (sum_le_sum (fun d hd' => pay_point h hw hs hr hd')).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul]
  refine (add_le_add (add_le_add hi hj) hk).trans ?_
  calc
    _ = (c*a+a)*(δ η*wt N ξ w/η^2) + (16*b*a+2*c*a)*(1/L N^2) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hv)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end QSgn
