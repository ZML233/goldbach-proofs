import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Combine
import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Norm
import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Diff
import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Product
import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Single

noncomputable section
open Finset
open scoped Classical
namespace QCov

private theorem pull (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, g * f i j) = g * ∑ i ∈ s, ∑ j ∈ t, f i j := by
  simp only [mul_sum]

private theorem ff {N U V : ℕ} {η C R : ℝ} (h : B N η) (hc : 1 ≤ C) (hr : 1 ≤ R)
    (hu : (∑ d ∈ D N η U, F N η d) ≤ R / η^2)
    (hv : (∑ q ∈ D N η V, F N η q) ≤ R / η^2) :
    (∑ d ∈ D N η U, ∑ q ∈ D N η V, Bc C * δ η * (F N η d * F N η q)) ≤
      Bc C * R^2 * err₂ N η := by
  have hbc : 0 < Bc C := by have := zero_lt_one.trans_le hc; unfold Bc; positivity
  have hd := dp η
  have hr0 := zero_lt_one.trans_le hr
  have hv0 := sum_nonneg (s := D N η V) (fun q _ => (frange h q).1)
  have hh := mul_le_mul hu hv hv0 (by positivity)
  rw [pull]
  simp only [← mul_sum, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hbc.le hd.le)).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (err2Bounds h).2.1 (by positivity : 0 ≤ Bc C * R^2))

private theorem sqterm {N U V : ℕ} {η P Q : ℝ} (h : B N η)
    (hp : 1 ≤ P) (hq : 1 ≤ Q) (hs : 0 < S N) (hp' : 1 / S N ≤ P)
    (l r : ℕ → ℕ → ℕ)
    (hsq : (∑ d ∈ D N η U, ∑ q ∈ D N η V,
        |H N η (l d q) (r d q) d q - K N η (l d q) (r d q) d q|) ≤
      Q * N * A N^8 / Real.sqrt (z N η)) :
    (∑ d ∈ D N η U, ∑ q ∈ D N η V, gain N *
        |H N η (l d q) (r d q) d q - K N η (l d q) (r d q) d q|) ≤
      P * Q * err₂ N η := by
  have hn := nr h
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  rw [pull]
  refine (mul_le_mul (gainBound h hs hp').2 hsq
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (err2Bounds h).2.2.2.1
    (by positivity : 0 ≤ P*Q))
  have hz := zp h
  field_simp

set_option maxHeartbeats 900000 in
theorem total : ∃ W : ℝ, 0 < W ∧ ∀ (N U V : ℕ) (η : ℝ), B N η → adm N η U V →
    (∑ d ∈ D N η (max U V), |M N η d - F N η d|) ≤ W * err₁ N η ∧
    ∀ l r : ℕ → ℕ → ℕ, (∀ d ∈ D N η U, ∀ q ∈ D N η V,
      1 ≤ l d q ∧ l d q ≤ r d q ∧ r d q ≤ N) →
    (∑ d ∈ D N η U, ∑ q ∈ D N η V,
       |L N^2 * H N η (l d q) (r d q) d q / (S N*N) -
         ratio N (l d q) (r d q) * M N η d * M N η q|) ≤ W * err₂ N η := by
  obtain ⟨P,hp,hno⟩ := normal
  obtain ⟨Q,hq,hsq⟩ := square_errors
  obtain ⟨C,hc,hm⟩ := maskExists
  obtain ⟨R,hr,hs⟩ := single_total
  obtain ⟨G,_,hG⟩ := marginal_product R hr
  let W := P*Q + (Bc C*R^2 + ((1+Bc C)*(P+4) + (P*(1+2*C) + G)))
  refine ⟨max R W,lt_of_lt_of_le (zero_lt_one.trans_le hr) (le_max_left _ _),?_⟩
  intro N U V η h ha
  have hs' := hs N U V η h ha
  refine ⟨(hs' _ le_rfl).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (err1Bounds h).1),?_⟩
  intro l r hl
  obtain ⟨hu,hv,_⟩ := ranges h ha
  obtain ⟨hS,hP,hno⟩ := hno N η h
  obtain ⟨b,e,hb⟩ := hm N η h
  have hpr := hG N U V η h hu hv (by
    intro Z hz
    obtain ⟨hf,hg⟩ := hs' Z hz
    have hw := coarse h (hz.trans (max_le hu hv))
    exact ⟨hf,hw.1,hw.2,hg⟩)
  have hq' := sqterm h hp hq hS hP l r ((hsq N η h).2 U V l r hl)
  have hff := ff h hc hr (hs' U (le_max_left _ _)).1 (hs' V (le_max_right _ _)).1
  have hbc : 0 < Bc C := by have := zero_lt_one.trans_le hc; unfold Bc; positivity
  have ho := mul_le_mul_of_nonneg_left (sum_off h hu hv hp) (by positivity : 0 ≤ 1+Bc C)
  have hrem : _ ≤ P * (1+2*C) * err₂ N η := (scale_pair h ha hc hS hP).trans (by
    have hcp := zero_lt_one.trans_le hc
    have hpp := zero_lt_one.trans_le hp
    rw [mul_assoc (P * (1+2*C))]
    exact mul_le_mul_of_nonneg_left (err2Bounds h).2.2.1 (by positivity))
  have ht (d : ℕ) (hd : d ∈ D N η U) (q : ℕ) (hq' : q ∈ D N η V) :=
    combine h hd hq' (hl d hd q hq').2.1 (hl d hd q hq').2.2 hc hb
      (gainBound h hS hP).1 (P := P)
      (diff_main h (hl d hd q hq').2.1 (hl d hd q hq').2.2 hp hno)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (err2Bounds h).1)
  have hg (x : ℝ) : L N ^ 2 * x / (S N * N) = gain N * x := by unfold gain; ring
  simp only [hg]
  refine (sum_le_sum fun d hd => sum_le_sum fun q hq' => ht d hd q hq').trans ?_
  simp only [sum_add_distrib]
  rw [pull (D N η U) (D N η V) (off N η P) (1+Bc C)]
  simp only [sum_const, nsmul_eq_mul]
  refine (add_le_add hq' (add_le_add hff (add_le_add ho (add_le_add hrem hpr)))).trans ?_
  unfold W err₂
  exact le_of_eq (by ring)

end QCov
