import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovScale
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovMask
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovSquares
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovThin

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Single (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
open Finset
open scoped Classical
noncomputable section
namespace QCov

variable {N U V R d : ℕ} {η c a : ℝ} {b e : ℕ → ℝ}

private lemma singleScaled (h : B N η) (hd : d ∈ D N η R) (hb : masks N η c b e) :
    |L N / N * J N η d - F N η d| ≤ c * δ η * F N η d + L N / N * rem₁ N η c := by
  have hn := nr h
  have hl := div_nonneg (lp h).le hn.le
  have hf : F N η d = L N / N * ((N:ℝ)*T N η / d) := by
    unfold F
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  rw [hf, ← mul_sub, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left (one_main h hd hb) hl).trans_eq ?_
  unfold rem₁
  ring

private lemma singleSum (h : B N η) (ha : adm N η U V) (hr : R ≤ max U V)
    (hc : 1 ≤ c) (hb : masks N η c b e)
    (hf : (∑ d ∈ D N η R, F N η d) ≤ a / η^2) :
    (∑ d ∈ D N η R, |L N / N * J N η d - F N η d|) ≤
      c * a * (δ η / η^2) + (1+c) * A N^3 * E N η := by
  refine (sum_le_sum fun d hd => singleScaled h hd hb).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ (scale_one h ha hr hc)
  have hc0 := zero_le_one.trans hc
  exact (mul_le_mul_of_nonneg_left hf (mul_nonneg hc0 (dp η).le)).trans_eq (by ring)

theorem single_total : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N U V : ℕ) (η : ℝ), B N η → adm N η U V →
    ∀ R : ℕ, R ≤ max U V →
      (∑ d ∈ D N η R, F N η d) ≤ C / η^2 ∧
      (∑ d ∈ D N η R, |M N η d - F N η d|) ≤ C * err₁ N η := by
  obtain ⟨a,ha,ht⟩ := thin
  obtain ⟨c,hc,hm⟩ := maskExists
  obtain ⟨s,_,hs⟩ := square_errors
  let C := max a (max s (max (c*a) (1+c)))
  have haC : a ≤ C := le_max_left _ _
  have hsC : s ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmC : max (c*a) (1+c) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, ha.trans haC, ?_⟩
  intro N U V η h had R hr
  obtain ⟨hu,hv,_⟩ := ranges h had
  have hf := ht N η h R (hr.trans (max_le hu hv))
  refine ⟨hf.trans (div_le_div_of_nonneg_right haC (sq_nonneg _)), ?_⟩
  obtain ⟨b,e,hb⟩ := hm N η h
  have hz := zp h
  have hA := ap h
  have he := ep N η
  have hδ := dp η
  refine (sum_le_sum fun d _ => abs_sub_le (M N η d) (L N / N * J N η d) (F N η d)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add ((hs N η h).1 R) (singleSum h had hr hc hb hf)).trans ?_
  calc
    _ ≤ C * A N^3 / z N η + (C * (δ η / η^2) + C * A N^3 * E N η) := by
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsC (by positivity)) hz.le)
        (add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hmC) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans hmC) (by positivity)) he))
    _ = C * err₁ N η := by unfold err₁; ring

end QCov
