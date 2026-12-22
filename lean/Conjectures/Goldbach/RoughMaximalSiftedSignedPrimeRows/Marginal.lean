import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.SignedNorm
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovSingle
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Grid

open Finset Filter
open scoped Classical
noncomputable section
namespace QSgn

open QCov

private lemma a_small (k : ℕ) {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, A N ^ k ≤ c * (N:ℝ)^e := by
  have he' : 0 < e/2 := by linarith
  have ht := (tendsto_rpow_atTop he').comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_small k he', log_lim.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((2:ℝ)^k/c)), eventually_ge_atTop (1:ℕ)]
    with N hlog hL hpow hn
  have hn' : (0:ℝ) < N := by positivity
  have hA : A N ≤ 2 * L N := by unfold A; linarith
  have hAl : 0 ≤ A N := by unfold A; linarith
  have hpow' : (2:ℝ)^k ≤ c * (N:ℝ)^(e/2) := by
    change (2:ℝ)^k/c ≤ (N:ℝ)^(e/2) at hpow
    exact ((div_le_iff₀ hc).mp hpow).trans_eq (mul_comm _ _)
  calc
    _ ≤ (2*L N)^k := pow_le_pow_left₀ hAl hA k
    _ = (2:ℝ)^k * L N^k := mul_pow _ _ _
    _ ≤ (2:ℝ)^k * (N:ℝ)^(e/2) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (c*(N:ℝ)^(e/2))*(N:ℝ)^(e/2) := mul_le_mul_of_nonneg_right hpow' (by positivity)
    _ = c*(N:ℝ)^e := by rw [mul_assoc, ← Real.rpow_add hn']; congr 2; ring

private lemma small_err {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_h : B N η),
      A N^6 / z N η ≤ δ η / η^2 ∧ A N^3 * E N η ≤ δ η / η^2 := by
  let c := δ η / η^2
  have hc : 0 < c := div_pos (dp _) (sq_pos_of_pos hη)
  have hε : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  -- Use the public divisor subpower theorem of ExceptionalModuli.
  obtain ⟨K,hK,hτ⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 1 hε
  filter_upwards [a_small 6 hη hc, a_small 3 hε (div_pos hc hK)] with N ha hb
  intro h
  constructor
  · exact (div_le_iff₀ (zp h)).mpr ha
  · have hτ' : (N.divisors.card:ℝ) ≤ K * (N:ℝ)^Real.sqrt η := by
      simpa using hτ N (np h)
    unfold E
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (nr h) _)).mpr
    calc
      _ ≤ ((c/K)*(N:ℝ)^Real.sqrt η) * (K*(N:ℝ)^Real.sqrt η) :=
        mul_le_mul hb hτ' (by positivity) (by positivity)
      _ = c * ((N:ℝ)^Real.sqrt η * (N:ℝ)^Real.sqrt η) := by field_simp
      _ = c * (N:ℝ)^(2*Real.sqrt η) := by rw [← Real.rpow_add (nr h)]; congr 2; ring

-- Single marginal estimates are from allezgavin's RoughAsymmetricMaximalSiftedCovariance.Single.
theorem marginal : ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1/10000 →
    ∀ᶠ N : ℕ in atTop, ∀ U : ℕ, B N η → Rng N U η →
      0 < S N ∧ 1 / S N ≤ C ∧
      (∑ d ∈ D N η U, coeff N η d) ≤ C / η^2 ∧
      (∑ d ∈ D N η U, |M N η d - coeff N η d|) ≤ C * δ η / η^2 := by
  obtain ⟨C₀,hC₀,hSingle⟩ := single_total
  obtain ⟨P₀,hP₀,hNorm⟩ := normalized
  let C := 3*C₀ + P₀
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro η hη hη'
  filter_upwards [small_err hη] with N hsmall
  intro U h hU
  have had : adm N η U U := by
    refine ⟨hU.1,hU.1,?_⟩
    have he := mul_le_mul hU.2 hU.2 (by positivity) (by positivity)
    rw [← Real.rpow_add (nr h)] at he
    convert he using 2; ring
  obtain ⟨hF,hMF⟩ := hSingle N U U η h had U (le_max_left _ _)
  obtain ⟨hs,hinv,hpos,hNF⟩ := hNorm N U η h hU
  obtain ⟨ha,hb⟩ := hsmall h
  have h3 : A N^3 / z N η ≤ δ η / η^2 :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (a1 h) (by norm_num)) (zp h).le).trans ha
  have hErr : err₁ N η ≤ 3*(δ η / η^2) := by
    unfold err₁
    rw [mul_add]
    have he : A N^3*(1/z N η) = A N^3/z N η := by ring
    rw [he]
    linarith
  have hNF' : (∑ d ∈ D N η U, |coeff N η d - F N η d|) ≤ P₀*(δ η / η^2) :=
    hNF.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ha (by linarith))
  have hMF' : (∑ d ∈ D N η U, |M N η d - F N η d|) ≤ 3*C₀*(δ η / η^2) :=
    hMF.trans ((mul_le_mul_of_nonneg_left hErr (by linarith)).trans_eq (by ring))
  refine ⟨hs,hinv.trans (by dsimp [C]; linarith),?_,?_⟩
  · calc
      _ ≤ ∑ d ∈ D N η U, (F N η d + |coeff N η d - F N η d|) := by
        refine sum_le_sum fun d _ => ?_
        linarith [le_abs_self (coeff N η d - F N η d)]
      _ ≤ C₀/η^2 + P₀*(δ η/η^2) := by
        rw [sum_add_distrib]
        exact add_le_add hF hNF'
      _ ≤ C / η^2 := by
        have hδ := d1 η
        have hδ' : δ η / η^2 ≤ 1 / η^2 := div_le_div_of_nonneg_right hδ (sq_nonneg _)
        have hh := mul_le_mul_of_nonneg_left hδ' (show 0 ≤ P₀ by linarith)
        calc
          _ ≤ C₀/η^2 + P₀*(1/η^2) := add_le_add le_rfl hh
          _ = (C₀+P₀)/η^2 := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)
  · calc
      _ ≤ ∑ d ∈ D N η U, (|M N η d-F N η d| + |coeff N η d-F N η d|) := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_sub_comm (coeff N η d)]
        exact abs_sub_le _ _ _
      _ ≤ 3*C₀*(δ η / η^2) + P₀*(δ η / η^2) := by
        rw [sum_add_distrib]
        exact add_le_add hMF' hNF'
      _ = _ := by dsimp [C]; ring

end QSgn
