import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014
import Conjectures.AiFoundations.HowardRationalEvaluation
import Conjectures.AiFoundations.HowardValueUnique

namespace RefuteHowardQuarter

open RefuteHowardQuarter
open Filter
open scoped Topology

/-- Choose a rational discount arbitrarily close to 1, in particular so close that
`1 - γ < 2^{-n^2}`, while all five counterexample steps succeed. -/
lemma exists_counter_gamma_close {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (n : ℕ) :
    ∃ γ : ℚ, 0 < γ ∧ γ < 1 ∧ 0 < scaleDen hd pf (γ : ℝ) ∧
      (1 : ℝ) - (γ : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (n ^ 2) ∧
      ∀ (b : Fin d → Bool) (hb : ¬ allOnes b) (_hb' : ¬ allOnes (bitSucc b hb)),
        coreUpdateOK hd pf (piEnc b) (piStep1 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) (γ : ℝ) := by
  have hall : ∀ᶠ γ in 𝓝[<] (1 : ℝ),
      0 < γ ∧ γ < 1 ∧ 0 < scaleDen hd pf γ ∧
      ∀ b : Fin d → Bool,
        ∀ (hb : ¬ allOnes b) (hb' : ¬ allOnes (bitSucc b hb)),
          coreUpdateOK hd pf (piEnc b) (piStep1 b hb) γ ∧
          coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) γ ∧
          coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) γ ∧
          coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) γ ∧
          coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) γ := by
    have hfor_all : ∀ᶠ γ in 𝓝[<] (1 : ℝ), ∀ b : Fin d → Bool,
        ∀ (hb : ¬ allOnes b) (hb' : ¬ allOnes (bitSucc b hb)),
          coreUpdateOK hd pf (piEnc b) (piStep1 b hb) γ ∧
          coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) γ ∧
          coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) γ ∧
          coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) γ ∧
          coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) γ := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb : allOnes b
      · filter_upwards with _ hb' _; exact absurd hb hb'
      · by_cases hb' : allOnes (bitSucc b hb)
        · filter_upwards with _ _ hb''; exact absurd hb' hb''
        · filter_upwards [step1_eventually_ok hd pf b hb, step2_eventually_ok hd pf b hb hb',
            step3_eventually_ok hd pf b hb, step4_eventually_ok hd pf b hb,
            step5_eventually_ok hd pf b hb] with γ h1 h2 h3 h4 h5 _ _
          exact ⟨h1, h2, h3, h4, h5⟩
    filter_upwards [eventually_in_Ioo, eventually_pos_scaleDen hd pf, hfor_all] with γ ⟨h0, h1⟩ hden hok
    exact ⟨h0, h1, hden, hok⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨ε, hεpos, hε⟩ := hall
  let lower : ℝ := max (0 : ℝ) (max (1 - ε / 2) (1 - (1 : ℝ) / (2 : ℝ) ^ (n ^ 2)))
  have hlow_lt : lower < 1 := by
    dsimp [lower]
    apply max_lt zero_lt_one
    apply max_lt
    · linarith
    · have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (n ^ 2) := by positivity
      linarith
  obtain ⟨γ, hγlo, hγhi⟩ := exists_rat_btwn hlow_lt
  have hγ0 : (0 : ℝ) < (γ : ℝ) := by
    have : (0 : ℝ) ≤ lower := le_max_left _ _
    linarith
  have hγ1 : (γ : ℝ) < 1 := hγhi
  have hdist : dist (γ : ℝ) 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have hle : (1 - ε / 2) ≤ lower := le_trans (le_max_left _ _) (le_max_right _ _)
    have : 1 - ε / 2 < (γ : ℝ) := lt_of_le_of_lt hle hγlo
    linarith
  have hclose : (1 : ℝ) - (γ : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (n ^ 2) := by
    have hle : (1 - (1 : ℝ) / (2 : ℝ) ^ (n ^ 2)) ≤ lower :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have : 1 - (1 : ℝ) / (2 : ℝ) ^ (n ^ 2) < (γ : ℝ) := lt_of_le_of_lt hle hγlo
    linarith
  obtain ⟨_, _, hden, hok⟩ := hε hdist hγ1
  exact ⟨γ, by exact_mod_cast hγ0, by exact_mod_cast hγ1, hden, hclose, hok⟩

end RefuteHowardQuarter

open RefuteHowardQuarter

theorem Conjectures.Cuts.Refute29624f950ace2ebe8e0edd76 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → N ≤ n →
    ∀ m : ℕ, n^(k+1) ≤ m^(4*k) →
    ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → Fin 89,
    ∀ d : ℚ, 0 < d → d < 1 → 1 - d < (1:ℚ) / 2^(n^2) →
    ∀ P : ℕ → Fin n → Bool, ∀ V : ℕ → Fin n → ℚ,
    let B := fun (t : ℕ) i a => ((r i a).val : ℚ) + d * V t (f i a)
    (∀ t i, V t i = B t i (P t i)) →
    (∀ t i, P (t+1) i = if B t i (!(P t i)) > V t i then !(P t i) else P t i) →
    ∃ t : ℕ, t < 2^m ∧ P (t+1) = P t) := by
  classical
  intro hconj
  obtain ⟨N0, hN0⟩ := hconj 4 (by omega)
  let M : ℕ := max 200 N0
  have hM200 : 200 ≤ M := le_max_left _ _
  have hMN0 : N0 ≤ M := le_max_right _ _
  let d : ℕ := 2 ^ M
  have hd20 : 20 ≤ d := by
    have : 2 ^ 5 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd3 : 3 ≤ d := by omega
  obtain ⟨pf⟩ := exists_poly_family hd20
  let n : ℕ := Fintype.card (MDPState d)
  obtain ⟨γ, hγ0, hγ1, hden, hcloseR, hsteps⟩ := exists_counter_gamma_close hd3 pf n
  have hn_ge2 : 2 ≤ n := by
    change 2 ≤ Fintype.card (MDPState d)
    rw [card_mdpState]
    have hpu : 1 ≤ 12 * pathUnit d + 1 := by
      have := pathUnit_ge_four hd3
      omega
    calc
      2 ≤ 16 * d + 4 := by omega
      _ = (16 * d + 4) * 1 := (Nat.mul_one _).symm
      _ ≤ (16 * d + 4) * (12 * pathUnit d + 1) := Nat.mul_le_mul_left _ hpu
  have hn_geN0 : N0 ≤ n := by
    have hM_le_d : M ≤ d := le_of_lt Nat.lt_two_pow_self
    have hd_le_n : d ≤ n := by
      change d ≤ Fintype.card (MDPState d)
      rw [card_mdpState]
      have hpu : 1 ≤ 12 * pathUnit d + 1 := by
        have := pathUnit_ge_four hd3
        omega
      calc
        d ≤ 16 * d + 4 := by omega
        _ = (16 * d + 4) * 1 := (Nat.mul_one _).symm
        _ ≤ (16 * d + 4) * (12 * pathUnit d + 1) := Nat.mul_le_mul_left _ hpu
    omega
  have hpow_cond : n ^ (4 + 1) ≤ d ^ (4 * 4) := card_mdpState_pow_five_le hM200
  let e : MDPState d ≃ Fin n := Fintype.equivFin (MDPState d)
  let f_fin : Fin n → Bool → Fin n := fun i a => e (mdpNext hd3 (e.symm i) a)
  let r_fin : Fin n → Bool → Fin 89 := fun i a => mdpRew hd3 pf (e.symm i) a
  have heval_ex : ∀ p : Fin n → Bool, ∃ v : Fin n → ℚ,
      ∀ i, v i = ((r_fin i (p i)).val : ℚ) + γ * v (f_fin i (p i)) :=
    Conjectures.AiFoundations.HowardRationalEvaluation n f_fin (fun i a => ((r_fin i a).val : ℚ)) γ hγ0 hγ1
  let evalQ (p : Fin n → Bool) : Fin n → ℚ := Classical.choose (heval_ex p)
  have hevalQ : ∀ p i, evalQ p i = ((r_fin i (p i)).val : ℚ) + γ * evalQ p (f_fin i (p i)) :=
    fun p => Classical.choose_spec (heval_ex p)
  let P : ℕ → Fin n → Bool := fun t =>
    Nat.rec (fun i => liftPol (piEnc (bitsOf d 0)) (e.symm i))
      (fun _ p i =>
        let v := evalQ p
        if ((r_fin i (!(p i))).val : ℚ) + γ * v (f_fin i (!(p i))) > v i then !(p i) else p i)
      t
  let V : ℕ → Fin n → ℚ := fun t => evalQ (P t)
  have hV_spec : ∀ t i, V t i = ((r_fin i (P t i)).val : ℚ) + γ * V t (f_fin i (P t i)) :=
    fun t i => hevalQ (P t) i
  have hP_spec : ∀ t i, P (t + 1) i =
      if ((r_fin i (!(P t i))).val : ℚ) + γ * V t (f_fin i (!(P t i))) > V t i then !(P t i) else P t i :=
    fun _ _ => rfl
  have hP_enc : ∀ k : ℕ, k ≤ 2 ^ d - 2 →
      ∀ s : MDPState d, P (5 * k) (e s) = liftPol (piEnc (bitsOf d k)) s := by
    intro k
    induction k with
    | zero =>
      intro _ s
      simp [P, e.symm_apply_apply]
    | succ k ih =>
      intro hk
      have hk_prev : k ≤ 2 ^ d - 2 := by omega
      have h0 := ih hk_prev
      have hk_lt1 : k < 2 ^ d - 1 := by omega
      have hk_lt2 : k + 1 < 2 ^ d - 1 := by omega
      have hb : ¬ allOnes (bitsOf d k) := not_allOnes_bitsOf hk_lt1
      have hsucc_eq : bitSucc (bitsOf d k) hb = bitsOf d (k + 1) := bitSucc_bitsOf hk_lt1
      have hb' : ¬ allOnes (bitSucc (bitsOf d k) hb) := by
        rw [hsucc_eq]; exact not_allOnes_bitsOf hk_lt2
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hsteps (bitsOf d k) hb hb'
      have h1 : ∀ s, P (5 * k + 1) (e s) = liftPol (piStep1 (bitsOf d k) hb) s :=
        howard_fin_step_matches hd3 pf hγ0 hγ1 hden e _ _ hs1 (P (5 * k)) (V (5 * k)) h0 (hV_spec (5 * k))
      have h2 : ∀ s, P (5 * k + 2) (e s) = liftPol (piStep2 (bitsOf d k) hb) s :=
        howard_fin_step_matches hd3 pf hγ0 hγ1 hden e _ _ hs2 (P (5 * k + 1)) (V (5 * k + 1)) h1 (hV_spec (5 * k + 1))
      have h3 : ∀ s, P (5 * k + 3) (e s) = liftPol (piStep3 (bitsOf d k) hb) s :=
        howard_fin_step_matches hd3 pf hγ0 hγ1 hden e _ _ hs3 (P (5 * k + 2)) (V (5 * k + 2)) h2 (hV_spec (5 * k + 2))
      have h4 : ∀ s, P (5 * k + 4) (e s) = liftPol (piStep4 (bitsOf d k) hb) s :=
        howard_fin_step_matches hd3 pf hγ0 hγ1 hden e _ _ hs4 (P (5 * k + 3)) (V (5 * k + 3)) h3 (hV_spec (5 * k + 3))
      have h5 : ∀ s, P (5 * k + 5) (e s) = liftPol (piEnc (bitSucc (bitsOf d k) hb)) s :=
        howard_fin_step_matches hd3 pf hγ0 hγ1 hden e _ _ hs5 (P (5 * k + 4)) (V (5 * k + 4)) h4 (hV_spec (5 * k + 4))
      intro s
      have heq5 : 5 * (k + 1) = 5 * k + 5 := by ring
      rw [heq5, h5 s, hsucc_eq]
  have hcloseQ : (1 : ℚ) - γ < (1 : ℚ) / (2 : ℚ) ^ (n ^ 2) := by
    have hcast : (((1 : ℚ) - γ : ℚ) : ℝ) <
        (((1 : ℚ) / (2 : ℚ) ^ (n ^ 2) : ℚ) : ℝ) := by
      norm_num [Rat.cast_sub, Rat.cast_div, Rat.cast_pow] at hcloseR ⊢
      exact hcloseR
    exact (Rat.cast_lt (K := ℝ)).mp hcast
  obtain ⟨t, ht_lt, hfix⟩ := hN0 n hn_ge2 hn_geN0 d hpow_cond f_fin r_fin γ hγ0 hγ1 hcloseQ P V hV_spec hP_spec
  have hconst := howard_const_after_fixed f_fin r_fin hγ0 hγ1 P V hV_spec hP_spec hfix
  have h2d_ge : 16 ≤ 2 ^ d := by
    have : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ht_le1 : t ≤ 5 * (2 ^ d - 3) := by omega
  have ht_le2 : t ≤ 5 * (2 ^ d - 2) := by omega
  have hP_eq : P (5 * (2 ^ d - 3)) = P (5 * (2 ^ d - 2)) := by
    have ha := hconst (5 * (2 ^ d - 3) - t)
    have hb := hconst (5 * (2 ^ d - 2) - t)
    rw [Nat.add_sub_cancel' ht_le1] at ha
    rw [Nat.add_sub_cancel' ht_le2] at hb
    exact ha.trans hb.symm
  have hbit_eq : P (5 * (2 ^ d - 3)) (e (Sum.inl (.s ⟨0, by omega⟩))) =
      P (5 * (2 ^ d - 2)) (e (Sum.inl (.s ⟨0, by omega⟩))) :=
    congrFun hP_eq _
  rw [hP_enc (2 ^ d - 3) (by omega), hP_enc (2 ^ d - 2) (by omega)] at hbit_eq
  simp only [liftPol, piEnc, bitsOf] at hbit_eq
  have h2d_even : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  obtain ⟨q, hq⟩ := h2d_even
  have hodd : Nat.testBit (2 ^ d - 3) 0 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
    have : (2 ^ d - 3) % 2 = 1 := by omega
    simp [this]
  have heven : Nat.testBit (2 ^ d - 2) 0 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
    have : (2 ^ d - 2) % 2 = 0 := by omega
    simp [this]
  rw [hodd, heven] at hbit_eq
  cases hbit_eq
