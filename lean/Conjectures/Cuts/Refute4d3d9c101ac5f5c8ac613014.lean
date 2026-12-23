import Mathlib
import Conjectures.AiFoundations.HowardRationalEvaluation
import Conjectures.AiFoundations.HowardValueUnique
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterCore
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterHelpers
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Steps12
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Step2
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Steps345
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Step5

namespace RefuteHowardQuarter

/-- Elementary growth bound: for all M >= 200, 10^35 * (M + 2)^10 <= 2^M. -/
lemma ten_pow_mul_le_two_pow {M : ℕ} (hM : 200 ≤ M) :
    10 ^ 35 * (M + 2) ^ 10 ≤ 2 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1 + 2) ^ 10 ≤ 2 * (k + 2) ^ 10 := by
      have hlin : 20 * (k + 1 + 2) ≤ 21 * (k + 2) := by omega
      have hpow : (20 * (k + 1 + 2)) ^ 10 ≤ (21 * (k + 2)) ^ 10 := Nat.pow_le_pow_left hlin 10
      rw [mul_pow, mul_pow] at hpow
      have h21 : 21 ^ 10 ≤ 2 * 20 ^ 10 := by norm_num
      have hmul : 21 ^ 10 * (k + 2) ^ 10 ≤ 2 * 20 ^ 10 * (k + 2) ^ 10 :=
        Nat.mul_le_mul_right _ h21
      have hcomb : 20 ^ 10 * (k + 1 + 2) ^ 10 ≤ 20 ^ 10 * (2 * (k + 2) ^ 10) := by
        calc 20 ^ 10 * (k + 1 + 2) ^ 10
            ≤ 21 ^ 10 * (k + 2) ^ 10 := hpow
          _ ≤ 2 * 20 ^ 10 * (k + 2) ^ 10 := hmul
          _ = 20 ^ 10 * (2 * (k + 2) ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
    calc 10 ^ 35 * (k + 1 + 2) ^ 10
        ≤ 10 ^ 35 * (2 * (k + 2) ^ 10) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (10 ^ 35 * (k + 2) ^ 10) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For d = 2^M with M >= 200, the state count n = card(MDPState d) satisfies n^5 <= d^16. -/
lemma card_mdpState_pow_five_le {M : ℕ} (hM : 200 ≤ M) :
    (Fintype.card (MDPState (2 ^ M))) ^ 5 ≤ (2 ^ M) ^ 16 := by
  set d := 2 ^ M
  have hd20 : 20 ≤ d := by
    have : 2 ^ 5 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set b := Nat.clog 2 (d + 2) + 1
  have hb_le : b ≤ M + 2 := by
    have h1 : d + 2 ≤ 2 ^ (M + 1) := by
      have : 2 ^ (M + 1) = 2 * d := by rw [pow_succ']
      omega
    have h2 : Nat.clog 2 (d + 2) ≤ M + 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h1
    omega
  have hb_pos : 1 ≤ b := by omega
  have hL_le : pathUnit d ≤ 40001 * d ^ 2 * b ^ 2 := by
    unfold pathUnit polyDeg
    have hd2 : 400 ≤ d ^ 2 := by nlinarith
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have hdb : 2 ≤ d ^ 2 * b ^ 2 := by nlinarith
    have hexp : (200 * d * b) ^ 2 = 40000 * d ^ 2 * b ^ 2 := by ring
    have hsplit : 40001 * d ^ 2 * b ^ 2 = 40000 * d ^ 2 * b ^ 2 + d ^ 2 * b ^ 2 := by ring
    change (200 * d * b) ^ 2 + 2 ≤ 40001 * d ^ 2 * b ^ 2
    rw [hexp, hsplit]
    omega
  have hcard_le : Fintype.card (MDPState d) ≤ 10 ^ 7 * d ^ 3 * (M + 2) ^ 2 := by
    rw [card_mdpState]
    have h16 : 16 * d + 4 ≤ 17 * d := by omega
    have h12 : 12 * pathUnit d + 1 ≤ 13 * pathUnit d := by
      have := pathUnit_ge_four (by omega : 3 ≤ d); omega
    have hb2 : b ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left hb_le 2
    calc (16 * d + 4) * (12 * pathUnit d + 1)
        ≤ (17 * d) * (13 * pathUnit d) := Nat.mul_le_mul h16 h12
      _ = 221 * d * pathUnit d := by ring
      _ ≤ 221 * d * (40001 * d ^ 2 * b ^ 2) := Nat.mul_le_mul_left _ hL_le
      _ = 8840221 * d ^ 3 * b ^ 2 := by ring
      _ ≤ 10 ^ 7 * d ^ 3 * b ^ 2 := by
          have : 8840221 ≤ 10 ^ 7 := by norm_num
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ ≤ 10 ^ 7 * d ^ 3 * (M + 2) ^ 2 := Nat.mul_le_mul_left _ hb2
  have hpow5 : (Fintype.card (MDPState d)) ^ 5 ≤ (10 ^ 7 * d ^ 3 * (M + 2) ^ 2) ^ 5 :=
    Nat.pow_le_pow_left hcard_le 5
  have hmain := ten_pow_mul_le_two_pow hM
  calc (Fintype.card (MDPState d)) ^ 5
      ≤ (10 ^ 7 * d ^ 3 * (M + 2) ^ 2) ^ 5 := hpow5
    _ = (10 ^ 35 * (M + 2) ^ 10) * d ^ 15 := by ring
    _ ≤ d * d ^ 15 := Nat.mul_le_mul_right _ hmain
    _ = d ^ 16 := by ring

/-- Bridge lemma: if P t matches liftPol π and coreUpdateOK holds for π -> π',
    then one Howard step on the shifted Fin n MDP yields liftPol π'. -/
lemma howard_fin_step_matches {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hden : 0 < scaleDen hd pf (γ : ℝ))
    (e : MDPState d ≃ Fin (Fintype.card (MDPState d)))
    (π π' : CoreState d → Bool)
    (hok : coreUpdateOK hd pf π π' (γ : ℝ))
    (p : Fin (Fintype.card (MDPState d)) → Bool)
    (v : Fin (Fintype.card (MDPState d)) → ℚ)
    (hp : ∀ s, p (e s) = liftPol π s)
    (hv : ∀ i, v i = ((mdpRew hd pf (e.symm i) (p i)).1 : ℚ) + γ * v (e (mdpNext hd (e.symm i) (p i)))) :
    ∀ s : MDPState d,
      let B := fun i a => ((mdpRew hd pf (e.symm i) a).1 : ℚ) + γ * v (e (mdpNext hd (e.symm i) a))
      (if B (e s) (!(p (e s))) > v (e s) then !(p (e s)) else p (e s)) = liftPol π' s := by
  have hγ0R : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ0
  have hγ1R : (γ : ℝ) < 1 := by exact_mod_cast hγ1
  have h1sub : (1 : ℝ) - (γ : ℝ) ≠ 0 := by linarith
  -- Show W s := (v (e s) : ℝ) - 44 / (1 - γ) equals mdpVal hd pf π γ s!
  let W : MDPState d → ℝ := fun s => (v (e s) : ℝ) - 44 / (1 - (γ : ℝ))
  have hW_bell : ∀ s : MDPState d,
      W s = (mdpRewUnshifted hd pf s (liftPol π s) : ℝ) + (γ : ℝ) * W (mdpNext hd s (liftPol π s)) := by
    intro s
    have hvs := hv (e s)
    rw [e.symm_apply_apply, hp s, mdpRew_val_cast] at hvs
    have hvsR : (v (e s) : ℝ) = (mdpRewUnshifted hd pf s (liftPol π s) : ℝ) + 44 +
        (γ : ℝ) * (v (e (mdpNext hd s (liftPol π s))) : ℝ) := by exact_mod_cast hvs
    dsimp [W]
    rw [hvsR]
    field_simp [h1sub]
    ring
  have hW_eq : W = mdpVal hd pf π (γ : ℝ) := mdpVal_unique hd pf π hγ0R hγ1R hW_bell
  intro s
  dsimp only
  have hshift_cmp : ∀ a : Bool,
      (((mdpRew hd pf (e.symm (e s)) a).1 : ℚ) + γ * v (e (mdpNext hd (e.symm (e s)) a)) > v (e s)) ↔
      ((mdpRewUnshifted hd pf s a : ℝ) + (γ : ℝ) * mdpVal hd pf π (γ : ℝ) (mdpNext hd s a) >
        mdpVal hd pf π (γ : ℝ) s) := by
    intro a
    rw [e.symm_apply_apply, mdpRew_val_cast, ← hW_eq]
    dsimp [W]
    have hcast :
        (((mdpRewUnshifted hd pf s a : ℚ) + 44 + γ * v (e (mdpNext hd s a)) > v (e s))) ↔
        ((mdpRewUnshifted hd pf s a : ℝ) + 44 + (γ : ℝ) * (v (e (mdpNext hd s a)) : ℝ) > (v (e s) : ℝ)) := by
      exact_mod_cast Iff.rfl
    rw [hcast]
    have hconst : (44 : ℝ) + (γ : ℝ) * (44 / (1 - (γ : ℝ))) = 44 / (1 - (γ : ℝ)) := by
      field_simp [h1sub]; ring
    constructor <;> intro h <;> linarith
  cases s with
  | inr pstate =>
    -- Intermediate/dummy states have identical next state and reward for both actions -> tie -> stay false!
    have hsame_next : mdpNext hd (Sum.inr pstate) (!(p (e (Sum.inr pstate)))) =
        mdpNext hd (Sum.inr pstate) (liftPol π (Sum.inr pstate)) := rfl
    have hsame_rew : mdpRewUnshifted hd pf (Sum.inr pstate) (!(p (e (Sum.inr pstate)))) =
        mdpRewUnshifted hd pf (Sum.inr pstate) (liftPol π (Sum.inr pstate)) := rfl
    have hnot : ¬ (((mdpRew hd pf (e.symm (e (Sum.inr pstate))) (!(p (e (Sum.inr pstate))))).1 : ℚ) +
        γ * v (e (mdpNext hd (e.symm (e (Sum.inr pstate))) (!(p (e (Sum.inr pstate)))))) >
        v (e (Sum.inr pstate))) := by
      rw [hshift_cmp, hsame_next, hsame_rew]
      have hb := mdpVal_bellman hd pf π hγ0R hγ1R (Sum.inr pstate)
      linarith
    split_ifs
    rw [hp]; rfl
  | inl u =>
    have hcmp := hshift_cmp (!(p (e (Sum.inl u))))
    rw [hp (Sum.inl u)] at hcmp ⊢
    change ((mdpRew hd pf (e.symm (e (Sum.inl u))) (!(π u))).1 : ℚ) +
        γ * v (e (mdpNext hd (e.symm (e (Sum.inl u))) (!(π u)))) > v (e (Sum.inl u)) ↔ _ at hcmp
    have hcore := howard_core_update hd pf π hγ0R hγ1R hden u
    dsimp only at hcore
    have hiff : (((mdpRew hd pf (e.symm (e (Sum.inl u))) (!(π u))).1 : ℚ) +
        γ * v (e (mdpNext hd (e.symm (e (Sum.inl u))) (!(π u)))) > v (e (Sum.inl u))) ↔
        (if π u then deltaScale hd pf π u (γ : ℝ) < 0 else 0 < deltaScale hd pf π u (γ : ℝ)) :=
      hcmp.trans hcore
    have hupd := hok u
    by_cases hcond : (if π u then deltaScale hd pf π u (γ : ℝ) < 0 else 0 < deltaScale hd pf π u (γ : ℝ))
    · have hl : ((mdpRew hd pf (e.symm (e (Sum.inl u))) (!(π u))).1 : ℚ) +
          γ * v (e (mdpNext hd (e.symm (e (Sum.inl u))) (!(π u)))) > v (e (Sum.inl u)) := hiff.mpr hcond
      simp only [hl, ite_true, liftPol]
      simpa [hcond] using hupd
    · have hl : ¬ (((mdpRew hd pf (e.symm (e (Sum.inl u))) (!(π u))).1 : ℚ) +
          γ * v (e (mdpNext hd (e.symm (e (Sum.inl u))) (!(π u)))) > v (e (Sum.inl u))) := fun h => hcond (hiff.mp h)
      simp only [hl, ite_false, liftPol]
      simpa [hcond] using hupd

/-- If P(t + 1) = P(t), then Howard policy iteration stays constant from t onward. -/
lemma howard_const_after_fixed {n : ℕ} (f : Fin n → Bool → Fin n) (r : Fin n → Bool → Fin 89)
    {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (P : ℕ → Fin n → Bool) (V : ℕ → Fin n → ℚ)
    (hV : ∀ t i, V t i = ((r i (P t i)).val : ℚ) + γ * V t (f i (P t i)))
    (hP : ∀ t i, P (t + 1) i =
      if ((r i (!(P t i))).val : ℚ) + γ * V t (f i (!(P t i))) > V t i then !(P t i) else P t i)
    {t : ℕ} (hfix : P (t + 1) = P t) :
    ∀ s : ℕ, P (t + s) = P t := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hV_eq : V (t + s) = V t := by
      apply Conjectures.AiFoundations.HowardValueUnique n f (fun i a => ((r i a).val : ℚ)) γ hγ0 hγ1
        (P t) (V (t + s)) (V t)
      · intro i; simpa [ih] using hV (t + s) i
      · intro i; exact hV t i
    funext i
    have h1 := hP (t + s) i
    have h2 := hP t i
    have hfix_i : P (t + 1) i = P t i := congrFun hfix i
    rw [ih, hV_eq] at h1
    have : t + (s + 1) = t + s + 1 := by omega
    rw [this, h1, ← h2, hfix_i]

end RefuteHowardQuarter

open RefuteHowardQuarter

theorem Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → N ≤ n →
    ∀ m : ℕ, n^(k+1) ≤ m^(4*k) →
    ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → Fin 89,
    ∀ d : ℚ, 0 < d → d < 1 →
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
  obtain ⟨γ, hγ0, hγ1, hden, hsteps⟩ := exists_counter_gamma hd3 pf
  let n : ℕ := Fintype.card (MDPState d)
  have hn_ge2 : 2 ≤ n := by
    change 2 ≤ Fintype.card (MDPState d)
    rw [card_mdpState]
    have := pathUnit_ge_four hd3
    nlinarith
  have hn_geN0 : N0 ≤ n := by
    have hM_le_d : M ≤ d := le_of_lt Nat.lt_two_pow_self
    have hd_le_n : d ≤ n := by
      change d ≤ Fintype.card (MDPState d)
      rw [card_mdpState]
      have := pathUnit_ge_four hd3
      nlinarith
    omega
  have hpow_cond : n ^ (4 + 1) ≤ d ^ (4 * 4) := card_mdpState_pow_five_le hM200
  let e : MDPState d ≃ Fin n := Fintype.equivFin (MDPState d)
  let f_fin : Fin n → Bool → Fin n := fun i a => e (mdpNext hd3 (e.symm i) a)
  let r_fin : Fin n → Bool → Fin 89 := fun i a => mdpRew hd3 pf (e.symm i) a
  -- Exact rational policy evaluator via HowardRationalEvaluation
  have heval_ex : ∀ p : Fin n → Bool, ∃ v : Fin n → ℚ,
      ∀ i, v i = ((r_fin i (p i)).val : ℚ) + γ * v (f_fin i (p i)) :=
    Conjectures.AiFoundations.HowardRationalEvaluation n f_fin (fun i a => ((r_fin i a).val : ℚ)) γ hγ0 hγ1
  let evalQ (p : Fin n → Bool) : Fin n → ℚ := Classical.choose (heval_ex p)
  have hevalQ : ∀ p i, evalQ p i = ((r_fin i (p i)).val : ℚ) + γ * evalQ p (f_fin i (p i)) :=
    fun p => Classical.choose_spec (heval_ex p)
  -- Define Howard trajectory (P, V) starting from piEnc (bitsOf d 0)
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
  -- Prove by induction on k <= 2^d - 2 that P (5 * k) encodes bitsOf d k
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
  -- Apply the assumed conjecture to obtain t < 2^d with P (t + 1) = P t
  obtain ⟨t, ht_lt, hfix⟩ := hN0 n hn_ge2 hn_geN0 d hpow_cond f_fin r_fin γ hγ0 hγ1 P V hV_spec hP_spec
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
  -- 2^d - 3 is odd while 2^d - 2 is even, contradiction on testBit ... 0!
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
