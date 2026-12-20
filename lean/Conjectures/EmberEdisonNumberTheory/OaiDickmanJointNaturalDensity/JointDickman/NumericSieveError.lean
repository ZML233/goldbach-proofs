import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstFormMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeCommonCell.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
theorem primeProductLogCell_eq {D : Type*} [DecidableEq D]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (B q : ℕ) (lower upper : D → ℝ)
    (hdisjoint : ∀ d e s, s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (w : (Q → Bool) → ℝ) (c : Q → Bool) (u r : (ZMod q)ˣ)
    (hu : (retainedPrimeProduct Q c : ZMod q) = u) (d : D) :
    optionCellMass w (primeProductCell Q (logResidueCell B q lower upper) c) (d, r) =
      ∑ e : Q → Bool,
        if Real.log (retainedPrimeProduct Q e) / B ∈
            Set.Ioc (lower d - Real.log (retainedPrimeProduct Q c) / B)
              (upper d - Real.log (retainedPrimeProduct Q c) / B) ∧
          (retainedPrimeProduct Q e : ZMod q) = (u⁻¹ * r : (ZMod q)ˣ) then w e else 0 := by
  unfold optionCellMass
  apply sum_congr rfl
  intro e _
  have hi := product_cell_iff (B := B) (retainedPrimeProduct_pos Q hQ c)
    (retainedPrimeProduct_pos Q hQ e) u r hu (lower d) (upper d)
  simp only [primeProductCell, logResidueCell_eq_some B q lower upper hdisjoint, hi]

open Classical in

theorem primeCommonLogCell_upper
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (D : Type*) [DecidableEq D], ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ lower upper : D → ℝ,
      (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
      (∀ d, 1 / 2 ≤ lower d) → (∀ d, lower d ≤ upper d) → (∀ d, upper d ≤ 16 / 5) →
      ∀ e : auxiliaryPrimes B → Bool,
      lowPrimeLog (auxiliaryPrimes B) B (1 / 4) e → ∀ d : D, ∀ r : (ZMod q)ˣ,
      optionCellMass (quarterPrimeMass (auxiliaryPrimes B))
        (fun c => primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper) c e) (d, r) ≤
        M * (upper d - lower d) / q.totient + C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨M, C, hM0, hC, hbound⟩ := primeSite_interval_upper hSD hSW hM hMP
    (Or.inl rfl : (1 / 4 : ℝ) = 1 / 4 ∨ (1 / 4 : ℝ) = 1 / 2)
  refine ⟨M, C, hM0, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro D _ q _ hq lower upper hdisjoint hlower horder hupper e he d r
  have hqP := auxiliary_modulus_le_cutoff hB hq
  have hcut : ∀ p ∈ auxiliaryPrimes B, q < p := by
    intro p hp
    have hP : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp hp).2
    exact hqP.trans_lt hP
  let u := ZMod.unitOfCoprime (retainedPrimeProduct (auxiliaryPrimes B) e)
    (retainedPrimeProduct_coprime (auxiliaryPrimes B) (auxiliaryPrimes_prime B) (NeZero.ne q) hcut e)
  let t := Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / (B : ℝ)
  have ht : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have ht' : t ≤ 1 / 4 := he
  have hcomm : (fun c => primeProductCell (auxiliaryPrimes B)
      (logResidueCell B q lower upper) c e) =
      primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper) e := by
    funext c
    simp only [primeProductCell, Nat.mul_comm]
  rw [hcomm, primeProductLogCell_eq _ (auxiliaryPrimes_prime B) B q lower upper
    hdisjoint _ e u r rfl d]
  have hb := hboundB (lower d - t) (upper d - t) (by linarith [hlower d])
    (by linarith [horder d]) (by linarith [hupper d]) q hq (u⁻¹ * r)
  simpa only [quarterPrimeMass_eq, t, sub_sub_sub_cancel_right] using hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeChannelMarginal.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
theorem primeLogCell_eq {D : Type*} [DecidableEq D]
    (Q : Finset ℕ) (B q : ℕ) (lower upper : D → ℝ)
    (hdisjoint : ∀ d e s, s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (w : (Q → Bool) → ℝ) (d : D) (r : (ZMod q)ˣ) :
    optionCellMass w (fun x => logResidueCell B q lower upper (retainedPrimeProduct Q x)) (d, r) =
      ∑ x : Q → Bool, if Real.log (retainedPrimeProduct Q x) / B ∈ Set.Ioc (lower d) (upper d) ∧
          (retainedPrimeProduct Q x : ZMod q) = r then w x else 0 := by
  unfold optionCellMass
  apply sum_congr rfl
  intro x _
  simp only [logResidueCell_eq_some B q lower upper hdisjoint]

open Classical in

theorem primeChannelMarginal_upper
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (D : Type*) [DecidableEq D], ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ lower upper : D → ℝ,
      (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
      (∀ d, 1 / 4 ≤ lower d) → (∀ d, lower d ≤ upper d) → (∀ d, upper d ≤ 16 / 5) →
      ∀ d : D, ∀ r : (ZMod q)ˣ,
      independentCellMarginal (quarterPrimeMass (auxiliaryPrimes B))
        (quarterPrimeMass (auxiliaryPrimes B))
        (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper)) (d, r) ≤
        M * (upper d - lower d) / q.totient + C * (B : ℝ) ^ (-(80 : ℝ)) +
          9 / (8 * (auxiliaryCutoff B : ℝ)) := by
  obtain ⟨M, C, hM0, hC, hbound⟩ := primeSite_interval_upper hSD hSW hM hMP
    (Or.inr rfl : (1 / 2 : ℝ) = 1 / 4 ∨ (1 / 2 : ℝ) = 1 / 2)
  refine ⟨M, C, hM0, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro D _ q _ hq lower upper hdisjoint hlower horder hupper d r
  have hcut : ∀ p ∈ auxiliaryPrimes B, auxiliaryCutoff B < p := by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have hN : auxiliaryCutoff B ≠ 0 := pow_ne_zero _ (by omega)
  have he := independentPrimeMarginal_fair_error (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    hN hcut (logResidueCell B q lower upper) (d, r)
  rw [primeLogCell_eq _ B q lower upper hdisjoint] at he
  have hw : (fun p : auxiliaryPrimes B => 1 / (2 * (p.val : ℝ))) =
      (fun p : auxiliaryPrimes B => (1 / 2 : ℝ) / p.val) := by
    funext p
    ring
  rw [hw] at he
  have hb := hboundB (lower d) (upper d) (hlower d) (horder d) (hupper d) q hq r
  have he' := (abs_le.mp he).2
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeRampLocalLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter MeasureTheory
open scoped Topology

open Classical in
noncomputable def rampIntervalIntegral (f : ℝ → ℝ) (lo hi a b t : ℝ) : ℝ :=
  (∫ θ in lo..hi, clippedIntervalIntegral f θ a b t) / (hi - lo)

open Classical in

theorem primeRampCell_local_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ v : ℕ → ℝ, v 0 = squarefreeLeadingConstant (1 / 4) ∧ 0 < v 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (D : Type*) [DecidableEq D], ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ lo hi : ℝ, (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ lo → lo < hi →
        ∀ lower upper : D → ℝ,
        (∀ d e s, s ∈ Set.Ioc (lower d) (upper d) → s ∈ Set.Ioc (lower e) (upper e) → d = e) →
        (∀ d, upper d ≤ 16 / 5) → ∀ c : auxiliaryPrimes B → Bool, ∀ d : D, ∀ r : (ZMod q)ˣ,
        |optionCellMass
            (fun e => quarterPrimeMass (auxiliaryPrimes B) e *
              averagingRamp lo hi (Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B))
            (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper) c) (d, r) -
          rampIntervalIntegral (scaledRoughDensity v (1 / 4) H B)
            lo hi (lower d) (upper d)
            (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B) / q.totient| ≤
          C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨v, hv, hvpos, H, C, hC, hbound⟩ := highExclusiveLogCell_threshold_law hSD hSW hM
  refine ⟨v, hv, hvpos, H, C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro D _ q _ hq lo hi hlo hlohi lower upper hdisjoint hupper c d r
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hlopos : 0 < lo := (Real.rpow_pos_of_pos hBpos _).trans_le hlo
  have hip := (scaledClippedProfile_intervalIntegrable v (1 / 4) H B
    hlopos hlohi.le (lower d) (upper d)
    (Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)).div_const (q.totient : ℝ)
  have herr := rampCellMass_local_error
    (quarterPrimeMass (auxiliaryPrimes B))
    (primeProductCell (auxiliaryPrimes B) (logResidueCell B q lower upper))
    (fun e => Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B)
    c (d, r) hlohi _ hip (fun θ hθ =>
      hboundB D q hq θ (hlo.trans hθ.1) lower upper hdisjoint hupper c d r)
  simpa only [rampIntervalIntegral, intervalIntegral.integral_div, div_div, mul_comm] using herr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/NumericSieveError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology


theorem numeric_sieve_scaled_error_tendsto {g a : ℝ} (ha : 0 < a) (hga : g < a) (D : ℝ) :
    Tendsto (fun B : ℝ => 32*B^(D+2)*Real.exp (3*B^g-B^a)) atTop (𝓝 0) := by
  have hp := (power_div_power_tendsto_zero hga).const_mul 3
  have hl := (log_power_div_power_tendsto_zero 1 ha).const_mul (D+2)
  have hc := (power_div_power_tendsto_zero ha).const_mul (Real.log 32)
  have hq : Tendsto (fun B : ℝ =>
      3*(B^g/B^a)-1+(D+2)*(Real.log B/B^a)+Real.log 32/B^a) atTop (𝓝 (-1)) := by
    simpa only [Real.rpow_one,Real.rpow_zero,one_div,mul_zero,zero_sub,sub_zero,
      (add_zero),mul_one,mul_inv_rev,div_eq_mul_inv,one_mul] using ((hp.sub_const 1).add hl).add hc
  have he := hq.neg_mul_atTop (by norm_num : (-1 : ℝ) < 0) (tendsto_rpow_atTop ha)
  have hlim := Real.tendsto_exp_atBot.comp he
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  dsimp
  have hBa := (Real.rpow_pos_of_pos hB a).ne'
  have hident : (3*(B^g/B^a)-1+(D+2)*(Real.log B/B^a)+Real.log 32/B^a)*B^a =
      Real.log 32+(D+2)*Real.log B+(3*B^g-B^a) := by field_simp; ring
  rw [hident,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 32)]
  simp only [Real.rpow_def_of_pos hB]
  congr 2
  congr 1
  ring

theorem numeric_sieve_remainder_small {g a : ℝ} (ha : 0 < a) (hga : g < a) (D : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (W : ℝ), 0 < j → (j : ℝ) ≤ (B : ℝ)^2 →
      Real.exp ((B : ℝ)^a)/4 ≤ W →
      4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W ≤
        (B : ℝ)^(-D)/(j : ℝ) := by
  have hlim := (numeric_sieve_scaled_error_tendsto ha hga D).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with B hsmall hB
  intro j W hj hjB hW
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hW0 : 0 < W := (by positivity : 0 < Real.exp ((B : ℝ)^a)/4).trans_le hW
  let E := Real.exp ((B : ℝ)^g)
  have hE1 : 1 ≤ E := Real.one_le_exp_iff.mpr (Real.rpow_nonneg hB0.le _)
  have hZ : (numericAdditionSieveCutoff B g : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
  have herr : 4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W ≤
      32*Real.exp (3*(B : ℝ)^g-(B : ℝ)^a) := by
    calc
      _ ≤ (4*(2*E)*E^2)/(Real.exp ((B : ℝ)^a)/4) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hW
        gcongr
        linarith only [hZ,hE1]
      _ = _ := by
        dsimp only [E]
        rw [Real.exp_sub,show (3 : ℝ)*(B : ℝ)^g = (B : ℝ)^g+2*(B : ℝ)^g by ring,
          Real.exp_add,show Real.exp (2*(B : ℝ)^g) = Real.exp ((B : ℝ)^g)^2 by
            simpa only [Nat.cast_ofNat] using Real.exp_nat_mul ((B : ℝ)^g) 2]
        ring
  have hpow : (B : ℝ)^(D+2) = (B : ℝ)^D*(B : ℝ)^2 := by
    rw [Real.rpow_add hB0,Real.rpow_two]
  have hepos : 0 ≤ 32*Real.exp (3*(B : ℝ)^g-(B : ℝ)^a) := by positivity
  have hmul : (32*Real.exp (3*(B : ℝ)^g-(B : ℝ)^a))*(j : ℝ)*(B : ℝ)^D ≤ 1 := by
    calc
      _ ≤ (32*Real.exp (3*(B : ℝ)^g-(B : ℝ)^a))*(B : ℝ)^2*(B : ℝ)^D := by gcongr
      _ = 32*(B : ℝ)^(D+2)*Real.exp (3*(B : ℝ)^g-(B : ℝ)^a) := by rw [hpow]; ring
      _ ≤ 1 := hsmall
  have hmain : 32*Real.exp (3*(B : ℝ)^g-(B : ℝ)^a) ≤ (B : ℝ)^(-D)/(j : ℝ) := by
    rw [Real.rpow_neg hB0.le]
    apply (le_div_iff₀ hj0).mpr
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr hmul
  exact herr.trans hmain

end JointDickman

end OAI

end
