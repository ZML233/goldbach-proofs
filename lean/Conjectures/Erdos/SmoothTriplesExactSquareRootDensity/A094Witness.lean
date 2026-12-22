import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A062Direct
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A081Extract
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A083Prefix
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A088Sample

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Witness.Long
/-! # Full-interval detection from the long prime rows

The prime law may be any nonnegative weights on a subset of the dyadic
band. Only an upper bound on their density relative to the whole band
is required.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Entropy.Row

variable {P H s : ℕ}

theorem long_rows {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
    {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ}
    (hs : 0 < s) (hP : 200^4 ≤ P) (hH : 0 < H)
    (hS : S ⊆ primes P) (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, ((primes P).card:ℝ) * w p ≤ D) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Extract.Direct W s H δ τ)
    (hv : LocalRows W.toWaves S (P*H) 1 v)
    (hc : 4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖) :
    τ^(2^s) * δ ≤ rows s H (primes P) (padWord B) := by
  have hv' := dilute_localRows hD hw hcap hv
  have hp : 0 < P := by omega
  refine ArrayChowla.Direct.rows_of_hasRows (hasRows_of_localRows hv') hs hp hH rfl
    (band_nonempty hP) (fun _ h => (mem_primes.mp h).1) (padWord_supported B)
    (padWord_bound hB) hδ hτ hd ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hP), show D * (4 * δ) = 4 * D * δ by ring]
  exact hc

/-- Long rows, at order s before concatenation. All scale constants
    are chosen independently of the signal precision u. -/
theorem high_long (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s H δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s)
        (window (P*H)) (padWord B) := by
  obtain ⟨A,hA,hjoin⟩ := join_dyadic hs
  refine ⟨2*A,by omega,?_⟩
  intro u P H W D δ τ S w B v hp hh hS hD hw hcap hB hδ hτ hcost hd hv hc
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega : 34 ≤ 2*A*(u+1))).trans hp)
  have hP : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hrow := long_rows hs hp' hH hS hD hw hcap hB hδ hτ hd hv hc
  have hu : A * (u+1) ≤ 2*A*(u+1) := by rw [Nat.mul_assoc]; omega
  have hn : (2:ℕ)^(A*(u+1))*P^2 ≤ P*H := by
    rw [show 2^(A*(u+1))*P^2 = P * (2^(A*(u+1))*P) by ring]
    exact Nat.mul_le_mul_left P ((Nat.mul_le_mul_right P
      (Nat.pow_le_pow_right (by decide) hu)).trans hh)
  rw [Nat.mul_assoc] at hp
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hu).trans ?_
  exact hjoin hp hn (padWord_supported B) (padWord_bound hB) hH
    (Nat.le_mul_of_pos_left H hP) le_rfl (hcost.trans hrow)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Short
/-! # Full-interval detection by transposing prime steps

For the first scale the original prime can exceed the local word length.
Use the short-grid estimate first and concatenate along its auxiliary primes.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Entropy.Row

variable {P H s : ℕ}

private theorem short_scale (A B d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ B ≤ C ∧ ∀ u : ℕ,
      let v := A*(B*(u+1)+1)
      v ≤ C*(u+1) ∧ 2^(2*v) * (4*shortLength d u) ≤ 2^(C*(u+1)) := by
  let C := 2*(A*(B+1))+B+d+4
  refine ⟨C, by unfold C; omega, by unfold C; omega, ?_⟩
  intro u v
  have h : 2*v + (2 + (u+d)) ≤ C*(u+1) := by
    unfold v C
    nlinarith
  refine ⟨by omega, ?_⟩
  rw [shortLength, show 4 = (2:ℕ)^2 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem short_cover {b J : ℕ} (hJ : J ≤ H)
    (hP : 2^b * H ≤ P) : 2^b * J^2 ≤ P*H := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hJ).trans hP) hJ

/-- Short rows. The auxiliary grid has a prescribed length depending only
    on the detection order and signal precision. -/
theorem high_short (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let K := shortLength (orderOffset s) u
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder (2^s))
        (window (P*H)) (padWord B) := by
  obtain ⟨A, _, hjoin⟩ := join_dyadic (show 0 < (2:ℕ)^s by positivity)
  obtain ⟨B, _, h⟩ := high_dyadic hs
  obtain ⟨C,hC,hBC,hsz⟩ := short_scale A B (orderOffset s)
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ S w f v K hH hP hS hD hw hcap hf hδ hτ hcost hd hv hc
  let J := auxStep H K
  let b := A * (B*(u+1)+1)
  obtain ⟨hb,hj⟩ := hsz u
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hh : 2^(B*(u+1)) ≤ H :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans hH
  have hp : 2^(B*(u+1)^2) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans
      ((Nat.le_mul_of_pos_right _ hH').trans hP)
  have hrow := h hh hp hS hD hw hcap hf hδ hτ hcost hd hv hc
  have hK : 0 < K := by unfold K shortLength; positivity
  have hJ : 2^(2*b) ≤ J := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr (hj.trans hH)
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have h₀ : b ≤ C*(u+1)^2 := hb.trans (Nat.mul_le_mul_left C
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have hN : 2^b * J^2 ≤ P*H :=
    short_cover (Nat.div_le_self _ _) ((Nat.mul_le_mul_right H
      (Nat.pow_le_pow_right (by decide) h₀)).trans hP)
  have hn : J ≤ P*H :=
    (Nat.div_le_self H (4*K)).trans (Nat.le_mul_of_pos_left _ hP')
  have heq : padded (P*H) J = rowLength (P*H) J 0 := by simp [padded, rowLength]
  obtain ⟨hM,hMN,hcover⟩ := rowLength_spec hj' hn (by omega : 0 < J)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hb).trans ?_
  exact hjoin hJ hN (padWord_supported f) (padWord_bound hf) hM hMN hcover hrow.le

end ArrayChowla.Witness
end
end

-- Chowla.Witness.High
/-! # High-order detection for the minimax argument -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

variable {P H s : ℕ}

theorem joinOrder_ge_two (hs : 2 ≤ s) : 2 ≤ joinOrder s := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold joinOrder
  omega

/-- Long progression branch with the pairing threshold of minimax. -/
theorem long_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s H δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder s) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_long hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hp hh hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hp hh hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

/-- First-scale branch with the pairing threshold of minimax. -/
theorem short_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s (shortLength (orderOffset s) u) δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder (2^s)) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_short hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hh hp hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hh hp hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Eventual
/-! # Detection at fixed precision for sufficiently large scales -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

variable {s : ℕ} {D η κ : ℝ}

theorem exists_precision (s : ℕ) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ u : ℕ, (2⁻¹ : ℝ)^u ≤ κ^(2^s) * (η^2/(16*D)) := by
  obtain ⟨u,h⟩ := exists_pow_lt_of_lt_one (show 0 < κ^(2^s) * (η^2/(16*D)) by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  exact ⟨u,h.le⟩

theorem pairing_budget (η : ℝ) (hD : 0 < D) : 4*D*(η^2/(16*D)) ≤ η^2/4 := by
  exact le_of_eq (by field_simp; ring)

/-- Fixed precision with primes small relative to the long row length. -/
theorem eventual_long (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ P → P^2 ≤ H →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η^2/(16*D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      High W S (P*H) w (joinOrder s) η ρ := by
  obtain ⟨A,_,h⟩ := long_high hs
  obtain ⟨u,hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ)^(A*(u+1)),2^(A*(u+1)),by positivity,by positivity,?_⟩
  intro P H hp hh W hd S hS w hw hcap
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  rw [sq] at hh
  exact h hp ((Nat.mul_le_mul_right P hp).trans hh) hS hD hw hcap (by positivity)
    hκ hu (hd H hH) (pairing_budget η hD)

/-- Fixed precision with primes large relative to the short row length. -/
theorem eventual_short (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ H → H^2 ≤ P →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η^2/(16*D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      High W S (P*H) w (joinOrder (2^s)) η ρ := by
  obtain ⟨A,_,h⟩ := short_high hs
  obtain ⟨u,hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ)^(A*(u+1)),2^(A*(u+1)^2),by positivity,by positivity,?_⟩
  intro P H hh hp W hd S hS w hw hcap
  have hH : 2^(A*(u+1)) ≤ H := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left A (show u+1 ≤ (u+1)^2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh
  rw [sq] at hp
  exact h hH ((Nat.mul_le_mul_right H hh).trans hp) hS hD hw hcap (by positivity)
    hκ hu (hd _ (by unfold shortLength; positivity)) (pairing_budget η hD)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Stages
/-! # The two branches at every stage H = H₀ Pʲ -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

variable {s : ℕ}

/-- The full-interval order on stage j, for local order s. -/
def stageOrder (s j : ℕ) : ℕ :=
  if j = 0 then joinOrder (2^s) else joinOrder s

theorem stageOrder_ge_two (hs : 2 ≤ s) (j : ℕ) : 2 ≤ stageOrder s j := by
  unfold stageOrder
  split
  · exact joinOrder_ge_two (by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      omega)
  · exact joinOrder_ge_two hs

theorem weaker {W : IntegerWaves} {S : Finset ℕ} {N k : ℕ} {w : S → ℝ} {η ρ ρ' : ℝ}
    (h : High W S N w k η ρ) (hr : ρ' ≤ ρ) : High W S N w k η ρ' :=
  fun v hv B hB hc => hr.trans (h v hv B hB hc)

/-- One bound works at every stage. The row length H is written explicitly
    to allow the use of either factorization in a dependent type. -/
theorem high_stages (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H H₀ j : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      H = H₀ * P^j → 2^(C*(u+1)^2) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      (∀ M, 0 < M → Extract.Direct W s M δ τ) → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨A,hA,hshort⟩ := short_high hs
  obtain ⟨B,_,hlong⟩ := long_high hs
  let C := max A B
  refine ⟨C,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro u P H H₀ j W D δ τ η S w hh hh₀ hp hS hD hw hcap hδ hτ hcost hd he
  have hH₀ : 0 < H₀ := lt_of_lt_of_le (by positivity) hh₀
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hc : 2^(C*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (show u+1 ≤ (u+1)^2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh₀
  rw [sq] at hp
  by_cases hj : j = 0
  · rw [stageOrder, ite_eq_left hj]
    rw [hj,pow_zero,mul_one] at hh
    subst H
    have ha : A*(u+1) ≤ C*(u+1) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hh' : 2^(A*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) ha).trans hc
    have hp' : 2^(A*(u+1)^2)*H₀ ≤ P :=
      (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (le_max_left _ _))).trans hh₀)).trans hp
    exact weaker (hshort hh' hp' hS hD hw hcap hδ hτ hcost
      (hd _ (by unfold shortLength; positivity)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
  · rw [stageOrder, ite_eq_right hj]
    have hb : B*(u+1) ≤ C*(u+1) := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hh' : 2^(B*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) hb).trans hc
    have hp' := hh'.trans ((Nat.le_mul_of_pos_right H₀ hH₀).trans hp)
    have hu : P ≤ P^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right hP (show 1 ≤ j by omega)
    have hH : 2^(B*(u+1))*P ≤ H := (Nat.mul_le_mul hh' hu).trans_eq hh.symm
    exact weaker (hlong hp' hH hS hD hw hcap hδ hτ hcost
      (hd _ (lt_of_lt_of_le (by positivity) hH)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Scale
/-! # Exponential calibration of the dyadic witness -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

open Real

theorem exp_neg_le_dyadic {u : ℕ} {x : ℝ} (h : (u : ℝ) ≤ x) :
    exp (-x) ≤ (2⁻¹:ℝ)^u := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_inv, mul_neg,
    neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg u)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] :
      Real.log 2 ≤ 1)).trans h

theorem dyadic_le_exp_neg {u : ℕ} {x : ℝ} (h : 2*x ≤ (u : ℝ)) :
    (2⁻¹:ℝ)^u ≤ exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hl : Real.log (2⁻¹:ℝ) ≤ -(1/2:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg u)]

theorem dyadic_le_length {u H : ℕ} {x : ℝ} (hu : (u : ℝ) ≤ x)
    (hh : exp x ≤ H) : 2^u ≤ H := by
  have h : (2:ℝ)^u ≤ H := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (2:ℝ)^u ≤ (exp 1)^u := pow_le_pow_left₀ (by norm_num) he _
      _ = exp u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ exp x := Real.exp_le_exp.mpr hu
      _ ≤ H := hh
  exact_mod_cast h

/-- Express the local precision as an integer number of binary digits. -/
theorem binary_precision (s : ℕ) {c : ℕ} (hc : 2 ≤ c) {p : ℝ} (hp : 0 ≤ p) :
    ∃ u : ℕ, (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      (u:ℝ) + 1 ≤ (2 * (2:ℝ)^s + 4) * (p + c)^c := by
  let x := (p + c)^c
  let n := (2:ℝ)^s
  let u := ⌈2 * (n*x + p)⌉₊
  have h₀ : (1:ℝ) ≤ p + c := by
    have : (2:ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have h₁ : p + c ≤ x := by
    simpa only [pow_one] using pow_le_pow_right₀ h₀ (show 1 ≤ c by omega)
  have hx : 1 ≤ x := h₀.trans h₁
  have hn : 0 < n := by unfold n; positivity
  refine ⟨u, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_pow, Nat.cast_ofNat, mul_neg,
      ← neg_add]
    exact dyadic_le_exp_neg (Nat.le_ceil _)
  · have hu : (u:ℝ) < 2 * (n*x+p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpc : p ≤ x := (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans h₁
    change (u:ℝ) + 1 ≤ (2*n+4)*x
    linarith

/-- One polynomial in the input precision controls the column lengths,
    the sieve cutoff and the final inverse correlation. -/
theorem precision_bound (s A : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ u : ℕ,
      (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      ((A * (u+1)^2 : ℕ) : ℝ) ≤ (p + C)^C := by
  let K : ℕ := A*(2*2^s+4)^2
  let C : ℕ := K+c*2+1
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro p hp
  obtain ⟨u,hu,hub⟩ := binary_precision s hc hp
  refine ⟨u,hu,?_⟩
  have hk : (K : ℝ) ≤ p + C := by
    have h : (K:ℝ) ≤ C := by exact_mod_cast (show K ≤ C by unfold C; omega)
    exact h.trans (le_add_of_nonneg_left hp)
  have hcc : (c:ℝ) ≤ C := by exact_mod_cast (show c ≤ C by unfold C; omega)
  have h₁ : (1:ℝ) ≤ p + C := by
    have : (2:ℝ) ≤ C := by exact_mod_cast hC
    linarith
  calc
    _ = (A:ℝ)*((u:ℝ)+1)^2 := by push_cast; rfl
    _ ≤ (A:ℝ) * ((2*(2:ℝ)^s+4)*(p+c)^c)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hub _) (Nat.cast_nonneg _)
    _ = (K:ℝ)*(p+c)^(c*2) := by unfold K; push_cast; rw [pow_mul]; ring
    _ ≤ (p+C)*(p+C)^(c*2) :=
      mul_le_mul hk (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hcc) _)
        (by positivity) (by positivity)
    _ = (p+C)^(c*2+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold C; omega)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Family
/-! # Quantitative Gowers detection at all prime-row stages

Only the local direct implication at the chosen precision is required.
The global Gowers order is 2^s − 1 at positive stages, and 2^(2^s) − 1
at stage zero. Both the scale requirement and the inverse detection
threshold are bounded by one exponential of a fixed polynomial.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

open Real

variable {s c : ℕ}

/-- Quantitative full-interval detection in exponential parameters. -/
theorem high_family (hs : 0 < s) (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {P H H₀ j : ℕ} {W : IntegerWaves} {D η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      0 ≤ p → H = H₀ * P^j → exp ((p+C)^C) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      (∀ M, 0 < M → Extract.Direct W s M (exp (-p)) (exp (-((p+c)^c)))) →
      4*D*exp (-p) ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η (exp (-((p+C)^C))) := by
  obtain ⟨A,_,hstage⟩ := high_stages hs
  obtain ⟨C,hC,hb⟩ := precision_bound s A hc
  refine ⟨C,hC,?_⟩
  intro p P H H₀ j W D η S w hp hh hh₀ hP hS hD hw hcap hd he
  obtain ⟨u,hu,hb'⟩ := hb p hp
  have h₀ := dyadic_le_length hb' hh₀
  have hb₁ : A*(u+1) ≤ A*(u+1)^2 := Nat.mul_le_mul_left _ (by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact weaker (hstage hh h₀ hP hS hD hw hcap (exp_pos _).le (exp_pos _) hu hd he)
    (exp_neg_le_dyadic ((Nat.cast_le.mpr hb₁).trans hb'))

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Parameters
/-! # Scale bookkeeping for the direct and inverse estimates -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

open Real

variable {a b c : ℕ}

/-- The precision 5z + c compensates for density exp(2z) and the
    squared signal required by minimax. -/
theorem exp_pairing_budget (c : ℕ) {z : ℝ} (hz : 100 ≤ z) :
    4 * exp (2*z) * exp (-(5*z+c)) ≤ exp (-z)^2 / 4 := by
  have h₁ : (16:ℝ) ≤ exp z := by linarith [add_one_le_exp z]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ = 16 * exp (2*z) * exp (-(5*z+c)) := by ring
    _ ≤ exp z * exp (2*z) * exp (-(5*z+c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) c]

/-- A common exponent absorbs every inverse estimate up to order-bound b. -/
theorem source_scale (c b : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {z : ℝ} {d : ℕ}, 100 ≤ z → 2 ≤ d → d ≤ b →
      let t := (5*z+c+a)^a
      let q := (t+1+d)^d
      2 ≤ t ∧ t ≤ (z+C)^C ∧ 2 ≤ q ∧ q ≤ (z+C)^C := by
  let C := c + a + b + (2*a+1)*b + 10
  refine ⟨C,by unfold C; omega,?_⟩
  intro z d hz hd hdb t q
  have hca : (c:ℝ) + a ≤ C := by exact_mod_cast (show c+a ≤ C by unfold C; omega)
  have hdc : (d:ℝ) ≤ C := by exact_mod_cast (show d ≤ C by unfold C; omega)
  have hx : (6:ℝ) ≤ z+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx' : (1:ℝ) ≤ z+C := by linarith
  have ht : 2 ≤ t := by
    have h : (2:ℝ) ≤ 5*z+c+a := by
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) a]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have ht' : t ≤ (z+C)^(2*a) := by
    rw [pow_mul]
    have h : 5*z+c+a ≤ (z+C)^2 := calc
      _ ≤ 6*(z+C) := by linarith [Nat.cast_nonneg (α := ℝ) C]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)
    have h₀ : 0 ≤ z := by linarith
    exact pow_le_pow_left₀ (by positivity) h _
  have hq : 2 ≤ q := by
    have h : (2:ℝ) ≤ t+1+d := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have hcb : 2*a+1 ≤ (2*a+1)*b := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨ht, ht'.trans (pow_le_pow_right₀ hx' (by unfold C; omega)), hq, ?_⟩
  have h₁ : (1:ℝ) + d ≤ (z+C)^(2*a) :=
    (show (1:ℝ) + d ≤ z+C by linarith).trans (le_self_pow₀ hx' (by omega))
  have h₂ : t + 1 + d ≤ (z+C)^(2*a+1) := calc
    _ ≤ 2 * (z+C)^(2*a) := by linarith
    _ ≤ (z+C) * (z+C)^(2*a) := mul_le_mul_of_nonneg_right
      (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ' _ _).symm
  have h₃ : (2*a+1)*d ≤ C :=
    (Nat.mul_le_mul_left _ hdb).trans (by unfold C; omega)
  refine le_trans (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) h₂ d) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hx' h₃

end ArrayChowla.Witness
end
end

-- Chowla.Prefix.Sample
/-! # Specialization to the initial truncated divisor weights -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy
open ArrayChowla.Entropy.StageBins (Label chosen)

variable {Q P K : ℕ} {A : Finset ℕ} {U V ε δ : ℝ}

/-- Read the exact divisor data supplied by the initial dictionary. -/
def ofWeights (h : Sample.SeedWeights A U V δ Q) : Seed Q :=
  ⟨A, U, V, h.hQ, h.hA, h.hm⟩

theorem ofWeights_loss (h : Sample.SeedWeights A U V δ Q) (u : Cut) :
    I u 1 (fun _ n => (ofWeights h).uncut n - (ofWeights h).weight n) ≤ δ := by
  have he := h.lost u 1
  simp only [Sample.prior_kernel h.hQ h.hA, Nat.cast_one, mul_one] at he
  exact he

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
  (G : Scale s Q P K)

theorem mass_of_weights (h : Sample.SeedWeights A U V δ Q) (u : Cut)
    (hδ : δ ≤ ε) (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) :
    (G.family (ofWeights h)).Mass ε :=
  G.mass _ ((ofWeights_loss h u).trans hδ) hbudget

theorem weight_bound (h : Sample.SeedWeights A U V δ Q) (a : Label s) (n : ℕ) :
    (G.family (ofWeights h)).W a n ≤ V / Divisors.mass A * (Fixed.cap (chosen s a))^2 :=
  mul_le_mul (h.bound n) (Fixed.L_le _ n) (Fixed.L_nonneg _ n) ((h.nonneg n).trans (h.bound n))

theorem weight_cap (h : Sample.SeedWeights A U V δ Q) {R : ℝ}
    (hR : ∀ a, Sample.cap₀ Q * (Fixed.cap (chosen s a))^2 ≤ R)
    (a : Label s) (n : ℕ) : (G.family (ofWeights h)).W a n ≤ R :=
  (G.weight_bound h a n).trans ((mul_le_mul_of_nonneg_right h.capHi (sq_nonneg _)).trans (hR a))

end Scale

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Candidate
/-! # From initial segment arithmetic and the fitted records to a common prime band

Only the row error depends on the fitted messages. All other requirements
come from the initial segment arithmetic, the numerical scales and the common fit.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy
open ArrayChowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ t e : ℝ} {u : Cut} {F N : ℕ} {Y : Obs}
  (hw : Sample.SeedWeights A U V δ Q)
  {σ : Label s → Type} [∀ a, Fintype (σ a)]
  (R : Combine.Records (G.family (ofWeights hw)) B σ)

/-- The row-combining hypotheses from the explicit slot and record data. -/
theorem inputs (hδ : δ ≤ ε) (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (hrecord : ∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P)
    (hf : Fit u F Y (t^2)) (htime : ∀ a, G.T a * P * 32 ≤ F)
    (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε) :
    R.Inputs u ε K F Γ t Y where
  mass := G.mass_of_weights hw u hδ hbudget
  band_pos := hc.band_pos
  length_pos := le_trans (by decide) hc.length
  length := G.length
  bins := G.card_labels
  period := le_rfl
  band_log := hc.log
  band_card := hc.band_card
  records a := hc.records (hrecord a)
  invariant a _ hp := G.W_prime (ofWeights hw) hp a
  fit := hf
  time := htime
  tol := ht
  precise := hprec
  threshold := hc.threshold
  scale := hc.scale
  cap := hc.cap
  fit_error := hc.fit_error ht hprec
  exposure_error := hc.exposure_error

/-- This implication is applied for each proposed suffix separately, before
the average over suffixes is used to fix the common band. -/
theorem candidate (hN : N ≤ K) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (hrecord : ∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P)
    (hf : Fit u F Y (t^2)) (htime : ∀ a, G.T a * P * 32 ≤ F)
    (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε)
    (he : R.meanBefore u Y ≤ e) : Combine.Candidate u ε N e := by
  have hp := G.top
  exact ⟨P, K, by omega, hN, Label s, Hidden (ofWeights hw) s,
    inferInstance, inferInstance, G.family (ofWeights hw), B, σ, inferInstance, R, F, Γ, t, Y,
    G.inputs hw R hδ hbudget hc hrecord hf htime ht hprec, he⟩

end Scale

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Schedule
/-! # Prefix costs on the ordinary schedule

The initial segment reciprocal budget goes to zero uniformly over all choices of
bins. The cap is the product of the stage caps with the initial cap.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
namespace Block

variable {Q r : ℕ}

/-- Quantitative reciprocal budget using only the lower bound on each slot. -/
theorem early_budget (a : Large Q) (s : Fin (h Q) × Fin (k Q) → Slot)
    (hs : ∀ i, log (u Q)^10 ≤ (s i).V) :
    StageBins.budget s ≤ 4848 / log (u Q) := by
  have hw := a.wq
  refine (budget_le s (by positivity) hs).trans ?_
  rw [div_le_div_iff₀ (by positivity) hw]
  have h₁ := mul_le_mul a.hhi a.khi (Nat.cast_nonneg (k Q)) (by positivity)
  have h₂ := pow_le_pow_right₀ a.w1 (show 3 ≤ 10 by decide)
  linarith only [mul_le_mul_of_nonneg_right h₁ hw.le, h₂]

/-- A single threshold for Q suffices, independently of the slots chosen. -/
theorem early_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Fin (h Q) × Fin (k Q) → Slot,
      (∀ i, log (u Q)^10 ≤ (s i).V) →
      exp (StageBins.budget s) - 1 ≤ ε^2 := by
  have he : 0 < log (ε^2 + 1) := log_pos (by linarith only [sq_pos_of_pos hε])
  filter_upwards [large, log_u_atTop.eventually_ge_atTop (4848 / log (ε^2 + 1))]
    with Q a hw s hs
  rw [sub_le_iff_le_add]
  have ht : 4848 / log (u Q) ≤ log (ε^2+1) := by
    rw [div_le_iff₀ a.wq, mul_comm]
    exact (div_le_iff₀ he).mp hw
  exact (exp_le_exp.mpr ((early_budget a s hs).trans ht)).trans_eq (exp_log (by positivity))

theorem B_eq (Q : ℕ) (B₀ : ℝ) (r : ℕ) :
    B Q B₀ r = B₀ * ∏ j : Fin r, (R Q j.val)^2 := by
  induction r with
  | zero => simp [B]
  | succ r ih =>
    rw [B_succ, ih, Fin.prod_univ_castSucc, ← mul_assoc]
    rfl

theorem cap_eq (b : Fin r × Fin (k Q) → Bin) :
    Fixed.cap b = ∏ j : Fin r, Fixed.cap (fun i => b (j,i)) :=
  Fintype.prod_prod_type (fun x => (b x).cap)

theorem cap_le (b : Fin r × Fin (k Q) → Bin) {B₀ : ℝ} (hB : 0 ≤ B₀)
    (hc : ∀ j : Fin r, Fixed.cap (fun i => b (j,i)) ≤ R Q j.val) :
    B₀ * (Fixed.cap b)^2 ≤ B Q B₀ r := by
  rw [B_eq, cap_eq, ← prod_pow]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun j _ => pow_le_pow_left₀ (Fixed.cap_pos _).le (hc j) 2)) hB

end Block

end ArrayChowla.Prefix
end
end

-- Chowla.Minimax.Band
/-! # Finite high-order and inverse-theorem interfaces for Part D

The shorter prime band S is a subset of the full dyadic band. The only
size condition here is H ≥ 2. In particular no special factorization
of H is needed in the small-prime application.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3

namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract Law

variable {P H k : ℕ} {S : Finset ℕ} {D η ρ τ : ℝ}
  {W : IntegerWaves} {Good : (ℤ → ℂ) → Prop}

theorem band (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hwit : Witness W.toWaves S (P*H) (reciprocal S) (tests (P*H) Good) η τ)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η := by
  refine calibrated hS hsub (fun p hp => (mem_primes.mp (hsub hp)).2) ?_ W.relative
    (band_weight_cap hsub hD hcount) hD hτ (tests_bound hG) hwit hlift
  intro p hp
  exact (mem_primes.mp (hsub hp)).1.2.le.trans
    ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))

theorem High.approximation (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window (P*H), ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window (P*H)) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window (P*H)) f U‖)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  band hS hsub hH hD hcount hτ hG (h.witness hinv) hlift

theorem High.approximation_of_inverseOn (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : Sieve.InverseOn k (P*H) (ρ/2) τ Good)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  h.approximation hS hsub hH hD hcount hτ hG
    (fun f hf hg => hinv f hf ((half_lt_self hρ).trans_le hg)) hlift

end ArrayChowla.Minimax
end
end
