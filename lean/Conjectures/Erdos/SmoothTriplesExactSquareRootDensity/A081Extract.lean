import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A061Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A065Sieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Extract.High
/-! # Extracting the transposed progressions at the first scale

The initial correlation is the one on the original word of length P H.
The tested order is s. The order of the extracted progressions is 2^s.
All parameters in the loss are given before the length of the word. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Law ArrayChowla.Sieve ArrayChowla.Raise

variable {s u K P J H R d : ℕ} {B : ℤ → ℂ} {δ τ : ℝ} {W : IntegerWaves}

def shortLength (d u : ℕ) : ℕ := 2^(u+d)

def auxStep (H K : ℕ) : ℕ := H / (4*K)

def transposeDepth (c d u : ℕ) : ℕ := c * (precision u (u+d+3)+1)

def transposeGain (s c d u : ℕ) : ℝ :=
  ((2⁻¹:ℝ)^precision u (u+d+3) / loss (2^s) (transposeDepth c d u)) ^ (2^(2^s))

theorem transposeGain_pos {c : ℕ} (hc : 0 < c) (s d u : ℕ) :
    0 < transposeGain s c d u := by
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hl := loss_pos (2^s) hr
  unfold transposeGain
  positivity

theorem auxStep_bounds (hK : 0 < K) (hH : 200^4 * (4*K) ≤ H) :
    200^4 ≤ auxStep H K ∧ 4*K*auxStep H K ≤ H ∧ H ≤ 8*K*auxStep H K := by
  have ha : 200^4 ≤ auxStep H K := (Nat.le_div_iff_mul_le (by positivity)).mpr hH
  have hb : H < (4*K)*(auxStep H K + 1) := by
    have hh := Nat.mod_add_div H (4*K)
    have hm := Nat.mod_lt H (by positivity : 0 < 4*K)
    unfold auxStep
    rw [mul_add, mul_one]
    omega
  have hc : auxStep H K + 1 ≤ 2 * auxStep H K := by omega
  refine ⟨ha,Nat.mul_div_le _ _,hb.le.trans ?_⟩
  exact (Nat.mul_le_mul_left (4*K) hc).trans_eq (by ring)

private theorem high_energy {v : ∀ _p : primes P, Fin (P*H) → ℂ}
    (hs : 0 < s) (hK : 0 < K) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hpad : 4*K*J ≤ H) (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Direct W s K δ τ)
    (hv : Raise.LocalRows W.toWaves (primes P) (P*H) 1 v)
    (hc : 4*δ ≤ ‖finiteCorrelation (window (P*H)) B
      (fun x => 𝔼 p ∈ primes P, extend v p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hpad
  have hL : 4*P*J*K ≤ P*H := by
    rw [show 4*P*J*K = P*(4*K*J) by ring]
    exact Nat.mul_le_mul_left _ hpad
  exact (hasRows_of_localRows hv).energy hsup hB hs hK hδ hτ hd (Nat.mul_pos hp' hH)
    (band_nonempty hp) (band_nonempty hj) hL (fun _ h => (mem_primes.mp h).2.pos)
    (fun _ h => (mem_primes.mp h).2.pos) (displacement K) hc

def orderOffset (s : ℕ) : ℕ := Nat.log 2 (diagonalCost s) + 1

/-- All short lengths, the auxiliary scale, and the sieve depth are chosen
before B and the local tests. The direct implication is needed only at the
chosen short length, and only on individual atoms. -/
theorem high_zero (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {δ τ : ℝ} {B : ℤ → ℂ}
      {v : ∀ _p : primes P, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      Raise.LocalRows W.toWaves (primes P) (P*H) 1 v →
      4*δ ≤ ‖finiteCorrelation (window (P*H)) B (fun x => 𝔼 p ∈ primes P, extend v p x)‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨c,hc,hcal⟩ := calibrated_rows hs
  refine ⟨c,hc,?_⟩
  intro u P H W δ τ B v d K J R hH hp hP hsup hB hδ hτ hcost hd hv hcorr
  have hK : 0 < K := by unfold K shortLength; positivity
  have hd' : diagonalCost s < 2^d :=
    Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) _
  have hk : diagonalCost s * 2^u < K := by
    rw [show K = 2^d * 2^u by unfold K shortLength; rw [Nat.add_comm, pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hd' (by positivity)
  obtain ⟨hj,hpad,hupper⟩ := auxStep_bounds hK hH
  have hlow : 2*K*J ≤ H := (Nat.mul_le_mul_right J
    (Nat.mul_le_mul_right K (by decide : 2 ≤ 4))).trans hpad
  have hratio : (H:ℝ) ≤ 2^(u+d+3) * (J:ℝ) := by
    have he : 2^(u+d+3) = 8*K := by
      unfold K shortLength
      rw [pow_add, Nat.mul_comm]
      rfl
    exact_mod_cast (show H ≤ 2^(u+d+3)*J by rw [he]; exact hupper)
  have hen := high_energy hs hK hp hj hpad hsup hB hδ hτ hd hv hcorr
  exact hcal hk (le_refl R) hP hp hj hlow hratio hsup hB
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)).trans hen)

end ArrayChowla.Extract
end
end

-- Chowla.Extract.Finite
/-! # Weighted extraction on finite blocks

Pass to the uniform prime band by diluting each test individually and
setting all unused tests to zero. The loss is at most the largest ratio
of a prime weight to its mass under the uniform law on the whole band. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical ComplexConjugate

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Law ArrayChowla.Sieve ArrayChowla.Raise
open ArrayChowla.Entropy ArrayChowla.Entropy.Row ArrayChowla.Levels

variable {N P s : ℕ} {S T : Finset ℕ} {D : ℝ} {w : S → ℝ} {W : IntegerWaves}
  {B : Fin N → ℂ} {v : ∀ _p : S, Fin N → ℂ}

/-- Pad a finite block by zero on both sides. -/
def padWord (B : Fin N → ℂ) (x : ℤ) : ℂ :=
  if h : 0 ≤ x ∧ x < N then B ⟨x.toNat,by omega⟩ else 0

theorem padWord_supported (B : Fin N → ℂ) : Supported N (padWord B) := by
  intro x hx
  exact dite_eq_right (fun h => hx (mem_Ico.mpr h))

theorem padWord_bound (hB : ∀ i, ‖B i‖ ≤ 1) (x : ℤ) : ‖padWord B x‖ ≤ 1 := by
  unfold padWord
  split
  · exact hB _
  · simp

@[simp] theorem padWord_apply (i : Fin N) : padWord B (i.val : ℤ) = B i := by
  rw [padWord, dite_eq_left (by omega)]
  simp

theorem padWord_pair (B : Fin N → ℂ) (C : ℤ → ℂ) :
    finiteCorrelation (window N) (padWord B) C = pair B (fun i => C i.val) := by
  have hw : (window N).card = N := by rw [Reverse.window, Int.card_Ico]; omega
  simp only [finiteCorrelation, expect_eq_sum_div_card, hw, pair, cav, uniformLaw,
    Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum,
    div_eq_inv_mul, Complex.star_def]
  symm
  apply congrArg ((N:ℂ)⁻¹ * ·)
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_Ico.mpr (by omega)
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro x hx
    have := mem_Ico.mp hx
    exact ⟨⟨x.toNat,by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _
    simp only [padWord_apply]

def dilute (T : Finset ℕ) (D : ℝ) (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ)
    (p : T) (n : Fin N) : ℂ :=
  if hp : p.val ∈ S then
    ((T.card : ℝ) * w ⟨p,hp⟩ / D) • v ⟨p,hp⟩ n
  else 0

theorem dilute_localRows (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, (T.card : ℝ) * w p ≤ D) (hv : LocalRows W.toWaves S N 1 v) :
    LocalRows W.toWaves T N 1 (dilute T D w v) := by
  intro p b
  by_cases hp : p.val ∈ S
  · obtain ⟨a,ha,he⟩ := hv ⟨p,hp⟩ b
    let t := (T.card : ℝ) * w ⟨p,hp⟩ / D
    have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) hD.le
    have ht' : t ≤ 1 := (div_le_one hD).mpr (hcap _)
    refine ⟨t • a, (ha.scale t).mono (by simpa) (by simpa), ?_⟩
    intro n hn
    rw [dilute, dite_eq_left hp, he _ hn]
    rfl
  · refine ⟨0,Waves.Scaled.zero _ _,?_⟩
    intro n _
    rw [dilute, dite_eq_right hp]
    rfl

theorem dilute_mean (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (n : Fin N) :
    (D:ℂ) * (𝔼 p ∈ T, extend (dilute T D w v) p n.val) =
      cav w (fun p => v p n) := by
  have htc : (T.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  have hdc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let F (p : ℕ) := extend (dilute T D w v) p n.val
  have hz : ∀ p ∈ T, p ∉ S → F p = 0 := by
    intro p hp h
    unfold F
    rw [extend, dite_eq_left hp, dite_eq_left (by omega), dilute, dite_eq_right h]
  rw [expect_eq_sum_div_card, ← sum_subset hst hz, ← sum_coe_sort S F, sum_div, mul_sum, cav]
  refine sum_congr rfl fun p _ => ?_
  unfold F
  rw [extend, dite_eq_left (hst p.property), dite_eq_left (by omega), dilute,
    dite_eq_left p.property, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp only [Int.toNat_natCast, Fin.eta]
  field_simp

theorem dilute_pair (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (B : Fin N → ℂ) :
    D * ‖finiteCorrelation (window N) (padWord B)
          (fun x => 𝔼 p ∈ T, extend (dilute T D w v) p x)‖ =
      ‖pair B (fun n => cav w (fun p => v p n))‖ := by
  have hd : ‖(D:ℂ)‖ = D := by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [padWord_pair]
  conv_lhs => lhs; rw [← hd]
  rw [← norm_mul]
  apply congrArg norm
  rw [pair, pair, ← mul_cav]
  refine cav_congr fun n => ?_
  rw [← dilute_mean hD hst hT w v n, map_mul, Complex.conj_ofReal, mul_left_comm]

end ArrayChowla.Extract
end
end

-- Chowla.Extract.Weighted
/-! # The transposed progressions from a finite weighted prime average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Law ArrayChowla.Sieve ArrayChowla.Raise
open ArrayChowla.Entropy.Row ArrayChowla.Levels

variable {s P : ℕ} {S : Finset ℕ} {D : ℝ}

/-- The reciprocal weights have density at most twice the inverse
proportion of retained primes. -/
theorem band_weight_cap (hS : S ⊆ primes P) (hD : 0 < D)
    (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card) (p : S) :
    ((primes P).card:ℝ) * Band.weight S p.val ≤ D := by
  have hprime : ∀ q ∈ S, Nat.Prime q := fun q hq => (mem_primes.mp (hS hq)).2
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr (hprime _ p.property).pos
  have hm := Band.mass_pos hprime ⟨p,p.property⟩
  have he : (S.card:ℝ) ≤ 2 * (p.val:ℝ) * Band.mass S := by
    calc
      _ = ∑ q ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ q ∈ S, 2 * (p.val:ℝ) * (1 / (q:ℝ)) := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (hprime q hq).pos)]
        exact_mod_cast ((mem_primes.mp (hS hq)).1.2.le).trans
          (Nat.mul_le_mul_left 2 (mem_primes.mp (hS p.property)).1.1)
      _ = _ := by rw [← mul_sum, Band.mass]
  rw [Band.weight, ← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos hp hm)]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  exact hcount.trans ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))

/-- Quantitative weighted first-scale extraction. The support of the
prime measure may be a strict subset of the full dyadic band. -/
theorem high_finite (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) (padWord B) := by
  obtain ⟨c,hc,h⟩ := high_zero hs
  refine ⟨c,hc,?_⟩
  intro u P H W D δ τ S w B v d K J R hH hp hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  refine h hH hp hP (padWord_supported B) (padWord_bound hB) hδ hτ hcost hd
    (dilute_localRows hD hw hcap hv) ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hp), show D*(4*δ) = 4*D*δ by ring]
  exact hcorr

end ArrayChowla.Extract
end
end

-- Chowla.Extract.Dyadic
/-! # Dyadic bounds for the finite witness

At each fixed order s, u bits of accuracy require a short length
exponential in u and a prime scale exponential in a quadratic in u.
The transposed progression average loses at most linearly many bits. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Law ArrayChowla.Sieve ArrayChowla.Raise
open ArrayChowla.Entropy.Row ArrayChowla.Levels

variable {s c d u : ℕ}

private lemma depth_upper (c d u : ℕ) :
    transposeDepth c d u ≤ c*(d+22)*(u+1) := by
  rw [transposeDepth, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold precision
  nlinarith

private lemma threshold_upper (s : ℕ) {R : ℕ} (hR : 0 < R) :
    threshold s R ≤ 2^(53*2^s*R^2) := by
  have h1 := Nat.mul_le_mul_right (2^s) (show R+1 ≤ 2*R by omega)
  have h2 : 1 ≤ R * 2^s := Nat.mul_pos hR (by positivity)
  have hm : level s R ≤ 53*2^s*R := by
    unfold level
    linarith only [h1, h2]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.mul_le_mul_left R hm).trans_eq (by ring)

private lemma loss_upper (s : ℕ) :
    ∃ E : ℕ, ∀ R : ℕ, 0 < R → loss s R ≤ (2:ℝ)^(E+9*R) := by
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (lossConstant s) (by norm_num : (1:ℝ)<2)
  refine ⟨E,?_⟩
  intro R hR
  have h : (R:ℝ) ≤ 2^R := by exact_mod_cast R.lt_two_pow_self.le
  rw [pow_add, mul_comm 9 R, pow_mul]
  exact (loss_le s hR).trans (mul_le_mul hE.le
    (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity))

private lemma gain_lower (s d : ℕ) (hc : 0 < c) :
    ∃ A : ℕ, ∀ u : ℕ, (2⁻¹:ℝ)^(A*(u+1)) ≤ transposeGain s c d u := by
  obtain ⟨E,hE⟩ := loss_upper (2^s)
  refine ⟨(d+22+E+9*(c*(d+22))) * 2^(2^s), ?_⟩
  intro u
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hh : precision u (u+d+3) + (E+9*transposeDepth c d u) ≤
      (d+22+E+9*(c*(d+22)))*(u+1) := by
    unfold precision
    nlinarith [depth_upper c d u]
  rw [Nat.mul_right_comm, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hh).trans ?_
  rw [pow_add, inv_pow 2 (E+_), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (loss_pos _ hr) (hE _ hr)

private lemma calibration (s d : ℕ) (hc : 0 < c) :
    ∃ C : ℕ, 0 < C ∧ ∀ u : ℕ,
      200^4 * (4*shortLength d u) ≤ 2^(C*(u+1)) ∧
      200^4 ≤ 2^(C*(u+1)^2) ∧
      threshold (2^s) (transposeDepth c d u) ≤ 2^(C*(u+1)^2) ∧
      (2⁻¹:ℝ)^(C*(u+1)) ≤ transposeGain s c d u := by
  obtain ⟨A,hA⟩ := gain_lower s d hc
  let B := 53*2^(2^s)*(c*(d+22))^2
  let C := A+B+d+34
  refine ⟨C,by unfold C; omega,?_⟩
  intro u
  have hc' : d+34 ≤ C := by unfold C; omega
  refine ⟨?_,?_,?_,?_⟩
  · have h : 200^4 * 4 ≤ (2:ℕ)^34 := by decide
    rw [← Nat.mul_assoc, shortLength]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · exact (show 200^4 ≤ (2:ℕ)^34 by decide).trans (Nat.pow_le_pow_right (by decide)
      ((show 34 ≤ C by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
    refine (threshold_upper _ hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (depth_upper c d u) 2)).trans ?_
    rw [mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (show B ≤ C by unfold C; omega)
  · exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
      (Nat.mul_le_mul_right _ (show A ≤ C by unfold C; omega))).trans (hA u)

/-- One constant controls the required lengths and resulting signal. -/
theorem high_dyadic (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let K := shortLength (orderOffset s) u
      let J := auxStep H K
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2) ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) < rows (2^s) (padded (P*H) J) (primes J) (padWord B) := by
  obtain ⟨c,hc,h⟩ := high_finite hs
  obtain ⟨C,hC,hcal⟩ := calibration s (orderOffset s) hc
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ S w B v K J hH hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hcal u
  exact h₄.trans_lt (h (h₁.trans hH) (h₂.trans hP) (h₃.trans hP) hS hD hw hcap
    hB hδ hτ hcost hd hv hcorr)

end ArrayChowla.Extract
end
end

-- Chowla.Minimax.High
/-! # Quantitative input from the high-order extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3

namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract

/-- An arbitrary cost-one pairing of squared signal η²/4 forces Gowers uniformity
norm at least ρ on its first input. -/
def High (W : IntegerWaves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (k : ℕ) (η ρ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W.toWaves P N 1 v →
    ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
      η^2 / 4 ≤ ‖pair B (mixture w v)‖ →
        ρ ≤ finiteSupportGowersNorm k (window N) (padWord B)

variable {N k : ℕ} {W : IntegerWaves} {P : Finset ℕ} {w : P → ℝ} {η ρ τ : ℝ}

/-- Restrict the global tests to the finite block under consideration. -/
def tests (N : ℕ) (Good : (ℤ → ℂ) → Prop) : Set (Block N) :=
  {g | ∃ U, Good U ∧ g = fun i : Fin N => U i.val}

theorem tests_bound {Good : (ℤ → ℂ) → Prop}
    (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1) :
    ∀ x ∈ tests N Good, ∀ i, ‖x i‖ ≤ 1 := by
  rintro x ⟨U,hU,rfl⟩ i
  exact hG _ hU _

theorem High.witness {Good : (ℤ → ℂ) → Prop} (h : High W P N w k η ρ)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window N, ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window N) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window N) f U‖) :
    Witness W.toWaves P N w (tests N Good) η τ := by
  intro v hv B hB hcorr
  obtain ⟨U,hU,hu⟩ := hinv _ (fun x _ => padWord_bound hB x) (h _ hv B hB hcorr)
  exact ⟨_,⟨U,hU,rfl⟩, by rwa [padWord_pair] at hu⟩

end ArrayChowla.Minimax
end
end
