import Conjectures.Erdos.Oai14Beal.AuxWindowPriceCostReduction
import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.BosePart02
import Conjectures.Erdos.Oai14Beal.BosePart03
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.DegreePart03
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Erdos.Oai14Beal.GaussPart02
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Erdos.Oai14Beal.SegrePart01
import Conjectures.Erdos.Oai14Beal.SensorPart01
import Conjectures.Erdos.Oai14Beal.SensorPart02
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fintype.BigOperators

section FileGBSystem
/-!
# 实际窗口价格系统及其冷系统的有限域下界

Adapted for this file from the Goldbach public source snapshot, modules
WindowProtocolPart01 and WindowPricePart02 with notices preserved below.
The local identity for log prices uses the product formula as in
CyclicPart03 lines 114–127. Unrelated file dependencies are removed.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/WindowProtocol/Near.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Asymptotic
open Filter

variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}

def Near (x : Asymptotic U) (r ε : ℝ) : Prop :=
  |x - const U r| ≤ const U ε

lemma Near.lower (h : Near x r ε) : const U (r-ε) ≤ x := by
  rw [map_sub, sub_le_comm]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h)

lemma Near.upper (h : Near x r ε) : x ≤ const U (r+ε) := by
  rw [map_add, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans h

lemma Near.sub (h : Near x r (ε/2)) (h' : Near y s (ε/2)) :
    Near (x-y) (r-s) ε := by
  rw [Near, map_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (by rw [← map_add, add_halves]))

lemma Near.diff (h : Near (x-b) r (ε/2)) (h' : Near (y-b) s (ε/2)) :
    Near (x-y) (r-s) ε := by simpa using h.sub h'

lemma Near.smul {g : ℝ} (hg : 0 < g) (h : Near x r (ε/g)) : Near (g • x) (g*r) ε := by
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U (ε/g) by rw [← const_mul, mul_div_cancel₀ _ hg.ne'],
    ← smul_neg]
  exact ⟨smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le⟩

def Tracks (f : ℝ → Asymptotic U) (r : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε

namespace Tracks
variable {f g c : ℝ → Asymptotic U}

lemma diff (h : Tracks (fun t => f t - c t) r) (h' : Tracks (fun t => g t - c t) s) :
    Tracks (fun t => f t - g t) (r-s) := by
  intro ε hε
  exact ((h _ (half_pos hε)).and (h' _ (half_pos hε))).mono fun _ p => p.1.diff p.2

lemma smul {a : ℝ} (h : Tracks f r) (ha : 0 < a) : Tracks (fun t => a • f t) (a*r) :=
  fun _ hε => (h _ (div_pos hε ha)).mono fun _ => Near.smul ha

lemma le (h : Tracks f r) (h' : Tracks g s) (hle : ∀ t, f t ≤ g t) : r ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := ((h _ (half_pos hε)).and (h' _ (half_pos hε))).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp (ht.lower.trans ((hle t).trans ht'.upper))

lemma eq (h : Tracks f r) (h' : Tracks g s) (he : ∀ t, f t = g t) : r = s :=
  le_antisymm (h.le h' fun t => (he t).le) (h'.le h fun t => (he t).ge)

end Tracks
end OAI.NumberTheory.Beal.Asymptotic

end
end
end

/- OAI/NumberTheory/Beal/WindowProtocol/Fee.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

def fee [Finite X] [Fintype D] : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms)

def discount (κ : ℝ) (i : D) := -κ * (P.win i).tau

def Covered (V : Finset (FinPlace K)) : Prop :=
  ∀ i v, v ∉ V → v.abv (P.win i).d = 1

omit [NumberField K] in
lemma weight_pos (i : D) : 0 < P.weight i :=
  div_pos (P.win i).cut.I.mass_pos (P.base i).pos

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end
end

/- OAI/NumberTheory/Beal/WindowProtocol/RMS.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N) [Finite X]

def rad (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) : ℝ :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖

def radius (σ : K →+* ℂ) (i : D) (t : P.Term i) : ℝ :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau

private def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3

private lemma parts_le (c : Cut) : (c.parts.card : ℝ) ≤ partsBound c := by
  unfold partsBound
  split
  · simp [c.parts_self ‹_›]
  · exact_mod_cast c.card_parts_le_three

local instance : Fintype X := Fintype.ofFinite X

private def moment (w : Win K A) (σ : K →+* ℂ) :=
  𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2

private def mass (w : Win K A) (σ : K →+* ℂ) :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)

private lemma mean_mass (w : Win K A) : 𝔼 σ, mass w σ = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let E := partsBound w.cut + exp (2*w.tau) * (𝔼 σ, moment w σ)
  have h : 0 < E := add_pos_of_pos_of_nonneg
    (by unfold partsBound; split <;> norm_num)
    (mul_nonneg (exp_pos _).le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  change E * (exp (2 * (log E / 2)))⁻¹ = 1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log h, mul_inv_cancel₀ h.ne']

omit [Finite X] [NumberField K] in
private lemma d_ne (σ : K →+* ℂ) (i : D) : σ (P.win i).d ≠ 0 :=
  (map_ne_zero σ).mpr (fun h => (P.win i).ne (NumberField.RingOfIntegers.ext h))

private lemma rad_norm (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    exp (2*P.rad σ i j) * ‖σ (P.win i).d‖^2 =
      prob (P.base i) j / exp (2*(P.win i).rms) := by
  have hd := norm_pos_iff.mpr (d_ne P σ i)
  rw [rad, mul_sub, mul_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub, exp_sub, exp_log (prob_pos _ _), two_mul (log _), exp_add, ← sq, exp_log hd,
    div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]

variable [Nonempty X] [Fintype J] [Fintype D] {b : ℝ} [Fintype (P.Assign b)]

omit [NumberField K] in
private lemma marginal (s : J) (f : X → ℝ) : (𝔼 x : P.Assign b, f (x.1 s)) = 𝔼 x, f x := by
  let Y : Type := (({ j // j ≠ s } → X) × (P.Noise → Seed b))
  let e : P.Assign b ≃ X × Y :=
    (Equiv.prodCongr (Equiv.piSplitAt s (fun _ => X)) (Equiv.refl _)).trans
      (Equiv.prodAssoc ..)
  let : Fintype Y := Fintype.ofFinite _
  refine (Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp

omit [NumberField K] in
private lemma carrier_second (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    (𝔼 x : P.Assign b, ‖σ (P.carrier true i j x.1)‖^2) ≤
      ‖σ (P.win i).d‖^2 * moment (P.win i) σ := by
  cases j using Fin.lastCases with
  | last =>
    refine le_trans (b := 0) (by simp [carrier]) (mul_nonneg (sq_nonneg _) ?_)
    exact expect_nonneg fun _ _ => sq_nonneg _
  | cast k =>
    simp only [carrier, ↓reduceIte, Fin.lastCases_castSucc]
    rw [marginal P _ (fun x => ‖σ ((P.win i).x x)‖^2), moment, mul_expect]
    apply expect_le_expect
    intro x _
    rw [map_div₀, norm_div, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (d_ne P σ i)))]

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (e : K →+* F)

private lemma rmsSlot (σ : F →+* ℂ) (i : D) (j : Fin (N+1)) :
    ∑ o, exp (2*P.radius (σ.comp e) i (j,o)) *
      (𝔼 x, ‖σ (P.coefficient e true b i (j,o) x)‖^2) ≤
        prob (P.base i) j * mass (P.win i) (σ.comp e) := by
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := exp (2*P.rad τ i j)
  let s := exp (2*(P.rad τ i j + w.tau))
  rw [Fintype.sum_option]
  refine le_trans (b := s * (d^2 * moment w τ) + partsBound w.cut * (r * d^2))
    (add_le_add (mul_le_mul_of_nonneg_left (carrier_second P τ i j) (exp_pos _).le) ?_) ?_
  · refine le_trans (b := ∑ _o : P.Piece i, r * d^2) (sum_le_sum ?_) ?_
    · intro o _
      simp [coefficient, radius, r, d, w, τ]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (parts_le _) (by unfold r; positivity)
  · have hs : s = r * exp (2*w.tau) := by rw [← exp_add, ← mul_add]
    have hr : r * d^2 = prob (P.base i) j / exp (2*w.rms) := rad_norm P τ i j
    change _ ≤ prob (P.base i) j * mass w τ
    apply le_of_eq
    rw [hs, mass, ← mul_div_assoc, mul_div_right_comm, ← hr]
    ring

lemma rms_rig (h T : ℝ) :
    (P.rig e h T true b).RMS e P.radius := by
  refine ⟨fun σ i => mass (P.win i) σ, ?_, fun i => (mean_mass _).le⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum fun j _ => rmsSlot P e σ i j).trans_eq (by rw [← sum_mul, sum_prob, one_mul])

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end

/- OAI/NumberTheory/Beal/WindowProtocol/Balance.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

private lemma entropy_trunc (B : Band) (N : ℕ) :
    log (1-ratio B) + ratio B * log (ratio B) / (1-ratio B) ≤
      ∑ j : Fin (N+1), prob B j * log (prob B j) := by
  let q := ratio B
  have hq : 0 < q := ratio_pos B
  have hq' : q < 1 := ratio_lt B
  have hp := sub_pos.mpr hq'
  change log (1-q) + q * log q / (1-q) ≤ _
  induction N with
  | zero =>
    simpa [prob] using add_nonpos (log_nonpos hp.le (by linarith))
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le hq'.le)) hp.le)
  | succ N ih =>
    rw [Fin.sum_univ_succ, prob_zero]
    simp_rw [prob_succ, log_mul (ratio_pos _).ne' (prob_pos _ _).ne', mul_assoc, ← mul_sum,
      mul_add, sum_add_distrib]
    rw [← sum_mul, sum_prob]
    simp only [← show q = ratio B from rfl]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) q * ih

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

section
variable [Finite X]

def beta (κ α : ℝ) (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :=
  κ * (α + P.rad σ i j)

lemma shift (h T κ α : ℝ) (σ : K →+* ℂ) :
    PowerPrice.shift (P.score h T 0 0) κ α (P.radius σ) =
      P.score h T (P.discount κ) (P.beta κ α σ) := by
  funext i t
  simp only [PowerPrice.shift, score, radius, beta, discount, Pi.zero_apply]
  split <;> ring

private lemma sensor_balance (B : Band) (N : ℕ) (c d : ℝ) {κ : ℝ} (hk : 0 < κ)
    (α : ℝ) :
    κ * PowerPrice.rate α -
      (∑ j : Fin (N+1), prob B j * (κ * (α + (log (prob B j)/2 - c - d)))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) := by
  simp only [mul_left_comm _ κ, ← mul_sum]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_div, sum_prob]
  unfold psi PowerPrice.rate
  linear_combination (entropy_trunc B N) / 2

end
variable [Fintype D]

def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

private def duesInf (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

private lemma finite_dues (x : K) {V : Finset (FinPlace K)}
    (hV : ∀ v : FinPlace K, v ∉ V → v.abv x = 1) :
    ∑ v ∈ V, v.place.weight * -log (v.abv x) = 𝔼 σ : K →+* ℂ, log ‖σ x‖ := by
  have h := Place.hasFiniteSupport_log x
  suffices hv : ∑ᶠ v : FinPlace K, v.place.weight * log (v.abv x) =
      -(𝔼 σ : K →+* ℂ, log ‖σ x‖) by
    rw [finsum_eq_sum_of_support_subset _ (s := V) (by
      intro v hv
      by_contra hv'
      exact hv (by simp [hV v hv']))] at hv
    simp only [mul_neg,Finset.sum_neg_distrib,hv,neg_neg]
  apply eq_neg_of_add_eq_zero_right
  have he : (𝔼 σ : K →+* ℂ, log ‖σ x‖) =
      ∑ᶠ v : Place K, (if v.base = none then v.weight * log (v.abv x) else 0) :=
    Emb.expect_place none (fun v ↦ log (v.abv x))
  rw [he, Place.finsum_split]
  · have hp := Place.product_formula x
    rw [Place.finsum_split] at hp
    · simpa using hp
    · exact h.mul_right Place.weight
  · exact (Place.finite_base K none).subset (fun v hv ↦ Classical.byContradiction fun hn ↦ hv (ite_eq_right hn))

private lemma dues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := by
  simp only [dues,duesInf,Finset.mul_sum,expect_sum_comm,← mul_expect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finite_dues ((P.win i).d : K) (V := V) (hc i)]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Finite X]

def offset (κ α : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j

private lemma balance (σ : K →+* ℂ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * (∑ i, P.weight i * PowerPrice.rate α) - P.offset κ α σ ≤
      κ * P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2) + P.duesInf κ σ := by
  rw [offset, fee, duesInf, mul_assoc _ _ (_ / 2), sum_mul]
  simp only [mul_sum _ _ κ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm κ, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (sensor_balance (P.base i) N (P.win i).rms (log ‖σ (P.win i).d‖) hk α)
    (P.weight_pos i).le).trans_eq ?_
  ring

open Filter Topology

lemma payable {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) {g : FinPlace K → ℝ} {a : ℝ}
    (h : ∀ α,
      ∑ v ∈ V, v.place.weight * (g v + P.dues κ v) ≤
        (𝔼 σ, (a - P.offset κ α σ)) + κ * ∑ i, P.weight i * PowerPrice.rate α) :
    ∑ v ∈ V, v.place.weight * g v ≤ a + κ * P.fee := by
  have ht : Tendsto
      (fun α => a + κ*P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2))
      atTop (𝓝 (a + κ*P.fee)) := by
    have ht' : Tendsto (fun α => exp (-2*α)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using ((ht'.div_const 2).const_mul (κ * ∑ i, P.weight i)).const_add (a + κ*P.fee)
  refine ge_of_tendsto' ht fun α => ?_
  have hb := expect_le_expect (s := univ) fun σ _ => P.balance σ hk α
  rw [expect_sub_distrib, Fintype.expect_const, expect_add_distrib, Fintype.expect_const] at hb
  specialize h α
  simp_rw [mul_add, sum_add_distrib, P.dues_eq hc, expect_sub_distrib, Fintype.expect_const] at h
  linear_combination hb + h

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end

/- OAI/NumberTheory/Beal/WindowProtocol/Quote.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)

section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)

def bid (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun i => (P.rig e h T live (b i)).bid a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (L.b i))

lemma bid_scale [Costs] {g : ℝ} (hg : 0 < g) (b : L.I → ℝ) (T : ℝ) :
    P.bid h δ β live e (L.scale g hg) (a.scale g) b T =
      g⁻¹ • (P.scale g g⁻¹ (inv_pos.mpr hg)).bid (g*h) δ β live e L a b T := by
  unfold bid PowerPrice.Rig.bid
  rw [← Asymptotic.mk_const_mul]
  change Asymptotic.mk L.u _ = _
  apply congrArg
  funext i
  change Trial.price _ (a.scale g) ((L.lab i).toPriceAt.scale hg)
    (PowerPrice.extend _ (PowerPrice.wt _ (g * L.b i)) 0) = _
  rw [Trial.price_scale, PowerPrice.smul_extend, rig_scale, ← PowerPrice.Rig.trial_scale]
  have hwt : g • PowerPrice.wt (P.score h T δ β) (g * L.b i) =
      PowerPrice.wt ((P.scale g g⁻¹ (inv_pos.mpr hg)).score (g*h) T δ β) (L.b i) := by
    funext s t
    have he := P.score_scale g g⁻¹ (inv_pos.mpr hg) h T δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul, one_mul] at he
    simp only [Pi.smul_apply, PowerPrice.wt, he, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne']
  rw [hwt]
  rfl

end

variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)

def frozen (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) (P.score h T δ β)

def warm (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z

lemma frozen_eq (hs : S.Valid) (v : FinPlace K) :
    P.frozen h δ β live Z =
      P.bid h δ β live e (Z.coldLab v) S.arena (fun i => Z.b i) :=
  funext fun _ => PowerPrice.frozen_eq _ _ _ hs v

lemma warm_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.warm h δ β live Z z =
      P.bid h δ β live e (Z.thermalLab hk z) S.arena (fun i => Z.b i) := rfl

lemma warm_le (hs : S.Valid) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    P.warm h δ β live Z z T ≤ P.frozen h δ β live Z T :=
  PowerPrice.warm_le _ _ _ hs hk z

lemma frozen_scale (hs : S.Valid) {g : ℝ} (hg : 0 < g) (T : ℝ) :
    (P.scale g 1 one_pos).frozen (g*h) (g • δ) (g • β) live Z T =
      g • P.frozen h δ β live Z T := by
  have he : (P.scale g 1 one_pos).score (g*h) T (g • δ) (g • β) = g • P.score h T δ β := by
    funext s t
    change _ = g * P.score h T δ β s t
    simpa only [mul_one] using P.score_scale g 1 one_pos h T δ β s t
  simp only [frozen, rig_scale, he]
  exact PowerPrice.frozen_scale _ _ _ hs hg

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end
end

/- OAI/NumberTheory/Beal/WindowProtocol/Transmit.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter Topology Asymptotic
open scoped BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable [Degree.PenaltyTheory]

private lemma eventually_payable (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, PowerPrice.Payable Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine PowerPrice.payable Z _ _ v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'

variable [Costs]

private lemma passage (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)}
    {κ : ℝ} (hk : 0 < κ) (α : ℝ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z) ε)
    (a : (K →+* ℂ) → ℝ)
    (ha : ∀ σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, a σ) + κ * ∑ i, P.weight i * PowerPrice.rate α := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ =>
      (𝔼 σ, a σ) + ε + κ * ∑ i, P.weight i * PowerPrice.rate α) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T, hp, hv, hσ⟩ := ((P.eventually_payable Z v₀ hs).and
    ((V.eventually_all.mpr (fun v hv => hg v hv ε hε)).and
      (eventually_all.mpr (fun σ => ha σ ε hε)))).exists
  let (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h := PowerPrice.pf Z _ _ hs P.weight_pos hp
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop)
    (fun _ => P.rms_rig e 1 T) V hk α (fun v z => g v z - ε)
    (fun v h => (hb v h).sub (.const ε))
    (fun v h z => (hv v h z).lower)
    (fun σ => a σ + ε) (fun σ => by rw [P.shift]; exact (hσ σ).upper)
  simpa only [Mean.sub, Mean.const, Finset.expect_add_distrib, Fintype.expect_const] using h

theorem transmit (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z + P.dues κ v) ε)
    (a : ℝ)
    (ha : ∀ α σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a - P.offset κ α σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ a + κ * P.fee := by
  refine P.payable hc hk fun α => ?_
  simpa only [Mean.add, Mean.const] using
    P.passage Z v₀ hs hk α (fun v z => g v z + P.dues κ v)
      (fun v h => (hb v h).add (.const _)) hg _ (ha α)

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end
end

/- OAI/NumberTheory/Beal/WindowProtocol/Page.lean -/
section
section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

structure Page : Prop where
  bounded (v : FinPlace K) (κ : ℝ) (δ : D → ℝ) :
    ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M
  equal (v v' : FinPlace K) (δ : D → ℝ) :
    P.cost (Z.coldLab v) δ = P.cost (Z.coldLab v') δ
  dom (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
      {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ
  pf (v₀ : FinPlace K) {V : Finset (FinPlace K)} (hc : P.Covered V) {κ : ℝ} (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight *
        (P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0)) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * P.fee
  hom (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ
  cold_scale (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.coldLab v).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.coldLab v) δ
  thermal_scale {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ)
      {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.thermalLab hk z).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.thermalLab hk z) δ

def WindowProtocol : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
      Page Z P

end OAI.NumberTheory.Beal.Gauss.Zoom

end
end

/- OAI/NumberTheory/Beal/WindowProtocol/Main.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
variable {v : FinPlace K} {κ h : ℝ}
variable (hf : SensorFormula)
include hf

private lemma near_bid (e : K →+* F) (v : FinPlace K) (κ : ℝ) (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool) (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid h δ β live e L a b T - P.baseline h T L b)
          ((if live then P.cost L δ else 0) - P.correction v κ β) ε := by
  filter_upwards [(hf P).1 v κ hh δ β hε] with T ht
  intro live L b hb a he ha
  unfold Mux.bid
  simp_rw [PowerPrice.Rig.bid_eq _ (ha _)]
  exact ht live L b hb e a.emb he
    (fun k => PowerPrice.vars (P.Assign (b k)) a (PowerPrice.wt (P.score h T δ β) (L.b k)))
    (fun k => PowerPrice.av_vars (ha k) _)

private lemma net (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (b : L.I → ℝ) (hb : ∃ g > 0, ∀ k, L.b k = g * b k)
    (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.bid h δ 0 true e L a b T - P.bid h δ 0 false e L a b T)
      (P.cost L δ) := by
  intro ε hε
  filter_upwards [near_bid P hf e v κ hh δ 0 (half_pos hε)] with T ht
  simpa only [sub_sub_sub_cancel_right, ↓reduceIte, Bool.false_eq_true, sub_zero]
    using (ht true L b hb a he ha).diff (ht false L b hb a he ha)

private lemma covary [Costs] (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost (L.scale g hg) δ = g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost L δ := by
  refine (net P hf e (L.scale g hg) (a.scale g) he (fun k => (ha k).scale hg)
    L.b ⟨g, hg, fun _ => rfl⟩ one_pos δ).eq
    ((net (P.scale g g⁻¹ (inv_pos.mpr hg)) hf e L a he ha
      L.b ⟨1, one_pos, fun _ => (one_mul _).symm⟩ (mul_pos hg one_pos) δ).smul
        (inv_pos.mpr hg)) ?_
  intro T
  rw [Mux.bid_scale, Mux.bid_scale, smul_sub]
  rfl

variable (hs : S.Valid)
include hs

private lemma ice_net (v : FinPlace K) (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.frozen h δ 0 true Z T - P.frozen h δ 0 false Z T)
      (P.cost (Z.coldLab v) δ) := by
  rw [P.frozen_eq _ _ _ _ _ hs v, P.frozen_eq _ _ _ _ _ hs v]
  exact net P hf e (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
    (fun k => Z.b k) ⟨1, one_pos, fun _ => (one_mul _).symm⟩ hh δ

private lemma homogeneous (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ := by
  refine (ice_net Z _ hf hs v (mul_pos hg one_pos) (g • δ)).eq
    ((ice_net Z P hf hs v one_pos δ).smul hg) ?_
  intro T
  rw [smul_sub, ← P.frozen_scale _ _ _ _ _ hs hg, ← P.frozen_scale _ _ _ _ _ hs hg,
    smul_zero]

private def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

private lemma ice (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 δ β true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ - P.correction v 0 β) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [near_bid P hf e v 0 one_pos δ β hε] with T ht
  exact ht true (Z.coldLab v) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))

private lemma ice₀ (v : FinPlace K) (δ : D → ℝ) :
    Tracks (fun T => P.frozen 1 δ 0 true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ) := by
  simpa [Mux.correction] using ice Z P hf hs v δ 0

variable [UnivBose]

omit hf [Finite X] [Nonempty X] in
private lemma bench_warm (v₀ : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    bench Z P v₀ T = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
  change Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k)
    ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) (Z.coldLab_price v₀ k) (Z.thermalLab_price hk z k)
  exact congrArg (P.baseCost 1 T (Z.b k)) (funext fun I => congrFun (congrFun he I) (Z.b k))

private lemma melt (v₀ v : FinPlace K) (hk : 0 < κ) (δ : D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
        (P.cost (Z.thermalLab hk z) δ - P.dues κ v) ε := by
  filter_upwards [near_bid P hf e v κ one_pos δ 0 hε] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, bench_warm Z P hs v₀ hk z, P.warm_eq _ _ _ _ _ hk z]
  exact ht true (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))

private lemma dominance (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
    (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ := by
  have ht : Tracks (fun T => P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
      (P.cost (Z.thermalLab hk z) δ - P.dues κ v) :=
    fun _ hε => (melt Z P hf hs v₀ v hk δ hε).mono fun _ h => h z
  rw [show P.dues κ v = 0 by simp [Mux.dues, hd], sub_zero] at ht
  exact ht.le (ice₀ Z P hf hs v₀ δ)
    (fun T => sub_le_sub (P.warm_le _ _ _ _ _ hs hk z T) le_rfl)

variable [Costs] [Degree.PenaltyTheory]

private theorem page : Z.Page P where
  bounded := (hf P).2
  equal v v' δ :=
    (ice_net Z P hf hs v one_pos δ).eq (ice_net Z P hf hs v' one_pos δ) (fun _ => rfl)
  dom v₀ hd _ _ hk := dominance Z P hf hs v₀ hd hk
  hom := homogeneous Z P hf hs
  cold_scale v := covary P hf e (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
  thermal_scale hk z :=
    covary P hf e (Z.thermalLab hk z) S.arena rfl (fun k => S.generic_lab (Z.pr z k))
  pf v₀ {V} hc {κ} hk := by
    let C (δ) := P.cost (Z.coldLab v₀) δ
    suffices ∑ v ∈ V, v.place.weight * Z.mean v κ
        (fun z => C 0 - P.cost (Z.thermalLab hk z) 0) ≤ C (P.discount κ) - C 0 + κ * P.fee by
      simpa only [Mean.sub, Mean.const] using this
    refine P.transmit Z v₀ hs hc hk _ ?_ ?_ _ ?_
    · intro v _
      obtain ⟨M,h⟩ := (hf P).2 v κ 0
      exact (Mean.Bdd.const _).sub ⟨M,fun _ => h _⟩
    · intro v _ ε hε
      filter_upwards [ice₀ Z P hf hs v₀ 0 _ (half_pos hε),
        melt Z P hf hs v₀ v hk 0 (half_pos hε)] with T hc hw
      intro z
      rw [sub_add]
      exact hc.diff (hw z)
    · intro α σ
      have he : P.correction v₀ 0 (P.beta κ α σ) = P.offset κ α σ := by
        simp [Mux.correction, Mux.offset]
      rw [sub_right_comm, ← he]
      exact (ice Z P hf hs v₀ (P.discount κ) (P.beta κ α σ)).diff (ice₀ Z P hf hs v₀ 0)

omit hs hf in
theorem sheet (hs : S.Valid) (hf : SensorFormula) : Z.WindowProtocol :=
  fun P => page Z P hf hs

end OAI.NumberTheory.Beal.Gauss.Zoom

end
end

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/WindowPrice/Factors.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Mean

abbrev Factor := {x : ℝ // 0 < x}

private def targets : Set (Factor → ℝ) :=
  {f | Bdd f ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : J → Factor),
    ∀ g : Factor, 0 ≤ ∑ j, (g * w j).val * f (g * w j)}

private lemma plus {f h : Factor → ℝ} (hf : f ∈ targets) (hh : h ∈ targets) :
    f + h ∈ targets := by
  obtain ⟨bf, I, _, _, u, hf⟩ := hf
  obtain ⟨bh, J, _, _, v, hh⟩ := hh
  refine ⟨bf.add bh, I × J, inferInstance, inferInstance, fun p => u p.1 * v p.2, fun g => ?_⟩
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  apply add_nonneg
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_nonneg fun j _ => ?_
    simpa only [mul_comm _ (v j), ← mul_assoc] using hf (g * v j)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa only [mul_assoc] using hh (g * u i)

private lemma exists_targets : ∃ m : Mean Factor, ∀ f ∈ targets, 0 ≤ m f := by
  refine solve _ ⟨Bdd.const 0, Unit, inferInstance, inferInstance, fun _ => 1, by simp⟩
    (fun _ hf _ hh => ⟨_, plus hf hh, fun _ => le_rfl⟩) ?_ (fun _ h => h.1)
  rintro f ⟨-, J, _, _, w, hf⟩ ε hε
  by_contra! bad
  refine (hf 1).not_gt (Finset.sum_neg (fun j _ => ?_) Finset.univ_nonempty)
  exact mul_neg_of_pos_of_neg (1 * w j).2 ((lt_add_of_pos_right _ hε).trans (bad _))

def factorMean : Mean Factor := exists_targets.choose

lemma factorMean_le {f : Factor → ℝ} {c : ℝ} (hf : Bdd f)
    {J : Type} [Fintype J] [Nonempty J] (w : J → Factor)
    (h : ∀ g : Factor, ∑ j, (g * w j).val * f (g * w j) ≤
      (∑ j, (g * w j).val) * c) : factorMean f ≤ c := by
  rw [← sub_nonneg, ← factorMean.const c, ← Mean.sub]
  refine exists_targets.choose_spec _ ⟨(Bdd.const c).sub hf,
    J, inferInstance, inferInstance, w, fun g => ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_nonneg.mpr (h g)

end OAI.NumberTheory.Beal.WindowPrice

end
end

/- OAI/NumberTheory/Beal/WindowPrice/Unmask.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Filter Cone ProbeCalculus Asymptotic

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {G : Type} [AddCommGroup G] [Finite G]
  {I J J' T : Sector}

private lemma fresh
    (R : Read L (fun _ => A)) {f : X → G} (hf : A.Typed I f)
    (h : T ≤ I) {P Q : Probe L I (fun _ => G)}
    (hle : P ≤ Q)
    (hfresh : P.res T = .tap 0)
    (hdef : Q.defect P = (Q.res T).defect (.tap 0)) :
    (R.left (fun _ => Env.atom T G) ⊔ Q.read (fun _ z => f z.1 + z.2)).cost =
      (R ⊔ P.read (fun _ => f)).cost + Q.defect P := by
  let B := Env.atom T G
  let g (z : X × G) := f z.1 + z.2
  have htyp : (A.prod B).Typed I g :=
    fun _ _ e => congrArg₂ _ (hf e.1) (e.2 h)
  have hf' : ∀ᶠ _ in u.toFilter, A.Typed I f := .of_forall fun _ => hf
  have hg : ∀ᶠ _ in u.toFilter, (A.prod B).Typed I g := .of_forall fun _ => htyp
  have hfst : ∀ᶠ _ in u.toFilter, (A.prod B).Local A Prod.fst :=
    .of_forall fun _ => Env.local_fst

  have eq : (P.read (fun _ => f) : Read L (fun _ => A)).left (fun _ => B) =
      P.read (fun _ => g) := by
    refine Read.ext fun W z hz => ?_
    rw [World.sees_comap hfst, World.sees_read hf', World.sees_read hg]
    have hy : W.Has P (fun i w => (z i w).2) :=
      ((World.has_res h).mp (by
        rw [hfresh, World.has_tap]
        exact World.assigns_atom.mp (World.assigns_prod.mp hz).2)).2
    exact ⟨fun ⟨_, _, hx⟩ => ⟨hz, hx.add hy⟩,
      fun ⟨_, hx⟩ => ⟨hz, (World.assigns_prod.mp hz).1,
        (hx.sub hy).congr (.of_forall fun _ => by ext; simp [g])⟩⟩
  unfold Read.left at eq
  apply le_antisymm
  · rw [← Read.cost_left (fun _ => B) (R ⊔ _)]
    unfold Read.left
    rw [Read.comap_sup hfst, eq]
    exact ((Probe.read_ub hg Q P).sup_left _).cost
  · rw [hdef, ← Probe.cost_read_id]
    refine Read.cost_decouple' ?_ (Q.read (fun _ => f)) ?_
    · unfold Read.left
      rw [Read.comap_sup hfst, eq]
      exact sup_le_sup_left (Probe.read_mono hg hle) _

    · refine Read.le_iff.mpr fun W z hz => ?_
      have hg := ((World.sees_read hg).mp (World.sees_sup.mp (World.sees_sup.mp hz).1).2).2
      have hx := ((World.sees_read hf').mp
        ((World.sees_comap hfst).mp (World.sees_sup.mp hz).2).2).2
      rw [World.sees_comap (.of_forall fun _ => Env.local_snd),
        World.sees_read (.of_forall fun _ => Env.typed_atom),
        World.has_res h]
      have hy := (World.assigns_prod.mp hz.assigns).2
      exact ⟨hz.assigns, hy, (World.assigns_atom.mp hy).1,
        (hg.sub hx).congr (.of_forall fun _ => by ext; simp [g])⟩

lemma grow_mask
    (R : Read L (fun _ => A)) {f : X → G} (hf : A.Typed I f)
    (hs : J'.Bisect J T) (hi : J' ≤ I) {t : ℝ} (ht : 0 ≤ t) :
    (R.left (fun _ => Env.atom T G) ⊔
      (Probe.mask (I := I) J' 0 (up t)).read (fun _ z => f z.1 + z.2)).cost =
        (R ⊔ (Probe.mask (I := I) J 0 (up t)).read (fun _ => f)).cost +
          const u (T.mass * t * Real.log (Nat.card G)) := by
  let m (U : Sector) : Probe L I (fun _ => G) := Probe.mask U 0 (up t)
  have hl := hs.left_le.trans hi
  have hr := hs.right_le.trans hi
  have hon {U : Sector} (hu : U ≤ J') : (m J').res U = Probe.tap (up t) := by
    rw [← Probe.res_res _ hi hu, Probe.res_mask _ _ hi, Probe.res_tap _ hu]
  have hle : m J ≤ m J' :=
    (Probe.focus_le_iff hl (Probe.tap_le_mask hi (fun _ _ => by simp [ht]))).mpr
      (hon hs.left_le).ge
  have len {U : Sector} (hu : U ≤ I) :
      (m U).len = const u (U.mass * t * Real.log (Nat.card G)) := by
    simpa [Probe.len_tap, mk_const, m, Probe.mask] using Probe.cap_focus
      (Probe.tap (up t) : Probe L U (fun _ => G)) 0 hu
  have cost : (m J').defect (m J) = const u (T.mass * t * Real.log (Nat.card G)) := by
    have mass : J'.mass = J.mass + T.mass :=
      hs.elim (fun h => h.mass) fun h => h.mass.trans (add_comm ..)
    rw [Probe.defect_of_ge hle, len hi, len hl, mass, ← map_sub]
    congr 1
    ring
  rw [← cost]
  refine fresh R hf hr hle (Probe.res_mask_apart _ _ hl hr hs.apart) ?_
  rw [cost, hon hs.right_le, Probe.defect_of_ge (Probe.tap_mono (by simp [ht]))]
  simp [Probe.len_tap, mk_const]

end OAI.NumberTheory.Beal.WindowPrice

end
end

/- OAI/NumberTheory/Beal/WindowPrice/Reduce.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

@[simp] theorem Tap.pull_cut {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Tap K A) : (w.pull hf).cut = w.cut := rfl

@[simp] theorem Tap.pull_m {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Tap K A) : (w.pull hf).m = w.m := rfl

@[simp] theorem Tap.pull_x {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Tap K A) : (w.pull hf).x = w.x ∘ f := rfl

@[simp] theorem Win.pull_cut {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Win K A) : (w.pull hf).cut = w.cut := rfl

@[simp] theorem Win.pull_d {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Win K A) : (w.pull hf).d = w.d := rfl

@[simp] theorem Win.pull_tau {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Win K A) : (w.pull hf).tau = w.tau := rfl

@[simp] theorem Win.pull_x {Y : Type} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) (w : Win K A) : (w.pull hf).x = w.x ∘ f := rfl

def Tap.Literal (a : Tap K A) : Prop :=
  a.m ≠ 0 ∧ a.cut.J = a.cut.I

def Test.Literal (t : Test K A) : Prop :=
  ∀ a h, (.tap a, h) ∈ t → a.Literal

section Grow

variable {J' T : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)

private def grow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (s.right_le.trans hi)],
    a.m⟩

variable [Profiles] [Finite X] [Nonempty X]

private theorem grow_cost [NeZero a.m]
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (grow a s hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh|hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, grow]
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) s hi hh

end Grow

section Pull
variable {Y : Type} {E : Env Y} (t : Test K A)

omit [NumberField K] in
private lemma all_pull {f} (hf : E.Local A f) (p : Win K E → Prop) :
    (t.pull hf).All p ↔ t.All (fun w => p (w.pull hf)) := by
  induction t using Test.induct2 <;> simp_all

omit [NumberField K] in
private lemma discount_pull {f} (hf : E.Local A f) (d : ℝ) :
    (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Test.induct2 <;> simp_all <;> rfl

variable [Finite X] [Finite Y] [Nonempty Y]

private lemma rms_left (w : Win K A) :
    (w.pull (Env.local_fst (B := E))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  simp only [Win.rms, hu, Finset.expect_product]
  simp
  rfl

private lemma fee_left :
    (t.pull (Env.local_fst (B := E))).fee = t.fee := by
  induction t using Test.induct2 <;> simp_all [rms_left]

end Pull

section Steps

variable [Profiles] [Finite X] [Nonempty X] (F : Frame K)

private lemma ok_grow (t : Test K A) (a : Tap K A) (h : ℝ) [NeZero a.m]
    {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    (ih : F.OK (t.pull Env.local_fst + Test.tap (grow a s hi) h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ (fun _ => ih)
    (T.mass * max h 0 * Real.log (Nat.card (ModO K a.m))) ?_ ?_ ?_ ?_ ?_
  · simp [Test.Taps, all_pull]
  · simp [Test.Pure, all_pull]
  · simp [Test.Covered, all_pull]
  · simp [fee_left]
  · intro b _ _ hb d g hg
    apply tendsto_const_nhds.congr'
    refine .of_forall fun _ => ?_
    simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
      mul_zero, sub_zero, Test.scale_run, discount_pull, ← Test.pull_scale]
    rw [grow_cost a s hi hb]
    have e : g * max h 0 = max (g*h) 0 := by
      rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
    rw [← e]
    ring

private lemma tap_limit {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0) :
    Tendsto (fun n => b.cost (t + Test.tap {a with m := n+1} h)) atTop
      (𝓝 (b.cost (t + Test.tap a h))) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (Read.tapMod_ub a.typed h _ (sub_pos.mpr hy))] with n hn
    refine hxy.trans_le (sub_le_sub_iff_left (b.cost (t + Test.tap a h)) |>.mp ?_)
    refine sub_le_iff_le_add'.mpr (hb.le (.cost _) (.add (.cost _) (.const _))
      (fun L => L.testPrice_le_of_ub ?_))
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact (hn L.series).sup_left _
  · refine .of_forall fun n =>
      lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact sup_le_sup_left (Read.tapMod_dvd a.typed (dvd_zero _)) _

private lemma ok_exact (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0)
    (ih : ∀ n : ℕ, F.OK (t + Test.tap {a with m := n+1} h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ ih 0 (by simp) (by simp) (by simp) (by simp) ?_
  intro b _ _ hb d g _
  simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
    mul_zero, sub_zero, Test.scale_run, add_zero]
  exact tap_limit hb _ a _ ha

end Steps

private def gaps (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

private lemma grow_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ gaps I J' < gaps I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [gaps, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩,
      by simp [J', gaps, hlt.ne']⟩

private def weight : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => gaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

private def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => weight ch.1)

omit [NumberField K] in
private lemma fuel_run (c : Cmd K A) (h : ℝ) : fuel (Test.run c h) = weight c := by
  simp [fuel, Test.run]

omit [NumberField K] in
private lemma fuel_pull (t : Test K A)
    {Y : Type} {E : Env Y} {f} (hf : E.Local A f) :
    fuel (t.pull hf) = fuel t := by
  induction t using Test.induct2 <;> simp_all [fuel_run, weight] <;> rfl

lemma Frame.reduce [Profiles] (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F.OK t) :
    Nonempty (PriceSystem K) := by
  apply F.assemble
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact F t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow F t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg

end OAI.NumberTheory.Beal.WindowPrice

end
end

/- OAI/NumberTheory/Beal/WindowPrice/Price.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

namespace TestPrice.At

variable {b : TestPrice K} (hb : b.At v κ)
include hb

theorem cost_congr {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := by
  refine transferEq hb (fun oracle => oracle.cost t) (fun oracle => oracle.cost t') (Aff.cost t) (Aff.cost t') ?_
  intro L
  exact L.testPrice_congr (h L)

variable [pr : Profiles]
include pr

theorem cost_le {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := by
  refine transferLE hb (fun oracle => oracle.cost t) (fun oracle => oracle.cost t') (Aff.cost t) (Aff.cost t') ?_
  intro L
  exact L.testPrice_le (h L)

theorem cost_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : ∀ L : ScaledModel v κ, (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    b.cost t ≤ b.cost t' + c := by
  refine transferLE hb (fun oracle => oracle.cost t) (fun oracle => oracle.cost t' + c) (Aff.cost t) (Aff.add (id (Aff.cost t')) (id (Aff.const c))) ?_
  intro L
  exact L.testPrice_le_of_ub (h L)

theorem cost_zero : b.cost (0 : Test K A) = 0 := by
  refine transferEq hb (fun oracle => oracle.cost 0) (fun oracle => 0) (Aff.cost 0) (Aff.const 0) ?_
  intro L
  refine Unbill.eq (ScaledModel.const_testPrice L 0) (Unbill.zero L.U) ?_
  simp

theorem cost_nonneg (t : Test K A) : 0 ≤ b.cost t :=
  hb.cost_zero (A := A) ▸ hb.cost_le (by simp)

theorem cost_mono {t t' : Test K A} (h : t ≤ t') : b.cost t ≤ b.cost t' := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  exact hb.cost_le (by simp)

theorem cost_interp {t₀ t₁ t : Test K A} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) (t.read L)) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  refine transferLE hb (fun oracle => oracle.cost t) (fun oracle => (1 - s) * oracle.cost t₀ + s * oracle.cost t₁) (Aff.cost t) (Aff.add (id (Aff.const_mul (1 - s) (id (Aff.cost t₀)))) (id (Aff.const_mul s (id (Aff.cost t₁))))) ?_
  intro L
  refine Unbill.le (ScaledModel.const_testPrice L t) (Unbill.add (Unbill.left (1 - s) (ScaledModel.const_testPrice L t₀)) (Unbill.left s (ScaledModel.const_testPrice L t₁))) ?_
  exact (h L).cost hs

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    (t : ∀ i, Test K (A i)) :
    b.cost (∑ i, (t i).pull (show (Env.pi A).Local (A i) (fun x => x i) from
        fun _ _ _ h => h i)) = ∑ i, b.cost (t i) := by
  refine transferEq hb (fun oracle => oracle.cost (∑ i, (Test.pull (show (Env.pi A).Local (A i) (fun x => x i) from fun _ _ _ h => h i)) (t i))) (fun oracle => ∑ i, oracle.cost (t i)) (Aff.cost (∑ i, (Test.pull (show (Env.pi A).Local (A i) (fun x => x i) from fun _ _ _ h => h i)) (t i))) (Aff.sum Finset.univ fun i a => id (Aff.cost (t i))) ?_
  intro L
  refine Unbill.eq (ScaledModel.const_testPrice L (∑ i, (Test.pull (show (Env.pi A).Local (A i) (fun x => x i) from fun _ _ _ h => h i)) (t i))) (Unbill.sum Finset.univ fun i => ScaledModel.const_testPrice L (t i)) ?_
  simp only [Test.read_sum, Test.read_pull]
  exact Read.cost_pi (fun i => (t i).read L)

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y}

theorem cost_iso {f : Y ≃ X} (hf : E.IsIso A f) (t : Test K A) :
    b.cost (t.pull hf.local) = b.cost t := by
  refine transferEq hb (fun oracle => oracle.cost ((Test.pull (Env.IsIso.local hf)) t)) (fun oracle => oracle.cost t) (Aff.cost ((Test.pull (Env.IsIso.local hf)) t)) (Aff.cost t) ?_
  intro L
  refine Unbill.eq (ScaledModel.const_testPrice L ((Test.pull (Env.IsIso.local hf)) t)) (ScaledModel.const_testPrice L t) ?_
  rw [Test.read_pull]
  exact Read.cost_comap (.of_forall fun _ => hf) _

theorem cost_prod (t : Test K A) (t' : Test K E) :
    b.cost (t.pull Env.local_fst + t'.pull Env.local_snd) = b.cost t + b.cost t' := by
  refine transferEq hb (fun oracle => oracle.cost ((Test.pull Env.local_fst) t + (Test.pull Env.local_snd) t')) (fun oracle => oracle.cost t + oracle.cost t') (Aff.cost ((Test.pull Env.local_fst) t + (Test.pull Env.local_snd) t')) (Aff.add (id (Aff.cost t)) (id (Aff.cost t'))) ?_
  intro L
  refine Unbill.eq (ScaledModel.const_testPrice L ((Test.pull Env.local_fst) t + (Test.pull Env.local_snd) t')) (Unbill.add (ScaledModel.const_testPrice L t) (ScaledModel.const_testPrice L t')) ?_
  rw [Test.read_add, Test.read_pull, Test.read_pull]
  exact Read.cost_prod ..

theorem cost_fst (t : Test K A) :
    b.cost (t.pull (Env.local_fst (B := E))) = b.cost t := by
  simpa only [map_zero, hb.cost_zero, add_zero] using hb.cost_prod (E := E) t 0

theorem cost_snd (t : Test K E) :
    b.cost (t.pull (Env.local_snd (A := A))) = b.cost t := by
  simpa only [map_zero, hb.cost_zero, zero_add] using hb.cost_prod (A := A) 0 t

end TestPrice.At

end WindowPrice
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Solo.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus

variable {K : Type} [Field K] [NumberField K]
variable {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)

namespace Mux

section
variable [Fintype D]

def windows (g d : ℝ) : Test K A :=
  ∑ i, Test.win (P.win i) (P.base i)
    (g * (P.top i 0 - d * ((P.win i).tau / (P.base i).hi)))

variable [Finite X] [Nonempty X]

structure Match (t : Test K A) : Prop where
  win : ∀ p, t.All p → ∀ i, p (P.win i)
  fee : ∑ i, (Cmd.win (P.win i) (P.base i)).fee = t.fee
  read {v : FinPlace K} {κ} (L : ScaledModel v κ) (g d : ℝ) :
    ((t.discount d).scale g).read L =
      ((P.tap ()).scale g).read L.series A ⊔ (P.windows g d).read L

end
def solo (tap : TapList X)
    (win : D → Win K A) (base : D → Band) (top : D → ℝ) :
    Mux K A Unit D 1 where
  off _ := 2
  off_pos _ := by norm_num
  tap _ := tap
  win := win
  base := base
  start _ := 2
  start_gt _ := by norm_num
  page _ _ := ()
  page_off _ j := by rw [Subsingleton.elim j 0]; simp
  top i _ := top i

variable [Finite X] [Nonempty X]

theorem exists_match (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1), P.Match t := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨Empty, inferInstance, solo 0 Empty.elim Empty.elim Empty.elim, ?_⟩
    constructor <;> simp [windows, solo]
  | tap a h =>
    obtain ⟨hm, hj⟩ := ht a h (by simp [Test.tap, Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨Empty, inferInstance,
      solo (TapList.ask (fun x => modO a.m (a.x x)) h) Empty.elim Empty.elim Empty.elim,
      by simp, by simp, ?_⟩
    intro v κ L g d
    simp [windows, solo, Tap.read, Read.tapMod_ne_zero, hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | win w B h =>
    refine ⟨Unit, inferInstance, solo 0 (fun _ => w) (fun _ => B) (fun _ => h), ?_⟩
    constructor <;> simp [windows, solo]
  | add t t' ih ih' =>
    obtain ⟨D, _, P, hP⟩ := ih (fun a d h => ht a d (by simp [h]))
    obtain ⟨D', _, Q, hQ⟩ := ih' (fun a d h => ht a d (by simp [h]))
    let R := solo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
      (Sum.elim P.base Q.base)
      (Sum.elim (fun i => P.top i 0) (fun i => Q.top i 0))
    refine ⟨D ⊕ D', inferInstance, R, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp, hq⟩ := (Test.all_add ..).mp hp
      rintro (i | i)
      · exact hP.win p hp i
      · exact hQ.win p hq i
    · rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]
      rfl
    · intro v κ L g d
      have e : R.windows g d = P.windows g d + Q.windows g d := by
        unfold windows
        rw [Fintype.sum_sum_type]
        rfl
      rw [map_add, map_add, Test.read_add, hP.read, hQ.read, e, Test.read_add,
        show R.tap () = _ + _ from rfl, map_add, TapList.read_add]
      exact sup_sup_sup_comm ..

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_one : P.scale 1 1 one_pos = P := by
  have tx (t : TapList X) : t.scale 1 = t := by
    induction t using TapList.induct <;> simp_all
  simp [scale, tx]

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_comm (g h d : ℝ) (hd : 0 < d) :
    (P.scale h 1 one_pos).scale g d hd = (P.scale g d hd).scale h 1 one_pos := by
  have tx (t : TapList X) : (t.scale h).scale g = (t.scale g).scale h := by
    induction t using TapList.induct <;> simp_all [mul_left_comm]
  simp [scale, tx, mul_left_comm]

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_empty (he : D → False) (g d : ℝ) (hd : 0 < d) :
    P.scale g d hd = P.scale g 1 one_pos := by
  unfold scale
  congr 1
  funext i
  exact (he i).elim

variable [Fintype D] {v : FinPlace K} {κ} (L : ScaledModel v κ)

theorem solo_read (δ : D → ℝ) :
    P.read L δ () =
      (P.tap ()).read L.series A ⊔
        Finset.univ.sup (fun i =>
          (P.win i).read L (P.base i) (P.top i 0) (δ i + (P.win i).slope v κ)) := by
  simp [read, slot, band]

theorem solo_cost (δ : D → ℝ) :
    P.cost L δ = Asymptotic.st (P.read L δ ()).cost := by simp [cost]

namespace Match
variable {P} {t : Test K A} (h : P.Match t)
include h

lemma scaled (g : ℝ) :
    (P.scale g 1 one_pos).cost L 0 = L.testPrice.cost (t.scale g) := by
  have e : t.discount 0 = t := by
    clear h
    induction t using Test.induct <;> simp_all
  have hm := h.read L g 0
  rw [e] at hm
  rw [solo_cost, ScaledModel.testPrice]
  simp [hm, solo_read, windows]

lemma cost₀ : P.cost L 0 = L.testPrice.cost t := by
  simpa only [solo_scale_one, Test.scale_one] using h.scaled L 1

lemma discount_le [Profiles] {d : ℝ} (hd : 0 ≤ d) :
    P.cost L (P.discount d) ≤ L.testPrice.cost (t.discount d) := by
  rw [solo_cost]
  suffices le : (P.read L (P.discount d) ()).cost ≤
        Asymptotic.const L.U (L.testPrice.cost (t.discount d)) by
    rw [← Asymptotic.const_le (u := L.U), Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) le]
    exact le
  rw [L.const_testPrice]
  apply Read.cost_mono
  have hm := h.read L 1 d
  rw [Test.scale_one] at hm
  rw [hm]
  conv_lhs =>
    arg 1
    rw [← solo_scale_one P]
  simp only [solo_read, tap_scale, windows, Test.read_sum, Test.read_win, one_mul,
    win_scale, base_scale, Band.scale_one, top_scale]
  refine sup_le_sup le_rfl (Finset.sup_mono_fun fun i _ => Win.read_mono_top L _ fun r hr => ?_)
  rw [add_div, ← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [discount, neg_mul, neg_div, mul_div_assoc, ← sub_eq_add_neg]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (P.win i).nonneg ((P.base i).mem_pos hr) hr.2.le) hd)

end Match
end Mux
end OAI.NumberTheory.Beal.WindowPrice

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Candidate.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith Mean

variable {K : Type} [Field K]

namespace TestPrice
variable {ι : Type*} (p : Mean ι) (b : ι → TestPrice K)

def mean : TestPrice K where
  cost t := p (fun i => (b i).cost t)

private lemma Aff.mean_eq {f : TestPrice K → ℝ} (hf : Aff f) :
    f (mean p b) = p (fun i => f (b i)) := by
  induction hf with
  | const => simp
  | cost => rfl
  | add _ _ h1 h2 => simp only [Mean.add, h1, h2]
  | const_mul _ _ h => simp only [Mean.mul, h]

variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr

lemma cost_bdd (h : ∀ i, (b i).At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    Bdd (fun i => (b i).cost t) := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  refine Bdd.of_interval (b := c) (fun i => (h i).cost_nonneg t) fun i => ?_
  simpa only [(h i).cost_zero, zero_add] using
    (h i).cost_le_of_ub (t := t) (c := c) (t' := 0) (fun L => by simpa only [Test.read_zero] using hc L)

private lemma Aff.bdd {f : TestPrice K → ℝ} (hf : Aff f) (h : ∀ i, (b i).At v κ) :
    Bdd (fun i => f (b i)) := by
  induction hf with
  | const => exact Bdd.const _
  | cost t => exact cost_bdd h t
  | add _ _ h1 h2 => exact h1.add h2
  | const_mul _ _ h => exact h.smul _

lemma mean_transfer (h : ∀ i, (b i).At v κ) : (mean p b).Transfer b := by
  refine ⟨fun hf hg he => ?_⟩
  rw [hf.mean_eq, hg.mean_eq]
  exact p.mono (hf.bdd h) (hg.bdd h) he

lemma mean_at (h : ∀ i, (b i).At v κ) : (mean p b).At v κ :=
  (mean_transfer p h).trans h

end TestPrice

namespace Pool
variable [NumberField K] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}

def frozen (g : Factor) : ScaledModel v₀ 0 :=
  (Z.coldLab v₀).scale g.val g.property

def scaledWarm (v : FinPlace K) (hk : 0 < κ) (g : Factor) (z : Z.Z v κ) : ScaledModel v κ :=
  (Z.thermalLab hk z).scale g.val g.property

def thermal (v : FinPlace K) (hk : 0 < κ) (g : Factor) : TestPrice K :=
  TestPrice.mean (Z.mean v κ) fun z => (scaledWarm Z v hk g z).testPrice

lemma thermal_at [Profiles] (v : FinPlace K) (hk : 0 < κ) (g : Factor) :
    (thermal Z v hk g).At v κ :=
  TestPrice.mean_at _ fun _ => ScaledModel.testPrice_at _

variable [pr : Profiles]

def frame : Frame K where
  C := TestPrice.mean factorMean fun g => (frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean factorMean (thermal Z v hk) else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (thermal_at Z v hk)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)

def gap (s : Finset (FinPlace K)) (hk : 0 < κ) (g : Factor) : ℝ :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount κ) - (frozen Z v₀ g).testPrice.cost t)

include pr

lemma gap_bdd (s : Finset (FinPlace K)) (hk : 0 < κ) :
    Bdd (gap Z v₀ t s hk) :=
  (Bdd.sum s _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) (t.discount κ)).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))

private lemma C_cost :
    (frame Z v₀).C.cost t = factorMean (fun g => (frozen Z v₀ g).testPrice.cost t) := rfl

private lemma W_cost (v : FinPlace K) (hk : 0 < κ) :
    ((frame Z v₀).W v κ).cost t = factorMean (fun g => (thermal Z v hk g).cost t) := by
  simp [frame, hk, TestPrice.mean]

lemma ok
    (same : t.Taps → ∀ g, (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t)
    (hom : ∀ {a : ℝ}, 0 < a → ∀ g, (frozen Z v₀ g).testPrice.cost (t.scale a) =
      a * (frozen Z v₀ g).testPrice.cost t)
    (dom : t.Pure → ∀ v {κ} (hk : 0 < κ) g z,
      (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t)
    (pf : ∀ s, t.Covered s → ∀ {κ} (hk : 0 < κ),
      factorMean (gap Z v₀ t s hk) ≤ κ * t.fee) :
    (frame Z v₀).OK t where
  same g ht := by
    change (frozen Z v₀ g).testPrice.cost t = _
    simp [C_cost, same ht]
    exact same ht g
  hom ha := by simp only [C_cost, hom ha, Mean.mul]
  dom v _ hk ht := by
    rw [C_cost, W_cost _ _ _ _ hk]
    refine factorMean.mono (TestPrice.cost_bdd (thermal_at Z v hk) t)
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t) fun g => ?_
    exact (Z.mean v _).le_const
      (TestPrice.cost_bdd (fun z => (scaledWarm Z v hk g z).testPrice_at) t) (dom ht v hk g)
  pf hk _ ht := by
    rw [← sub_le_iff_le_add']
    have h := pf _ ht hk
    unfold gap at h
    simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul]
      using h

end Pool
end OAI.NumberTheory.Beal.WindowPrice

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Mix.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

namespace Test

inductive Mix (a b : ℝ) : Test K A → Test K A → Test K A → Prop
  | zero : Mix a b 0 0 0
  | run {c : Cmd K A} {h h' H : ℝ} (hle : H ≤ a*h + b*h') :
      Mix a b (run c h) (run c h') (run c H)
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b (x+x') (y+y') (z+z')

namespace Mix
omit [NumberField K]

variable {a b : ℝ}

theorem sum {ι : Type*} {s : Finset ι} {x y z : ι → Test K A}
    (h : ∀ i ∈ s, Mix a b (x i) (y i) (z i)) :
    Mix a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))

theorem scale (x : Test K A) {r s t : ℝ} (h : t = a*r + b*s) :
    Mix a b (x.scale r) (x.scale s) (x.scale t) := by
  induction x using Test.induct with
  | zero => simpa using (Mix.zero (K := K) (A := A) (a := a) (b := b))
  | run =>
    simp only [scale_run, h]
    exact .run (le_of_eq (by ring))
  | add x y hx hy => simpa using hx.add hy

theorem refl (x : Test K A) (s : ℝ) : Mix (1-s) s x x x := by
  simpa using scale (a := 1-s) (b := s) (r := 1) (s := 1) (t := 1) x (by ring)

theorem pad_left (x : Test K A) : Mix 1 1 (x.scale 0) x x := by
  simpa using scale (a := 1) (b := 1) (r := 0) (s := 1) (t := 1) x (by ring)

theorem pad_right (x : Test K A) : Mix 1 1 x (x.scale 0) x := by
  simpa using scale (a := 1) (b := 1) (r := 1) (s := 0) (t := 1) x (by ring)

variable {x y z : Test K A}

theorem pull {Y : Type} {B : Env Y} {f : Y → X} (h : Mix a b x y z)
    (hf : B.Local A f) : Mix a b (x.pull hf) (y.pull hf) (z.pull hf) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | run h => simp only [pull_run]; exact .run h
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

theorem rescale (h : Mix a b x y z) {a' b' i j : ℝ} (hi : a = a'*i) (hj : b = b'*j) :
    Mix a' b' (x.scale i) (y.scale j) z := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | run h => simp only [scale_run]; exact .run (by rw [← mul_assoc, ← hi, ← mul_assoc, ← hj]; exact h)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

end Mix
end Test

variable [Finite X] [Nonempty X] {x y z : Test K A} {a s : ℝ}

theorem Test.Mix.interp [L.WindowLaws] (h : Test.Mix (1-s) s x y z)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp s (x.read L) (y.read L) (z.read L) := by
  induction h with
  | zero => exact Read.interp_refl _ _
  | run h =>
    rw [Test.read_run, Test.read_run, Test.read_run]
    exact Cmd.interp_read L _ hs h
  | add _ _ hx hy => simpa using hx.sup hy

namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb

theorem mix (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : Test.Mix (1-s) s x y z) :
    b.cost z ≤ (1-s)*b.cost x + s*b.cost y :=
  hb.cost_interp hs fun L => h.interp L hs

theorem convex_cost {t : ℝ → Test K A}
    (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    ConvexOn ℝ Set.univ (fun x => b.cost (t x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a s ha hs h
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  obtain rfl : a = 1-s := by linarith
  exact hb.mix hs' (ht x y s hs')

theorem continuous_cost {t : ℝ → Test K A}
    (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    Continuous (fun x => b.cost (t x)) :=
  continuousOn_univ.mp ((hb.convex_cost ht).continuousOn isOpen_univ)

end TestPrice.At

theorem Test.read_scale_zero_of [L.WindowLaws]
    (hx : x.All (fun w => w.slope v κ = 0)) :
    (x.scale 0).read L = ⊥ := by
  induction x using Test.induct2 <;> simp_all

theorem Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ h => Win.slope_one (hx _ _ _ h).1

theorem Test.read_scale_zero (L : ScaledModel v 0) [L.WindowLaws] (x : Test K A) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ _ => Win.slope_zero _

namespace PriceSystem

variable [Profiles] (P : PriceSystem K)

theorem C_scale_nonneg (ha : 0 ≤ a) (x : Test K A) :
    P.C.cost (x.scale a) = a * P.C.cost x := by
  rcases ha.eq_or_lt with rfl | h
  · refine TestPrice.transferEq (C_transfer P) (fun oracle => oracle.cost ((Test.scale 0) x)) (fun oracle => 0 * oracle.cost x) (TestPrice.Aff.cost ((Test.scale 0) x)) (TestPrice.Aff.const_mul 0 (id (TestPrice.Aff.cost x))) ?_
    intro L
    rw [zero_mul]
    refine Unbill.eq (ScaledModel.const_testPrice L ((Test.scale 0) x)) (Unbill.zero L.U) ?_
    rw [x.read_scale_zero, Read.cost_bot]
  · exact P.C_scale h x

theorem C_mix (ha : 0 ≤ a) (hs : 0 ≤ s) (h : Test.Mix a s x y z) :
    P.C.cost z ≤ a*P.C.cost x + s*P.C.cost y := by
  have h' := P.C_transfer.mix (s := 1/2) (by constructor <;> norm_num)
    (h.rescale (i := 2*a) (j := 2*s) (by ring) (by ring))
  rw [P.C_scale_nonneg (by positivity), P.C_scale_nonneg (by positivity)] at h'
  exact h'.trans_eq (by ring)

theorem C_add_scale_zero (x y : Test K A) :
    P.C.cost (x + y.scale 0) = P.C.cost x :=
  P.C_transfer.cost_congr (by intro L; rw [Test.read_add, y.read_scale_zero, sup_bot_eq])

theorem C_scale_zero_add (x y : Test K A) :
    P.C.cost (x.scale 0 + y) = P.C.cost y := by
  rw [add_comm, P.C_add_scale_zero]

theorem C_add_le (x y : Test K A) :
    P.C.cost (x+y) ≤ P.C.cost x + P.C.cost y := by
  simpa only [one_mul, C_add_scale_zero, C_scale_zero_add] using
    P.C_mix zero_le_one zero_le_one
      ((Test.Mix.pad_right x).add (Test.Mix.pad_left y))

end PriceSystem
end WindowPrice
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Grid.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Filter Topology Sensor Cone OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {D : Type} {n : ℕ}

abbrev WindowProtocol (D : Type) (n : ℕ) := D → Fin (n+1)

abbrev Fiber (n : ℕ) (i : D) := WindowProtocol {i' : D // i' ≠ i} n

variable [DecidableEq D]

def line (i : D) : Fin (n+1) × Fiber n i ≃ WindowProtocol D n :=
  (Equiv.piSplitAt i (fun _ => Fin (n+1))).symm

private lemma coord (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    line i (j, f) i = j := by simp [line]

private lemma other (i : D) (f : Fiber n i) (j : Fin (n+1)) (k : {k : D // k ≠ i}) :
    line i (j, f) k = f k := by simp [line, k.property]

variable [Fintype D]

def gridOffset (s : WindowProtocol D n) : ℝ :=
  ((n + 1 : ℕ) : ℝ) + 1 + ∑ i : D, (((n + 1 : ℕ) : ℝ) - (s i).val)

omit [DecidableEq D] in
lemma lt_gridOffset (s : WindowProtocol D n) : ((n + 1 : ℕ) : ℝ) < gridOffset s :=
  lt_add_of_lt_of_nonneg (lt_add_one _) (Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (Nat.cast_le.mpr (s i).isLt.le))

lemma gridOffset_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    gridOffset (line i (j, f)) = gridOffset (line i (0, f)) - j.val := by
  unfold gridOffset
  conv_lhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, Nat.cast_zero]
  ring

variable {K : Type} [Field K] {X : Type} {A : Env X}
  (P : Mux K A Unit D 1) (g : Factor)

def ratioProd (s : WindowProtocol D n) : Factor :=
  ⟨∏ i, ratio (P.base i) ^ (s i).val, Finset.prod_pos fun _ _ => pow_pos (ratio_pos _) _⟩

def factor (s : WindowProtocol D n) : Factor :=
  g * P.ratioProd s

private lemma factor_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    (P.factor g (line i (j, f))).val =
      (P.factor g (line i (0, f))).val * ratio (P.base i) ^ j.val := by
  simp only [factor, Positive.val_mul, ratioProd]
  conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, pow_zero, one_mul]
  ring

def stretch : Mux K A Unit D 1 :=
  P.scale g.val g.val⁻¹ (inv_pos.mpr g.property)

def grid (n : ℕ) : Mux K A (WindowProtocol D n) (Σ i : D, Fiber n i) (n+1) where
  off := gridOffset
  off_pos s := lt_trans (by positivity) (lt_gridOffset s)
  tap s := (P.stretch (P.factor g s)).tap ()
  win F := P.win F.1
  base F := (P.stretch (P.factor g (line F.1 (0, F.2)))).base F.1
  start F := gridOffset (line F.1 (0, F.2))
  start_gt F := lt_gridOffset _
  page F j := line F.1 (j, F.2)
  page_off F j := gridOffset_line ..
  top F j := (P.stretch (P.factor g (line F.1 (j, F.2)))).top F.1 0

private lemma band_grid (F : Σ i : D, Fiber n i) (j : Fin (n+1)) :
    (P.grid g n).band F j =
      (P.stretch (P.factor g (line F.1 (j, F.2)))).base F.1 := by
  apply Band.ext <;> simp [band, bandAt, grid, stretch, factor_line _ _ _ _ j, mul_assoc]

variable [NumberField K] [Finite X]

lemma cost_grid [Nonempty X] {v : FinPlace K} {κ} (L : ScaledModel v κ) (δ : D → ℝ) (n : ℕ) :
    (P.grid g n).cost L (fun F => δ F.1) =
      ∑ s : WindowProtocol D n, (P.stretch (P.factor g s)).cost L δ := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [solo_cost]
  congr 2
  rw [solo_read, read]
  refine congrArg (_ ⊔ ·) (le_antisymm (Finset.sup_le fun F _ =>
    Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_))
  · split
    · next e =>
        subst s
        unfold slot
        rw [band_grid]
        refine Finset.le_sup_of_le (Finset.mem_univ F.1) ?_
        exact le_rfl
    · exact bot_le
  · obtain ⟨⟨j,f⟩, rfl⟩ := (line i).surjective s
    refine (Finset.le_sup_of_le (Finset.mem_univ ⟨i,f⟩)
      (Finset.le_sup_of_le (Finset.mem_univ j) ?_))
    rw [ite_eq_left (by rfl), slot, band_grid]
    exact le_rfl

def gridFee (n : ℕ) : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms) /
    ∑ j : Fin (n+1), ratio (P.base i) ^ j.val

lemma fee_grid (n : ℕ) :
    (P.grid g n).fee =
      (∑ s : WindowProtocol D n, (P.factor g s).val) * P.gridFee n := by
  rw [fee, Fintype.sum_sigma, gridFee, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (line i).sum_comp (fun s => (P.factor g s).val), Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have eq :=
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => P.factor_line g i f j
  have pos : 0 < ∑ j : Fin (n+1), ratio (P.base i) ^ j.val :=
    Finset.sum_pos (fun _ _ => pow_pos (ratio_pos _) _) Finset.univ_nonempty
  rw [eq, ← Finset.mul_sum, mul_assoc, mul_div_cancel₀ _ pos.ne']
  simp [grid, stretch, weight, div_eq_mul_inv]
  ring

omit [DecidableEq D] in
lemma Match.limit_gridFee [Nonempty X] {t : Test K A} (hm : P.Match t) :
    Tendsto (P.gridFee) atTop (𝓝 t.fee) := by
  rw [← hm.fee]
  refine tendsto_finsetSum _ fun i _ => ?_
  let q := ratio (P.base i)
  have lim : Tendsto (fun n : ℕ => ∑ j : Fin (n+1), q ^ j.val) atTop
      (𝓝 (1-q)⁻¹) := by
    simp only [Fin.sum_univ_eq_sum_range (fun j => q^j)]
    exact (hasSum_geometric_of_lt_one (ratio_pos _).le
      (ratio_lt _)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have width : (P.base i).width = (1-q) / (P.base i).lo := by
    rw [Band.width, sub_div, show q = _ / _ from rfl,
      div_right_comm (P.base i).lo, div_self (P.base i).pos.ne']
  rw [show (Cmd.win (P.win i) (P.base i)).fee =
      P.weight i * (psi q + (P.win i).rms) / (1-q)⁻¹ by
        simp only [Cmd.fee, width, weight, div_inv_eq_mul, q, ratio]; ring]
  exact tendsto_const_nhds.div lim
    (inv_ne_zero (sub_pos.mpr (ratio_lt _)).ne')

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Recession.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

def Win.strip (w : Win K A) : Win K A :=
  { w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl }

@[simp] theorem Win.strip_tau (w : Win K A) : w.strip.tau = 0 := rfl
@[simp] theorem Win.strip_d (w : Win K A) : w.strip.d = 1 := rfl
@[simp] theorem Win.strip_slope (w : Win K A) : w.strip.slope v κ = 0 := Win.slope_one rfl
@[simp] theorem Win.strip_read [Finite X] [Nonempty X] (w : Win K A) (D : Band) (h s : ℝ) :
    w.strip.read L D h s = w.read L D h s := rfl

@[simp] def Cmd.strip : Cmd K A → Cmd K A
  | .tap t => .tap t
  | .win w D => .win w.strip D

@[simp] def Cmd.premium (v : FinPlace K) (κ : ℝ) : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.J.mass * (w.slope v κ * D.width)

namespace Test

def strip : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.strip, ch.2)

def premium (v : FinPlace K) (κ : ℝ) : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.premium v κ)

@[simp] theorem strip_run (c : Cmd K A) (h : ℝ) :
    (run c h).strip = run c.strip h := by simp [run, strip]

@[simp] theorem pure_strip (x : Test K A) : x.strip.Pure := by
  induction x using Test.induct2 <;> simp_all

@[simp] theorem premium_run (c : Cmd K A) (h : ℝ) :
    (run c h).premium v κ = c.premium v κ := by simp [run, premium]

theorem premium_of {x : Test K A} (hx : x.All (fun w => w.slope v κ = 0)) :
    x.premium v κ = 0 := by
  induction x using Test.induct2 <;> simp_all

theorem Mix.premium {a b : ℝ} {x y z : Test K A} (h : Mix a b x y z)
    (v : FinPlace K) (κ : ℝ) :
    z.premium v κ = x.premium v κ := by
  induction h <;> simp_all

variable [Finite X] [Nonempty X]

theorem read_strip (L : ScaledModel v 0) (x : Test K A) :
    read L x.strip = read L x := by
  induction x using Test.induct2 <;> simp_all

theorem read_ub_strip [L.WindowLaws] (x : Test K A) :
    (x.read L).UB (read L x.strip) (Asymptotic.const L.U (x.premium v κ)) := by
  induction x using Test.induct2 with
  | zero =>
    simp only [map_zero]; exact Read.ub_refl _
  | tap =>
    simp; exact Read.ub_refl _
  | win w D h =>
    have hn : 0 ≤ w.slope v κ := (L.val_glob w.ne).nonneg
    have h' := w.read_ub_excess L (h := h) (h' := h) (s := w.slope v κ) (s' := 0)
      (a := 0) (b := w.slope v κ) (D := D)
      (fun _ hr => add_nonneg le_rfl (div_nonneg hn (D.mem_pos hr).le)) (by simp)
    simpa only [strip_run, premium_run, read_run, Cmd.read, Cmd.strip, Win.strip_slope, Win.strip_read, Cmd.premium, mul_zero, zero_add] using h'
  | add _ _ hx hy => simpa using hx.sup hy

end Test

omit [NumberField K] in
private theorem extrapolate {x y z : Test K A} (h : Test.Mix 1 1 x y z)
    {t : ℝ} (ht : 0 < t) :
    ∃ r, Test.Mix (1-t) t x r z ∧ Test.Mix 1 t⁻¹ x y r := by
  induction h with
  | zero => exact ⟨0, .zero, .zero⟩
  | run h =>
    refine ⟨_, .run (h.trans ?_), .run le_rfl⟩
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    exact le_of_eq (by ring)
  | add _ _ hr hr' =>
    obtain ⟨r, h, hh⟩ := hr
    obtain ⟨r', h', hh'⟩ := hr'
    exact ⟨r+r', h.add h', hh.add hh'⟩

namespace PriceSystem

variable [Finite X] [Nonempty X]

theorem C_strip (P : PriceSystem K) (x : Test K A) :
    P.C.cost x.strip = P.C.cost x :=
  P.C_transfer.cost_congr (fun _ => x.read_strip _)

variable [Profiles] (P : PriceSystem K) (v : FinPlace K) (hκ : 0 < κ)
include hκ

theorem dom_premium (x : Test K A) :
    (P.W v κ).cost x ≤ P.C.cost x + x.premium v κ :=
  ((P.W_transfer v hκ).cost_le_of_ub (fun _ => x.read_ub_strip _)).trans
    (add_le_add_left ((P.dom v hκ x.pure_strip).trans_eq (P.C_strip x)) _)

theorem dom_unit {x : Test K A} (hx : x.All (fun w => v.abv w.d = 1)) :
    (P.W v κ).cost x ≤ P.C.cost x := by
  have e : x.premium v κ = 0 :=
    Test.premium_of fun _ _ _ hw => by simp [Win.slope, hx _ _ _ hw]
  simpa [e] using P.dom_premium v hκ x

open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  let f (t : ℝ) := (1-t)*(P.W v κ).cost x + P.C.cost y +
    t*(P.C.cost x + x.premium v κ)
  have hf : Continuous f := by unfold f; fun_prop
  have e : f 0 = (P.W v κ).cost x + P.C.cost y := by simp [f]
  rw [← e]
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨r, hz, hr⟩ := extrapolate h ht.1
  have er : (P.W v κ).cost r ≤ 1 * P.C.cost x + t⁻¹ * P.C.cost y + x.premium v κ :=
    (P.dom_premium v hκ r).trans (add_le_add
      (P.C_mix zero_le_one (inv_nonneg.mpr ht.1.le) hr) (hr.premium v κ).le)
  refine ((P.W_transfer v hκ).mix ⟨ht.1.le, ht.2⟩ hz).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left er ht.1.le) _).trans_eq ?_
  unfold f
  rw [mul_add t, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
  ring

theorem recession_scale {s : ℝ} (hs : s ≤ 1) (t : Test K A) :
    (P.W v κ).cost t ≤ (P.W v κ).cost (t.scale s) + (1-s)*P.C.cost t := by
  rw [← P.C_scale_nonneg (sub_nonneg.mpr hs)]
  apply P.recession v hκ
  simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) t (by ring))

theorem recession_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : Test K A} (ht : t.Pure)
    (m : Test K A) :
    (P.W v κ).cost (t+m) ≤
      (P.W v κ).cost (m.scale s) + (1-s)*P.C.cost (t+m) + s*P.C.cost t := by
  have h : Test.Mix 1 1 (m.scale s) (m.scale (1-s)) m := by
    simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) m (by ring))
  refine (P.recession v hκ ((Test.Mix.pad_left t).add h)).trans ?_
  have e : (P.W v κ).cost (t.scale 0 + m.scale s) = (P.W v κ).cost (m.scale s) :=
    (P.W_transfer v hκ).cost_congr (fun L => by
      rw [Test.read_add, ht.read_scale_zero, bot_sup_eq])
  rw [e, add_assoc]
  refine add_le_add_right ?_ _
  rw [← P.C_add_scale_zero t m]
  apply P.C_transfer.mix hs
  refine (Test.Mix.refl t s).add ?_
  simpa using (Test.Mix.scale (r := 1) (s := 0) (t := 1-s) (a := 1-s) (b := s) m (by ring))

end PriceSystem
end WindowPrice
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/ProtocolBounds.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Gauss.Zoom S)

namespace Pool

variable (v₀ : FinPlace K)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable {κ : ℝ}
variable (h : Z.WindowProtocol)
include h

private lemma stretch (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ =
      g.val * P.cost (frozen Z v₀ g) δ := by
  rw [frozen, (h P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma stretch_v (g : Factor) (v : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm Z v hk g z) 0 := by
  rw [scaledWarm, (h P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma homogeneous {a : ℝ} (ha : 0 < a) :
    (P.scale a 1 one_pos).cost (Z.coldLab v₀) 0 = a * P.cost (Z.coldLab v₀) 0 := by
  simpa using (h P).hom v₀ 0 ha

variable {t : Test K A} (m : P.Match t)
include m

private lemma same (ht : t.Taps) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch _ _ _ h, Mux.stretch,
    P.solo_scale_empty (m.win _ ht)]
  exact homogeneous Z v₀ P h g.property

private lemma hom {a : ℝ} (ha : 0 < a) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost (t.scale a) = a * (frozen Z v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm _ a,
    ← stretch _ _ _ h, ← stretch _ _ _ h]
  rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
  exact homogeneous Z v₀ _ h ha

private lemma dom (ht : t.Pure) (v : FinPlace K) (hk : 0 < κ)
    (g : Factor) (z : Z.Z v κ) :
    (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property,
    ← stretch _ _ _ h, ← stretch_v _ _ h]
  exact (h (P.stretch g)).dom v₀ (fun i => (m.win _ ht i).1) hk z _

section

variable [DecidableEq D] (g : Factor) (n : ℕ)

private lemma cold_grid :
    (P.grid g n).cost (Z.coldLab v₀) 0 =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost t := by
  refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [stretch _ _ _ h, m.cost₀]

private lemma warm_grid (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0) =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (thermal Z v hk (P.factor g s)).cost t := by
  have eq (z : Z.Z v κ) :
      (P.grid g n).cost (Z.thermalLab hk z) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (scaledWarm Z v hk (P.factor g s) z).testPrice.cost t := by
    refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [stretch_v _ _ h, m.cost₀]
  simp only [eq, Mean.sum, Mean.mul]
  rfl

variable [pr : Profiles]
include pr

private lemma discount_grid (hk : 0 < κ) :
    (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount κ) := by
  refine (P.cost_grid g _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
  rw [stretch _ _ _ h]
  exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le

private lemma gap_grid (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee n) := by
  have ineq := ((h (P.grid g n)).pf v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
    (add_le_add (sub_le_sub (discount_grid Z v₀ P h m g n hk) le_rfl) le_rfl)
  simp only [cold_grid _ _ _ h m, warm_grid _ _ h m, P.fee_grid g n] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]

end

private lemma final_gap [Profiles]
    (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    factorMean (gap Z v₀ t V hk) ≤ κ * t.fee := by
  classical
  refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
  exact factorMean_le (gap_bdd Z v₀ t V hk) (P.ratioProd (n := n)) fun g =>
    gap_grid Z v₀ P h m g n V hc hk

omit m in
private theorem literal [Profiles] (ht : t.Literal) : (frame Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  exact ok Z v₀ t (same Z v₀ P h m) (hom Z v₀ P h m)
    (fun hp v _ hk => dom Z v₀ P h m hp v hk)
    (fun s hc _ hk => final_gap Z v₀ P h m s hc hk)

end Pool

theorem exists_system_of_sheet [Profiles]
    (v₀ : FinPlace K) (h : Z.WindowProtocol) : Nonempty (PriceSystem K) :=
  (Pool.frame Z v₀).reduce fun _ => Pool.literal Z v₀ h

end OAI.NumberTheory.Beal.WindowPrice

end
end

/- OAI/NumberTheory/Beal/WindowPrice/LocalLaws.lean -/
section


end

/- OAI/NumberTheory/Beal/WindowPrice/Existence.lean -/
section
namespace OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith

theorem from_inputs
    [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    (g : Gauss.Existence) (h : SensorFormula)
    (K : Type) [Field K] [NumberField K] :
    Nonempty (PriceSystem K) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S, hs⟩ := g (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  exact exists_system_of_sheet Z v.val (Z.sheet hs h)

end OAI.NumberTheory.Beal.WindowPrice

end

noncomputable section
namespace Goldbach.Arithmetic.Prices
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField WindowPrice ProbeCalculus

theorem existence (K : Type) [Field K] [NumberField K] : Nonempty (PriceSystem K) := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : UnivBose := univBose
  let _ : Profiles := profiles
  let _ : Degree.PenaltyTheory := Degree.penaltyTheory
  exact WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K

variable {K : Type} [Field K] [NumberField K]

theorem cold (P : PriceSystem K) {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (h : Z.testPrice.SameTaps P.C) :
    Segre.Saturated Z.series := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : Profiles := profiles
  let _ : Degree.SegreTheory := Degree.segreTheory
  exact Segre.saturated P Z h

end Goldbach.Arithmetic.Prices
end
end FileGBSystem
