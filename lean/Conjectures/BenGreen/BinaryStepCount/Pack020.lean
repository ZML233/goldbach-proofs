import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Conjectures.BenGreen.BinaryStepCount.Pack016

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/BernoulliDegree.lean
section
open scoped BigOperators

namespace Green17

 
def bernoulliAtom (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

 
noncomputable def bernoulliWeight {I : Type*} [Fintype I] (p : I → ℝ)
    (u : I → Bool) : ℝ := ∏ i, bernoulliAtom (p i) (u i)

 
noncomputable def activeDegree {I : Type*} [Fintype I] (u : I → Bool) : ℕ :=
  ∑ i, if u i then 1 else 0

theorem bernoulliWeight_nonneg {I : Type*} [Fintype I] (p : I → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (u : I → Bool) :
    0 ≤ bernoulliWeight p u := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  cases h : u i
  · simpa [bernoulliAtom, h] using sub_nonneg.mpr (h1 i)
  · simpa [bernoulliAtom, h] using h0 i

 
theorem sum_bernoulliWeight {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    ∑ u : I → Bool, bernoulliWeight p u = 1 := by
  classical
  unfold bernoulliWeight
  rw [← Fintype.prod_sum]
  have h (i : I) : ∑ b : Bool, bernoulliAtom (p i) b = 1 := by
    simp [bernoulliAtom]
  simp only [h, Finset.prod_const_one]

 
theorem bernoulli_weighted_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (j : I) :
    ∑ u : I → Bool, (if u j then (1 : ℝ) else 0) * bernoulliWeight p u = p j := by
  let g : I → Bool → ℝ := fun i b =>
    (if i = j then (if b then (1 : ℝ) else 0) else 1) * bernoulliAtom (p i) b
  have hu (u : I → Bool) : (if u j then (1 : ℝ) else 0) * bernoulliWeight p u =
      ∏ i, g i (u i) := by
    dsimp [g, bernoulliWeight]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j]
    · simp
    · intro i hij
      simp [hij]
  simp only [hu, ← Fintype.prod_sum]
  rw [Fintype.prod_eq_single j]
  · simp [g, bernoulliAtom]
  · intro i hij
    simp [g, hij, bernoulliAtom]

 
theorem bernoulli_expected_degree {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) :
    ∑ u : I → Bool, (activeDegree u : ℝ) * bernoulliWeight p u =
      ∑ i, p i := by
  unfold activeDegree
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h (u : I → Bool) : ((if u i then 1 else 0 : ℕ) : ℝ) =
      (if u i then (1 : ℝ) else 0) := by cases u i <;> simp
  simpa only [h] using bernoulli_weighted_indicator p i

 
theorem bernoulli_degree_tail {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (D : ℕ) (hD : 0 < D) :
    ∑ u : I → Bool, (if D ≤ activeDegree u then bernoulliWeight p u else 0) ≤
      (∑ i, p i) / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  apply (le_div_iff₀ hDr).2
  rw [mul_comm _ (D : ℝ), Finset.mul_sum, ← bernoulli_expected_degree p]
  apply Finset.sum_le_sum
  intro u _
  have hnon := bernoulliWeight_nonneg p h0 h1 u
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hnon
  · rw [mul_zero]
    positivity

end Green17
end

-- Green17/LocalDeficit.lean
section
open Filter
open scoped BigOperators Topology

namespace Green17

 
theorem weighted_anchored_pair_sq (a b : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 =
      (a + b) ^ 2 - a * b * ‖z - 1‖ ^ 2 := by
  have hx : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simp [Complex.normSq_apply, pow_two] at h ⊢
    exact h.symm
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination (b ^ 2 + a * b) * hx

 
theorem anchored_phase_deficit {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) {o j : ι} (ho : o ∈ s) (hj : j ∈ s)
    (hanchor : z o = 1) :
    w o * w j * ‖z j - 1‖ ^ 2 ≤
      2 * (1 - ‖∑ i ∈ s, (w i : ℂ) * z i‖) := by
  let m := ∑ i ∈ s, (w i : ℂ) * z i
  have hnorm (t : Finset ι) (ht : t ⊆ s) :
      ‖∑ i ∈ t, (w i : ℂ) * z i‖ ≤ ∑ i ∈ t, w i := by
    calc
      _ ≤ ∑ i ∈ t, ‖(w i : ℂ) * z i‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i (ht hi)),
          hz i (ht hi), mul_one]
  have hm : ‖m‖ ≤ 1 := (hnorm s (fun _ h => h)).trans (le_of_eq hs)
  by_cases he : j = o
  · subst j
    rw [hanchor, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    linarith
  let t := (s.erase o).erase j
  have ht : t ⊆ s := fun _ hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hjo : j ∈ s.erase o := Finset.mem_erase.mpr ⟨he, hj⟩
  have hsumw : (∑ i ∈ t, w i) + (w o + w j) = 1 := by
    have h1 := Finset.sum_erase_add (s := s) w ho
    have h2 := Finset.sum_erase_add (s := s.erase o) w hjo
    change (∑ i ∈ t, w i) + w j = _ at h2
    linarith
  let p : ℂ := (w o : ℂ) + (w j : ℂ) * z j
  have hsumm : m = (∑ i ∈ t, (w i : ℂ) * z i) + p := by
    have h1 := Finset.sum_erase_add (s := s) (fun i => (w i : ℂ) * z i) ho
    have h2 := Finset.sum_erase_add (s := s.erase o) (fun i => (w i : ℂ) * z i) hjo
    change (∑ i ∈ t, (w i : ℂ) * z i) + (w j : ℂ) * z j = _ at h2
    dsimp [m, p]
    rw [← h1, ← h2, hanchor, mul_one, add_assoc, add_comm ((w j : ℂ) * z j)]
  have hp : ‖p‖ ≤ w o + w j := by
    calc
      _ ≤ ‖(w o : ℂ)‖ + ‖(w j : ℂ) * z j‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_mul, hz j hj, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw o ho), abs_of_nonneg (hw j hj)]
  have hwle : w o + w j ≤ 1 := by
    have hnon : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg fun i hi => hw i (ht hi)
    linarith
  have hcomp : w o + w j - ‖p‖ ≤ 1 - ‖m‖ := by
    have hM : ‖m‖ ≤ (∑ i ∈ t, w i) + ‖p‖ := by
      rw [hsumm]
      exact (norm_add_le _ _).trans (add_le_add (hnorm t ht) (le_refl _))
    linarith
  have hpair := weighted_anchored_pair_sq (w o) (w j) (z j) (hz j hj)
  change ‖p‖ ^ 2 = _ at hpair
  have hprod : (w o + w j - ‖p‖) * (w o + w j + ‖p‖) ≤ (1 - ‖m‖) * 2 := by
    apply mul_le_mul hcomp (by linarith) (add_nonneg (add_nonneg (hw o ho) (hw j hj)) (norm_nonneg _)) (sub_nonneg.mpr hm)
  change _ ≤ 2 * (1 - ‖m‖)
  nlinarith only [hpair, hprod]

 
theorem four_norm_le_unit_circle_chord (x : AddCircle (1 : ℝ)) :
    4 * ‖x‖ ≤ ‖(AddCircle.toCircle x : ℂ) - 1‖ := by
  obtain ⟨a⟩ := x
  change 4 * ‖(a : AddCircle (1 : ℝ))‖ ≤ ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) - 1‖
  let b : ℝ := a - (round a : ℝ)
  have hb : (b : AddCircle (1 : ℝ)) = a := by simp [b]
  have hnorm : ‖(a : AddCircle (1 : ℝ))‖ = |b| := by
    simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  have hbsmall : |b| ≤ 1 / 2 := by
    rw [← hnorm]
    simpa using (AddCircle.norm_le_half_period (1 : ℝ) (x := (a : AddCircle (1 : ℝ)))
      (by norm_num : (1 : ℝ) ≠ 0))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpib : |Real.pi * b| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith [mul_le_mul_of_nonneg_left hbsmall hpi.le]
  have hsin := Real.mul_abs_le_abs_sin hpib
  rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at hsin
  rw [hnorm, ← hb, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hex : Complex.exp (↑(2 * Real.pi / 1 * b) * Complex.I) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * b) : ℂ)) := by
    simp [div_one, mul_comm]
  rw [hex, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : (2 * Real.pi * b) / 2 = Real.pi * b := by ring
  rw [hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

 
theorem anchored_circle_energy_le_deficit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (a : ι → AddCircle (1 : ℝ))
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    {o j : ι} (ho : o ∈ s) (hj : j ∈ s) (hanchor : a o = 0) :
    16 * w o * w j * ‖a j‖ ^ 2 ≤
      2 * (1 - ‖∑ i ∈ s, (w i : ℂ) * (AddCircle.toCircle (a i) : ℂ)‖) := by
  have h := anchored_phase_deficit s w
    (fun i => (AddCircle.toCircle (a i) : ℂ)) hw hs
    (fun i _ => Circle.norm_coe _) ho hj (by simp [hanchor])
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * ‖a j‖)
    (four_norm_le_unit_circle_chord (a j)) 2
  have hmul := mul_le_mul_of_nonneg_left hc (mul_nonneg (hw o ho) (hw j hj))
  calc
    _ = w o * w j * (4 * ‖a j‖) ^ 2 := by ring
    _ ≤ _ := hmul.trans h

 
theorem anchored_phase_product_vanishes {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1)
    {N : ℕ → ℕ} (U : Ultrafilter ℕ) (a : ι → ScalarPhaseArray N)
    {o j : ι} (ho : o ∈ s) (hj : j ∈ s) (hwo : 0 < w o) (hwj : 0 < w j)
    (hanchor : a o = 0) (hescape : a j ∉ boundedPhaseSubgroup N U) :
    Tendsto (fun n => ∏ i : Fin (N n),
      ∑ x ∈ s, (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ)) (U : Filter ℕ) (𝓝 0) := by
  let z : (n : ℕ) → Fin (N n) → ℂ := fun n i =>
    ∑ x ∈ s, (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ)
  let c := 8 * w o * w j
  have hc : 0 < c := by dsimp [c]; positivity
  refine product_tendsto_zero_of_deficit_tendsto_atTop _ N z (tendsto_atTop.2 fun M => ?_)
  have hlim := (tendsto_atTop.1 (energy_tendsto_atTop_of_not_bounded U (a j) hescape))
    (M / c)
  filter_upwards [hlim] with n hn
  have hlocal (i : Fin (N n)) : c * ‖a j n i‖ ^ 2 ≤ 1 - ‖z n i‖ := by
    have h0 : a o n i = 0 := by rw [hanchor]; rfl
    have h := anchored_circle_energy_le_deficit s w (fun x => a x n i) hw hs ho hj h0
    dsimp [c, z]
    linarith only [h]
  calc
    M ≤ c * scalarPhaseEnergy (a j) n := by
      have hh := (div_le_iff₀ hc).mp hn
      simpa [mul_comm] using hh
    _ = ∑ i, c * ‖a j n i‖ ^ 2 := by
      unfold scalarPhaseEnergy
      exact Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlocal i

end Green17
end

-- Green17/PhaseTripleLaw.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {G S B : Type*} [AddCommGroup G] [AddCommGroup B]

 
def phaseResonance (F : G →+ (S → B)) (D : Set (Fin 3 → S)) :
    AddSubgroup (Fin 3 → G) :=
  (show (Fin 3 → G) →+ (D → B) from
    { toFun := fun a d => ∑ j, F (a j) (d.val j)
      map_zero' := by ext d; simp
      map_add' := by intro a b; ext d; simp [Finset.sum_add_distrib] }).ker

def roleEmbed (j : Fin 3) : G →+ (Fin 3 → G) where
  toFun g k := if j = k then g else 0
  map_zero' := by funext k; simp
  map_add' g h := by funext k; by_cases h : j = k <;> simp [h]

def phaseSum : (Fin 3 → G) →+ G where
  toFun a := ∑ j, a j
  map_zero' := by simp
  map_add' := by intro a b; simp [Finset.sum_add_distrib]

@[simp] theorem phaseSum_roleEmbed (j : Fin 3) (g : G) :
    phaseSum (roleEmbed j g) = g := by
  change (∑ k : Fin 3, if j = k then g else 0) = g
  simp

theorem resonance_sum_zero (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D)
    (a : Fin 3 → G) (ha : a ∈ phaseResonance F D) : phaseSum a = 0 := by
  apply hF
  funext x
  have hz : (fun d : D => ∑ j, F (a j) (d.val j)) = 0 := ha
  have hx := congrFun hz ⟨fun _ => x,hD x⟩
  change (∑ j, F (a j) x) = 0 at hx
  change F (∑ j, a j) x = F 0 x
  rw [map_sum,map_zero]
  exact hx

theorem roleEmbed_mem_resonance_iff (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D)
    (j : Fin 3) (g : G) : roleEmbed j g ∈ phaseResonance F D ↔ g = 0 := by
  constructor
  · intro h
    simpa using resonance_sum_zero F hF D hD _ h
  · rintro rfl
    rw [map_zero]
    exact (phaseResonance F D).zero_mem

variable [Countable G]

 
noncomputable def phaseRole (F : G →+ (S → B)) (D : Set (Fin 3 → S)) (j : Fin 3) :
    phaseDual (phaseResonance F D) →+ phaseDual (⊥ : AddSubgroup G) :=
  pullbackPhase (⊥ : AddSubgroup G) (phaseResonance F D) (roleEmbed j) <| by
    intro r hr
    have : r = 0 := hr
    rw [this,map_zero]
    exact (phaseResonance F D).zero_mem

theorem map_phaseRole_haar (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) (j : Fin 3) :
    (phaseHaar (phaseResonance F D)).map (phaseRole F D j) = phaseHaar (⊥ : AddSubgroup G) := by
  apply map_pullbackPhase_haar
  exact roleEmbed_mem_resonance_iff F hF D hD j

 
noncomputable def phaseDiagonal (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) :
    phaseDual (⊥ : AddSubgroup G) →+ phaseDual (phaseResonance F D) :=
  pullbackPhase (phaseResonance F D) ⊥ phaseSum fun r hr => resonance_sum_zero F hF D hD r hr

omit [Countable G] in
theorem phaseRole_diagonal (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) (j : Fin 3)
    (p : phaseDual (⊥ : AddSubgroup G)) :
    phaseRole F D j (phaseDiagonal F hF D hD p) = p := by
  apply Subtype.ext
  funext g
  change p.val (phaseSum (roleEmbed j g)) = p.val g
  rw [phaseSum_roleEmbed]

theorem map_phase_common_add (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) :
    ((phaseHaar (⊥ : AddSubgroup G)).prod (phaseHaar (phaseResonance F D))).map
      (fun q => phaseDiagonal F hF D hD q.1 + q.2) = phaseHaar (phaseResonance F D) := by
  apply PrefixHitting.map_add_prod_leftInvariant
  apply Continuous.measurable
  exact continuous_pullbackPhase _ _ _ _

end Green17.PhaseHaar
end

-- Green17/ProductPhaseNorm.lean
section
open scoped BigOperators

namespace Green17

 
noncomputable def localPhaseMean {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ) : ℂ :=
  ∑ x ∈ s, (w x : ℂ) * z x

private theorem norm_sub_sq_eq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

 
theorem unit_phase_variance_at {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ)
    (hw : ∑ x ∈ s, w x = 1) (hz : ∀ x ∈ s, ‖z x‖ = 1) (c : ℂ) :
    ∑ x ∈ s, w x * ‖z x - c‖ ^ 2 =
      1 - ‖localPhaseMean s w z‖ ^ 2 + ‖localPhaseMean s w z - c‖ ^ 2 := by
  let m := localPhaseMean s w z
  have hr : m.re = ∑ x ∈ s, w x * (z x).re := by
    simp [m, localPhaseMean, Complex.re_sum, Complex.mul_re]
  have hi : m.im = ∑ x ∈ s, w x * (z x).im := by
    simp [m, localPhaseMean, Complex.im_sum, Complex.mul_im]
  have hconst : ∑ x ∈ s, w x * (1 + ‖c‖ ^ 2) = 1 + ‖c‖ ^ 2 := by
    rw [← Finset.sum_mul, hw, one_mul]
  have hcross : ∑ x ∈ s, w x * (2 * ((z x).re * c.re + (z x).im * c.im)) =
      2 * (m.re * c.re + m.im * c.im) := by
    have hpt (x : S) : w x * (2 * ((z x).re * c.re + (z x).im * c.im)) =
        2 * ((w x * (z x).re) * c.re + (w x * (z x).im) * c.im) := by ring
    simp only [hpt]
    rw [hr, hi, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [show localPhaseMean s w z = m by rfl, norm_sub_sq_eq m c]
  calc
    _ = ∑ x ∈ s, (w x * (1 + ‖c‖ ^ 2) -
        w x * (2 * ((z x).re * c.re + (z x).im * c.im))) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [norm_sub_sq_eq, hz x hx, one_pow, mul_sub]
    _ = _ := by
      rw [Finset.sum_sub_distrib, hconst, hcross]
      ring

theorem unit_phase_centered_mass {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ)
    (hw : ∑ x ∈ s, w x = 1) (hz : ∀ x ∈ s, ‖z x‖ = 1) :
    ∑ x ∈ s, w x * ‖z x - localPhaseMean s w z‖ ^ 2 = 1 - ‖localPhaseMean s w z‖ ^ 2 := by
  simpa using unit_phase_variance_at s w z hw hz (localPhaseMean s w z)

 
noncomputable def localPhaseMode {I S : Type*}
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (i : I) (b : Bool) (x : S) : ℂ :=
  if b then z i x - localPhaseMean s (w i) (z i) else localPhaseMean s (w i) (z i)

 
noncomputable def tensorPhaseMode {I S : Type*} [Fintype I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (u : I → Bool) (x : I → S) : ℂ :=
  ∏ i, localPhaseMode s w z i (u i) (x i)

 
theorem tensorPhaseMode_sqMass {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (h_sum : ∀ i, ∑ x ∈ s, w i x = 1) (h_unit : ∀ i x, x ∈ s → ‖z i x‖ = 1)
    (u : I → Bool) :
    ∑ x ∈ Fintype.piFinset (fun _ : I => s),
      (∏ i, w i (x i)) * ‖tensorPhaseMode s w z u x‖ ^ 2 =
      bernoulliWeight (fun i => 1 - ‖localPhaseMean s (w i) (z i)‖ ^ 2) u := by
  have hf (x : I → S) : (∏ i, w i (x i)) * ‖tensorPhaseMode s w z u x‖ ^ 2 =
      ∏ i, w i (x i) * ‖localPhaseMode s w z i (u i) (x i)‖ ^ 2 := by
    rw [tensorPhaseMode, Complex.norm_prod, ← Finset.prod_pow, Finset.prod_mul_distrib]
  simp only [hf]
  rw [Finset.sum_prod_piFinset (ι := I) s
    (fun i x => w i x * ‖localPhaseMode s w z i (u i) x‖ ^ 2)]
  unfold bernoulliWeight
  apply Finset.prod_congr rfl
  intro i _
  cases h : u i
  · simp [localPhaseMode, bernoulliAtom, ← Finset.sum_mul, h_sum]
  · simpa [localPhaseMode, bernoulliAtom, h] using
      unit_phase_centered_mass s (w i) (z i) (h_sum i) (h_unit i)

 
theorem tensorPhaseMode_sum {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ) (x : I → S) :
    ∑ u : I → Bool, tensorPhaseMode s w z u x = ∏ i, z i (x i) := by
  unfold tensorPhaseMode
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => localPhaseMode s w z i b (x i))]
  apply Finset.prod_congr rfl
  intro i _
  simp [localPhaseMode]

 
theorem weighted_local_centered_zero {S : Type*}
    (s : Finset S) (w : S → ℝ) (z : S → ℂ) (hs : ∑ j ∈ s, w j = 1) :
    ∑ j ∈ s, (w j : ℂ) * (z j - localPhaseMean s w z) = 0 := by
  have hc : ∑ j ∈ s, (w j : ℂ) = 1 := by exact_mod_cast hs
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]
  exact sub_self _

 
theorem tensorPhaseMode_orthogonal {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (hs : ∀ i, ∑ x ∈ s, w i x = 1)
    (u v : I → Bool) (huv : u ≠ v) :
    ∑ x ∈ Fintype.piFinset (fun _ : I => s),
      (∏ i, (w i (x i) : ℂ)) *
        (tensorPhaseMode s w z u x * star (tensorPhaseMode s w z v x)) = 0 := by
  classical
  have hf (x : I → S) :
      (∏ i, (w i (x i) : ℂ)) *
          (tensorPhaseMode s w z u x * star (tensorPhaseMode s w z v x)) =
        ∏ i, (w i (x i) : ℂ) *
          (localPhaseMode s w z i (u i) (x i) * star (localPhaseMode s w z i (v i) (x i))) := by
    simp only [tensorPhaseMode, star_prod, Finset.prod_mul_distrib]
  simp only [hf]
  rw [Finset.sum_prod_piFinset (ι := I) s
    (fun i x => (w i x : ℂ) *
      (localPhaseMode s w z i (u i) x * star (localPhaseMode s w z i (v i) x)))]
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
    by_contra! h
    exact huv (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  let m := localPhaseMean s (w j) (z j)
  have h := weighted_local_centered_zero s (w j) (z j) (hs j)
  change ∑ x ∈ s, (w j x : ℂ) * (z j x - m) = 0 at h
  have hstar : ∑ x ∈ s, (w j x : ℂ) * star (z j x - m) = 0 := by
    have h' := congrArg star h
    simpa [star_sum, star_mul, mul_comm] using h'
  cases hu : u j <;> cases hv : v j
  · exact (hj (hu.trans hv.symm)).elim
  · simp only [localPhaseMode, Bool.false_eq_true, ite_false, ite_true]
    change ∑ x ∈ s, (w j x : ℂ) * (m * star (z j x - m)) = 0
    have he (x : S) : (w j x : ℂ) * (m * star (z j x - m)) =
        m * ((w j x : ℂ) * star (z j x - m)) := by ring
    simp only [he, ← Finset.mul_sum, hstar, mul_zero]
  · simp only [localPhaseMode, Bool.false_eq_true, ite_false, ite_true]
    change ∑ x ∈ s, (w j x : ℂ) * ((z j x - m) * star m) = 0
    simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]
  · exact (hj (hu.trans hv.symm)).elim

 
theorem unit_circle_chord_le_two_pi_norm (x : AddCircle (1 : ℝ)) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ (2 * Real.pi) * ‖x‖ := by
  obtain ⟨a⟩ := x
  change ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) - 1‖ ≤
    (2 * Real.pi) * ‖(a : AddCircle (1 : ℝ))‖
  let b : ℝ := a - (round a : ℝ)
  have hb : (b : AddCircle (1 : ℝ)) = a := by simp [b]
  have hnorm : ‖(a : AddCircle (1 : ℝ))‖ = |b| := by
    simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  rw [hnorm, ← hb, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hex : Complex.exp (↑(2 * Real.pi / 1 * b) * Complex.I) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * b) : ℂ)) := by
    simp [div_one, mul_comm]
  rw [hex]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * b)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  exact h

 
theorem local_phase_active_mass_le_energy {S : Type*} (s : Finset S) (w : S → ℝ)
    (a : S → AddCircle (1 : ℝ))
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j = 1) :
    1 - ‖localPhaseMean s w (fun j => (AddCircle.toCircle (a j) : ℂ))‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ∑ j ∈ s, w j * ‖a j‖ ^ 2 := by
  let z : S → ℂ := fun j => (AddCircle.toCircle (a j) : ℂ)
  have hvar := unit_phase_variance_at s w z hs (fun j _ => Circle.norm_coe _) 1
  calc
    _ ≤ ∑ j ∈ s, w j * ‖z j - 1‖ ^ 2 := by linarith [sq_nonneg ‖localPhaseMean s w z - 1‖]
    _ ≤ ∑ j ∈ s, w j * ((2 * Real.pi) ^ 2 * ‖a j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (unit_circle_chord_le_two_pi_norm (a j)) 2
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

 
theorem norm_localPhaseMean_le_one {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j = 1)
    (hz : ∀ j ∈ s, ‖z j‖ = 1) : ‖localPhaseMean s w z‖ ≤ 1 := by
  unfold localPhaseMean
  calc
    _ ≤ ∑ j ∈ s, ‖(w j : ℂ) * z j‖ := norm_sum_le _ _
    _ = 1 := by
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj),
        hz j hj, mul_one]

 
theorem tensorCirclePhase_degree_tail {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (a : I → S → AddCircle (1 : ℝ))
    (hw : ∀ i j, j ∈ s → 0 ≤ w i j) (hs : ∀ i, ∑ j ∈ s, w i j = 1)
    (D : ℕ) (hD : 0 < D) :
    ∑ u : I → Bool, (if D ≤ activeDegree u then
      (∑ x ∈ Fintype.piFinset (fun _ : I => s), (∏ i, w i (x i)) *
        ‖tensorPhaseMode s w (fun i j => (AddCircle.toCircle (a i j) : ℂ)) u x‖ ^ 2)
      else 0) ≤
    ((2 * Real.pi) ^ 2 * ∑ i, ∑ j ∈ s, w i j * ‖a i j‖ ^ 2) / (D : ℝ) := by
  let z : I → S → ℂ := fun i j => (AddCircle.toCircle (a i j) : ℂ)
  let p : I → ℝ := fun i => 1 - ‖localPhaseMean s (w i) (z i)‖ ^ 2
  have hu : ∀ i j, j ∈ s → ‖z i j‖ = 1 := fun _ _ _ => Circle.norm_coe _
  have hp0 (i : I) : 0 ≤ p i := by
    unfold p
    have h := norm_localPhaseMean_le_one s (w i) (z i) (hw i) (hs i) (hu i)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  have hp1 (i : I) : p i ≤ 1 := by dsimp [p]; linarith [sq_nonneg ‖localPhaseMean s (w i) (z i)‖]
  have hm (u : I → Bool) :
      ∑ x ∈ Fintype.piFinset (fun _ : I => s),
        (∏ i, w i (x i)) * ‖tensorPhaseMode s w z u x‖ ^ 2 = bernoulliWeight p u :=
    tensorPhaseMode_sqMass s w z hs hu u
  change (∑ u : I → Bool, (if D ≤ activeDegree u then
      (∑ x ∈ Fintype.piFinset (fun _ : I => s), (∏ i, w i (x i)) *
        ‖tensorPhaseMode s w z u x‖ ^ 2) else 0)) ≤ _
  simp only [hm]
  refine (bernoulli_degree_tail p hp0 hp1 D hD).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => local_phase_active_mass_le_energy s (w i) (a i) (hw i) (hs i)

end Green17
end

-- Green17/PhaseEmpiricalLimit.lean
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {G S : Type*} [AddCommGroup G] [Countable G] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))

def atomArray (a : Fin 3 → G) (d : D) : ScalarPhaseArray N :=
  ∑ j, F (a j) (d.val j)

def wordPhase (n : ℕ) (x : Fin (N n) → D) :
    phaseDual (phaseResonance F D) :=
  ⟨fun a => ∑ i, atomArray F D a (x i) n i, ⟨by
    intro a b
    simp [atomArray,Finset.sum_add_distrib],
    by
      intro a ha
      have hz : ∀ d : D, atomArray F D a d = 0 := by
        intro d
        exact congrFun (show (fun d : D => atomArray F D a d) = 0 from ha) d
      simp [hz]⟩⟩

omit [Countable G] in
theorem wordPhase_character (n : ℕ) (x : Fin (N n) → D) (a : Fin 3 → G) :
    (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) =
      ∏ i, (AddCircle.toCircle (atomArray F D a (x i) n i) : ℂ) := by
  have h (t : Finset (Fin (N n))) :
      (AddCircle.toCircle (∑ i ∈ t, atomArray F D a (x i) n i) : ℂ) =
        ∏ i ∈ t, (AddCircle.toCircle (atomArray F D a (x i) n i) : ℂ) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih => simp [Finset.sum_insert hit,Finset.prod_insert hit,AddCircle.toCircle_add,ih]
  exact h Finset.univ

section FiniteLaws
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

noncomputable def empiricalPhase (n : ℕ) : ProbabilityMeasure (phaseDual (phaseResonance F D)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (wordPhase F D n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

omit [Countable G] in
theorem empiricalPhase_character (n : ℕ) (a : Fin 3 → G) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(empiricalPhase F D μ n).val) =
      ∏ i, ∑ d : D, (μ.real {d} : ℂ) * (AddCircle.toCircle (atomArray F D a d n i) : ℂ) := by
  have h : Measurable (fun p : phaseDual (phaseResonance F D) =>
      (AddCircle.toCircle (p.val a) : ℂ)) :=
    (continuous_subtype_val.comp (continuous_evalPhase (phaseResonance F D) a)).measurable
  change (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂((Measure.pi _).map (wordPhase F D n))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable h.aestronglyMeasurable]
  simp only [wordPhase_character]
  let g (i : Fin (N n)) (d : D) : ℂ := AddCircle.toCircle (atomArray F D a d n i)
  change (∫ x : Fin (N n) → D, ∏ i, g i (x i) ∂(Measure.pi fun _ => μ)) = _
  rw [integral_fintype_prod_eq_prod g]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_fintype]
  · simp [g,Complex.real_smul]
  · exact (integrable_const (1 : ℝ)).mono' (measurable_of_finite _).aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp [g])

theorem empiricalPhase_tendsto_haar (U : Ultrafilter ℕ)
    (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) :
    Tendsto (empiricalPhase F D μ) (U : Filter ℕ) (𝓝 (phaseProbability (phaseResonance F D))) := by
  classical
  apply tendsto_phaseHaar_of_resonance_moments
  intro a
  simp only [empiricalPhase_character]
  by_cases ha : a ∈ phaseResonance F D
  · simp only [ite_eq_left ha]
    have hz (d : D) : atomArray F D a d = 0 :=
      congrFun (show (fun d : D => atomArray F D a d) = 0 from ha) d
    have hsum : (∑ d : D, (μ.real {d} : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum]
      simp
    simp [hz,hsum]
  · simp only [ite_eq_right ha]
    have hsome : ∃ d : D, atomArray F D a d ≠ 0 := by
      by_contra! hh
      apply ha
      exact funext hh
    obtain ⟨d,hd⟩ := hsome
    have hout : atomArray F D a d ∉ boundedPhaseSubgroup N U := fun h =>
      hd (hK _ (K.sum_mem fun j _ => hF (a j) (d.val j)) h)
    have hzero : atomArray F D a o = 0 := by simp [atomArray,ho]
    apply anchored_phase_product_vanishes Finset.univ (fun d => μ.real {d})
      (fun _ _ => measureReal_nonneg) (by simp) U (atomArray F D a)
      (Finset.mem_univ o) (Finset.mem_univ d) (hμ o) (hμ d) hzero hout

end FiniteLaws

end Green17.PhaseHaar
end
