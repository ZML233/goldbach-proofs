import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A038Levels
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A060Raising

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Raising.Restore
/-! # Restoring the harmonic mass in the four block calculations -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise.Stage
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

variable {S : Stage} {W : Waves} {a : Word} {r K δ D e : ℝ} {f : S.Frame r}

/-- Uniform bound for the reciprocal-weight error per unit of sampled mass. -/
def gridError (S : Stage) (K : ℝ) : ℝ := S.drift * (16 * (S.B:ℝ)^2 * K^2)

omit σ₀ in
lemma Valid.grid_nonneg (h : S.Valid) (K : ℝ) : 0 ≤ S.gridError K :=
  mul_nonneg h.drift_pos.le (by positivity)

lemma Frame.restore_off (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - (S.total r:ℂ) * S.localOff r a‖ ≤ S.total r * S.gridError K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  rw [off, localOff, ← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun j => ?_
  rw [← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun i => ?_
  by_cases hij : i = j
  · simp only [hij, ite_true, cav_const f.prob_sum, mul_zero, sub_zero, norm_zero]
    exact mul_nonneg f.total_pos.le (f.grid_nonneg _)
  simp only [ite_eq_right hij]
  refine f.freeze_ip (a := lifted i.val a) (b := lifted j.val a)
    (T := 16 * (S.B:ℝ)^2 * K^2) ?_ ?_
  · exact fun n hn _ => f.covers_window (f.lifted_cover ha i) n hn
  intro x v
  refine (mul_le_mul (f.lifted_bound hb i _) (f.lifted_bound hb j _)
    (norm_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (sq_nonneg (S.B:ℝ)) (sq_nonneg K)]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

lemma restore_power (hK : 0 ≤ K) :
    ‖((size T.result ^ 2 : ℝ) : ℂ) - (S.total r:ℂ) * T.power‖ ≤
      S.total r * S.gridError K := by
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have hb (x : S.Sample r) (v : Fin S.N) :
      ‖T.result (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤ 16 * (S.B:ℝ)^2 * K^2 := by
    change ‖S.tile T.result x v‖ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result, ← sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) 2).trans ?_
    have ht := le_mul_of_one_le_left (sq_nonneg K) (one_le_pow₀ hB (n := 2))
    linarith only [ht, sq_nonneg K]
  have hp := f.freeze_ip (a := T.result) (b := T.result) (fun n hn _ => T.covered n hn) hb
  change ‖ip T.result T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile T.result x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_self, blockIntegral, T.tile_result, pair_self, power, gridError] using hp

lemma restore_adj (hK : 0 ≤ K) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip a (U S.P T.result) - (S.total r:ℂ) * T.adj‖ ≤ S.total r * S.gridError K := by
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖transport S.P a (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤
        16 * (S.B:ℝ)^2 * K^2 := by
    change _ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result]
    refine (mul_le_mul (f.transport_bound hb _) (T.Z_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := transport S.P a) (b := T.result)
    (fun n _ hn => T.covered n hn) ht
  change ‖ip (transport S.P a) T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile (transport S.P a) x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_transport f.prime T.window.finite, blockIntegral, T.tile_result, adj,
    gridError] using hp

lemma restore_mark (hK : 0 ≤ K) :
    ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares T.result) - (S.total r:ℂ) * T.marked‖ ≤
      S.total r * S.gridError K := by
  let m : Word := fun n => (mark S.P n:ℂ) - 1
  have hm (x : S.Sample r) : S.tile m x = R.experiment.ν x - 1 := by
    funext v
    rw [Pi.sub_apply, R.mark_eq]
    rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖m (S.point x v)‖ * ‖squares T.result (S.point x v)‖ ≤ 16 * (S.B:ℝ)^2 * K^2 := by
    change _ * ‖S.tile (squares T.result) x v‖ ≤ _
    rw [T.tile_squares]
    refine (mul_le_mul (f.mark_bound _) (T.Zsq_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := m) (b := squares T.result)
    (fun n _ hn => T.covered n (fun hz => hn (by simp [squares,hz]))) ht
  change ‖ip m (squares T.result) - S.blockIntegral (fun x : S.Sample r =>
      pair (S.tile m x) (S.tile (squares T.result) x))‖ ≤ _ at hp
  simp only [blockIntegral, hm, T.tile_squares] at hp
  exact hp

end Rounded.Choice
end ArrayChowla.Raise.Stage
end
end

-- Chowla.Raising.Finish
/-! # Combining the three errors in the raising estimate -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Raise
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

omit σ₀ in
private lemma restore_two {M G L : ℝ} {a b u v : ℂ} (hM : 0 ≤ M)
    (ha : ‖a - M * u‖ ≤ M * G) (hb : ‖b - M * v‖ ≤ M * G) (h : ‖u-v‖ ≤ L) :
    ‖a-b‖ ≤ M * (2*G+L) := by
  have h' : ‖M * u - M * v‖ ≤ M * L := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left h hM
  rw [norm_sub_rev] at hb
  exact (three_errors ha h' hb).trans_eq (by ring)

namespace Stage

variable {S : Stage} {W : Waves} {a c : Word} {r K δ D e E : ℝ} {f : S.Frame r}

/-- Price of one comparison after restoring the harmonic mass, including
the omitted lower diagonal. -/
def price (S : Stage) (K δ D e : ℝ) : ℝ :=
  512 * (2 * S.gridError K + localError K δ e (S.infoError D)) + 2 / S.P.card * (64 * K^2)

/-- Bounds relative to the norm of the constructed word. -/
structure Comparison (S : Stage) (a c : Word) (E : ℝ) : Prop where
  power : |size c ^ 2 - size (U S.P a) ^ 2| ≤ E
  adj : ‖ip a (U S.P c) - ((size c ^ 2 : ℝ) : ℂ)‖ ≤ E
  lower : size (U S.P c)^2 ≤ size c ^ 2 + E

lemma Comparison.combined (h : S.Comparison a c E) :
    |size c ^ 2 - size (U S.P a) ^ 2| +
    ‖ip a (U S.P c) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ +
    max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 5 * E := by
  have hp : ‖((size c ^ 2 : ℝ) : ℂ) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.power
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h.adj hp)
  have he : 0 ≤ E := (abs_nonneg _).trans h.power
  have hm : max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 2 * E := by
    refine max_le (by positivity) ?_
    linarith [h.lower, (abs_le.mp h.power).2]
  linarith only [ha, hm, h.power]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

/-- The price is uniform in the support radius and the selected words. -/
lemma comparison (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    S.Comparison a T.result (S.price K δ D e) := by
  let L := localError K δ e (S.infoError D)
  have hl : 0 ≤ L := by unfold L localError; positivity
  have hg := f.grid_nonneg K
  have hm : S.total r * (2*S.gridError K + L) ≤ 512 * (2*S.gridError K + L) :=
    mul_le_mul_of_nonneg_right f.total_le (by positivity)
  have hd : 512 * (2*S.gridError K + L) ≤ S.price K δ D e :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · have hn := restore_two f.total_pos.le (T.restore_power hK) (f.restore_off ha hb)
      (T.local_power hF hc hK hδ he hb)
    have hq := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hn.trans hm) (f.off_error ha hb))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hq
    exact hq
  · exact (restore_two f.total_pos.le (T.restore_adj hK hb) (T.restore_power hK)
      (T.local_adj hF hc hK hδ he)).trans (hm.trans hd)
  · have h₀ : ‖(0:ℂ) - S.total r * (0:ℂ)‖ ≤ S.total r * S.gridError K := by
      rw [mul_zero, sub_zero, norm_zero]
      exact mul_nonneg f.total_pos.le hg
    have hn := restore_two f.total_pos.le (T.restore_mark hK) h₀
      (show ‖T.marked - 0‖ ≤ L by rw [sub_zero]; exact T.local_mark hF hc hK hδ he)
    rw [sub_zero] at hn
    exact (f.lower_size_bound T.window.finite).trans (add_le_add le_rfl (hn.trans (hm.trans hd)))

end Rounded.Choice

/-- Finite raising with a given dictionary of rounded lower rows. -/
theorem Frame.raise_from_dictionary (f : S.Frame r) (hW : Relative W)
    (hK : 0 < K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (hD : 1 ≤ S.messageCap D)
    (hi : S.infoError (S.messageCap D) ≤ 1)
    (hnet : HullNet W S.h (2*K) δ D) (happ : Approximation W S.P S.N e)
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    ∃ c : Word, InWindow S.Y (r+2*S.ξ) c ∧ W.Aligned S.N (2*K) c ∧
      S.Comparison a c (S.price K δ (S.messageCap D) e) := by
  obtain ⟨R⟩ := f.rounded hW hcost hnet
  have hF := R.hypotheses hK.le hD hi
  obtain ⟨G,hG⟩ := hF.exists_conditioned
  obtain ⟨T⟩ := R.choose G hK happ
  exact ⟨T.result, T.window, T.aligned hW hK.le,
    T.comparison hF hG hK.le hδ he ha (hcost.bound f.length)⟩

end Stage
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Single
/-! # A single raising step in harmonic measure (Appendix A.5)

`Stage.Valid.raised` has the exact conclusion used by the walk and the
two-band ladder. Its remaining numerical conditions, collected in
`Stage.Budget`, are independent of the word and the support radius.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Real (exp log)

namespace ArrayChowla.Raise
open Levels Levels.Harmonic Levels.Band

namespace Stage

variable {S : Stage} {W : Waves} {K K' δ δ' D e η L t z : ℝ} {n : ℕ}

/-- Scalar conditions for net size, entropy, and the final error at the
largest cost permitted in the raising step. -/
structure Budget (S : Stage) (z : ℝ) (n : ℕ) (η L t : ℝ) : Prop where
  samples : 0 < n
  mesh : 0 ≤ η
  parameter : 0 < t
  small : t ≤ 1/3
  entropy : 1 ≤ S.messageCap (n * L)
  information : S.infoError (S.messageCap (n * L)) ≤ 1
  price : 5 * S.price (exp (Real.sqrt z)) (netError S.h n (2*exp (Real.sqrt z)) η t)
      (S.messageCap (n * L)) (exp (-z)) ≤ exp (-z/2)

lemma Valid.price_mono (h : S.Valid) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (he : 0 ≤ e) :
    S.price K δ D e ≤ S.price K' δ' D e := by
  have := h.drift_pos
  have hk := hK.trans hKK
  unfold price gridError localError
  gcongr

lemma Valid.net_mono (h : S.Valid) (hη : 0 ≤ η) (ht : 0 ≤ t) (hK : 0 ≤ K) (hKK : K ≤ K') :
    0 ≤ netError S.h n (2*K) η t ∧
    netError S.h n (2*K) η t ≤ netError S.h n (2*K') η t := by
  have hh : (1:ℝ) ≤ S.h := by exact_mod_cast h.length
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 4*S.h by linarith)
  unfold netError
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩

/-- The finite form of the raising lemma. The mesh and the approximation
input refer only to the fixed wave class. -/
theorem Valid.raised (h : S.Valid) (hW : Relative W) (hb : S.Budget z n η L t)
    (hnet : AtomNet W S.h η L) (happ : Approximation W S.P S.N (exp (-z))) :
    Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z := by
  intro r K a hr hr' hk hk' ha hcost rowTag σ₀
  have f : S.Frame r := ⟨h, hr, hr'⟩
  have hK : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨hδ,hδδ⟩ := h.net_mono (n := n) hb.mesh hb.parameter.le hK.le hk'
  have ht := hnet.hull h.length hb.samples (by positivity : 0 ≤ 2*K) hb.parameter hb.small
  obtain ⟨c,hw,hc,hcomp⟩ := f.raise_from_dictionary hW hK hδ (Real.exp_pos _).le hb.entropy
    hb.information ht happ ha hcost
  refine ⟨c,hw,hc,hcomp.combined.trans (le_trans ?_ hb.price)⟩
  exact mul_le_mul_of_nonneg_left (h.price_mono hK.le hk' hδ hδδ (Real.exp_pos _).le)
    (by norm_num)

end Stage

/-- The norm consequence of raising follows from positivity of the squared
distance from the lowered upper test. -/
theorem size_lower_bound {rowTag : ℕ} [σ₀ : Signal rowTag] {S : Stage} {W : Waves} {a : Word} {K r z : ℝ}
    (h : S.Valid) (hraise : Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hk : 1 ≤ K) (hk' : K ≤ exp (Real.sqrt z))
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    size (U S.P a) ≤ size a + 2 * exp (-z / 4) := by
  obtain ⟨c,hc,_,he⟩ := hraise hr hr' hk hk' ha hcost (_σ := σ₀)
  have hfin := finite_U h.prime hc.finite
  have h₁ := cross_diff_le a hfin (size (U S.P a)^2)
  have h₂ := size_sub ha.finite hfin 1
  rw [one_smul, one_pow, one_mul, mul_one] at h₂
  have h₃ := sq_nonneg (size (a - U S.P c))
  have h₄ := le_max_right (0:ℝ) (size (U S.P c)^2 - size (U S.P a)^2)
  have h₅ : size (U S.P a)^2 ≤ size a ^ 2 + 2 * exp (-z / 2) := by
    have h₆ := (abs_le.mp h₁).1
    linarith only [he,h₂,h₃,h₄,h₆, abs_nonneg (size c^2 - size (U S.P a)^2),
      le_max_left (0:ℝ) (size (U S.P c)^2 - size (U S.P a)^2)]
  have h₆ : exp (-z/2) = exp (-z/4)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h₆] at h₅
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _) (by positivity))
  nlinarith only [h₅, mul_nonneg (size_nonneg a) (Real.exp_pos (-z/4)).le,
    sq_nonneg (exp (-z / 4))]

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Budget
/-! # Explicit numerical conditions sufficient for raising -/

noncomputable section
noncomputable section
open Real (exp log)

namespace ArrayChowla.Raise
open Entropy Entropy.Row

lemma absorb_constant {z : ℝ} (hz : 100 ≤ z) :
    40000000 * (exp (Real.sqrt z))^2 * exp (-z) ≤ exp (-z/2) := by
  have hc : 40000000 ≤ exp 30 := by
    calc
      _ ≤ (2:ℝ)^30 := by norm_num
      _ ≤ (exp 1)^30 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hs : 2 * Real.sqrt z ≤ z / 2 - 30 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z), sq_nonneg (Real.sqrt z - 10)]
  calc
    _ ≤ exp 30 * (exp (Real.sqrt z))^2 * exp (-z) := by gcongr
    _ ≤ _ := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

namespace Stage

variable {S : Stage} {z η L t K D : ℝ} {n : ℕ}

lemma netError_le (hK : 0 ≤ K) (ht : 0 < t) (hn : 0 < n)
    (hη : η ≤ t) (hln : log (4 * S.h) ≤ n * t^2) :
    netError S.h n (2*K) η t ≤ 44 * K * t := by
  have hs : log (4 * S.h) / (n*t) ≤ t := (div_le_iff₀ (by positivity)).mpr
    (hln.trans_eq (by ring))
  unfold netError
  linarith only [mul_le_mul_of_nonneg_left hη hK, mul_le_mul_of_nonneg_left hs hK]

lemma price_le (hK : 0 ≤ K) (ht : 0 ≤ t) {δ : ℝ} (hδ : δ ≤ 44*K*t)
    (hi : S.infoError D ≤ t^2) (hg : S.drift * (S.B:ℝ)^2 ≤ t)
    (hm : (S.P.card:ℝ)⁻¹ ≤ t) :
    5 * S.price K δ D t ≤ 40000000 * K^2 * t := by
  have h₁ : Real.sqrt (S.infoError D) ≤ t := (Real.sqrt_le_left ht).mpr hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg K)
  have h₃ := mul_le_mul_of_nonneg_right hg (sq_nonneg K)
  have h₄ := mul_le_mul_of_nonneg_right hm (sq_nonneg K)
  have h₅ := mul_le_mul_of_nonneg_left hδ hK
  unfold price gridError localError
  rw [div_eq_mul_inv]
  linarith only [h₂, h₃, h₄, h₅, mul_nonneg (sq_nonneg K) ht]

/-- All the approximation, sampling and grid errors may be compared
directly to `exp (-z)` before accounting for the cost allowance. -/
theorem Budget.of_bounds (hz : 100 ≤ z) (hn : 0 < n) (hη : 0 ≤ η) (hmesh : η ≤ exp (-z))
    (hln : log (4 * S.h) ≤ n * exp (-z)^2)
    (hD : 1 ≤ S.messageCap (n * L))
    (hi : S.infoError (S.messageCap (n * L)) ≤ exp (-z)^2)
    (hg : S.drift * (S.B:ℝ)^2 ≤ exp (-z))
    (hm : (S.P.card:ℝ)⁻¹ ≤ exp (-z)) :
    S.Budget z n η L (exp (-z)) := by
  have ht := Real.exp_pos (-z)
  have hs : exp (-z) ≤ 1/3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp z])
  refine ⟨hn, hη, ht, hs, hD, hi.trans (by nlinarith), ?_⟩
  exact (price_le (Real.exp_pos _).le ht.le
    (netError_le (Real.exp_pos _).le ht hn hmesh hln) hi hg hm).trans (absorb_constant hz)

end Stage
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Powers
/-! # Entropy budget for the large-prime regime

The auxiliary scale `u = H^(1/100)` lets us check the inequalities at
fixed integral powers. The number of samples can be taken to be `⌈u^14⌉`
at every bounded level.
-/

noncomputable section
noncomputable section
open Real (exp log)

namespace ArrayChowla.Raise
open Entropy Entropy.Row

/-- A common choice of sample count at all levels. -/
def samples (u : ℝ) : ℕ := ⌈u^14⌉₊

namespace Stage

/-- Quantitative conditions needed only for the entropy budget. -/
structure Room (S : Stage) (u z : ℝ) : Prop where
  large : 100 ≤ u
  height : 100 ≤ z
  cost : exp z ≤ u
  base : u^100 ≤ S.B
  length : u^100 ≤ S.h
  logB : 1 ≤ log (S.B:ℝ)
  logBase : log S.B ≤ u^10
  logLength : log (4*S.h) ≤ u^11
  count : (S.B:ℝ) ≤ 32 * exp z * log S.B * S.P.card

namespace Room
variable {S : Stage} {u z C : ℝ} (h : S.Room u z)
include h

lemma pos : 0 < u := by linarith [h.large]
lemma one : 1 ≤ u := by linarith [h.large]

lemma base_large : u ≤ S.B := (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.base
lemma length_large : u ≤ S.h := (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.length

lemma base_pos : 0 < S.B := Nat.cast_pos.mp (h.pos.trans_le h.base_large)
lemma length_pos : 0 < S.h := Nat.cast_pos.mp (h.pos.trans_le h.length_large)

lemma inv_le : u⁻¹ ≤ exp (-z) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) h.cost

lemma card_growth : (S.B:ℝ) ≤ u^12 * S.P.card := by
  refine h.count.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have huo := h.pos
  calc
    _ ≤ u * u * u^10 := by
      refine mul_le_mul ?_ h.logBase (zero_le_one.trans h.logB) (by positivity)
      exact mul_le_mul (by linarith [h.large]) h.cost (Real.exp_pos _).le h.pos.le
    _ = _ := by ring

lemma card_large : u ≤ S.P.card := by
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 12)
  calc
    _ = u^13 := by ring
    _ ≤ u^100 := pow_le_pow_right₀ h.one (by decide : 13 ≤ 100)
    _ ≤ _ := h.base.trans h.card_growth

lemma card_inv : (S.P.card:ℝ)⁻¹ ≤ exp (-z) :=
  (inv_anti₀ h.pos h.card_large).trans h.inv_le

lemma sample_pos : 0 < samples u := Nat.ceil_pos.mpr (pow_pos h.pos _)

lemma sample_fit : log (4 * S.h) ≤ samples u * exp (-z)^2 := by
  have hu := h.pos
  have hn : u^14 ≤ (samples u:ℝ) := Nat.le_ceil _
  calc
    _ ≤ u^11 := h.logLength
    _ ≤ u^12 := pow_le_pow_right₀ h.one (by decide : 11 ≤ 12)
    _ = u^14 * (u⁻¹)^2 := by field_simp
    _ ≤ _ := by
      exact mul_le_mul hn (pow_le_pow_left₀ (by positivity) h.inv_le _)
        (sq_nonneg _) (Nat.cast_nonneg _)

lemma sample_bound : (samples u:ℝ) ≤ 2 * u^14 := by
  have hs := Nat.ceil_lt_add_one (show 0 ≤ u^14 from (pow_pos h.pos _).le)
  unfold samples
  linarith [one_le_pow₀ h.one (n := 14)]

lemma mesh_le : (S.h:ℝ)⁻¹ ≤ exp (-z) :=
  (inv_anti₀ h.pos h.length_large).trans h.inv_le

lemma log_twice : log (2 * (S.B:ℝ)) ≤ u^11 := by
  have h₀ : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  rw [Real.log_mul (by norm_num) h₀.ne']
  have h₁ : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ u by linarith [h.large])
    (pow_pos h.pos 10).le
  rw [pow_succ' u 10]
  linarith [one_le_pow₀ h.one (n := 10), h.logBase]

lemma entropy_limits (hC : 0 ≤ C) (hCu : C ≤ u) :
    1 ≤ S.messageCap (samples u * (C * log (4 * S.h))) ∧
    S.messageCap (samples u * (C * log (4 * S.h))) ≤ u^27 := by
  have h₀ : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hl : 0 ≤ log (4*(S.h:ℝ)) := Real.log_nonneg
    (by linarith [h.length_large, h.large])
  unfold messageCap
  constructor
  · refine le_add_of_le_of_nonneg (h.logB.trans ?_) (by positivity)
    exact Real.log_le_log h₀ (by linarith)
  have hu := h.pos
  calc
    _ ≤ u^11 + 2 * u^14 * (u * u^11) :=
      (add_le_add) h.log_twice (mul_le_mul h.sample_bound
        (mul_le_mul hCu h.logLength hl hu.le) (by positivity) (by positivity))
    _ ≤ u^27 := by
      have h₁ := pow_le_pow_right₀ h.one (by decide : 11 ≤ 26)
      have h₂ := mul_le_mul_of_nonneg_right (show 3 ≤ u by linarith [h.large]) (pow_pos hu 26).le
      linarith only [h₁, h₂]

lemma overlap_scaled :
    overlapCap S.N S.B * u^100 ≤ 5 * (S.B:ℝ) := by
  have hb : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hh : (0:ℝ) < S.h := Nat.cast_pos.mpr h.length_pos
  rw [overlapCap, N, Nat.cast_mul, add_mul, one_mul]
  have hv : 4 * (S.B:ℝ)^2 / (S.B * (S.h:ℝ)) * u^100 ≤ 4 * S.B := by
    calc
      _ ≤ 4 * (S.B:ℝ)^2 / (S.B * (S.h:ℝ)) * S.h :=
        mul_le_mul_of_nonneg_left h.length (by positivity)
      _ = _ := by field_simp
  linarith [h.base]

lemma overlap_small :
    overlapCap S.N S.B / S.P.card ≤ ((u^29)⁻¹)^2 := by
  have hu := h.pos
  have hm : 0 < (S.P.card:ℝ) := hu.trans_le h.card_large
  rw [inv_pow, ← one_div, div_le_div_iff₀ hm (by positivity), one_mul, ← pow_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hu 42)
  calc
    _ = overlapCap S.N S.B * u^100 := by ring
    _ ≤ 5 * (S.B:ℝ) := h.overlap_scaled
    _ ≤ 5 * (u^12 * S.P.card) := mul_le_mul_of_nonneg_left h.card_growth (by norm_num)
    _ ≤ u^42 * S.P.card := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hm.le
      calc
        _ ≤ u * u^12 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
        _ = u^13 := by ring
        _ ≤ u^42 := pow_le_pow_right₀ h.one (by decide : 13 ≤ 42)

lemma information (hC : 0 ≤ C) (hCu : C ≤ u) :
    S.infoError (S.messageCap (samples u * (C * log (4 * S.h)))) ≤ exp (-z)^2 := by
  have hu := h.pos
  obtain ⟨h₁,h₂⟩ := h.entropy_limits hC hCu
  rw [infoError, rowError, add_zero]
  calc
    _ ≤ u^27 * (u^29)⁻¹ := mul_le_mul h₂
      ((Real.sqrt_le_left (by positivity)).mpr h.overlap_small)
      (Real.sqrt_nonneg _) (by positivity)
    _ = (u⁻¹)^2 := by field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.inv_le _

lemma budget (hC : 0 ≤ C) (hCu : C ≤ u) (hg : S.drift * (S.B:ℝ)^2 ≤ exp (-z)) :
    S.Budget z (samples u) (S.h:ℝ)⁻¹ (C * log (4 * S.h)) (exp (-z)) :=
  Budget.of_bounds h.height h.sample_pos (by positivity) h.mesh_le h.sample_fit
    (h.entropy_limits hC hCu).1 (h.information hC hCu) hg h.card_inv

end Room
end Stage
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Drift
/-! # Fitting complete periods and freezing the harmonic weight -/

noncomputable section
noncomputable section
open Finset
open Real (log exp)

namespace ArrayChowla.Raise.Stage
open Levels

variable {S : Stage} {u z C : ℝ} {W : Waves}

/-- The integer product period has logarithm at most `2B log(2B)`. -/
lemma modulus_log (hp : ∀ p ∈ S.P, Nat.Prime p)
    (hb : ∀ p ∈ S.P, p ≤ 2*S.B) (hB : 0 < S.B) :
    log (S.Q:ℝ) ≤ 2*S.B * log (2*(S.B:ℝ)) := by
  have hcard : S.P.card ≤ 2*S.B := by
    have hsub : S.P ⊆ Icc 1 (2*S.B) :=
      fun p h => mem_Icc.mpr ⟨(hp p h).pos, hb p h⟩
    simpa using card_le_card hsub
  have hB' : (1:ℝ) ≤ S.B := by exact_mod_cast hB
  have h₀ : ∀ p ∈ S.P, (p:ℝ) ≠ 0 := fun p hm => by exact_mod_cast (hp _ hm).ne_zero
  rw [Q, Erase.modulus, Nat.cast_prod, Real.log_prod h₀]
  calc
    _ ≤ ∑ _p ∈ S.P, log (2 * (S.B:ℝ)) :=
      sum_le_sum fun p hm => Real.log_le_log (Nat.cast_pos.mpr (hp _ hm).pos)
        (by exact_mod_cast hb _ hm)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))

lemma drift_identity (hB : 0 < S.B) :
    S.drift * (S.B:ℝ)^2 = (32 * S.Q * S.h * (S.B:ℝ)^2) / S.X := by
  have hb : (S.B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [drift, span, N, Y, Nat.cast_mul, Nat.cast_mul]
  field_simp

namespace Room

variable (h : S.Room u z)
include h

lemma log_size : u^11 ≤ (S.B:ℝ) / 100 := by
  have hv := mul_le_mul_of_nonneg_right h.large (pow_pos h.pos 11).le
  have hp := pow_le_pow_right₀ h.one (by decide : 12 ≤ 100)
  linarith only [hv, hp, h.base]

lemma drift_fit (hp : ∀ p ∈ S.P, Nat.Prime p) (hb : ∀ p ∈ S.P, p ≤ 2*S.B)
    (hX : 0 < S.X) (hx : (S.B:ℝ)^2 ≤ log S.X) :
    S.drift * (S.B:ℝ)^2 ≤ exp (-z) := by
  have hv := h.log_size
  have hB : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hH : (0:ℝ) < S.h := Nat.cast_pos.mpr h.length_pos
  have hQ : (0:ℝ) < S.Q := Nat.cast_pos.mpr (Erase.modulus_pos hp)
  have hl : log S.Q ≤ (S.B:ℝ)^2 / 50 := by
    refine (modulus_log hp hb h.base_pos).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (h.log_twice.trans hv) hB.le]
  have h₁ := (Real.log_le_log hH (by linarith : (S.h:ℝ) ≤ 4*S.h)).trans h.logLength
  have h₂ := h.logBase.trans (pow_le_pow_right₀ h.one (by decide : 10 ≤ 11))
  have h₃ : z ≤ u := by linarith [Real.add_one_le_exp z,h.cost]
  have h₄ : log 32 ≤ 32 := Real.log_le_self (by norm_num)
  have h₅ : 100 * (S.B:ℝ) ≤ (S.B:ℝ)^2 :=
    by nlinarith only [mul_le_mul_of_nonneg_right (h.large.trans h.base_large) hB.le]
  rw [drift_identity h.base_pos, div_le_iff₀ hX]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by norm_num) hQ.ne', Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hX.ne',
    Real.log_exp, Nat.cast_ofNat]
  linarith only [hl,h₁,h₂,h₃,h₄,h₅,hv,hx,h.base_large,h.large]

lemma drift_width (hξ : exp (-z) ≤ S.ξ) (hfit : S.drift * (S.B:ℝ)^2 ≤ exp (-z)) :
    S.drift ≤ (2:ℝ)^S.ξ - 1 := by
  have hb : 2 ≤ (S.B:ℝ)^2 := by nlinarith [h.large.trans h.base_large]
  have h₁ : S.drift ≤ S.ξ/2 := by
    rcases le_or_gt S.drift 0 with hd | hd
    · exact hd.trans (by linarith [Real.exp_pos (-z)])
    linarith [mul_le_mul_of_nonneg_left hb hd.le]
  have h₂ : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ ((Real.exp_pos _).le.trans hξ)
  linarith [Real.add_one_le_exp (log 2 * S.ξ)]

/-- The remaining geometric hypotheses provide a valid stage and the
complete numerical budget. -/
theorem valid_and_budget
    (hp : ∀ p ∈ S.P, Nat.Prime p) (hne : S.P.Nonempty)
    (hb : ∀ p ∈ S.P, S.B ≤ p) (hb' : ∀ p ∈ S.P, (p:ℝ) ≤ S.B * (2:ℝ)^S.ξ)
    (hcop : ∀ p ∈ S.P, Nat.Coprime p S.N) (hξ : exp (-z) ≤ S.ξ) (hξ' : S.ξ ≤ 1)
    (hX : 0 < S.X) (hx : (S.B:ℝ)^2 ≤ log S.X) (hC : 0 ≤ C) (hCu : C ≤ u) :
    S.Valid ∧ S.Budget z (samples u) (S.h:ℝ)⁻¹ (C * log (4 * S.h)) (exp (-z)) := by
  have hb₂ : ∀ p ∈ S.P, p ≤ 2*S.B := by
    intro p hm
    have h₂ : (2:ℝ)^S.ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ'
    have h₃ := (hb' p hm).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
    rw [mul_comm] at h₃
    exact_mod_cast h₃
  have hg := h.drift_fit hp hb₂ hX hx
  exact ⟨⟨hp,hne,h.base_pos,h.length_pos,hX,(Real.exp_pos _).le.trans hξ,hξ',
    hb,hb',hcop,h.drift_width hξ hg⟩,h.budget hC hCu hg⟩

end Room
end ArrayChowla.Raise.Stage
end
end

-- Chowla.Raising.Appendix
/-! # Raising for the full range of levels in Appendix A.5

We use the one-hundredth power of the base length as a scale parameter.
The estimates are uniform for current lengths `H * B^j` as long as the
level and the logarithmic net constant are below this scale.
-/

noncomputable section
noncomputable section
open Real (exp log)

namespace ArrayChowla.Raise
open Levels Levels.Harmonic

def scale (H : ℕ) := (H:ℝ)^(1/100:ℝ)

/-- Common data for all levels above a base length `H`. The prime count
condition follows either from the upper weight cap and the dyadic count,
or from a direct lower bound in a narrow multiplicative interval. -/
structure Large (H B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ) : Prop where
  pos : 0 < H
  base : 0 < B
  large : 100 ≤ scale H
  height : 100 ≤ z
  cost : exp z ≤ scale H
  lower : (H:ℝ)^(1/20:ℝ) ≤ log B
  upper : log B ≤ (H:ℝ)^(1/10:ℝ)
  width : exp (-z) ≤ ξ
  narrow : ξ ≤ 1
  center : 0 < Z
  fit : (B:ℝ) ≤ Real.sqrt (log Z)
  prime : ∀ p ∈ P, Nat.Prime p
  left : ∀ p ∈ P, B < p
  right : ∀ p ∈ P, (p:ℝ) ≤ B * (2:ℝ)^ξ
  count : (B:ℝ) ≤ 32 * exp z * log B * P.card

variable {H B j J : ℕ} {P : Finset ℕ} {Z ξ z δ C : ℝ} {W : Waves}

lemma scale_pow (H : ℕ) : scale H ^ 100 = H := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_fifth (H : ℕ) : scale H ^ 5 = (H:ℝ)^(1/20:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_tenth (H : ℕ) : scale H ^ 10 = (H:ℝ)^(1/10:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

/-- The stage at level `j` in the walk. -/
def atLevel (H B : ℕ) (P : Finset ℕ) (Z ξ : ℝ) (j : ℕ) : Stage :=
  ⟨P, B, H * B^j, Z * (B:ℝ)^j, ξ⟩

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma nonempty : P.Nonempty := by
  by_contra hn
  have hb := h.count
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hb
  exact (Nat.cast_pos.mpr h.base : (0:ℝ) < B).not_ge hb

lemma scale_one : 1 ≤ scale H := by linarith [h.large]

lemma scale_lower : scale H ^ 5 ≤ log B := (scale_fifth H).trans_le h.lower

lemma log_one : 1 ≤ log B := (one_le_pow₀ h.scale_one).trans h.scale_lower

lemma base_large : H ≤ B := by
  have hu := zero_lt_one.trans_le h.scale_one
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hr : (H:ℝ) ≤ B := by
    rw [← scale_pow H]
    apply (Real.log_le_log_iff (pow_pos hu _) hB).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    calc
      _ ≤ 100 * scale H := mul_le_mul_of_nonneg_left (Real.log_le_self hu.le) (by norm_num)
      _ ≤ scale H ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h.large hu.le
      _ ≤ scale H ^ 5 := pow_le_pow_right₀ h.scale_one (by decide : 2 ≤ 5)
      _ ≤ _ := h.scale_lower
  exact_mod_cast hr

lemma length_large (j : ℕ) : H ≤ H * B^j := Nat.le_mul_of_pos_right _ (pow_pos h.base _)

lemma log_length (hj : (j:ℝ)+4 ≤ scale H) :
    log (4 * ((H*B^j:ℕ):ℝ)) ≤ scale H ^ 11 := by
  have hH : (0:ℝ) < H := by exact_mod_cast h.pos
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hg := Real.log_le_log hH (show (H:ℝ) ≤ B by exact_mod_cast h.base_large)
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂ := h.upper.trans_eq (scale_tenth H).symm
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hH.ne' (by positivity), Real.log_pow]
  calc
    _ ≤ (j + 4 : ℝ) * log B := by linarith [h.log_one]
    _ ≤ scale H * scale H ^ 10 := mul_le_mul hj h₂ (zero_le_one.trans h.log_one)
      (zero_le_one.trans h.scale_one)
    _ = _ := by ring

lemma room (hj : (j:ℝ)+4 ≤ scale H) :
    (atLevel H B P Z ξ j).Room (scale H) z where
  large := h.large
  height := h.height
  cost := h.cost
  base := by rw [scale_pow]; exact_mod_cast h.base_large
  length := by rw [scale_pow]; exact_mod_cast h.length_large j
  logB := h.log_one
  logBase := h.upper.trans_eq (scale_tenth H).symm
  logLength := h.log_length hj
  count := h.count

lemma coprime (j : ℕ) (p : ℕ) (hp : p ∈ P) :
    Nat.Coprime p (B*(H*B^j)) := by
  have hn (m : ℕ) (hm : 0 < m) (hb : m ≤ B) : Nat.Coprime p m :=
    (h.prime _ hp).coprime_iff_not_dvd.mpr fun hd =>
      ((h.left p hp).not_ge ((Nat.le_of_dvd hm hd).trans hb))
  have hB := hn B h.base le_rfl
  exact hB.mul_right ((hn H h.pos h.base_large).mul_right (hB.pow_right j))

lemma center_fit (j : ℕ) : (B:ℝ)^2 ≤ log (Z * (B:ℝ)^j) := by
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr h.base
  have hf := (Real.le_sqrt' hb).mp h.fit
  rw [Real.log_mul h.center.ne' (by positivity), Real.log_pow]
  exact le_add_of_le_of_nonneg hf (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.log_one))

/-- Uniform in the center, prime set, and current level. -/
lemma parameters (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H) :
    (atLevel H B P Z ξ j).Valid ∧
    (atLevel H B P Z ξ j).Budget z (samples (scale H)) (((H*B^j:ℕ):ℝ)⁻¹)
      (C * log (4 * ((H*B^j:ℕ):ℝ))) (exp (-z)) :=
  (h.room hj).valid_and_budget h.prime h.nonempty (fun _ hp => (h.left _ hp).le)
    h.right (h.coprime j) h.width h.narrow
    (mul_pos h.center (pow_pos (Nat.cast_pos.mpr h.base) _)) (h.center_fit j) hC hCu

/-- One level of the large-prime raising lemma. -/
theorem raised (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H)
    (hW : Relative W)
    (hnet : AtomNet W (H*B^j) (((H*B^j:ℕ):ℝ)⁻¹) (C * log (4 * ((H*B^j:ℕ):ℝ))))
    (happ : Approximation W P (H*B^(j+1)) (exp (-z))) :
    Ladder.Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1))
      (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨hv,hb⟩ := h.parameters hj hC hCu
  have hN : (atLevel H B P Z ξ j).N = H*B^(j+1) := by
    change B*(H*B^j) = _
    ring
  have hY : (atLevel H B P Z ξ j).Y = Z * (B:ℝ)^(j+1) := by
    change (B:ℝ)*(Z*(B:ℝ)^j) = _
    ring
  rw [← hN] at happ
  rw [← hY, ← hN]
  intros r k a hr hr₁ hk hk₁ ha hc
  exact hv.raised hW hb hnet happ hr hr₁ hk hk₁ ha hc

end Large

/-- Polynomials in the block length have logarithms linear in its log. -/
structure WaveNets (W : Waves) : Prop where
  relative : Relative W
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℕ in Filter.atTop,
    AtomNet W h (h:ℝ)⁻¹ (C * log (4 * (h:ℝ)))

end ArrayChowla.Raise
end
end
