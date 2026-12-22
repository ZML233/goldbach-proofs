import Mathlib
import Conjectures.Erdos.P436.C56LocalLift
import Conjectures.Erdos.P436.C57Ladder

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Raising.Restore
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

variable {S : Stage} {W : Waves} {a : Word} {r K δ D e : ℝ} {f : S.Frame r}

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
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Finish
noncomputable section
noncomputable section
open Finset

namespace Chowla.Raise
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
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

def price (S : Stage) (K δ D e : ℝ) : ℝ :=
  512 * (2 * S.gridError K + localError K δ e (S.infoError D)) + 2 / S.P.card * (64 * K^2)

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
end Chowla.Raise
end
end

-- Chowla.Raising.Single
noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band

namespace Stage

variable {S : Stage} {W : Waves} {K K' δ δ' D e η L t z : ℝ} {n : ℕ}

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

theorem Valid.raised (h : S.Valid) (hW : Relative W) (hb : S.Budget z n η L t)
    (hnet : AtomNet W S.h η L) (happ : Approximation W S.P S.N (exp (-z))) :
    Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z := by
  intro r K a hr hr' hk hk' ha hcost φ₀ σ₀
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

theorem size_lower_bound {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {S : Stage} {W : Waves} {a : Word} {K r z : ℝ}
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

end Chowla.Raise
end
end

-- Chowla.Raising.Budget
noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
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
end Chowla.Raise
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

namespace Chowla.Raise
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
end Chowla.Raise
end
end

-- Chowla.Raising.Drift
/-! # Fitting complete periods and freezing the harmonic weight -/

noncomputable section
noncomputable section
open Finset
open Real (log exp)

namespace Chowla.Raise.Stage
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
end Chowla.Raise.Stage
end
end

-- Chowla.Pair.Lattice
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)

/-- Lattice children of a subgroup comparison. The denominator range
is chosen once from u, independent of the prime, test and row data.
The same logarithmic budget q suffices for every child. -/
theorem lattice_children (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e n k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      {u : ℝ} (A : Data D B π (k+1) u), 1 ≤ u →
      ∀ {P H Q : ℕ} {ε : ℝ}, 0 < P → 0 < H → 1 ≤ Q → (Q:ℝ) ≤ Real.exp u → 0 ≤ ε →
      ∀ (K : LieSubalgebra ℚ L) {v : L}, v ∉ K → π v = 0 →
      ∀ (E : RationalFilteredNilmanifold K s n),
        E.filtration = D.filtration.restrictLieSubalgebra K → E.GeometryComplexityLE u →
        (∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ u) →
      ∀ (g : Paths B.filtration) (z : Paths B.filtration × Paths B.filtration),
        rem g z ∈ (A.orbit.π.comp (subgroupPaths D K)).range →
      ∀ new : Transport.Bound (Paths D.filtration), Realizes A P H new z →
      ∀ q : ℝ, (u+C)^C ≤ q →
        A.orbit.Children (progression B.filtration.realification) g (P*H) Q P
          (subgroupPaths D K) new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  obtain ⟨c,hc,hpull⟩ := Freeze.exists_pullbacks.{0,0} s
  obtain ⟨C,hC,hbudget⟩ := lattice_budget c
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e n k D B π u A hu P H Q ε hP hH hQ hQ' hε
    K v hv hπ E hf hE he g z hg new hr q hq
  let w := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have huw : u ≤ w := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u+c) (by omega : c ≠ 0))
  have hw := hu₀.trans huw
  obtain ⟨h₁,h₂⟩ := hbudget u hu
  let Q' := ⌈Real.exp (u+w+1)⌉₊
  have hQ₁ : 1 ≤ Q' := one_le_ceil_exp _
  have hQ₂ : (Q':ℝ) ≤ Real.exp q := by
    apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ u+w+1)).trans
    apply Real.exp_le_exp.mpr
    rw [show u+w+1+1 = u+w+2 by ring]
    exact h₁.trans hq
  have hN := Nat.mul_pos hP hH
  refine children_of_denominators (Q':=Q') A _ g z new hε hN hr ?_
  intro m hm hm'
  let : FiniteDimensional ℚ K := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := intrinsic_t2 E
  obtain ⟨E',hfil,hbasis,hgeom,t,W,ht,ht',hW,hfun⟩ :=
    hpull E D K.incl u hu hE A.source (fun i j => he j i) m hm hm'
  have hfil' := hfil.trans hf
  have hmap (i j) : rationalLogHeight (D.basis.repr (K.incl (E'.basis i)) j) ≤ w := by
    rw [hbasis]
    exact (he i j).trans huw
  have R := ((A.mono le_rfl huw).restrict hw K hv hπ E' hfil' hgeom hmap).mono
    le_rfl (h₂.trans hq)
  have ht₁ : Q*t ≤ Q' :=
    (Nat.mul_le_mul_left Q (Nat.le_succ t)).trans (lattice_size hw hQ' ht')
  have hW₁ : Q*(W+1) ≤ Q' := lattice_size hw hQ' hW
  exact lattice_of_model A K (D.filtration.restrictLieSubalgebra K) (fun _ _ h => h)
    E' hfil' R (rem g z) hg hQ₁ hQ₂ ht ht₁ hW₁ (fun hι => hfun hι _ hN)

end Chowla.LocalLift
end
end

-- Chowla.Archimedean.Margins
noncomputable section
noncomputable section
open Real Filter

namespace Chowla.Terminal
open Ladder

theorem log_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * R x ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C,R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 1 at hu
  rwa [pow_one, le_div_iff₀ hr,show exp (R x) = log x from exp_log (log_pos hx)] at hu

theorem moment_room (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ rate x (k+2) := by
  let c : ℝ := 3 * (2+2*((j:ℝ)+1))^(j+1)
  let d : ℕ := 5*(j+1)
  filter_upwards [R_tendsto.eventually_ge_atTop c,R_tendsto.eventually_gt_atTop 0,
    tendsto_log_R.eventually_ge_atTop ((d+1:ℕ):ℝ),tendsto_log_R.eventually_ge_atTop 1] with x h₁ hr h₂ h₃
  have h₄ : 0 ≤ log (R x) := (Nat.cast_nonneg _).trans h₂
  calc
    _ = c * R x ^ d := by unfold c d; rw [pow_mul,mul_pow]; ring
    _ ≤ R x ^ (d+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ rate x 2 := by
      rw [← rate_one hr]
      exact rate_nat_pow h₂ h₄ 1
    _ ≤ _ := rate_mono h₃ (by omega)

theorem period_room (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    10^20 * rate x k ^ 3 ≤ rate x (k+2) := by
  filter_upwards [R_tendsto.eventually_ge_atTop (10^20),tendsto_log_R.eventually_ge_atTop 3] with x h₁ h₂
  have hr : 0 < R x := lt_of_lt_of_le (by norm_num) h₁
  calc
    _ ≤ rate x 1 * rate x (k+1) := mul_le_mul
      (h₁.trans_eq (rate_one hr).symm)
      (rate_nat_pow (by simpa using h₂) (by linarith) k) (pow_nonneg (rate_pos _ _).le _) (rate_pos ..).le
    _ ≤ _ := by simpa [max_eq_right (show 1 ≤ k + 1 by omega)] using
      rate_max_mul (show 2 ≤ log (R x) by linarith) 1 (k+1)

structure ArchSpace (x : ℝ) (j k : ℕ) (a B C : ℝ) : Prop where
  start : 2 ≤ x
  scale : 1 ≤ R x
  power : 20*(j:ℝ)*R x ≤ log x
  upper : 10*B*R x ≤ log x
  length : C*(R x)^2 ≤ log x
  period : rate x k < exp (a*R x)
  coeff : 3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ rate x (k+2)
  saving : 10^20 * rate x k ^ 3 ≤ rate x (k+2)

theorem length_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * (R x)^2 ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 2).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C,R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 2 at hu
  rwa [le_div_iff₀ (pow_pos hr 2),show exp (R x) = log x from exp_log (log_pos hx)] at hu

theorem arch_space {a : ℝ} (ha : 0 < a) (B C : ℝ) (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ArchSpace x j k a B C := by
  filter_upwards [eventually_ge_atTop (2:ℝ),R_tendsto.eventually_ge_atTop 1,
    log_room (20*j),log_room (10*B),length_room C,rate_lt_exp k ha,
    moment_room j k,period_room k] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Chowla.Terminal
end
end

-- Chowla.Mellin.Target
noncomputable section
open Finset
namespace Chowla.Mellin
open MarkedArithmetic PrimeTwist

def Target {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (ι : Type*) (X C B U : ℝ) (j : ℕ) : Prop :=
  ∀ {S : Finset ℕ} {P D Q H K τ : ℝ},
    BandBounds S P D H → BandBounds (dyadicPrimes Q) P Q H →
    D ≤ Q → Disjoint S (dyadicPrimes Q) →
    (Real.log X)^44 ≤ Q → Q ≤ X^((1:ℝ)/10) →
    Real.log Q ≤ B * Ladder.R X →
    3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U →
    1 ≤ K → K < P → K ≤ U → |τ| ≤ X^C →
    ∀ {A : Finset ι} {B : ι → Finset ℕ}, Windows A B X → A.card * Q^5 * K ≤ X →
    ∀ (q : ι → ℕ) (ψ : ι → ℕ → ℂ),
      (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
      (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
      (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
      ∑ i ∈ A, ‖∑ n ∈ B i, tagged S (dyadicPrimes Q) j n * ψ i n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ X*(10^20 / U)*K^2

end Chowla.Mellin
end

-- Chowla.Mellin.Scales
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {X C Q U H Y K : ℝ} {j g m : ℕ}

theorem budget_lower (hH : 1 ≤ H)
    (h : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    H ≤ U ∧ 3*(H*(2+2*(j:ℝ)))^j ≤ U := by
  let a := H*(2+2*((j:ℝ)+1))
  have h₁ : H ≤ a := by
    unfold a
    exact le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₂ := hH.trans h₁
  have hp : 0 ≤ a^(j+1) := pow_nonneg (zero_le_one.trans h₂) _
  have hh : 0 ≤ H := zero_le_one.trans hH
  constructor
  · refine h₁.trans ?_
    have hle : a ≤ a^(j+1) := by
      simpa using pow_le_pow_right₀ h₂ (show 1 ≤ j+1 by omega)
    exact hle.trans ((le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 3)).trans h)
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith : 2+2*(j:ℝ) ≤ 2+2*((j:ℝ)+1)) hh) j).trans
    (pow_le_pow_right₀ h₂ (by omega))

theorem cofactor_scale (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hQ' : Q ≤ X^((1:ℝ)/10))
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q) :
    X^((1:ℝ)/2) ≤ X / g / Q ∧ X / g / Q ≤ X := by
  have hx := zero_lt_one.trans_le hX
  have hq := zero_lt_one.trans_le hQ
  have hg₀ : 0 < g := hg
  constructor
  · rw [le_div_iff₀ hq, le_div_iff₀ (by positivity)]
    calc
      _ ≤ X^((1:ℝ)/2) * X^((1:ℝ)/10) * X^((1:ℝ)/10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ' (by positivity)) (hg'.trans hQ')
          (by positivity) (by positivity)
      _ ≤ X := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        exact Real.rpow_le_self_of_one_le hX (by norm_num)
  exact (div_le_self (by positivity) hQ).trans
    (div_le_self hx.le (by exact_mod_cast hg))

theorem grid_height {τ : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C) (hτ : |τ| ≤ X^C)
    (hY : Y ≤ X) (hm : (m:ℝ) ≤ 2*Y) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    |τ + time z| ≤ X^(C+3) := by
  have hx : 0 < X := by linarith
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  have h₁ : (z.1:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₁)
  have h₂ : (z.2:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₂)
  have hs : |time z| ≤ 2*X := by
    rw [time, abs_le]
    have h₃ := Nat.cast_nonneg (α := ℝ) z.1
    have h₄ := Nat.cast_nonneg (α := ℝ) z.2
    constructor <;> linarith
  have hc := Real.one_le_rpow (by linarith : 1 ≤ X) hC
  calc
    _ ≤ X^C + 2*X := (abs_add_le _ _).trans (add_le_add hτ hs)
    _ ≤ X^C * X^3 := by
      have h₅ : 1 + 2*X ≤ X^3 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ X^2 by nlinarith) hx.le]
      have h₆ : 2*X ≤ X^C*(2*X) := le_mul_of_one_le_left (by positivity) hc
      linarith only [h₆, mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hc)]
    _ = X^(C+3) := by rw [Real.rpow_add hx, Real.rpow_ofNat]

end Chowla.Mellin
end

-- Chowla.Mellin.Dilation
noncomputable section
open Finset Real
namespace Chowla

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

def Dilates (d : ℕ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ n, signalAt (d*n) = w * signalAt n

theorem dilates_one : Dilates 1 :=
  ⟨1, norm_one, fun _ => by simp⟩

theorem Dilates.mul {a b : ℕ} (ha : Dilates a) (hb : Dilates b) : Dilates (a*b) := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  exact ⟨u*v, by rw [norm_mul,hu,hv,one_mul],
    fun n => by rw [Nat.mul_assoc, ha, hb, mul_assoc]⟩

theorem Acts.prod {P : Finset ℕ} (h : Acts P) {α : Type*} (I : Finset α)
    (v : α → ↥P) : Dilates (∏ i ∈ I, (v i : ℕ)) :=
  prod_induction _ Dilates (fun _ _ => Dilates.mul) dilates_one
    (fun i _ => ⟨rot (v i), norm_rot _, h _ (v i).property⟩)

theorem Ladder.TestsAt.dilates {A : ℕ} {X : ℝ} (h : Ladder.TestsAt A X)
    (d : ℕ) (hd : 0 < d) (hl : log d ≤ A * Ladder.R X) : Dilates d := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => exact dilates_one
  | prime p hp => exact ⟨rot p,norm_rot _,h.acts p hp hl⟩
  | mul a b ha hb =>
    have ha' := Nat.pos_of_mul_pos_right hd
    have hb' := Nat.pos_of_mul_pos_left hd
    exact (ha ha' ((log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hb'))).trans hl)).mul
        (hb hb' ((log_le_log (by positivity)
          (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ ha'))).trans hl))

end Chowla
end

-- Chowla.Mellin.BlockTwists
noncomputable section
open Finset
namespace Chowla.Mellin
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {Y U : ℝ} {q d : ℕ}

def twisted (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  signalAt n * χ n * (n:ℂ)^((s:ℂ)*Complex.I)

theorem multiples_block (χ : DirichletCharacter ℂ q) (s : ℝ) (hd : 0 < d)
    (act : Dilates d) (hY : 0 < Y) :
    ‖∑ n ∈ block Y 4 with d ∣ n, twisted χ s n‖ ≤
      ‖∑ n ∈ block (Y/d) 4, twisted χ s n‖ := by
  obtain ⟨w,hw,ha⟩ := act
  let b := w * χ d * (d:ℂ)^((s:ℂ)*Complex.I)
  have hd' : 0 < (d:ℝ) := by positivity
  have hb : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_mul,norm_mul,hw,one_mul,
      ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hd']
    simpa using χ.norm_le_one d
  refine le_trans ?_ (mul_le_of_le_one_left (norm_nonneg _) hb)
  rw [← norm_mul, mul_sum]
  apply le_of_eq
  congr 1
  symm
  have he (n : ℕ) : n ∈ block (Y/d) 4 ↔ d*n ∈ block Y 4 := by
    rw [mem_block (by positivity), mem_block (by positivity), Nat.cast_mul,
      div_right_comm, ← mul_div_assoc,div_le_iff₀ hd',le_div_iff₀ hd',mul_comm _ (d:ℝ)]
  refine sum_bij (fun n _ => d*n) (fun n hn => mem_filter.mpr ⟨(he _).mp hn,
    dvd_mul_right _ _⟩) (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hd) ?_ ?_
  · intro n hn
    obtain ⟨hn',hdn⟩ := mem_filter.mp hn
    exact ⟨_, (he (n/d)).mpr ((Nat.mul_div_cancel' hdn).symm ▸ hn'), Nat.mul_div_cancel' hdn⟩
  intro n _
  have hp := Complex.natCast_mul_natCast_cpow d n ((s:ℂ)*Complex.I)
  simp only [twisted,b,ha,Nat.cast_mul,map_mul,hp]
  ring

omit σ₀ in
theorem block_of_prefix (f : ℕ → ℂ) (hY : 8 ≤ Y) (hu : 0 < U)
    (h : ∀ y : ℝ, Y/8 ≤ y → y ≤ 4*Y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, f n‖ * U ≤ y) :
    ‖∑ n ∈ block Y 4, f n‖ ≤ 8*Y / U := by
  have hy : 0 < Y := by linarith
  let a := ⌈Y/4⌉₊ - 1
  have ha : a + 1 = ⌈Y/4⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
  have hh : (a:ℝ) + 1 = (⌈Y/4⌉₊:ℝ) := by exact_mod_cast ha
  have hl : Y/8 ≤ a := by linarith [Nat.le_ceil (Y/4)]
  have hr : (a:ℝ) ≤ 4*Y := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Y/4)]
  have hab := Nat.le_floor hr
  have he : (∑ n ∈ block Y 4, f n) =
      (∑ n ∈ Ioc 0 ⌊4*Y⌋₊, f n) - ∑ n ∈ Ioc 0 a, f n := by
    rw [block, ← ha, show Icc (a+1) ⌊4*Y⌋₊ = Ioc a ⌊4*Y⌋₊ by
      ext n; simp, ← sum_Ioc_consecutive f (Nat.zero_le a) hab]
    abel
  have ha' := h a hl hr
  rw [Nat.floor_natCast] at ha'
  rw [he, le_div_iff₀ hu]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hu.le).trans ?_
  linarith [h (4*Y) (by linarith) le_rfl]

end Chowla.Mellin
end

-- Chowla.PeriodicTwists.Marks
noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Mellin Levels.Band

variable {S T : Finset ℕ} {g : ℕ} {K : ℝ}

def LargePrimes (S : Finset ℕ) (K : ℝ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ K < p

omit σ₀ in
theorem LargePrimes.coprime (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    {p : ℕ} (hp : p ∈ S) : Nat.Coprime p g := by
  obtain ⟨hprime,hgt⟩ := h p hp
  have hpg : g < p := by exact_mod_cast hg'.trans_lt hgt
  exact hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hpg)

omit σ₀ in
theorem LargePrimes.mark_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (n : ℕ) : mark S (g*n) = mark S n := by
  unfold mark
  congr 1
  refine sum_congr rfl fun p hp => ?_
  simp only [(h.coprime hg hg' hp).dvd_mul_left]

omit σ₀ in
theorem LargePrimes.nu_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (j n : ℕ) : ν S j (g*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) g :=
    Nat.Coprime.prod_left fun i _ => h.coprime hg hg' (v i).property
  simp only [hc.dvd_mul_left]

def wave (S T : Finset ℕ) (j : ℕ) (τ : ℝ) (n : ℕ) : ℂ :=
  tagged S T j n * (n:ℂ)^((τ:ℂ)*Complex.I)

private def factor (w : ℂ) (g : ℕ) (τ : ℝ) : ℂ := w * (g:ℂ)^((τ:ℂ)*Complex.I)

omit σ₀ in
private theorem factor_norm {w : ℂ} (hw : ‖w‖ = 1) (hg : 0 < g) (τ : ℝ) :
    ‖factor w g τ‖ = 1 := by
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  rw [factor,norm_mul,hw,one_mul,
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hg']
  simp

private theorem wave_mul {w : ℂ} (he : ∀ n, signalAt (g*n) = w * signalAt n)
    (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (j : ℕ) (τ : ℝ) (n : ℕ) :
    wave S T j τ (g*n) = factor w g τ * wave S T j τ n := by
  have hp := Complex.natCast_mul_natCast_cpow g n ((τ:ℂ)*Complex.I)
  simp only [wave, factor, tagged, he, hS.nu_eq hg hg', hT.mark_eq hg hg',
    Nat.cast_mul, hp]
  ring

theorem residue_wave_norm (act : Dilates g) (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (D : Finset ℕ) (m r j : ℕ) (τ : ℝ) :
    ‖residueSum D (g*m) (g*r) (wave S T j τ)‖ =
      ‖residueSum (scaled g D) m r (wave S T j τ)‖ := by
  obtain ⟨w,hw,he⟩ := act
  rw [residue_scale D hg]
  have he : residueSum (scaled g D) m r (fun n => wave S T j τ (g*n)) =
      factor w g τ * residueSum (scaled g D) m r (wave S T j τ) := by
    simp only [residueSum,mul_sum,mul_ite,mul_zero,wave_mul he hS hT hg hg']
  rw [he,norm_mul,factor_norm hw hg,one_mul]

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Bound
noncomputable section
noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {S T : Finset ℕ} {j : ℕ}
  {X Q K E τ : ℝ}

theorem single_class_bound (act : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g)
    (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ K) (a : ℕ) :
    ∑ i ∈ A, ‖residueSum (B i) q a (wave S T j τ)‖ ≤ X*E := by
  obtain ⟨g,m,r,hg,hgq,hm,hmq,hr,he,ha⟩ := reduced_class hq a
  have hg' : (g:ℝ) ≤ K := (Nat.cast_le.mpr hgq).trans hq'
  have hm' : (m:ℝ) ≤ K := (Nat.cast_le.mpr hmq).trans hq'
  have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hcnt : (A.card:ℝ)*Q^5 ≤ X/g :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hg' (by positivity)).trans hsize)
  have hx : 0 ≤ X := (mul_nonneg (by positivity) (hp.le.trans hg')).trans hsize
  let : NeZero m := ⟨hm.ne'⟩
  simp only [he,ha,residue_wave_norm (act g hg hg') hS hT hg hg']
  refine (residue_norm_sum_le (R := X/g*E) hr ?_).trans ?_
  · intro χ
    have h := hχ g hg hg' A _ (scaled_windows hg hW) hcnt m hm' χ
    simpa only [wave, mul_right_comm (tagged S T j _) _ (χ _)] using h
  · exact mul_le_mul_of_nonneg_right (div_le_self hx (by exact_mod_cast hg)) hE

theorem periodic_bound (act : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g)
    (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * ψ i n * (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤
      X*E*K^2 := by
  have hk := zero_le_one.trans hK
  have hx : 0 ≤ X := (show 0 ≤ (A.card:ℝ) * Q^5 * K by positivity).trans hsize
  have h := aggregate_periods hk (mul_nonneg hx hE)
    (single_class_bound act hS hT hQ hE hW hsize hχ) q ψ hq hψ hb
  simpa only [wave,mul_right_comm (tagged S T j _) _ (ψ _ _)] using h

end Chowla.PeriodicTwists
end
end

-- Chowla.LogWeight.Tuples
noncomputable section
open Finset Filter Complex
open Chowla.Mellin
namespace Chowla.LogWeight

open Chowla.Levels

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {q j : ℕ} {S : Finset ℕ} {U Y : ℝ}

def divisor (v : Fin j → ↥S) : ℕ := ∏ i, (v i : ℕ)

omit σ₀ in
theorem reciprocal (S : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥S, (divisor v : ℝ)⁻¹) = Band.mass S ^ j := by
  have he : Band.mass S = ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  calc
    _ = ∏ _i : Fin j, ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
      rw [Fintype.prod_sum]
      simp only [divisor, Nat.cast_prod, prod_inv_distrib]
    _ = _ := by rw [← he, prod_const, card_univ, Fintype.card_fin]

theorem expansion (χ : DirichletCharacter ℂ q) (s : ℝ) (S : Finset ℕ) (j a b : ℕ) :
    (∑ n ∈ Icc a b, signalAt n * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I)) =
    (((Band.mass S)⁻¹ ^ j : ℝ):ℂ) *
      ∑ v : Fin j → ↥S, ∑ n ∈ Icc a b with divisor v ∣ n, twisted χ s n := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin j → ↥S))), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : (Band.count S j n : ℂ) * twisted χ s n =
      ∑ v : Fin j → ↥S, if divisor v ∣ n then twisted χ s n else 0 := by
    rw [Band.count, ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    unfold divisor
    split <;> simp
  rw [← he, Band.ν, ofReal_mul]
  unfold twisted
  ring

theorem marked (χ : DirichletCharacter ℂ q) (s : ℝ) (hY : 0 < Y) (hU : 0 < U)
    (act : Acts S)
    (hd : ∀ v : Fin j → ↥S, 0 < divisor v)
    (hx : ∀ v : Fin j → ↥S, 8 ≤ Y / divisor v)
    (h : ∀ v : Fin j → ↥S, ∀ y : ℝ, Y/divisor v/8 ≤ y → y ≤ 4*(Y/divisor v) →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, twisted χ s n‖ * U ≤ y) :
    ‖Mellin.cofactor S Y j χ s‖ ≤ 8*Y/U := by
  have hdv (v : Fin j → ↥S) :
      ‖∑ n ∈ block Y 4 with divisor v ∣ n, twisted χ s n‖ ≤
        (divisor v:ℝ)⁻¹ * (8*Y/U) := by
    refine (multiples_block χ s (hd v) (act.prod univ v) hY).trans ?_
    exact (block_of_prefix _ (hx v) hU (h v)).trans_eq (by ring)
  have he : cofactor S Y j χ s = ∑ n ∈ block Y 4,
      signalAt n * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I) :=
    sum_congr rfl fun n hn => by
      rw [Mellin.coeff, PrimeTwist.Spectrum.osc_log_nat s (block_pos hY hn).ne']
  have hm : 0 ≤ Band.mass S := sum_nonneg fun i _ => by positivity
  have hm' : ((Band.mass S)⁻¹)^j * Band.mass S ^ j ≤ 1 := by
    rw [inv_pow]
    by_cases h₀ : Band.mass S ^ j = 0
    · simp [h₀]
    exact (inv_mul_cancel₀ h₀).le
  rw [he, block, expansion, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_sum_le_of_le _ (fun v _ => hdv v))
    (by positivity)).trans ?_
  rw [← sum_mul, reciprocal, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hm'

end Chowla.LogWeight
end

-- Chowla.Mellin.Cofactor
noncomputable section
open Finset Real
namespace Chowla.Mellin
open Ladder Terminal MarkedArithmetic LogWeight

variable {S : Finset ℕ} {X D Q P H s : ℝ} {j g q A k : ℕ}

theorem divisor_size (hS : BandBounds S P D H) (hDQ : D ≤ Q)
    (v : Fin j → ↥S) :
    0 < divisor v ∧ (divisor v:ℝ) ≤ (2*Q)^j := by
  refine ⟨prod_pos (fun i _ => (hS.prime _ (v i).property).pos), ?_⟩
  rw [divisor,Nat.cast_prod]
  have hh : (∏ _i : Fin j, (2*Q)) = (2*Q)^j := by
    rw [prod_const,card_univ,Fintype.card_fin]
  refine le_trans ?_ hh.le
  exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
    (hS.span _ (v i).property).2.le.trans
      (mul_le_mul_of_nonneg_left hDQ (by norm_num)))

theorem divided_window (hX : 0 < X) (hg : 1 ≤ g)
    (hg' : (g:ℝ) ≤ Q) (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X)
    (hA : A * R X ≤ log X) {d : ℕ}
    (hd : 0 < d) (hd' : (d:ℝ) ≤ (2*Q)^j) :
    8 ≤ X / g / Q / d ∧
      ∀ y : ℝ, X / g / Q / d / 8 ≤ y → y ≤ 4*(X / g / Q / d) →
        |log y - log X| ≤ A * R X := by
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hq := hg₁.trans hg'
  have hq' := zero_lt_one.trans_le hq
  have hg₀ := zero_lt_one.trans_le hg₁
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog := log_le_log (by positivity) hd'
  rw [log_pow] at hlog
  have hlow : 8 ≤ log (X / g / Q / d) := by
    rw [log_div (by positivity) (by positivity), log_div (by positivity) hq'.ne',
        log_div hX.ne' hg₀.ne']
    linarith [log_le_log hg₀ hg',log_le_log hq' (show Q ≤ 2*Q by linarith)]
  have h₈ : 8 ≤ X / g / Q / d := by
    linarith [log_le_sub_one_of_pos (show 0 < X / g / Q / d by positivity)]
  refine ⟨h₈,fun y hl hu => ?_⟩
  have hy : 0 < y := by linarith
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log hy hu
  rw [log_div (by positivity) (by norm_num)] at h₁
  rw [log_mul (by norm_num) (by positivity)] at h₂
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hq'.ne',
      log_div hX.ne' hg₀.ne'] at h₁ h₂
  have h₃ := log_nonneg (by linarith : 1 ≤ 2*Q)
  rw [abs_le]
  constructor
  · linarith [log_le_log hg₀ hg',log_le_log hq' (show Q ≤ 2*Q by linarith),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith [log_nonneg hg₁,log_nonneg hq,log_nonneg hd₁,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h₃]

theorem cofactor_bound {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (ht : TestsAt A X) (hk : k+1 ≤ A)
    (hX : 0 < X) (hr : 4 ≤ log (R X))
    (hS : BandBounds S P D H) (hDQ : D ≤ Q) (act : Acts S)
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q)
    (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X) (hA : A * R X ≤ log X)
    [NeZero q] (χ : DirichletCharacter ℂ q) (hq : log q ≤ A * R X)
    (hs : |s| ≤ X^A) :
    ‖cofactor S (X/g/Q) j χ s‖ ≤ 8*(X/g/Q)/(rate X k)^4 := by
  have hg₀ : 0 < g := hg
  have hq₀ : 0 < Q := lt_of_lt_of_le (by positivity) hg'
  have hw (v : Fin j → ↥S) :=
    divided_window hX hg hg' hL hA (divisor_size hS hDQ v).1 (divisor_size hS hDQ v).2
  refine marked χ s (by positivity) (pow_pos (rate_pos X k) 4) act
    (fun v => (divisor_size hS hDQ v).1) (fun v => (hw v).1) ?_
  intro v y hl hu
  have hy : 0 < y := by linarith [(hw v).1]
  have hh := ht.twist _ hk q hq χ s hs y hy ((hw v).2 y hl hu)
  exact (mul_le_mul_of_nonneg_left
    (rate_nat_pow (by simpa using hr) (by linarith) k) (norm_nonneg _)).trans hh

end Chowla.Mellin
end

-- Chowla.Mellin.Controls
noncomputable section
open Finset Filter Real
namespace Chowla.Mellin
open Ladder Terminal Chowla.PrimeTwist.Spectrum

structure Control {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (X C B : ℝ) (j k A : ℕ) : Prop where
  tests : TestsAt A X
  base : 2 ≤ X
  rad : 1 ≤ R X
  logs : 4 ≤ log (R X)
  height : X^(C+3) ≤ X^A
  depth : k+1 ≤ A
  width : A*R X ≤ log X
  power : (rate X k)^14 ≤ (log X)^44
  room : ∀ Q : ℝ, 1 ≤ Q → log Q ≤ B * R X →
    ((j:ℝ)+2)*log (2*Q) + 8 ≤ A*R X

theorem eventual_control (C B : ℝ) (j k : ℕ) :
    ∀ᶠ d in arrays, ∃ A, @Control _ (Chowla.Signal.profile d.sig) d.x C B j k A := by
  let A := max (k+1) (max ⌈C+3⌉₊ ⌈((j:ℝ)+2)*(B+1)+8⌉₊)
  have h₁ : C+3 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_left ..) (le_max_right ..)))
  have h₂ : ((j:ℝ)+2)*(B+1)+8 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_right ..) (le_max_right ..)))
  filter_upwards [tests_eventually A,base_large.eventually_ge_atTop 2,
      (R_tendsto.comp base_large).eventually_ge_atTop 1,
      (tendsto_log_R.comp base_large).eventually_ge_atTop 4,
      base_large.eventually (log_room A),
      base_large.eventually (rate_lt_exp k (by norm_num : (0:ℝ) < 1))]
      with d ht hx hr hl he hp
  let _ := Chowla.Signal.profile (d.sig)
  let X := d.x
  have hx : 2 ≤ X := by exact hx
  have hr : 1 ≤ R X := by exact hr
  have hl : 4 ≤ log (R X) := by exact hl
  have hx₁ : 1 < X := by linarith
  refine ⟨A,ht,hx,hr,hl,?_,le_max_left ..,he,?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le h₁
  · rw [one_mul,show exp (R X) = log X from exp_log (log_pos hx₁)] at hp
    exact (pow_le_pow_left₀ (rate_pos ..).le hp.le 14).trans
      (pow_le_pow_right₀ (by unfold R at hr; linarith [log_le_sub_one_of_pos (log_pos hx₁)] : 1 ≤ log X)
        (by decide))
  intro Q hQ hq
  rw [log_mul (by norm_num) (by linarith)]
  have hh : log 2 + log Q ≤ (B+1)*R X := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ R X),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (j:ℝ)+2)]

theorem grid_difference {X Y : ℝ} {m : ℕ} (hx : 2 ≤ X) (hy : Y ≤ X)
    (hm : (m:ℝ) ≤ 2*Y) {i z : ℕ × ℕ} (hi : i ∈ grid m) (hz : z ∈ grid m) :
    |time i - time z| ≤ X^(3:ℝ) := by
  have ht (r : ℕ × ℕ) (hr : r ∈ grid m) : |time r| ≤ X := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hr
    rw [time,abs_le]
    constructor <;> linarith [Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp h₁),
      Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp h₂),
      Nat.cast_nonneg (α:=ℝ) r.1,Nat.cast_nonneg (α:=ℝ) r.2]
  rw [Real.rpow_ofNat]
  refine (abs_sub _ _).trans ((add_le_add (ht _ hi) (ht _ hz)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ X^2 by nlinarith) (by linarith : 0 ≤ X)]

end Chowla.Mellin
end

-- Chowla.Mellin.Archimedean
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open PrimeTwist Levels.Band MarkedArithmetic PeriodicTwists Filter

theorem eventually_target (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ι : Type*) (C B : ℝ) (hC : 0 ≤ C) (j k : ℕ) :
    ∀ᶠ d in Ladder.arrays, @Target _ (Chowla.Signal.profile d.sig) ι d.x C B (Terminal.rate d.x k) j := by
  filter_upwards [eventual_control C B j k, Ladder.base_large.eventually
    (prime_bound hGRH 3 (by norm_num))] with d h hprime
  let _ := Chowla.Signal.profile (d.sig)
  let X := d.x
  obtain ⟨A,h⟩ := h
  have hX : 2 ≤ X := h.base
  intro S P D Q H K τ hS hT hDQ hd hQ hQ' hlog hb hK hKP hKU hτ I J w hw
  have hX₁ : 1 ≤ X := by linarith
  have hq := hT.ppos.trans hT.ple
  have hq₀ := zero_lt_one.trans_le hq
  have hq' := hQ'.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num))
  have hU := Terminal.rate_ge_one h.rad k
  have hu := zero_lt_one.trans_le hU
  have hU₁₄ := h.power.trans hQ
  have hUQ : Terminal.rate X k ^ 2 ≤ Q :=
    (pow_le_pow_right₀ hU (by decide : 2 ≤ 14)).trans hU₁₄
  have hU' : Terminal.rate X k ≤ Terminal.rate X k^2 := by nlinarith
  have hKQ := hKU.trans (hU'.trans hUQ)
  have hL := h.room Q hq hlog
  have hr : Real.log (2*Q) ≤ A * Ladder.R X := by
    have h₀ := Real.log_nonneg (show 1 ≤ 2*Q by linarith)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h₀]
  have ha (q : ℕ) (hq' : 0 < q) (hq'' : (q:ℝ) ≤ 2*Q) : Real.log q ≤ A * Ladder.R X :=
    (Real.log_le_log (by positivity) hq'').trans hr
  have actT : Acts (dyadicPrimes Q) := fun p hp => h.tests.acts p (hT.prime p hp)
    (ha p (hT.prime p hp).pos (hT.span p hp).2.le)
  have actS : Acts S := fun p hp => h.tests.acts p (hS.prime p hp)
    (ha p (hS.prime p hp).pos ((hS.span p hp).2.le.trans (by linarith)))
  obtain ⟨hH,hb'⟩ := budget_lower hS.hpos hb
  have hS' : LargePrimes S K :=
    fun p hp => ⟨hS.prime p hp, hKP.trans_le (hS.ple.trans (hS.span p hp).1)⟩
  have hT' : LargePrimes (dyadicPrimes Q) K :=
    fun p hp => ⟨hT.prime p hp, hKP.trans_le (hT.ple.trans (hT.span p hp).1)⟩
  have actK : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g :=
    fun g hg hg' => h.tests.dilates g hg (ha g hg (hg'.trans (by linarith)))
  refine periodic_bound actK hS' hT' hK hq₀.le (by positivity :
    0 ≤ 10^20 / Terminal.rate X k) w hw ?_
  intro g hg hg'
  let Y := X / g / Q
  have hyx : Q*Y = X/g := mul_div_cancel₀ _ hq₀.ne'
  obtain ⟨hY₀,hY'⟩ := cofactor_scale hX₁ hq hQ' hg
    (hg'.trans (hKU.trans (hU'.trans hUQ)))
  have hY : 1 ≤ Y := (Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans hY₀
  let m := ⌈Y⌉₊
  have hm : Y ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*Y := by
    dsimp only [m]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
  have hν := second_nu hS hY hb'
  have hw' := second_joint hS hT hd hDQ (one_le_mul_of_one_le_of_one_le hq hY) hb
  rw [← hyx]
  intro I' J' win hs q _ hχ χ
  have hχ' := ha q (NeZero.pos _) (hχ.trans (by linarith))
  refine windowed_character actT hS hT hd hY hU hUQ hm hm' χ hν hw' ?_ ?_ win hs
  · intro i hi z hz
    have hh := hprime hT (pow_pos hu 2) (hH.trans hU')
      (by rw [← pow_mul]; exact hU₁₄) hQ hq'
      (q:=1) (by simpa using Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 3)) 1 _
      (grid_difference hX hY' hm' hi hz)
    rwa [← pow_mul,show 2*2 = 4 by rfl] at hh
  intro z hz
  exact cofactor_bound h.tests h.depth (by linarith) h.logs hS hDQ actS hg
    (hg'.trans hKQ) hL h.width χ hχ' ((grid_height hX hC hτ hY' hm' hz).trans h.height)

end Chowla.Mellin
end

-- Chowla.LocalLift.Limits
/-! # One simultaneous choice of the budgets at a positive node

All the logarithmic sizes on a node are fixed before the row, the
subgroup and the test are selected. The auxiliary exponent for the
terminal estimate is included so that an injective projection can
stop immediately, even at a node of nominally positive rank.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
namespace Chowla.LocalLift

/-- The four outer exponents govern the subgroup criterion, the
transport theorem, affine extension, and the lattice children. -/
structure Limits (s C c a b : ℕ) (p q : ℝ) where
  u : ℝ
  w : ℝ
  y : ℝ
  z : ℝ
  j : ℝ
  f : ℝ
  l : ℝ
  x : ℝ
  start : p ≤ u
  basis : (p+3)^14 ≤ u
  line : (((p+3)^14+1)^2+2)^7 ≤ u
  small : power C (verticalSize u) = w
  uw : u ≤ w
  wy : w+1 ≤ y
  model : (w+3)^11 ≤ y
  yz : y ≤ z
  restriction : (y+2)^4 ≤ z
  prime : u+2+(w+4)^4 ≤ z
  zj : z ≤ j
  image : mapHeight s z ≤ j
  jf : j ≤ f
  move : power c j + 1 ≤ f
  fl : f ≤ l
  correction : adjustHeight s f ≤ l
  lift : liftHeight s f ≤ l
  lx : l ≤ x
  extend : power a l ≤ x
  xq : x < q
  lattice : power b x ≤ q
  mean : meanHeight s u ≤ q
  count : u+3+(w+4)^4+(power c j+1)+(x+1) ≤ q

namespace Cost
variable {f : ℝ → ℝ}

lemma power_cost (hf : Cost f) (a : ℕ) : Cost (fun p => power a (f p)) :=
  (hf.add (nat a)).pow a

lemma mean_cost (hf : Cost f) (s : ℕ) : Cost (fun p => meanHeight s (f p)) := by
  have h : Cost (fun p => quotientHeight (f p)) :=
    (((hf.add three).pow 51).add two).pow 9
  have h' : Cost (fun p => changeHeight (quotientHeight (f p))) :=
    (((h.add three).pow 5).add two).pow 4
  exact h'.add ((((h.add one).add (nat (Vertical.quotientExponent s))).pow
    (Vertical.quotientExponent s)).add one)

lemma map_cost (hf : Cost f) (s : ℕ) : Cost (fun p => mapHeight s (f p)) :=
  (hf.power_cost (mapExponent s)).add one

lemma correction_cost (hf : Cost f) (s : ℕ) : Cost (fun p => adjustHeight s (f p)) := by
  have h : Cost (fun p => sectionHeight (f p)) :=
    (((((hf.add two).pow 4).add three).pow 7).add two).pow 4
  exact (((h.map_cost s).map_cost s).power_cost (productExponent s)).add one

end Cost

lemma adjust_lift {p : ℝ} (s : ℕ) (hp : 0 ≤ p) : liftHeight s p ≤ adjustHeight s p := by
  have hm := mapHeight_ge s (hp.trans (liftHeight_ge s hp))
  exact (hm.trans (power_ge (productExponent_two s)
    (hp.trans (pushedHeight_ge s hp)))).trans (le_add_of_nonneg_right zero_le_one)

lemma growth_three {p : ℝ} {c : ℕ} (h : 0 ≤ p) (hc : 1 ≤ c) :
    p+1 ≤ (p+3)^c := by
  rw [show p+3=p+1+2 by ring]
  exact le_power_budget (by positivity) hc

lemma vertical_weaken {p : ℝ} (h : 0 ≤ p) : p ≤ verticalSize p := by
  unfold verticalSize
  linarith only [h,sq_nonneg p]

lemma mean_pos {p : ℝ} (s : ℕ) (h : 0 ≤ p) : 0 ≤ meanHeight s p := by
  have hq := h.trans (quotientHeight_ge h)
  have hc := hq.trans (changeHeight_ge hq)
  exact add_nonneg hc (add_nonneg (pow_nonneg
    (add_nonneg (add_nonneg hq zero_le_one) (Nat.cast_nonneg _)) _) zero_le_one)

lemma u_ge {p : ℝ} (hp : 0 ≤ p) : p ≤ ((p+1)^2+2)^7 := by
  have h : 1 ≤ p+1 := le_add_of_nonneg_left hp
  have h' := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ h (by decide : 2 ≠ 0))
  exact h'.trans (le_power_budget (hp.trans h') (by decide : 1 ≤ 7))


theorem limits (s t C c a b : ℕ) (ht : 2 ≤ t) (hC : 2 ≤ C)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ p : ℝ, 2 ≤ p →
      power t p ≤ power m p ∧ Nonempty (Limits s C c a b p (power m p)) := by
  let U (p : ℝ) := (((p+3)^14+1)^2+2)^7
  let W p := power C (verticalSize (U p))
  let Y p := (W p + 3)^11
  let Z p := (Y p + 2)^4 + (U p + 2 + (W p + 4)^4)
  let J p := mapHeight s (Z p)
  let F p := power c (J p) + 1
  let L' p := adjustHeight s (F p)
  let X p := power a (L' p)
  let M p := U p + 3 + (W p + 4)^4 + F p + (X p + 1)
  have hU : Cost U :=
    (((((Cost.var.add Cost.three).pow 14).add Cost.one).pow 2).add Cost.two).pow 7
  have hW : Cost W :=
    (Cost.fortyThree.mul ((hU.pow 2).add (Cost.three.mul hU))).power_cost C
  have hY : Cost Y := (hW.add Cost.three).pow 11
  have hZ : Cost Z :=
    ((hY.add Cost.two).pow 4).add ((hU.add Cost.two).add ((hW.add Cost.four).pow 4))
  have hJ : Cost J := hZ.map_cost s
  have hF : Cost F := (hJ.power_cost c).add Cost.one
  have hL : Cost L' := hF.correction_cost s
  have hX : Cost X := hL.power_cost a
  have hM : Cost M :=
    (((hU.add Cost.three).add ((hW.add Cost.four).pow 4)).add hF).add (hX.add Cost.one)
  obtain ⟨m,hm,hbudget⟩ := ((((Cost.var.power_cost t).add (hU.mean_cost s)).add
    (hX.power_cost b)).add hM).bound
  refine ⟨m,hm,fun p hp => ?_⟩
  have hp₀ : 0 ≤ p := by linarith
  have h₀ : (p+3)^14 ≤ U p := u_ge (by positivity)
  have h₁ := ((le_add_of_nonneg_right zero_le_one).trans
    (growth_three hp₀ (by decide : 1 ≤ 14))).trans h₀
  have hu := hp₀.trans h₁
  have hv : U p ≤ verticalSize (U p) := vertical_weaken hu
  have h₂ : U p ≤ W p := hv.trans (power_ge hC (hu.trans hv))
  have hw := hu.trans h₂
  have h₃ : W p+1 ≤ Y p := growth_three hw (by decide : 1 ≤ 11)
  have hy := (add_nonneg hw zero_le_one).trans h₃
  have hz₁ : (Y p+2)^4 ≤ Z p := le_add_of_nonneg_right
    (add_nonneg (add_nonneg hu (by norm_num)) (pow_nonneg (add_nonneg hw (by norm_num)) _))
  have hz₂ : U p+2+(W p+4)^4 ≤ Z p := le_add_of_nonneg_left
    (pow_nonneg (add_nonneg hy (by norm_num)) _)
  have h₄ := (le_power_budget hy (by decide : 1 ≤ 4)).trans hz₁
  have hz := hy.trans h₄
  have h₅ : Z p ≤ J p := mapHeight_ge s hz
  have hj := hz.trans h₅
  have h₆ : J p ≤ F p := (power_ge hc hj).trans (le_add_of_nonneg_right zero_le_one)
  have hf := hj.trans h₆
  have h₇ : F p ≤ L' p := adjustHeight_ge s hf
  have hl := hf.trans h₇
  have h₈ : L' p ≤ X p := power_ge ha hl
  have hx := hl.trans h₈
  have h₉ := mean_pos s hu
  have ht' := hp₀.trans (power_ge ht hp₀)
  have hb' := hx.trans (power_ge hb hx)
  have hm' : X p + 1 ≤ M p := le_add_of_nonneg_left
    (add_nonneg (add_nonneg (add_nonneg hu (by norm_num))
      (pow_nonneg (add_nonneg hw (by norm_num)) _)) hf)
  have hm₀ := (add_nonneg hx zero_le_one).trans hm'
  have h := hbudget p hp₀
  change power t p + meanHeight s (U p) + power b (X p) + M p ≤ power m p at h
  have htotal : M p ≤ power m p :=
    (le_add_of_nonneg_left (add_nonneg (add_nonneg ht' h₉) hb')).trans h
  refine ⟨?_,⟨⟨U p,W p,Y p,Z p,J p,F p,L' p,X p,h₁,h₀,le_rfl,rfl,h₂,h₃,le_rfl,h₄,hz₁,
    hz₂,h₅,le_rfl,h₆,le_rfl,h₇,le_rfl,adjust_lift _ hf,h₈,le_rfl,?_,?_,?_,htotal⟩⟩⟩
  · exact (((le_add_of_nonneg_right h₉).trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (lt_add_of_pos_right _ zero_lt_one).trans_le (hm'.trans htotal)
  · exact ((le_add_of_nonneg_left (add_nonneg ht' h₉)).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (((le_add_of_nonneg_left ht').trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h

end Chowla.LocalLift
end
end
