import Mathlib
import Conjectures.Erdos.P436.C49Ascent
import Conjectures.Erdos.P436.C50Ladder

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

-- Chowla.Raising.Lowering
noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma dilate_finite {p : ℕ} (hp : 0 < p) {a : Word} (ha : HasFiniteSupport a) :
    HasFiniteSupport (dilate p a) := by
  have hh := ha.fun_comp_of_injective (show Injective (fun n => p*n) from
    fun _ _ he => Nat.mul_left_cancel hp he)
  exact hh

lemma ip_neg_neg (a b : Word) : ip (-a) (-b) = ip a b := by
  simp [ip]

namespace Stage

variable (S : Stage)

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

lemma lower_cav (a : Word) :
    U S.P a = fun n => cav S.w (fun p => pullRow p.val a n) := by
  funext n
  rw [U_eq, cav, ← sum_coe_sort S.P (fun p => weight S.P p • (conj (rot p) • a (p*n)))]
  simp only [w, Complex.real_smul, pullRow, Pi.smul_apply, dilate]

lemma lower_point (a : Word) (n : ℕ) :
    U S.P a n = cav S.w (fun p => conj (rot p.val) * a (p.val*n)) := by
  simp only [S.lower_cav, pullRow, Pi.smul_apply, smul_eq_mul, dilate]

def off (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i =>
    if i = j then 0 else ip (lifted i.val a) (lifted j.val a)

variable {S} {a : Word} {K r : ℝ}

namespace Valid

omit σ₀ in
lemma weight_mul (h : S.Valid) (p : S.P) :
    S.w p * p.val = (mass S.P)⁻¹ := by
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast (h.prime _ p.property).ne_zero
  rw [w, weight, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp, mul_one]

lemma transport_eq (h : S.Valid) (a : Word) (n : ℕ) :
    transport S.P a n = cav S.w (fun p => lifted p.val a n) := by
  rw [transport, ← sum_coe_sort S.P (fun p =>
    if p ∣ n then rot p * (mass S.P:ℂ)⁻¹ * a (n/p) else 0)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n
  · have he := congrArg Complex.ofReal (h.weight_mul p)
    push_cast at he
    simp only [lifted, ite_eq_left hd]
    rw [← he]
    ring
  simp [lifted, hd]

omit σ₀ in
lemma mark_eq (h : S.Valid) (n : ℕ) :
    mark S.P n = avg S.w (fun p => if p.val ∣ n then (p.val:ℝ) else 0) := by
  rw [mark, ← sum_coe_sort S.P (fun p => if p ∣ n then (1:ℝ) else 0), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n <;> simp [hd, h.weight_mul]

lemma lifted_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (p : S.P) (n : ℕ) :
    ‖lifted p.val a n‖ ≤ 2 * S.B * K := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hb n)
  by_cases hd : p.val ∣ n
  · rw [lifted, ite_eq_left hd, norm_mul, norm_mul, norm_rot, one_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h.prime_le p.property) (hb _) (norm_nonneg _) (by positivity)
  rw [lifted, ite_eq_right hd, norm_zero]
  positivity

lemma transport_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (n : ℕ) :
    ‖transport S.P a n‖ ≤ 2 * S.B * K := by
  rw [h.transport_eq]
  exact norm_cav_le S.w_nonneg h.weight_sum (fun p => h.lifted_bound hb p n)

omit σ₀ in
lemma mark_bound (h : S.Valid) (n : ℕ) : ‖(mark S.P n:ℂ) - 1‖ ≤ 3 * S.B := by
  have hm : mark S.P n ≤ 2 * S.B := by
    rw [h.mark_eq]
    refine avg_le S.w_nonneg h.weight_sum fun p => ?_
    split
    · exact_mod_cast h.prime_le p.property
    positivity
  have hm₀ : 0 ≤ mark S.P n := by
    rw [h.mark_eq]
    exact avg_nonneg S.w_nonneg fun p => ite_nonneg (Nat.cast_nonneg _) le_rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast h.base
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm₀]
  linarith

lemma size_lower (h : S.Valid) (ha : HasFiniteSupport a) :
    ((size (U S.P a) ^ 2 : ℝ) : ℂ) =
      cav S.w fun j => cav S.w fun i => ip (pullRow j.val a) (pullRow i.val a) := by
  have hf (i : S.P) : HasFiniteSupport (pullRow i.val a) :=
    HasFiniteSupport.smul_right (fun _ => conj (rot i.val)) (dilate_finite (h.prime _ i.property).pos ha)
  calc
    _ = ip (U S.P a) (U S.P a) := (ip_self _).symm
    _ = cav S.w fun j => ip (pullRow j.val a) (U S.P a) := by
      rw [← ip_cav_left S.w (fun j => pullRow j.val a) (finite_U h.prime ha), S.lower_cav]
    _ = _ := by
      refine cav_congr fun j => ?_
      rw [S.lower_cav, ip_cav_right (b := fun i : S.P => pullRow i.val a) S.w _ hf]

lemma lifted_cover (h : S.Valid) (ha : InWindow S.X r a) (i : S.P) :
    InWindow S.Y (r+S.ξ) (lifted i.val a) :=
  lifted_window h.width (h.edge.range _ i.property).1 (h.edge.range _ i.property).2 ha

end Valid

lemma Frame.off_error (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ 2 / S.P.card * (64 * K^2) := by
  rw [f.size_lower ha.finite, off, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg S.w_nonneg _).trans ?_
  refine le_trans (b := avg S.w (fun i => if i = j then 64 * K^2 else 0)) ?_ ?_
  · refine avg_mono S.w_nonneg fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, zero_sub, norm_neg, ip_pullRow_self]
      exact diagonal_bound (f.prime _ j.property).pos f.center f.hi ha hb
    · have hc := f.geo.hcop i j hij
      simp only [ite_eq_right hij,
        ip_lifted (f.prime _ i.property).pos (f.prime _ j.property).pos hc, sub_self, norm_zero,
        le_refl]
  · simpa [avg, mul_ite] using
      mul_le_mul_of_nonneg_right (f.weight_max j) (by positivity : 0 ≤ 64 * K^2)

end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Jensen
noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

def squares (c : Word) : Word := fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ)

lemma squares_finite {c : Word} (hc : HasFiniteSupport c) : HasFiniteSupport (squares c) :=
  Set.Finite.subset hc (fun n hn h => hn (by simp [squares, h]))

lemma ip_squares (c : Word) : ip 1 (squares c) = ((size c ^ 2 : ℝ) : ℂ) := by
  rw [← ip_self]
  exact tsum_congr fun n => by simp [squares, Complex.mul_conj']

lemma term_sq (a : Word) (n : ℕ) : term a a n = ‖a n‖ ^ 2 / n := by
  rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

namespace Stage.Valid

variable {S : Stage} {c : Word}

lemma lower_jensen_point {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (h : S.Valid) (c : Word) (n : ℕ) :
    term (U S.P c) (U S.P c) n ≤
    ∑ p : S.P, S.w p * term (dilate p.val c) (dilate p.val c) n := by
  simp only [term_sq, S.lower_point, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hv := norm_cav_le_avg S.w_nonneg (fun p => conj (rot p.val) * c (p.val*n))
  simp only [norm_mul, Complex.norm_conj, norm_rot, one_mul] at hv
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
    (sq_mean_le_mean_sq S.w_nonneg h.weight_sum (fun p => ‖c (p.val*n)‖))

lemma lower_jensen {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ avg S.w (fun p => size (dilate p.val c) ^ 2) := by
  have hs : ∀ p ∈ (univ : Finset S.P), Summable (fun n =>
      S.w p * term (dilate p.val c) (dilate p.val c) n) :=
    fun p _ => (summable_term (dilate_finite (h.prime _ p.property).pos hc) _).mul_left _
  simp only [size_sq, cross, avg, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact (summable_term (finite_U h.prime hc) _).tsum_le_tsum
    (h.lower_jensen_point c) (summable_sum hs)

lemma marked_squares (h : S.Valid) (hc : HasFiniteSupport c) :
    ip (fun n => (mark S.P n:ℂ)) (squares c) =
      (avg S.w (fun p => size (dilate p.val c) ^ 2) : ℂ) := by
  let _ := Chowla.Signal.profile (⟨0, fun _ => 1, by simp, by simp⟩)
  have he : (fun n => (mark S.P n:ℂ)) = transport S.P 1 := by
    funext n
    rw [mark, transport, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : p ∣ n <;> simp [hd]
  have hfin (i : S.P) : HasFiniteSupport (dilate i.val (squares c)) :=
    (dilate_finite (h.prime _ i.property).pos (squares_finite hc))
  rw [he, ip_transport h.prime (squares_finite hc), S.lower_cav]
  simp only [pullRow,map_one,one_smul]
  rw [
    ip_cav_right (b := fun i : S.P => dilate i.val (squares c)) S.w _ hfin, ← cav_ofReal]
  refine cav_congr fun i => ?_
  exact ip_squares (dilate i.val c)

lemma lower_size_bound {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ size c ^ 2 +
      ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares c)‖ := by
  have he := ip_mark_diff (f := (1 : Word)) S.P (squares_finite hc)
  simp only [Pi.one_apply, one_mul] at he
  rw [he, h.marked_squares hc, ip_squares, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (h.lower_jensen hc).trans (sub_le_iff_le_add'.mp (le_abs_self _))

end Stage.Valid
end Chowla.Raise
end
end

-- Chowla.Raising.Rounding
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma dictionary_entropy {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {q : ℕ} (hq : 0 < q) (b : Ω → Fin q) {D : Finset Word} (hD : D.Nonempty)
    (v : Ω → Word) (hv : ∀ x, v x ∈ D) :
    entropy p (joint b v) ≤ Real.log q + Real.log D.card := by
  let d := fun x => (⟨v x, hv x⟩ : D)
  have he : entropy p (joint b v) = entropy p (joint b d) :=
    entropy_congr (fun i j => by simp [d])
  rw [he]
  refine (ent_le_card hp).trans_eq ?_
  rw [hp1, one_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast (card_pos.mpr hD).ne')

namespace Stage

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D L : ℝ}

def messageCap (S : Stage) (L : ℝ) : ℝ := Real.log (2 * (S.B:ℝ)) + L

def infoError (S : Stage) (D : ℝ) : ℝ :=
  rowError S.P.card (overlapCap S.N S.B) D 0

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

structure Rounded (f : S.Frame r) (W : Waves) (a : Word) (K δ D : ℝ) where
  words : S.P → S.Sample r → Word
  cost : ∀ i x, W.Scaled (2*K) (words i x)
  close : ∀ i x t, t < S.h → ‖words i x t - f.raw a i x t‖ ≤ δ
  entropy : ∀ i, Entropy.entropy (S.prob r) (joint (f.residue i) (words i)) ≤ D

lemma Frame.rounded (f : S.Frame r) (hW : Relative W)
    (ha : W.Aligned S.h K a) (hnet : HullNet W S.h (2*K) δ L) :
    Nonempty (Rounded f W a K δ (S.messageCap L)) := by
  obtain ⟨T,hT,hlog,hcost,hcover⟩ := hnet
  have hs (i : S.P) (x : S.Sample r) :
      ∃ d ∈ T, ∀ t < S.h, ‖d t - f.raw a i x t‖ ≤ δ := by
    obtain ⟨v,hv,he⟩ := hW.segment (f.offset_pos i x) f.length ha
    obtain ⟨d,hd,hh⟩ := hcover ((-rot i.val) • v) (hv.rotate (by simp))
    refine ⟨d,hd,fun t ht => ?_⟩
    simpa only [Valid.raw, Pi.smul_apply, smul_eq_mul, he t ht, neg_mul_neg] using hh t ht
  choose u hu hclose using hs
  refine ⟨⟨u, fun i x => hcost _ (hu i x), hclose, ?_⟩⟩
  intro i
  have hp := (f.prime _ i.property).pos
  refine (dictionary_entropy f.prob_nonneg f.prob_sum hp _ hT _ (hu i)).trans ?_
  exact add_le_add (Real.log_le_log (Nat.cast_pos.mpr hp)
    (by exact_mod_cast f.prime_le i.property)) hlog

namespace Rounded

variable {f : S.Frame r} (R : Rounded f W a K δ D)

abbrev experiment : Family (S.Sample r) S.P where
  N := S.N
  P := S.B
  q := fun i => i.val
  p := S.prob r
  w := S.w
  b := f.residue
  a := R.words
  K := 2*K
  D := D
  W := 2
  χ := 0

lemma epsilon : R.experiment.ε = S.infoError D := by
  simp only [Family.ε, infoError, Fintype.card_coe]

lemma word_bound (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (t : ℕ) :
    ‖R.words i x t‖ ≤ 2*K := (R.cost i x).bound (by positivity) t

lemma hypotheses (hK : 0 ≤ K) (hD : 1 ≤ D) (he : S.infoError D ≤ 1) :
    R.experiment.Hyp := by
  refine ⟨f.geo, f.prob_nonneg, f.prob_sum, S.w_nonneg, f.weight_sum, f.weight_max,
    hD, le_rfl, by norm_num [experiment], ?_, R.epsilon.trans_le he,
    R.word_bound hK, R.entropy, ?_⟩
  · change 0 ≤ 2*K
    positivity
  · change ∀ b : ∀ i : S.P, Fin i.val, atom (S.prob r) (fun x i => f.residue i x) b ≤
      (1+0) / Fintype.card (∀ i : S.P, Fin i.val)
    intro b
    rw [f.residue_atom, add_zero]

lemma row_distance (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v - lifted i.val a (S.point x v)‖ ≤ spike (f.residue i x) v * δ := by
  rw [← f.response_raw]
  change ‖response (f.residue i) (R.words i) x v - response (f.residue i) (f.raw a i) x v‖ ≤ _
  rw [response, response, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (R.close i x _ (f.index_lt i v)) (spike_nonneg ..)

lemma mark_eq (x : S.Sample r) (v : Fin S.N) :
    R.experiment.ν x v = (Band.mark S.P (S.point x v) : ℂ) := by
  change cav S.w (fun i => (spike (f.residue i x) v : ℂ)) = _
  rw [cav_ofReal, f.mark_eq]
  congr 1
  exact avg_congr fun i => by simp only [spike, f.residue_iff]

end Rounded
end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Pointwise
/-! # Local block error estimates for rounding and approximation -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Raise
open Entropy Entropy.Row

variable {N : ℕ} {K T δ E : ℝ} {a b c d z : Fin N → ℂ}

lemma pair_sub_right (a b c : Fin N → ℂ) : pair a (b-c) = pair a b - pair a c := by
  simp only [pair, Pi.sub_apply, map_sub, mul_sub, cav_sub]

lemma row_test_change {p : ℕ} {s : Fin p} (hN : 0 < N) (hp : p ≤ 2*N)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (h : ∀ n, ‖a n - b n‖ ≤ spike s n * δ) (hz : ∀ n, ‖z n‖ ≤ T) :
    ‖pair (a-b) z‖ ≤ 3 * (δ * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw (Fin N)) (fun v => spike s v * (δ*T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun v => ?_
    rw [← mul_assoc]
    exact mul_le_mul (h v) (hz v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hp s) (mul_nonneg hδ hT)

lemma product_change (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [show a * conj b - c * conj d = (a-c) * conj b + c * conj (b-d) by
    rw [map_sub]; ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])

lemma row_pair_change {p q : ℕ} {s : Fin p} {t : Fin q} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha : ∀ n, ‖a n - c n‖ ≤ spike s n * δ) (hb : ∀ n, ‖b n - d n‖ ≤ spike t n * δ)
    (hc : ∀ n, ‖c n‖ ≤ spike s n * K) (hb' : ∀ n, ‖b n‖ ≤ spike t n * (2*K)) :
    ‖pair a b - pair c d‖ ≤ (3*K*δ) * overlap N s t := by
  unfold Chowla.Entropy.Row.overlap
  rw [pair, pair, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans (avg_mono uniformLaw_nonneg fun v => ?_)
  refine (product_change ..).trans ?_
  have h₁ := mul_le_mul (ha v) (hb' v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  have h₂ := mul_le_mul (hc v) (hb v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hK)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma avg_distance (hN : 0 < N) (hE : 0 ≤ E) (he : energy (a-b) ≤ E^2) :
    avg (uniformLaw _) (fun v => ‖(a-b) v‖) ≤ E := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have h := Real.le_sqrt_of_sq_le
    ((sq_mean_le_mean_sq uniformLaw_nonneg (sum_uniformLaw (Fin N))
      (fun v => ‖(a-b) v‖)).trans he)
  rwa [Real.sqrt_sq hE] at h

lemma pair_distance_left (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair a z - pair b z‖ ≤ E*K := by
  rw [← pair_sub]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  exact avg_mono uniformLaw_nonneg fun v => mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma pair_distance_right (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair z a - pair z b‖ ≤ E*K := by
  rw [← pair_sub_right]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  refine avg_mono uniformLaw_nonneg fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma energy_distance (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (ha : ∀ v, ‖a v‖ ≤ K) (hb : ∀ v, ‖b v‖ ≤ K) :
    ‖(energy a:ℂ) - (energy b:ℂ)‖ ≤ 2*(E*K) := by
  rw [← pair_self, ← pair_self, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pair b a) _).trans
    (add_le_add (pair_distance_left hN hE hK he ha) (pair_distance_right hN hE hK he hb))

end Chowla.Raise
end
end

-- Chowla.Raising.Compare
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Levels Levels.Harmonic Entropy Entropy.Row

variable (S : Stage) {r : ℝ}

def tile (a : Word) (x : S.Sample r) : Fin S.N → ℂ := fun v => a (S.point x v)

def localOff (r : ℝ) (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i => cav (S.prob r) fun x =>
    if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x)

variable {S} {W : Waves} {a : Word} {K δ D : ℝ} {f : S.Frame r}

omit σ₀ in
lemma tile_assemble (u : S.Sample r → Word) (x : S.Sample r) :
    S.tile (S.assemble u) x = (fun n => u x n.val) := funext (S.assemble_point u x)

lemma Valid.tile_transport (h : S.Valid) (a : Word) (x : S.Sample r) :
    S.tile (transport S.P a) x = fun v => cav S.w (fun i => S.tile (lifted i.val a) x v) :=
  funext (fun _ => h.transport_eq _ _)

namespace Rounded

variable (R : Rounded f W a K δ D)

lemma test_round {T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (x : S.Sample r)
    {Z : Fin S.N → ℂ} (hZ : ∀ v, ‖Z v‖ ≤ T) :
    ‖pair (R.experiment.B x - S.tile (transport S.P a) x) Z‖ ≤ 3 * (δ*T) := by
  rw [pair_sub, f.tile_transport]
  change ‖pair (fun v => cav S.w (fun i => R.experiment.row i x v)) Z - _‖ ≤ _
  rw [pair_cav_left, pair_cav_left, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun i => ?_
  rw [← pair_sub]
  exact row_test_change f.Npos (f.geo.small i) hδ hT (R.row_distance i x) hZ

lemma row_norm (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v‖ ≤ spike (f.residue i x) v * (2*K) :=
  norm_response_le (b := f.residue i) (R.word_bound hK i) x v

lemma pair_round_point (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K)
    (i j : S.P) (x : S.Sample r) :
    ‖(if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)) -
      (if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x))‖ ≤
        3*K*δ * rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x) := by
  by_cases hij : i = j
  · simp [hij, rowOverlap]
  simp only [rowOverlap, ite_eq_right hij]
  refine row_pair_change hδ hK (R.row_distance i x) (R.row_distance j x) ?_ (R.row_norm hK j x)
  intro v
  rw [tile, ← f.response_raw]
  exact norm_response_le (b := f.residue i) (a := f.raw a i)
    (fun y t => by rw [Valid.raw, norm_mul, norm_rot, one_mul]; exact ha _) x v

lemma overlap_average (hF : R.experiment.Hyp) :
    avg S.w (fun j => avg S.w (fun i => avg (S.prob r) (fun x =>
      rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x)))) ≤ 6 := by
  refine le_trans (le_trans (le_of_eq ?_) hF.model_hyp.first) ?_
  · refine avg_congr fun j => ?_
    rw [avg_swap]
    exact avg_congr fun x => avg_congr fun i => rowOverlap_symm S.N _ i j _ _
  · change Real.sqrt (2 * (9 + 2 * 3)) ≤ 6
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

lemma pair_round (hF : R.experiment.Hyp) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖R.experiment.off - S.localOff r a‖ ≤ 18*K*δ := by
  have hb := mul_le_mul_of_nonneg_left (R.overlap_average hF)
    (by positivity : 0 ≤ 3*K*δ)
  refine le_trans ?_ (hb.trans_eq (by ring))
  change ‖cav S.w (fun j => cav S.w (fun i => cav (S.prob r) (fun x =>
    if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)))) - _‖ ≤ _
  rw [localOff, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun i => ?_)
  rw [← cav_sub, ← mul_avg]
  exact (norm_cav_le_avg f.prob_nonneg _).trans (avg_mono f.prob_nonneg
    (R.pair_round_point hδ hK ha i j))

end Rounded
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Conditional
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Levels Levels.Harmonic Entropy Entropy.Row

omit σ₀ in
lemma scaled_conditional {Ω : Type*} [Fintype Ω] {W : Waves} {K : ℝ}
    {w : Ω → ℝ} {u : Ω → Word} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hu : ∀ x, W.Scaled K (u x)) :
    W.Scaled K (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) := by
  have h : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  have h₁ : ∑ x, w x / ∑ y, w y ≤ 1 := by
    rw [← sum_div]
    rcases h.eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact zero_le_one
    exact (div_self hz.ne').le
  have he : (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) =
      (fun n => cav (fun x => w x / ∑ y, w y) (fun x => u x n)) := by
    funext n
    rw [cav, cav, Finset.sum_div]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_div]; ring
  rw [he]
  exact scaled_average hK (fun x => div_nonneg (hw x) h) h₁ hu

namespace Stage.Rounded

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} (R : Rounded f W a K δ D)
  {J : Type*} [DecidableEq J] (G : S.Sample r → J)

lemma local_rows (hK : 0 ≤ K) (x : S.Sample r) :
    LocalRows W S.P S.N (2*K) (fun i => R.experiment.CRow G i x) := by
  intro i b
  let w := fun y => if G y = G x ∧ (f.residue i y).val = b.val then S.prob r y else 0
  have hw (y) : 0 ≤ w y := ite_nonneg (f.prob_nonneg y) le_rfl
  refine ⟨_, scaled_conditional (by positivity : 0 ≤ 2*K) hw (R.cost i), ?_⟩
  intro n hn
  change conditionalWord (S.prob r) G (f.residue i) (R.words i) x n = _
  have he : conditionalWeights (S.prob r) G (f.residue i) x n = w := by
    funext y
    simp only [conditionalWeights, hn, w]
  rw [conditionalWord, he]

structure Choice (e : ℝ) where
  u : S.Sample r → Word
  cost : ∀ x, W.Scaled (2*K) (u x)
  determined : ∀ x y, G x = G y → u x = u y
  error : ∀ x, energy ((fun n : Fin S.N => u x n.val) - R.experiment.C G x) ≤ (2*K*e)^2

lemma choose (hK : 0 < K) (happ : Approximation W S.P S.N e) :
    Nonempty (R.Choice G e) := by
  have h₁ (x : S.Sample r) :
      ∃ c : Word, W.Scaled (2*K) c ∧
        energy ((fun n : Fin S.N => c n.val) - R.experiment.C G x) ≤ (2*K*e)^2 :=
    happ (by positivity : 0 < 2*K) _ (R.local_rows G hK.le x)
  choose c hc he using h₁
  let rep := fun x => Set.rangeSplitting G (Set.rangeFactorization G x)
  have hrep (x) : G (rep x) = G x := Set.apply_rangeSplitting G _
  refine ⟨⟨fun x => c (rep x), fun _ => hc _, ?_, ?_⟩⟩
  · intro x y hxy
    exact congrArg c (congrArg (Set.rangeSplitting G)
      ((Set.rangeFactorization_eq_rangeFactorization_iff x y).mpr hxy))
  · intro x
    rw [← R.experiment.C_eq_of_eq (hrep x)]
    exact he _

variable {R G}

namespace Choice

variable (T : R.Choice G e)

def result : Word := S.assemble T.u

def Z (x : S.Sample r) (v : Fin S.N) : ℂ := T.u x v.val

def Zsq (x : S.Sample r) (v : Fin S.N) : ℂ := ((‖T.Z x v‖ ^ 2 : ℝ) : ℂ)

lemma tile_result (x : S.Sample r) : S.tile T.result x = T.Z x := tile_assemble T.u x

lemma tile_squares (x : S.Sample r) : S.tile (squares T.result) x = T.Zsq x := by
  funext n
  change ((‖S.tile T.result x n‖ ^ 2 : ℝ) : ℂ) = _
  rw [T.tile_result]
  rfl

lemma window : InWindow S.Y (r+2*S.ξ) T.result := f.assemble_window T.u

lemma aligned (hW : Relative W) (hK : 0 ≤ K) : W.Aligned S.N (2*K) T.result :=
  assemble_aligned hW (by positivity) T.cost

lemma covered : S.Covered r T.result := assemble_covered T.u

lemma Z_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Z x v‖ ≤ 2*K := (T.cost x).bound (by positivity) v.val

lemma Zsq_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Zsq x v‖ ≤ (2*K)^2 := by
  rw [Zsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) _

lemma Z_eq {x y : S.Sample r} (hxy : G x = G y) : T.Z x = T.Z y := by
  funext n
  exact congrFun (T.determined x y hxy) n.val

lemma Zsq_eq {x y : S.Sample r} (hxy : G x = G y) : T.Zsq x = T.Zsq y := by
  funext n
  rw [Zsq, Zsq, T.Z_eq hxy]

end Choice
end Stage.Rounded
end Chowla.Raise
end
end

-- Chowla.Raising.Local
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Levels Levels.Harmonic Entropy Entropy.Row

def localError (K δ e ε : ℝ) : ℝ := 256 * (K*δ + K^2 * (e + Real.sqrt ε))

omit σ₀ in
lemma testFactor_two : testFactor 2 ≤ 4 := by
  have h₁ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold testFactor
  linarith

omit σ₀ in
lemma pairFactor_two : pairFactor 2 + 2 ≤ 50 := by
  have h₁ : Real.sqrt (2*(9+2*3)) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (Real.sqrt (2*(9+2*3))) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h₃ : Real.sqrt (2*(9+2*3)*(2*2)) ≤ 11 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₄ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold pairFactor
  linarith

omit σ₀ in
lemma cav_distance {I : Type*} [Fintype I] {w : I → ℝ} {a b : I → ℂ} {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ∀ i, ‖a i - b i‖ ≤ T) :
    ‖cav w a - cav w b‖ ≤ T := by
  rw [← cav_sub]
  exact norm_cav_le hw hw1 h

omit σ₀ in
lemma three_errors {a b c d : ℂ} {E F G : ℝ}
    (h₁ : ‖a-b‖ ≤ E) (h₂ : ‖b-c‖ ≤ F) (h₃ : ‖c-d‖ ≤ G) :
    ‖a-d‖ ≤ E+F+G :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h₁ h₂)) h₃)

namespace Stage.Rounded.Choice

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} {R : Rounded f W a K δ D}
  {J : Type*} [DecidableEq J] {G : S.Sample r → J}

lemma mean_bound (hc : R.experiment.Conditioned G) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.C G x v‖ ≤ 2*K :=
  norm_cav_le S.w_nonneg f.weight_sum (fun i => hc.row_bound i x v)

variable (T : R.Choice G e)

def power : ℂ := cav (S.prob r) fun x => (energy (T.Z x) : ℂ)

def adj : ℂ := cav (S.prob r) fun x => pair (S.tile (transport S.P a) x) (T.Z x)

def marked : ℂ := cav (S.prob r) fun x => pair (R.experiment.ν x - 1) (T.Zsq x)

lemma local_power (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖T.power - S.localOff r a‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.power - (avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ)‖ ≤
      2 * (2*K*e * (2*K)) := by
    rw [← cav_ofReal]
    exact cav_distance f.prob_nonneg f.prob_sum fun x =>
      energy_distance f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
        (T.error x) (T.Z_bound hK x) (mean_bound hc x)
  have h₂ := hc.energy_bound
  rw [R.epsilon] at h₂
  change ‖(avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ) - R.experiment.off‖ ≤
    (2*K)^2 * ((pairFactor 2 + 2) * Real.sqrt (S.infoError D)) at h₂
  refine (three_errors h₁ h₂ (R.pair_round hF hδ hK ha)).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pairFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg (2*K))
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_adj (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.adj - T.power‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.adj - cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x))‖ ≤
      3 * (δ*(2*K)) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_sub]
    exact R.test_round hδ (by positivity : 0 ≤ 2*K) x (T.Z_bound hK x)
  have h₂ := hc.test T.Z (2*K) (by positivity) (T.Z_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Z_eq))
  simp only [pair_sub, cav_sub, R.epsilon] at h₂
  change ‖cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x)) -
    cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x))‖ ≤
      3 * (2*K * (2*K)) * (testFactor 2 * Real.sqrt (S.infoError D)) at h₂
  have h₃ : ‖cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x)) - T.power‖ ≤
      2*K*e * (2*K) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_self]
    exact pair_distance_left f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
      (T.error x) (T.Z_bound hK x)
  refine (three_errors h₁ h₂ h₃).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_mark (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.marked‖ ≤ localError K δ e (S.infoError D) := by
  have hm := hc.mark T.Zsq ((2*K)^2) (sq_nonneg _) (T.Zsq_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Zsq_eq))
  rw [R.epsilon] at hm
  change ‖T.marked‖ ≤ 3 * (2*K)^2 * (testFactor 2 * Real.sqrt (S.infoError D)) at hm
  refine hm.trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

end Stage.Rounded.Choice
end Chowla.Raise
end
end

-- Chowla.Gram.Scale
/-! # Explicit polynomial room for a pair of bands

One scale R bounds the reciprocal masses, the entropy of the dictionary
and the target saving. Both large and small prime regimes are allowed.
-/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {R ρ C : ℝ} {W : Waves} {d : ℕ}
  {D : Finset Word} {b : ℕ → ℝ}

lemma scale_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R)
    (hρ : ρ ≤ 2/R) (hc : C ≤ R) :
    blockPrice d (1/R^8) ρ (R^2) (R^2) 2 C ≤ 16/R := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2/R*2 + R/R^2) := by gcongr
    _ = 12/R + 4/R^2 := by field_simp; ring
    _ ≤ 16/R := by
      field_simp
      linarith

lemma scale_row (hr : 1 ≤ R) (hp : ∀ p ∈ P, Nat.Prime p)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9) :
    RowSize P H (1/R^8) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  apply rowSize_of_reciprocals hp
  intro p hmem
  rw [div_eq_mul_inv _ (mass P)]
  have hn : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul (hl p hmem) hm (inv_nonneg.mpr hn) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma scale_large (hr : 1 ≤ R) (hH : 3*R^9 ≤ H) (hp : ∀ p ∈ P, H ≤ p) :
    ∀ p ∈ P, 2/(p:ℝ) + 1/((3*H:ℕ):ℝ) ≤ 1/R^9 := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  intro p hmem
  have hh' : (H:ℝ) ≤ p := by exact_mod_cast hp p hmem
  have h₁ : 2/(p:ℝ) ≤ 2/(H:ℝ) := div_le_div_of_nonneg_left (by norm_num) hh hh'
  have h₂ : 1/((3*H:ℕ):ℝ) ≤ 1/(H:ℝ) := by
    exact one_div_le_one_div_of_le hh (by push_cast; linarith)
  apply (add_le_add h₁ h₂).trans
  rw [← add_div, div_le_div_iff₀ hh (by positivity)]
  linarith

/-- Existence of a bounded dictionary at the required scale. -/
def SmallNet (W : Waves) (H : ℕ) (R : ℝ) : Prop :=
  ∃ D : Finset Word, ∃ ρ, Net W H D ρ ∧ ρ ≤ 1/R ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma SmallNet.products (hn : SmallNet W H R) :
    ∃ D : Finset Word, ∃ ρ, Net (Gram.products W) H D ρ ∧ ρ ≤ 2/R ∧
      Real.log (4 * (D.card:ℝ)) ≤ R := by
  obtain ⟨D,ρ,h,hρ,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := h.products
  refine ⟨E,2*ρ,hn',?_,?_⟩
  · rw [show 2/R = 2*(1/R) by ring]
    exact mul_le_mul_of_nonneg_left hρ (by norm_num)
  · have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
    exact (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard

theorem scale_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hr : 1 ≤ R) (hρ : ρ ≤ 2/R) (hcard : Real.log (4 * (D.card:ℝ)) ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hb₁ : periodMean q (fun y => |b y|) ≤ 2)
    (hb₂ : periodMean q (fun y => (b y)^2) ≤ R) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q) (16/R) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn hh hp hs hq hc hb (by positivity) (scale_row hr hp hm hl)
    (by positivity) (by positivity) ht hb₁ hb₂).mono (scale_price hr hcard hρ le_rfl)

theorem scale_two (hn : SmallNet W H R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q) :
    HasEnvelope (products W) H (fun n => ((gap P n * gap Q n : ℝ):ℂ))
      (modulus P*modulus Q) (16/R) := by
  obtain ⟨_,_,hn',hρ,hcard⟩ := hn.products
  apply scale_envelope hn' hh hr hρ hcard hp hs hm hl (modulus_pos hq)
    (coprime_moduli hp hq hd) (gap_periodic Q) (pm_gap_abs hq hs')
  exact (pm_gap_sq hq hs').trans (by rwa [one_div])

/-- The harmonic off-diagonal entry, with only size and dictionary inputs. -/
theorem off_diagonal {X : ℝ} (hn : SmallNet W (3*H) R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*H:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q)
    (hqX : ((modulus P*modulus Q:ℕ):ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X) :
    OffDiagonal W X H P Q (49152/R) := by
  intro a b ha _ h₁ h₂
  have hx := scale_two hn (by positivity) hr hp hs hm hl hq hs' hm' hd
  have hb := hx.aligned hh (Nat.mul_pos (modulus_pos hp) (modulus_pos hq))
    hqX hX (product_window ha b) (product_aligned h₁ h₂)
  exact hb.trans_eq (by ring)

end Chowla.Gram
end
end

-- Chowla.Gram.Four
/-! # Two-band removal on the harmonic ladder

For the large-prime regime the hypotheses only involve net sizes, the
reciprocal masses, the periods and lower bounds on the block length and
the primes. No correlation hypotheses on the arithmetic function enter.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f : Word} {X Y ε R : ℝ} {h k : ℕ}

/-- Common prime and period bounds for the two levels. -/
structure Large (s : Finset ι) (P : ι → Finset ℕ)
    (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, (mass (P i))⁻¹ ≤ R
  period : ∀ i ∈ s, (modulus (P i):ℝ)^2 ≤ min X Y / 32
  lower : ∀ i ∈ s, ∀ p ∈ P i, max h k ≤ p

/-- Geometric conditions and the two covering-number estimates. -/
structure Windows (W : Waves) (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3*R^9 ≤ min (h:ℝ) k
  center : 64*(h:ℝ) ≤ X
  center' : 64*(k:ℝ) ≤ Y
  net : SmallNet W (3*h) R
  net' : SmallNet W (3*k) R

lemma pair_size {a b c : ℝ} (ha : a^2 ≤ c) (hb : b^2 ≤ c) : a*b ≤ c := by
  linarith only [ha,hb,sq_nonneg (a-b)]

private lemma large_off (hp : Bands s P w) (hl : Large s P X Y h k R)
    {H : ℕ} {Z : ℝ} (hh : 0 < H) (hr : 1 ≤ R) (hH : 3*R^9 ≤ H)
    (hH' : H ≤ max h k) (hz : 64*(H:ℝ) ≤ Z) (hz' : min X Y ≤ Z)
    (hn : SmallNet W (3*H) R) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Z H (P i) (P j) (49152/R) := by
  intro i hi j hj hne
  refine off_diagonal hn hh hr (hp.prime i hi) (hp.nonempty i hi) (hl.reciprocal i hi)
    (scale_large hr hH fun p hm => hH'.trans (hl.lower i hi p hm))
    (hp.prime j hj) (hp.nonempty j hj) (hl.reciprocal j hj) (hp.disjoint hi hj hne) ?_ hz
  rw [Nat.cast_mul]
  exact (pair_size (hl.period i hi) (hl.period j hj)).trans
    (div_le_div_of_nonneg_right hz' (by norm_num))

/-- The simultaneous removal theorem, with explicit constants. -/
theorem four (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w) (hc : Windows W X Y h k R)
    (hl : Large s P X Y h k R) (hl' : Large s Q X Y h k R)
    (hb : 4 * (100 * (768 + 49152/R * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε := by
  have hr := hc.scale
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc.length
  have hh : 0 < h := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 3*R^9) h₁)
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 3*R^9) h₂)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hc.center
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hc.center'
  exact four_of_offdiag hw (by positivity) he hx hh hy hk hf hp hq
    (large_off hp hl hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hq hl' hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hp hl hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    (large_off hq hl' hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    hb

end Chowla.Gram
end
end

-- Chowla.Gram.LawWeight
/-! # The outer mark in the ordinary-law problem

It uses an unweighted average of prime kernels, not the reciprocal-mass
normalization used in the auxiliary bands. Its first moment is exactly
one, and its diagonal variance costs at most twice the lower endpoint
divided by the number of primes.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped BigOperators ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg mem_primes)

variable {H p q : ℕ}

def oldPeriod (H : ℕ) := modulus (primes H)

def oldBound (H : ℕ) : ℝ := 1 + 2*(H:ℝ)/(primes H).card

lemma old_prime (H p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

lemma old_pos (H : ℕ) : 0 < oldPeriod H := modulus_pos (old_prime H)

lemma old_periodic (H : ℕ) : Periodic (markMean H 0) (oldPeriod H) := by
  intro z
  simp only [markMean,expect_eq_sum_div_card]
  congr 1
  exact sum_congr rfl fun p h => by simp [Erase.mark, oldPeriod, ← Nat.dvd_add_iff_left (dvd_modulus h)]

lemma mark_as_hit (p z : ℕ) : Erase.mark p z = p * hit p z := by
  simp only [Erase.mark,hit]
  split <;> simp

lemma pm_kernel (hp : 0 < p) : periodMean p (Erase.mark p) = 1 := by
  have he : Erase.mark p = fun z => p * hit p z := funext (mark_as_hit p)
  rw [he,pm_mul,pm_hit hp,mul_one_div,div_self (by positivity)]

lemma kernel_periodic (p : ℕ) : Periodic (Erase.mark p) p := by
  intro n
  simp [Erase.mark]

lemma old_mean (hs : (primes H).Nonempty) : periodMean (oldPeriod H) (markMean H 0) = 1 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have hh (p : ℕ) (h : p ∈ primes H) : periodMean (oldPeriod H) (Erase.mark p) = 1 :=
    (pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p)).trans
      (pm_kernel (old_prime H p h).pos)
  have he : markMean H 0 = fun z => (∑ p ∈ primes H, Erase.mark p z) *
      ((primes H).card:ℝ)⁻¹ := by
    funext z
    simp only [markMean,expect_eq_sum_div_card,div_eq_mul_inv]
  rw [he,pm_mul',pm_sum _ _ Erase.mark, sum_congr rfl hh, sum_const, nsmul_eq_mul,
    mul_one, mul_inv_cancel₀ (by positivity)]

private lemma old_pair (h : p ∈ primes H) (k : q ∈ primes H) :
    periodMean (oldPeriod H) (fun z => Erase.mark p z * Erase.mark q z) ≤
      1 + (if p = q then 2*(H:ℝ) else 0) := by
  have hp := old_prime H p h
  have hq := old_prime H q k
  by_cases he : p = q
  · subst q
    have heq : (fun z => Erase.mark p z * Erase.mark p z) =
        fun z => (p:ℝ) * Erase.mark p z := by
      funext z
      simp only [Erase.mark]
      split <;> simp
    rw [heq,pm_mul,pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p),
      pm_kernel hp.pos,ite_eq_left rfl]
    have he : (p:ℝ) < 2*H := by exact_mod_cast (mem_primes.mp h).1.2
    linarith
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => Erase.mark p z * Erase.mark q z) (p*q) := by
      intro z
      simp only [Erase.mark, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    rw [pm_multiple (old_pos H) hd hh, pm_independent hp.pos hq.pos hc
      (kernel_periodic p) (kernel_periodic q), pm_kernel hp.pos, pm_kernel hq.pos,
      ite_eq_right he,add_zero,one_mul]

lemma old_second (hs : (primes H).Nonempty) :
    periodMean (oldPeriod H) (fun z => markMean H 0 z ^ 2) ≤ oldBound H := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have he (z : ℕ) : markMean H 0 z ^ 2 =
      (∑ p ∈ primes H, ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z) *
        (((primes H).card:ℝ)⁻¹)^2 := by
    rw [markMean,expect_eq_sum_div_card, div_eq_mul_inv, mul_pow,sq (∑ _ ∈ _, _),sum_mul_sum]
  simp_rw [he]
  rw [pm_mul',pm_sum _ _ (fun p z => ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z)]
  calc
    _ ≤ (∑ p ∈ primes H, ∑ q ∈ primes H, ((1:ℝ) +
        (if p = q then 2*(H:ℝ) else 0))) * (((primes H).card:ℝ)⁻¹)^2 := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum _ _ (fun q z => Erase.mark p z * Erase.mark q z)]
      exact sum_le_sum fun q k => old_pair h k
    _ = (((primes H).card:ℝ)^2 + (primes H).card * (2*(H:ℝ))) *
        (((primes H).card:ℝ)⁻¹)^2 := by
      simp only [sum_add_distrib]
      congr 2
      · simp [sq]
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by unfold oldBound; field_simp

lemma old_harmonic {S : Finset ℕ} (hw : Window S 256) (hs : (primes H).Nonempty) :
    ∑ n ∈ S, markMean H 0 n / (n:ℝ) ≤ 9 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have h (p : ℕ) (hp : p ∈ primes H) :
      ∑ n ∈ S, Erase.mark p n / (n:ℝ) ≤ 9 := by
    have hpp := (old_prime H p hp).pos
    have hh := Ladder.window_multiples (j := 8) hw hpp
    have he : (∑ n ∈ S, Erase.mark p n / (n:ℝ)) =
        (p:ℝ) * ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [mark_as_hit,hit,mul_div_assoc]
    rw [he]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    norm_num
  have he (n : ℕ) : markMean H 0 n / (n:ℝ) =
      (∑ p ∈ primes H, Erase.mark p n / (n:ℝ)) / (primes H).card := by
    rw [markMean,expect_eq_sum_div_card,div_right_comm,sum_div]
  simp_rw [he]
  rw [← sum_div,sum_comm,div_le_iff₀ (by positivity)]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end Chowla.Gram
end
end

-- Chowla.Gram.WeightedProduct
/-! # Weighted off-diagonal estimates on the shorter-prime scale

The old mark can stay in the Gram pairing. Its second moment is used
only for clipping. Keep the covering mesh separate from the entropy
parameter so the mesh may improve arbitrarily slowly.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h : ℕ} {P Q : Finset ℕ} {R ρ r : ℝ} {W : Waves} {d : ℕ}

/-- Product of the second centered mark and the old weight. -/
def oldGap (H : ℕ) (Q : Finset ℕ) (z : ℕ) := gap Q z * markMean H 0 z

lemma oldGap_periodic (H : ℕ) (Q : Finset ℕ) :
    Periodic (oldGap H Q) (modulus Q * oldPeriod H) := by
  have h₁ : Periodic (gap Q) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic Q).nsmul (oldPeriod H)
  have h₂ : Periodic (markMean H 0) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus Q)
  exact fun z => congrArg₂ (· * ·) (h₁ z) (h₂ z)

lemma oldGap_abs (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => |oldGap H Q y|) ≤ 2 := by
  have he : (fun y => |oldGap H Q y|) = (fun y => |gap Q y| * markMean H 0 y) := by
    funext y
    rw [oldGap,abs_mul,abs_of_nonneg (markMean_nonneg H 0 _)]
  have hf : Periodic (fun y => |gap Q y|) (modulus Q) :=
    fun y => congrArg abs (gap_periodic Q y)
  rw [he,pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H),old_mean hH,mul_one]
  exact pm_gap_abs hq hs

lemma oldGap_sq (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => (oldGap H Q y)^2) ≤
      oldBound H / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  have hg : Periodic (fun y => markMean H 0 y ^ 2) (oldPeriod H) :=
    fun y => congrArg (· ^ 2) (old_periodic H y)
  simp only [oldGap,mul_pow]
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf hg]
  exact (mul_le_mul (pm_gap_sq hq hs) (old_second hH)
    (pm_nonneg fun _ => sq_nonneg _) (by have := mass_pos hq hs; positivity)).trans_eq (by ring)

/-- Weighted diagonal, using the old mark just once. -/
lemma oldGap_diagonal (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => gap Q y ^ 2 * markMean H 0 y) ≤
      1 / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H), old_mean hH, mul_one]
  exact pm_gap_sq hq hs

/-- The mesh may be fixed first and R subsequently taken as large as needed. -/
def LooseNet (W : Waves) (h : ℕ) (R ρ : ℝ) : Prop :=
  ∃ D : Finset Word, Net W h D ρ ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma loose_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R) :
    blockPrice d (1/R^8) (2*ρ) (R^2) (R^2) 2 R ≤ 8/R + 8*ρ := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2*ρ*2 + R/R^2) := by gcongr
    _ = 4/R + 4/R^2 + 8*ρ := by field_simp; ring
    _ ≤ 8/R + 8*ρ := by
      gcongr
      field_simp
      linarith

lemma old_mass_le (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hm : oldBound H / mass Q ≤ R) : (mass Q)⁻¹ ≤ R := by
  have hh : 1 ≤ oldBound H := le_add_of_nonneg_right (by positivity)
  rw [← one_div]
  exact (div_le_div_of_nonneg_right hh (mass_pos hq hs).le).trans hm

theorem weighted_envelope (hn : LooseNet W h R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(h:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H)) :
    HasEnvelope (products W) h (fun n => ((gap P n * oldGap H Q n:ℝ):ℂ))
      (modulus P * (modulus Q * oldPeriod H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := hD.products
  have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn' hh hp hs (Nat.mul_pos (modulus_pos hq) (old_pos H))
    ((coprime_moduli hp hq hd).mul_right (coprime_moduli hp (old_prime H) hd₁))
    (oldGap_periodic H Q) (by positivity) (scale_row hr hp (old_mass_le hp hs hm) hl)
    (by positivity) (by positivity) ht (oldGap_abs hq hs' hH hd₂)
    ((oldGap_sq hq hs' hH hd₂).trans hm')).mono (loose_price hr hc)

end Chowla.Gram
end
end

-- Chowla.Ladder.Scale
/-! # The polynomial scale for simultaneous removal -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def scale (H : ℕ) := (H:ℝ)^(1/10:ℝ)
def left (H : ℕ) := (H:ℝ)^(29/400:ℝ)
def right (H : ℕ) := (H:ℝ)^(19/240:ℝ)
def indices (H : ℕ) := Finset.Ioc ⌊left H⌋₊ ⌊right H⌋₊

variable {a b c d : ℝ} {H k ℓ : ℕ}

theorem smaller_power (d : ℝ) (h : a < b) :
    ∀ᶠ H : ℕ in atTop, d * (H:ℝ)^a ≤ (H:ℝ)^b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop d] with H hh hH
  change d ≤ (H:ℝ)^(b-a) at hH
  simpa only [← Real.rpow_add (show (0:ℝ) < H by positivity),sub_add_cancel] using
    mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (H:ℝ)^a)

theorem log_smaller (d : ℝ) (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ H : ℕ in atTop, d * Real.log H ≤ (H:ℝ)^a := by
  have ho := (isLittleO_log_rpow_atTop ha).def (inv_pos.mpr hd)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho] with H hH h
  have h₀ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  rw [Real.norm_of_nonneg (Real.log_nonneg h₀), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ hd] at h
  linarith

theorem mem_indices (hk : k ∈ indices H) : Index H k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hk
  exact ⟨((Nat.floor_lt (by unfold left; positivity : 0 ≤ left H)).mp hl).le,
    (Nat.le_floor_iff (by unfold right; positivity : 0 ≤ right H)).mp hu⟩

theorem widths {H : ℕ} (h : 0 < H) : left H ≤ right H ∧ right H ≤ scale H ∧ scale H ≤ H := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast h
  unfold left right scale
  exact ⟨Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    by simpa using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1/10:ℝ) ≤ 1)⟩

/-- Bare scale inequalities used in the proof of the four selections. -/
structure Room (H : ℕ) : Prop where
  pos : 0 < H
  log : 300 ≤ Real.log H
  loglog : 1 ≤ R H
  third : 1 ≤ triple H
  gap : 16 * (3+Real.log H+3*(H:ℝ)^(1/15:ℝ)) ≤ left H
  exponent : 64 * right H * Real.log H ≤ scale H
  budget : 1000000000000 * (R H)^3 ≤ Real.log H
  fit : 3*(scale H)^9 ≤ (H:ℝ)

theorem room_eventually : ∀ᶠ H : ℕ in atTop, Room H := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hR : Tendsto (fun H : ℕ => R H) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hfit := smaller_power 3 (by norm_num : (1/10:ℝ)*(9:ℕ) < 1)
  have hex := log_smaller 64 (by norm_num) (by norm_num : (0:ℝ) < 1/10 - 19/240)
  have hgap := smaller_power 100 (by norm_num : (1/15:ℝ) < 29/400)
  have hb := (Real.tendsto_exp_div_pow_atTop 3).comp hR
  filter_upwards [eventually_gt_atTop 0,hlog.eventually_ge_atTop 300,
    hR.eventually_ge_atTop 1,triple_tendsto.eventually_ge_atTop 1,
    log_smaller 100 (by norm_num) (by norm_num : (0:ℝ) < 29/400), hgap, hex,
    hb.eventually_ge_atTop 1000000000000, hfit] with H h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change 300 ≤ Real.log (H:ℝ) at h₁
  change 1 ≤ R H at h₂
  refine ⟨h₀,h₁,h₂,h₃,?_,?_,?_,?_⟩
  · unfold left
    linarith
  · have he := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ (H:ℝ)^(19/240:ℝ))
    rw [← Real.rpow_add (by positivity),sub_add_cancel] at he
    unfold right scale
    linarith
  · change 1000000000000 ≤ Real.exp (R H) / (R H)^3 at h₇
    rw [le_div_iff₀ (by positivity)] at h₇
    have ht : Real.exp (R H) = Real.log H := Real.exp_log (by linarith)
    linarith
  · simpa only [Real.rpow_mul_natCast (Nat.cast_nonneg H),Real.rpow_one,scale] using h₈

theorem Room.log_le (r : Room H) : Real.log H ≤ scale H := by
  have hh := r.pos
  have hr : 1 ≤ right H :=
    Real.one_le_rpow (by exact_mod_cast hh) (by norm_num)
  nlinarith only [r.exponent,hr,r.log]

theorem Room.loglog_le (r : Room H) : R H ≤ Real.log H :=
  Real.log_le_self (by linarith [r.log])

theorem Room.loglog_cube (r : Room H) : (R H)^2 ≤ (R H)^3 :=
  pow_le_pow_right₀ r.loglog (by decide)

theorem Room.scale_one (r : Room H) : 1 ≤ scale H :=
  (show 1 ≤ Real.log H by linarith [r.log]).trans r.log_le

theorem Room.threshold_control (r : Room H) (hc : c ≤ 1) :
    1 / R H ≤ width (threshold c H) ∧ 1 / R H ≤ goal (threshold c H) := by
  have ht : 0 < triple H := by linarith [r.third]
  have hr : 0 < R H := by linarith [r.loglog]
  have he : Real.exp (triple H) = R H := Real.exp_log hr
  have ht' : triple H ≤ R H := Real.log_le_self hr.le
  constructor
  · rw [width,threshold,Real.rpow_neg ht.le,inv_pow,← Real.rpow_mul_natCast ht.le,
      one_div]
    have hsmall : (triple H) ^ (c/100 * (4:ℕ)) ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third
        (show c/100 * (4:ℕ) ≤ 1 by push_cast; linarith)
    exact inv_anti₀ (by positivity) (hsmall.trans ht')
  · rw [goal,threshold_z c ht,← he,one_div,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third hc
    linarith

theorem Room.index_room (r : Room H) (hi : Index H k) (g : Gap H ℓ) :
    16*(3 + Real.log H + (ℓ:ℝ)) ≤ (k:ℝ) := by
  linarith [r.gap,g.bounds.2,show left H ≤ (k:ℝ) from hi.1]

theorem Room.growth (r : Room H) (hi : Index H k) (g : Gap H ℓ)
    {j : ℕ} (hj : k-ℓ ≤ j) :
    (2^ℓ*H:ℕ) ≤ 2^j ∧ 100 * Real.log H ≤ Real.log ((2:ℝ)^j)^2 := by
  have hi' := r.index_room hi g
  have h₁ : (k:ℝ) ≤ j + (ℓ:ℝ) := by exact_mod_cast (by omega : k ≤ j + ℓ)
  have hlog : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have target : 8*(3+Real.log H)+7*(ℓ:ℝ) ≤ Real.log ((2:ℝ)^j) := by
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)]
  constructor
  · have hh := r.pos
    have h₂ := (Real.log_le_log_iff (by positivity : 0 < (2:ℝ)^ℓ*H)
      (by positivity : 0 < (2:ℝ)^j)).mp (by
        rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
        have hb : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hb,r.log,
          Nat.cast_nonneg (α := ℝ) ℓ])
    exact_mod_cast h₂
  · have ht : 8*Real.log H ≤ Real.log ((2:ℝ)^j) := by
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    nlinarith [r.log]

end Chowla.Ladder
end
end

-- Chowla.Forbidden.Window
/-! # Cofactor windows and denominator clearing -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {Q R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

/-- The denominator is common to all coefficients on this window. Error
is measured after clearing it. -/
def Approx (d : ℕ) (F : ℝ → ℝ) (c R K : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
    ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D t| ≤ K

/-- The cofactor radius R/Q contains the full pullback of the original
interval under t ↦ p t, since each label p is at least Q. -/
def Cofactor (d : ℕ) (F : ℝ → ℝ) (c R K Q : ℝ) (p : ℕ) : Prop :=
  Approx d (fun t => F (p*t)) (c/p) (R/Q) K

lemma Approx.mono {K' : ℝ} (h : Approx d F c R K) (hle : K ≤ K') :
    Approx d F c R K' := by
  obtain ⟨D,m,hm,hk,h⟩ := h
  exact ⟨D,m,hm,hk.trans hle,fun t ht => (h t ht).trans hle⟩

lemma Approx.on_block {z h : ℕ} (a : Approx d F z h K) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ n ∈ Ico z (z+h), |(m:ℝ)*F n - rightEval d D n| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,fun n hn => hD _ ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)),sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr h₂.le

lemma Cofactor.pullback {p : ℕ} (hQ : 0 < Q) (hp : Q ≤ (p:ℝ))
    (a : Cofactor d F c R K Q p) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,?_⟩
  intro t ht
  have hp' := hQ.trans_le hp
  have hb : |t / p - c / p| ≤ R / Q := by
    rw [← sub_div,abs_div,abs_of_pos hp']
    exact (div_le_div_of_nonneg_right ht hp'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans ht) hQ hp)
  simpa only [mul_div_cancel₀ _ hp'.ne'] using hD (t/p) hb

/-- Run the forbidden-label test for every form and every admissible
denominator. The denominator can depend on the prime being tested. -/
theorem cofactor_exclusion {ι : Type*} {f : ι → ℝ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, Q ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Q)
    (hQ : 1 ≤ Q) (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι) (hx : ∀ i ∈ A, ¬Approx d (f i) c R K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*(A.card * ⌊K⌋₊) ∧
      ∀ i ∈ A, ∀ p ∈ P, p ∉ bad → ¬Cofactor d (f i) c R K Q p := by
  let S := A ×ˢ Icc 1 ⌊K⌋₊
  let g (a : ι × ℕ) (t : ℝ) := (a.2:ℝ)*f a.1 t
  have he : ∀ a ∈ S, ∀ D : ℕ → ℤ,
      ¬∀ t : ℝ, |t-c| ≤ R → |g a t - rightEval d D t| ≤ K := by
    intro a ha D hD
    obtain ⟨hi,hm⟩ := mem_product.mp ha
    obtain ⟨hm',hk⟩ := mem_Icc.mp hm
    exact hx a.1 hi ⟨D,a.2,hm',(Nat.le_floor_iff hK).mp hk,hD⟩
  obtain ⟨B,hB,hb⟩ := finite_one hp (fun p hp' => (hu p hp').2) (by linarith) hr S he
  refine ⟨B,by simpa only [S,card_product,Nat.card_Icc, Nat.add_sub_cancel] using hB,?_⟩
  intro i hi p hp' hpb hc
  obtain ⟨D,m,hm,hk,hD⟩ := hc.pullback (zero_lt_one.trans_le hQ) (hu p hp').1
  have hs : (i,m) ∈ S :=
    mem_product.mpr ⟨hi,mem_Icc.mpr ⟨hm,(Nat.le_floor_iff hK).mpr hk⟩⟩
  exact hb (i,m) hs p hp' hpb D hD

end Chowla.Forbidden
end
end
