import Mathlib
import Conjectures.Erdos.P436.C05Paths
import Conjectures.Erdos.P436.C08Direct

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

-- Chowla.Sieve.Fejer
/-! # Detecting a cluster of polynomial values by one positive frequency

The square of the finite character sum pays only a single diagonal.
All constants are explicit and no trigonometric approximation is
needed. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

variable {j P D K : ℕ} {α η : ℝ}

/-- Real number within η of an integer. -/
def Near (η x : ℝ) : Prop := ∃ a : ℤ, |x - a| ≤ η

lemma near_iff (η x : ℝ) : Near η x ↔ ‖(x : UnitAddCircle)‖ ≤ η := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun ⟨a, ha⟩ => (round_le x a).trans ha, fun h => ⟨round x, h⟩⟩

private lemma large_real {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1)
    {k : ℕ} (hk : k < K) : 1/2 ≤ (ePhase (k*x)).re := by
  have hx' := (near_iff _ _).mp hx
  have hη : 0 ≤ η := (norm_nonneg _).trans hx'
  have hchar : ‖ePhase (k*x)-1‖ ≤ 1/2 := by
    have he : (((k:ℝ)*x:ℝ) : UnitAddCircle) = k • (x : UnitAddCircle) := by
      simpa only [nsmul_eq_mul] using
        (AddCircle.coe_nsmul (p := (1:ℝ)) (n := k) (x := x))
    apply (CircleFourier.norm_character_sub_one_le _).trans
    rw [he]
    have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
    have hu : ‖k • (x : UnitAddCircle)‖ ≤ K * η :=
      norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr hk.le) hx' (norm_nonneg _)
        (Nat.cast_nonneg _))
    exact (mul_le_mul hpi hu (norm_nonneg _) (by norm_num)).trans (by linarith only [h])
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hchar)).1
  simp only [Complex.sub_re, Complex.one_re] at hl
  linarith

def harmonicSum (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) : ℂ :=
  ∑ n ∈ range N, (W n : ℂ) * ePhase (a * (n:ℝ)^j)

private lemma harmonicSum_neg (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) :
    harmonicSum W N j (-a) = star (harmonicSum W N j a) := by
  unfold harmonicSum
  rw [star_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [neg_mul, ← zero_sub, ePhase_sub, ePhase_zero, one_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

def shortKernel (K : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range K, ePhase (k*x)

lemma shortKernel_large {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1) :
    (K:ℝ)^2/4 ≤ ‖shortKernel K x‖^2 := by
  have hr : (K:ℝ)/2 ≤ ‖shortKernel K x‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [shortKernel, Complex.re_sum]
    calc
      _ = ∑ _k ∈ range K, (1:ℝ)/2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun k hk => large_real hx h (mem_range.mp hk)
  nlinarith only [pow_le_pow_left₀ (by positivity) hr 2]

/-- Expansion of the nonnegative weighted kernel into pair correlations. -/
theorem shortKernel_energy (W : ℕ → ℝ) (N j K : ℕ) (α : ℝ) :
    ∑ n ∈ range N, W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 =
      ∑ k ∈ range K, ∑ l ∈ range K, (harmonicSum W N j (((k:ℝ)-l)*α)).re := by
  have h (n : ℕ) :
      W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 =
        ∑ k ∈ range K, ∑ l ∈ range K, ((W n : ℂ) *
          ePhase ((((k:ℝ)-l)*α)*(n:ℝ)^j)).re := by
    have hsq (z : ℂ) : (‖z‖^2:ℝ) = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, ← Complex.re_ofReal_mul, shortKernel, star_sum, sum_mul]
    simp only [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [show (((k:ℝ)-l)*α)*(n:ℝ)^j =
      (k:ℝ)*(α*(n:ℝ)^j) - (l:ℝ)*(α*(n:ℝ)^j) by ring, ePhase_sub]
  simp only [h, harmonicSum, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma pair_bound {N : ℕ} {W : ℕ → ℝ}
    (hW : ∑ n ∈ range N, W n ≤ 3*P)
    (hpair : ∀ m : ℕ, 0 < m → m < K →
      8 * D * ‖harmonicSum W N j (m * α)‖ ≤ (P:ℝ))
    (k : ℕ) (hk : k < K) (l : ℕ) (hl : l < K) :
    8 * D * (harmonicSum W N j (((k:ℝ)-l)*α)).re ≤
      (if k=l then 24*D*(P:ℝ) else 0) + P := by
  by_cases he : k = l
  · subst l
    simp only [sub_self, zero_mul, harmonicSum, ePhase_zero, mul_one, Complex.re_sum,
      Complex.ofReal_re, ite_true]
    linarith only [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg D : (0:ℝ) ≤ D),
      Nat.cast_nonneg (α := ℝ) P]
  rw [ite_eq_right he, zero_add]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : (0:ℝ) ≤ 8*D)).trans
  rcases lt_or_gt_of_ne he with h | h
  · rw [show ((k:ℝ)-l)*α = -(((l-k:ℕ):ℝ)*α) by rw [Nat.cast_sub h.le]; ring,
      harmonicSum_neg, norm_star]
    exact hpair (l-k) (by omega) (by omega)
  · rw [← Nat.cast_sub h.le]
    exact hpair (k-l) (by omega) (by omega)

/-- A positive frequency with large weighted sum. -/
theorem harmonic_witness {N : ℕ} (hP : 0 < P) (hD : 0 < D)
    {W : ℕ → ℝ} (hw : ∀ n, 0 ≤ W n) (hW : ∑ n ∈ range N, W n ≤ 3*P)
    (S : Finset ℕ) (hS : S ⊆ range N) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hj : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32*D ∧ (P:ℝ) ≤ 8 * D * ‖harmonicSum W N j (k * α)‖ := by
  let K := 32 * D
  have hk : 16 * (K:ℝ) * η ≤ 1 := by unfold K; push_cast; linarith only [hη]
  have hlarge : 2 * (K:ℝ)^2 * P ≤ 8 * D *
      ∑ n ∈ range N, W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 := by
    calc
      _ ≤ 2 * (K:ℝ)^2 * (D * ∑ n ∈ S, W n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 8 * D * ∑ n ∈ S, W n * ((K:ℝ)^2/4) := by rw [← sum_mul]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (shortKernel_large (hj n hn) hk) (hw n)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
  by_contra! h
  rw [shortKernel_energy] at hlarge
  simp only [mul_sum] at hlarge
  have hsmall (k : ℕ) (hk : k ∈ range K) :
      (∑ l ∈ range K, 8 * D * (harmonicSum W N j (((k:ℝ)-l)*α)).re) ≤
      24 * D * (P:ℝ) + K * P := by
    refine (sum_le_sum fun l hl => pair_bound hW (fun m hm hm' => (h m hm hm').le)
      k (mem_range.mp hk) l (mem_range.mp hl)).trans ?_
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hk, sum_const, card_range, nsmul_eq_mul]
  have hh := hlarge.trans (sum_le_sum hsmall)
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  unfold K at hh
  push_cast at hh
  linarith only [hh, show 0 < (D:ℝ)^2 * P by positivity]

end Chowla.Sieve
end
end

-- Chowla.LinearForms.Integer
/-! # Transport from integral windows to prime fields

The centered representatives agree with every specified integer argument.
Pair sums lift on the two windows, so both interval norms retain their
intrinsic integer normalization.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- The centered integer representative of a residue class. -/
def Centered (q : ℕ) (x : ℤ) : Prop := x * 2 ∈ Set.Ioc (-(q : ℤ)) q

/-- Conditions ensuring the centered representatives and the Gowers cubes
    on the window are the same before and after reduction modulo q. -/
structure Fits (q : ℕ) (Q : Finset ℤ) : Prop where
  centered : ∀ x ∈ Q, Centered q x
  reflects : ReflectsPairSums (Int.castAddHom (ZMod q)) (Q : Set ℤ)

variable {q : ℕ} {Q : Finset ℤ}

theorem centered_of_small {x : ℤ} (hx : 2 * |x| < (q : ℤ)) : Centered q x := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  exact ⟨by omega, by omega⟩

theorem fits_of_small (h : ∀ x ∈ Q, 4 * |x| < (q : ℤ)) : Fits q Q := by
  constructor
  · intro x hx
    apply centered_of_small
    have := h x hx
    omega
  · intro a ha b hb c hc d hd he
    have heq : ((a + b : ℤ) : ZMod q) = ((c + d : ℤ) : ZMod q) := by
      rw [Int.cast_add, Int.cast_add]
      exact he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
    have hbnd (x : ℤ) (hx : x ∈ Q) : - (q : ℤ) < 4 * x ∧ 4 * x < (q : ℤ) := by
      have := h x hx
      have := le_abs_self x
      have := neg_le_abs x
      omega
    have := hbnd a ha
    have := hbnd b hb
    have := hbnd c hc
    have := hbnd d hd
    have he₀ := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega

variable [NeZero q]

theorem Centered.val {x : ℤ} (h : Centered q x) : (x : ZMod q).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h⟩

namespace Fits

theorem lift_value (h : Fits q Q) {x : ℤ} (hx : x ∈ Q) :
    (Int.castAddHom (ZMod q) x).valMinAbs = x :=
  (h.centered x hx).val

theorem mem_lift (h : Fits q Q) {u : ZMod q} (hu : u ∈ Q.image (Int.castAddHom (ZMod q))) :
    u.valMinAbs ∈ Q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [h.lift_value hx]
  exact hx

theorem restrict_lift (h : Fits q Q) (f : ℤ → ℂ) :
    restrictTo (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      imageExtension (Int.castAddHom (ZMod q)) Q f := by
  funext u
  by_cases hu : u ∈ Q.image (Int.castAddHom (ZMod q))
  · rw [restrictTo, ite_eq_left hu]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [h.lift_value hx, imageExtension_apply h.reflects.injOn f hx]
  · rw [restrictTo, ite_eq_right hu]
    exact (imageExtension_eq_zero f (by
      rintro ⟨x, hx, rfl⟩
      exact hu (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).symm

theorem norm_lift (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    restrictedGowersNorm s (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      finiteSupportGowersNorm s Q f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  unfold restrictedGowersNorm
  rw [h.restrict_lift f, restrictTo_imageExtension]

theorem gowersNorm_le (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    gowersNorm s (imageExtension (Int.castAddHom (ZMod q)) Q f) ≤
      finiteSupportGowersNorm s Q f := by
  rw [← h.restrict_lift, ← h.norm_lift hs]
  exact gowersNorm_le_restricted hs _ _

theorem phase_lift (h : Fits q Q) {θ : ℤ → ℂ} (hθ : IsFreimanPhase Q θ) :
    IsFreimanPhase (Q.image (Int.castAddHom (ZMod q))) (fun u => θ u.valMinAbs) := by
  refine ⟨fun _ hu => hθ.unit _ (h.mem_lift hu), ?_⟩
  intro t x y hx hxt hy hyt
  have he : x.valMinAbs + (y + t).valMinAbs = y.valMinAbs + (x + t).valMinAbs := by
    apply h.reflects _ (h.mem_lift hx) _ (h.mem_lift hyt) _ (h.mem_lift hy) _ (h.mem_lift hxt)
    simp only [Int.coe_castAddHom, ZMod.coe_valMinAbs]
    abel
  let d := (x + t).valMinAbs - x.valMinAbs
  have hdx : x.valMinAbs + d = (x + t).valMinAbs := by unfold d; omega
  have hdy : y.valMinAbs + d = (y + t).valMinAbs := by unfold d; omega
  have hi := hθ.parallel d x.valMinAbs y.valMinAbs (h.mem_lift hx)
    (hdx.symm ▸ h.mem_lift hxt) (h.mem_lift hy) (hdy.symm ▸ h.mem_lift hyt)
  simpa only [hdx, hdy] using hi

end Fits

end Chowla.LinearForms
end

-- Chowla.Sieve.Window
/-! # A prime-weighted sample on an integer window

Starting positions are normalized on range P and the comparison word
uses the intrinsic integer cube norm on [0,P). The other arguments are
nonnegative and only need to be smaller than the field characteristic.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve
variable {N P s R k : ℕ}

def starts (P : ℕ) : Finset ℤ := Ico 0 (P : ℤ)

def startWord (N P : ℕ) (f : ℕ → ℂ) : ZMod N → ℂ :=
  imageExtension (Int.castAddHom (ZMod N)) (starts P) (fun x => f x.toNat)

lemma fits_starts (hN : 4 * P < N) : Fits N (starts P) := by
  refine fits_of_small fun x hx => ?_
  obtain ⟨hl, hr⟩ := mem_Ico.mp hx
  rw [abs_of_nonneg hl]
  omega

lemma startWord_bound [NeZero N] (hT : Fits N (starts P))
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : ZMod N) :
    ‖startWord N P f z‖ ≤ 1 := by
  unfold startWord
  rw [← hT.restrict_lift, restrictTo]
  split
  · exact hf _
  · simp

lemma startWord_mean [NeZero N] (f : ℕ → ℂ) (g : ZMod N → ℂ) :
    (𝔼 z, startWord N P f z * g z) = ((P : ℂ) / N) *
      (𝔼 v ∈ range P, f v * g v) := by
  have he : (∑ z, startWord N P f z * g z) =
      ∑ x ∈ starts P, f x.toNat * g (x : ZMod N) := by
    simp only [startWord, imageExtension, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (x : ZMod N) (mem_univ _)]
    · simp [Int.coe_castAddHom]
    · intro y _ hy
      simp [Int.coe_castAddHom, Ne.symm hy]
  have he' : (∑ x ∈ starts P, f x.toNat * g (x : ZMod N)) =
      ∑ v ∈ range P, f v * g v := by
    refine sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, h⟩ := mem_Ico.mp hx
      rw [mem_range]
      omega
    · intro x hx y hy heq
      have := (mem_Ico.mp hx).1
      have := (mem_Ico.mp hy).1
      omega
    · intro v hv
      rw [mem_range] at hv
      exact ⟨(v : ℤ), mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro x hx
      have hl := (mem_Ico.mp hx).1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hl]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he, he', ← card_mul_expect, card_range]
  ring

variable [Fact N.Prime]

/-- The raw comparison retains the exact two normalizing densities. -/
theorem integer_sample_window {M : ℕ} (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((M / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts M) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  let H : Fin (k+1) → ZMod N := Fin.cons 0 fun i => (h i : ZMod N)
  let F : Fin (k+1) → ZMod N → ℂ := Fin.cons (startWord N M f)
    (fun i z => g i z.val)
  have hH (i : Fin k) : H 0 ≠ H i.succ := by
    simpa only [H, Fin.cons_zero, Fin.cons_succ] using (hn i).symm
  have hF (i : Fin (k+1)) (x : ZMod N) : ‖F i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact startWord_bound hT f hf x
    | succ i => exact hg i x.val
  have he (p : ℕ) (hp : p ∈ S) :
      progression H F p = (M / (N : ℂ)) * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i)) := by
    unfold progression
    simp only [Fin.prod_univ_succ, H, F, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
    rw [startWord_mean f (fun z : ZMod N => ∏ i, g i (z + h i * (p : ZMod N)).val)]
    congr 1
    refine expect_congr rfl fun v hv => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm (h i : ZMod N), ← Nat.cast_mul, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (hsup p hp v hv i)]
  have hx : (𝔼 p ∈ S, a p * progression H F p) =
      (M / (N : ℂ)) * (𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))) := by
    rw [mul_expect]
    exact expect_congr rfl fun p hp => by rw [he p hp, mul_left_comm]
  have hb := prime_progression hks hR hP S hS a ha H F hH hF
  rw [hx, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hT.gowersNorm_le (Nat.succ_pos k |>.trans_le hks) (fun x => f x.toNat)) _)
    (loss_pos _ hR).le)

/-- Specialization when the window length coincides with the lower prime scale. -/
theorem integer_sample (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts P))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range P, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((P / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range P,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts P) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) :=
  integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg

end Chowla.Sieve
end
end

-- Chowla.Sieve.Windows
/-! # Integer windows of arbitrary length

The prime scale P and the window length M may be different. Both
normalizations are retained separately for windows in the high rows. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

/-- Cost of changing from the two ambient field densities to a prime
mean and a window mean. -/
theorem normalize_window {p m q ℓ c A B K x y : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : p ≤ K * ℓ * c) (ha : q ≤ A * p) (hb : q ≤ B * m)
    (h : ℓ * (c / q) * ((m / q) * x)^2 ≤ y) :
    x^2 ≤ K * A * B^2 * y := by
  apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
  calc
    _ = q * q^2 * x^2 := by ring
    _ ≤ A * p * (B * m)^2 * x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul ha (pow_le_pow_left₀ hq.le hb 2) (sq_nonneg _) (hq.le.trans ha))
      (sq_nonneg _)
    _ ≤ A * (K * ℓ * c) * (B * m)^2 * x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt hA)
        (sq_nonneg _)) (sq_nonneg _)
    _ = q^3 * (K * A * B^2 * (ℓ * (c / q) * ((m / q) * x)^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

variable {N M P R s k : ℕ} [Fact N.Prime]

/-- The normalized window estimate pays linearly in N/P and
quadratically in N/M. -/
theorem integer_sample_window_bound (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    {A B K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : (P:ℝ) ≤ K * Real.log P * S.card)
    (hNP : (N:ℝ) ≤ A * P) (hNM : (N:ℝ) ≤ B * M) :
    ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i))‖^2 ≤
      K * A * B^2 * (loss s R * (finiteSupportGowersNorm s (starts M)
        (fun x => f x.toNat) + gowersNorm s (fluctuation s R P 0 N (N := N)))) :=
  normalize_window (Nat.cast_pos.mpr (Fact.out : N.Prime).pos) hA hK hcnt hNP hNM
    (integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg)

end Chowla.Sieve
end
end

-- Chowla.Extract.Cubes
/-! # A single distinct pattern from a mean of short Gowers powers

The starting point is summed on a finite interval containing every possible
nonzero summand. Translating the minimum vertex to zero and conjugating the
whole product if necessary preserves its real part. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical

namespace Chowla.Extract
open Chowla.Reverse

variable {s K N L p j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The left margin covers even the largest displacement.
The denominator remains the original word length. -/
def energy (s K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L:ℤ)) N,
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s)) / N

/-- Starting at the minimum vertex gives the original function in the first slot. -/
def pattern (N : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, 𝔼 x ∈ range N,
    B x * ∏ i, conjugationPower (a i) (B ((x:ℤ) + p * (j:ℤ) * h i))

def Supported (N : ℕ) (B : ℤ → ℂ) : Prop :=
  ∀ x : ℤ, x ∉ window N → B x = 0

def cubeTerm (q : Cube s K) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (B (x + (p:ℤ) * j * vertex q ω))

def cubeMean (N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (q : Cube s K) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / N

private theorem norm_pow (hs : 0 < s) (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (K : ℕ) :
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s) =
      (∑ q : Cube s K, (cubeTerm q B p j x).re) / Nat.card (Cube s K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hf : LinearForms.Fits (4*K+1) (window K) := by
    refine LinearForms.fits_of_small ?_
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
    rw [abs_of_nonneg hy₁]
    omega
  rw [finiteSupportGowersNorm_eq_restricted hf.reflects,
    restrictedGowersNorm_imageExtension_pow hf.reflects, supportedCubeSum, Complex.re_sum]
  congr 1
  refine Fintype.sum_congr _ _ fun q => congrArg Complex.re ?_
  unfold mixedCubeProduct cubeTerm
  refine prod_congr rfl fun ω _ => ?_
  rw [vertex, Int.toNat_of_nonneg (mem_Ico.mp (q.property ω)).1]

/-- Expand first, so a single cube can be chosen for every prime and start. -/
theorem energy_expand (hs : 0 < s) (K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) :
    energy s K N L S T B =
      (∑ q : Cube s K, cubeMean N L S T B q) / Nat.card (Cube s K) := by
  have hx (p j : ℕ) :
      (∑ x ∈ Ico (-(L:ℤ)) N, finiteSupportGowersNorm s (window K)
          (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s)) / (N:ℝ) =
        (∑ q : Cube s K, (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / (N:ℝ)) /
          Nat.card (Cube s K) := by
    simp_rw [norm_pow hs]
    rw [← sum_div, sum_comm, ← sum_div, div_right_comm]
  simp only [energy, hx, ← expect_div, expect_sum_comm, cubeMean]

private theorem conj_re (a : ℕ) (z : ℂ) : (conjugationPower a z).re = z.re := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change (star (conjugationPower a z)).re = z.re
    rw [Complex.star_def, Complex.conj_re, ha]

private theorem conj_add (a b : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower b z) = conjugationPower (a+b) z := by
  induction a with
  | zero => simp [conjugationPower]
  | succ a ha =>
    rw [Nat.succ_add]
    exact congrArg star ha

private theorem conj_twice (a : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower a z) = z := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change star (conjugationPower a (star (conjugationPower a z))) = z
    rw [conjugationPower_star, ha, star_star]

private theorem vertex_lt (q : Cube s K) (ω : Fin s → Bool) : vertex q ω < K := by
  have := mem_Ico.mp (q.property ω)
  unfold vertex
  omega

private theorem enumerate_min (hk : k+1 = 2^s) (q : Cube s K) :
    ∃ e : Fin (k+1) ≃ (Fin s → Bool), ∀ ω, vertex q (e 0) ≤ vertex q ω := by
  obtain ⟨ω, _, hw⟩ := exists_min_image univ (vertex q) univ_nonempty
  let f : Fin (k+1) ≃ (Fin s → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [hk])).symm
  refine ⟨f.trans (Equiv.swap (f 0) ω), fun v => ?_⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  exact hw v (mem_univ _)

private def shifts (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  vertex q (e i.succ) - vertex q (e 0)

private def powers (e : Fin (k+1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  booleanWeight (e 0) + booleanWeight (e i.succ)

private theorem translate_term (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (B : ℤ → ℂ) (p j x : ℕ) :
    (cubeTerm q B p j ((x:ℤ) - (p:ℤ)*j*vertex q (e 0))).re =
      (B x * ∏ i, conjugationPower (powers e i)
        (B ((x:ℤ) + (p:ℤ) * j * shifts q e i))).re := by
  unfold cubeTerm
  rw [← e.prod_comp, Fin.prod_univ_succ, sub_add_cancel, ← conj_re (booleanWeight (e 0)),
    map_mul, map_prod, conj_twice]
  refine congrArg Complex.re (congrArg (B x * ·) (prod_congr rfl fun i _ => ?_))
  rw [powers, conj_add, shifts, Nat.cast_sub (he _)]
  congr 2
  ring

private theorem translate_sum (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : p*j*K ≤ L) :
    (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / (N:ℝ) =
      (𝔼 x ∈ range N, B x * ∏ i, conjugationPower (powers e i)
        (B ((x:ℤ) + (p:ℤ) * j * shifts q e i))).re := by
  let d := (p:ℤ) * j * vertex q (e 0)
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : d ≤ L := by
    have := (Nat.mul_le_mul_left (p*j) (vertex_lt q (e 0)).le).trans hL
    unfold d
    exact_mod_cast this
  let u (x : ℕ) := (x:ℤ) - d
  have hu : Set.InjOn u (range N) := by
    intro a _ b _ heq
    unfold u at heq
    omega
  have hsub : (range N).image u ⊆ Ico (-(L:ℤ)) N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hzero (y : ℤ) (_ : y ∈ Ico (-(L:ℤ)) N) (hy : y ∉ (range N).image u) :
      (cubeTerm q B p j y).re = 0 := by
    have hn : y + d ∉ window N := by
      intro hm
      obtain ⟨ha, hb⟩ := mem_Ico.mp hm
      exact hy (mem_image.mpr ⟨(y+d).toNat, mem_range.mpr (by omega),
        by unfold u; omega⟩)
    have hz : cubeTerm q B p j y = 0 := by
      unfold cubeTerm
      apply prod_eq_zero (mem_univ (e 0))
      rw [hB _ hn, map_zero]
    rw [hz, Complex.zero_re]
  rw [← sum_subset hsub hzero, sum_image hu, Complex.re_expect, expect_eq_sum_div_card,
    card_range]
  exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => translate_term q e he B p j x)

theorem pattern_bound (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) : ‖pattern N S T B h a‖ ≤ 1 := by
  unfold pattern
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hS fun p _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hT fun j _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le ⟨0, mem_range.mpr hN⟩ fun x _ => ?_)
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB _)
  exact (prod_le_one₀ (fun i _ => norm_nonneg _)
      (fun i _ => (conjugationPower_norm _ _).trans_le (hB _)))

private theorem cubeMean_pattern (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L) :
    cubeMean N L S T B q = (pattern N S T B (shifts q e) (powers e)).re := by
  rw [cubeMean, pattern, Complex.re_expect]
  refine expect_congr rfl fun p hp => ?_
  rw [Complex.re_expect]
  exact expect_congr rfl fun j hj => translate_sum q e he hB (hL p hp j hj)

/-- The exact diagonal loss. This holds for any two finite nonempty step sets,
without any distribution or primality assumption. -/
theorem extract_pattern (hs : 0 < s) (hK : 0 < K) (hN : 0 < N) (hk : k+1 = 2^s)
    (hS : S.Nonempty) (hT : T.Nonempty) (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Cube s K) <
      energy s K N L S T B) :
    ∃ h a : Fin k → ℕ, Function.Injective h ∧ (∀ i, 0 < h i ∧ h i < K) ∧
      δ < ‖pattern N S T B h a‖ := by
  by_contra! h
  have hc (q : Cube s K) : cubeMean N L S T B q ≤ δ +
      (if ¬ Function.Injective (vertex q) then (1 : ℝ) else 0) := by
    obtain ⟨e, he⟩ := enumerate_min hk q
    rw [cubeMean_pattern q e he hsup hL]
    refine (Complex.re_le_norm _).trans ?_
    by_cases hi : Function.Injective (vertex q)
    · rw [ite_eq_right (not_not.mpr hi), add_zero]
      apply h
      · intro i j hij
        have hi₁ := he (e i.succ)
        have hj₁ := he (e j.succ)
        unfold shifts at hij
        exact Fin.succ_inj.mp (e.injective (hi (by omega)))
      · intro i
        have hn : vertex q (e i.succ) ≠ vertex q (e 0) :=
          fun h => Fin.succ_ne_zero i (e.injective (hi h))
        have hm := he (e i.succ)
        have ht := vertex_lt q (e i.succ)
        unfold shifts
        omega
    · rw [ite_eq_left hi]
      exact (pattern_bound hN hS hT hB _ _).trans (le_add_of_nonneg_left hδ)
  rw [energy_expand hs] at hlarge
  have hp := card_cube_pos s hK
  refine hlarge.not_ge ((div_le_div_of_nonneg_right
    (sum_le_sum (fun q _ => hc q)) hp.le).trans_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, sum_boole, add_div, mul_div_cancel_left₀ _ hp.ne']
  rfl

end Chowla.Extract
end
end

-- Chowla.Extract.Swap
/-! # Exchanging the two steps

Split the integer starts into residue classes of the auxiliary step.
The normalization is exact for the zero-extended word, even when the
last row has fewer than M points. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {M N j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The subsequence in one residue class of the auxiliary step. -/
def row (B : ℤ → ℂ) (j b : ℕ) (v : ℕ) : ℂ := B ((b:ℤ) + j * (v:ℤ))

/-- The prime progression average in the coordinates of a single row. -/
def sample (M : ℕ) (S : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) (j b : ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 v ∈ range M, row B j b v *
    ∏ i, conjugationPower (a i) (row B j b (v + p * h i))

def rowNorm (s M : ℕ) (B : ℤ → ℂ) (j b : ℕ) : ℝ :=
  finiteSupportGowersNorm s (window M) (fun y => B ((b:ℤ) + j * y))

def rows (s M : ℕ) (T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2^s)

/-- Divide by the auxiliary step. Zero extension makes the padding exact. -/
theorem split_starts (hj : 0 < j) (hcover : N ≤ j*M) (F : ℕ → ℂ)
    (hF : ∀ x, N ≤ x → F x = 0) :
    (𝔼 x ∈ range N, F x) =
      ((j:ℂ) * M / N) * (𝔼 b ∈ range j, 𝔼 y ∈ range M, F (b+j*y)) := by
  let r (u : ℕ × ℕ) := u.1 + j*u.2
  have he : (∑ x ∈ range N, F x) = ∑ u ∈ range j ×ˢ range M, F (r u) := by
    rw [sum_subset (range_mono hcover) (fun x _ hx => hF x (not_lt.mp (mt mem_range.mpr hx)))]
    refine sum_nbij' (fun x => (x % j, x/j)) r ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hu := mem_range.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hj),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hj).mpr (by rwa [mul_comm]))⟩
    · rintro ⟨b,y⟩ hu
      obtain ⟨hb,hy⟩ := mem_product.mp hu
      simp only [mem_range] at hb hy
      change b+j*y ∈ range (j*M)
      rw [mem_range]
      have h := Nat.mul_le_mul_left j hy
      rw [Nat.mul_succ] at h
      omega
    · intro x _
      exact Nat.mod_add_div _ _
    · rintro ⟨b,y⟩ hu
      have hb : b < j := mem_range.mp (mem_product.mp hu).1
      change ((b+j*y) % j,(b+j*y)/j) = (b,y)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left b y hj,
        Nat.div_eq_of_lt hb, zero_add]
    · intro x _
      change F x = F (x % j+j*(x/j))
      rw [Nat.mod_add_div]
  rw [expect_eq_sum_div_card, card_range, he, ← card_mul_expect,
    card_product, card_range, card_range, Nat.cast_mul, expect_product, div_mul_eq_mul_div]

/-- The two step averages commute before the prime estimate is made.
The smallest shift is zero, so padding is always legitimate. -/
theorem interchange (hB : Supported N B)
    (hT : ∀ j ∈ T, 0 < j ∧ N ≤ j*M) (S : Finset ℕ) (h a : Fin k → ℕ) :
    pattern N S T B h a =
      𝔼 j ∈ T, ((j:ℂ)*M/N) * (𝔼 b ∈ range j, sample M S B h a j b) := by
  rw [pattern, expect_comm]
  refine expect_congr rfl fun j hj => ?_
  unfold sample
  rw [expect_comm (range j) S, mul_expect]
  refine expect_congr rfl fun p _ => ?_
  let F (x : ℕ) := B x * ∏ i, conjugationPower (a i) (B ((x:ℤ) + p * (j:ℤ) * h i))
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun hx' => by
      have := (mem_Ico.mp hx').2
      omega
    unfold F
    rw [hB x hn, zero_mul]
  rw [split_starts (hT _ hj).1 (hT _ hj).2 F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => expect_congr rfl fun y _ => ?_)
  simp only [F, row, Nat.cast_add, Nat.cast_mul]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  congr 2
  ring

/-- Jensen for the powers of two occurring in the Gowers normalization. -/
theorem power_mean {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (f : ι → ℝ) (s : ℕ) :
    (𝔼 x ∈ A, f x) ^ (2^s) ≤ 𝔼 x ∈ A, f x ^ (2^s) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have h : (𝔼 x ∈ A, f x)^2 ≤ 𝔼 x ∈ A, f x^2 := by
      simpa only [mul_one, one_pow, expect_const hA] using
        expect_mul_sq_le_sq_mul_sq A f (fun _ => (1:ℝ))
    simp_rw [pow_succ' 2 s, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => f x^2))

theorem power_rows (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j) (s M : ℕ) (B : ℤ → ℂ) :
    (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) ^ (2^s) ≤ rows s M T B := by
  refine (power_mean hT _ s).trans (expect_le_expect fun j hj' => ?_)
  exact power_mean ⟨0, mem_range.mpr (hj j hj')⟩ _ s

private theorem complex_mean_sq {ι : Type*} {A : Finset ι} (ha : A.Nonempty) (f : ι → ℂ) :
    ‖𝔼 x ∈ A, f x‖^2 ≤ 𝔼 x ∈ A, ‖f x‖^2 := by
  have hu := power_mean ha (fun x => ‖f x‖) 1
  rw [pow_one] at hu
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (RCLike.norm_expect_le (K := ℂ) (s := A) (f := f)) 2).trans hu

/-- Uniform bound for the mean of the squared prime samples after padding. -/
theorem interchange_sq (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (S : Finset ℕ) (h a : Fin k → ℕ) :
    ‖pattern N S T B h a‖^2 ≤
      9 * (𝔼 j ∈ T, 𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) := by
  rw [interchange (T := T) (M := M) hB (fun j hj₀ => ⟨(hj j hj₀).1, (hj j hj₀).2.1⟩) S h a]
  rw [mul_expect]
  refine (complex_mean_sq hT _).trans (expect_le_expect fun j hj' => ?_)
  have hi := hj _ hj'
  have hc : ‖(j:ℂ)*M/N‖ ≤ 3 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr hN)]
    exact_mod_cast hi.2.2
  rw [norm_mul, mul_pow]
  have hleft : ‖(j:ℂ)*M/N‖ ^ 2 ≤ 9 :=
    (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (by norm_num)
  have hright := complex_mean_sq (A := range j) ⟨0, mem_range.mpr hi.1⟩ (sample M S B h a j)
  exact mul_le_mul hleft hright (sq_nonneg _) (by norm_num)

end Chowla.Extract
end
end

-- Chowla.Extract.Bound
/-! # Controlling the transposed pattern by the Gowers norm of the rows

The prime comparison uses a nonnegative majorant for a squared sample.
For a window of length M, the chosen prime characteristic lies between
4M and 8M. The normalization loss is linear in the upper bound for M/P. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Sieve

variable {M N P R k s K L : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {A η δ : ℝ}

def sampleCost (A : ℝ) : ℝ := 8 * (8 * A) * 8^2

def patternCost (A : ℝ) : ℝ := 9 * sampleCost A

theorem patternCost_pos (hA : 0 < A) : 0 < patternCost A := by
  unfold patternCost sampleCost
  positivity

theorem sample_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K)
    (j b : ℕ) :
    ‖sample M S B h a j b‖^2 ≤ sampleCost A * (loss s R * rowNorm s M B j b + η) := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le hP
  have hm : 2*P ≤ M := (Nat.le_mul_of_pos_right _ hK).trans hM
  have hmp : 0 < M := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*M) (by positivity)
  let : Fact q.Prime := ⟨hq⟩
  have hS' (p : ℕ) (he : p ∈ S) : p.Prime ∧ P ≤ p ∧ p < q := by
    obtain ⟨hu,hv,hw⟩ := hS p he
    exact ⟨hu,hv,by omega⟩
  have hn (i : Fin k) : (h i : ZMod q) ≠ 0 := by
    have hkm : K ≤ M := (Nat.le_mul_of_pos_left K (by omega : 0 < 2*P)).trans hM
    have hlt : h i < q := (hh i).2.trans_le (by omega)
    intro he
    exact (hh i).1.ne' ((ZMod.val_natCast_of_lt hlt).symm.trans (by rw [he]; simp))
  have hbnd (p : ℕ) (he : p ∈ S) (v : ℕ) (hv : v ∈ range M) (i : Fin k) :
      v + p * h i < q := by
    have hu := (Nat.mul_le_mul (hS p he).2.2.le (hh i).2.le).trans hM
    have := mem_range.mp hv
    omega
  have hqm : (q : ℝ) ≤ 8 * M := by exact_mod_cast (show q ≤ 8*M by omega)
  have hqp : (q : ℝ) ≤ 8 * A * P := by
    rw [mul_assoc]
    exact hqm.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  have hw : finiteSupportGowersNorm s (starts M) (fun x => row B j b x.toNat) =
      rowNorm s M B j b := by
    apply finiteSupportGowersNorm_congr_on
    intro y hy
    unfold row
    rw [Int.toNat_of_nonneg (mem_Ico.mp hy).1]
  have ht := integer_sample_window_bound hks hR hP (fits_starts hlo) S hS'
    (fun _ => (1:ℂ)) (fun _ _ => by simp) h hn hbnd
    (row B j b) (fun i v => conjugationPower (a i) (row B j b v)) (fun _ => hB _)
    (fun i _ => (conjugationPower_norm _ _).trans_le (hB _))
    (by positivity) (by norm_num) hcnt hqp hqm
  simp only [one_mul, hw, mul_add (loss s R)] at ht
  unfold sample sampleCost
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (herr (by omega : P ≤ q)) _) (by positivity))

/-- The order s need only dominate the number of vertices. The row density
and the ratio of prime and row lengths are the only normalization losses. -/
theorem pattern_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K) :
    ‖pattern N S T B h a‖^2 ≤ patternCost A *
      (loss s R * (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
  refine (interchange_sq hsup hN hT hj S h a).trans ?_
  rw [patternCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 9)
  have hb (j : ℕ) (hj' : j ∈ T) : (𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) ≤
      sampleCost A * (loss s R * (𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
    have hp : (range j).Nonempty := ⟨0, mem_range.mpr (hj j hj').1⟩
    rw [mul_expect, ← expect_const hp η, ← expect_add_distrib, mul_expect]
    exact expect_le_expect fun b _ =>
      sample_sq_bound hks hK hR hP hS hcnt hM hA hratio herr hB h a hh j b
  rw [mul_expect, ← expect_const hT η, ← expect_add_distrib, mul_expect]
  exact expect_le_expect hb

/-- If the energy exceeds the diagonal fraction by δ, it forces a large
moment at order m = 2^s, now averaging only over j and its residues. -/
theorem rows_lower (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 < A) (hratio : (M:ℝ) ≤ A * P)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost A))
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) <
      energy s K N L S T B) :
    (δ^2 / (2 * patternCost A) / loss (2^s) R) ^ (2^(2^s)) <
      rows (2^s) M T B := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt _ hR)).trans_le hP
  have hSn : S.Nonempty := by
    by_contra he
    simp only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero] at hcnt
    exact (Nat.cast_pos.mpr hp : (0:ℝ) < P).not_ge hcnt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^s ≠ 0)
  obtain ⟨h,a,_,hh,hval⟩ :=
    extract_pattern hs hK hN hk.symm hSn hT hsup hB hL hδ.le hlarge
  have hu := pattern_sq_bound hk.symm.le hK hR hP hS hcnt hM hA.le hratio herr
    hN hT hj hsup hB h a hh
  let μ := 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm (2^s) M B j b
  have hc := patternCost_pos hA
  have hl := loss_pos (2^s) hR
  have hμ : δ^2 / (2 * patternCost A) / loss (2^s) R < μ := by
    rw [div_lt_iff₀' hl]
    have hu' : δ^2 < patternCost A * (loss (2^s) R * μ + δ^2 / (2 * patternCost A)) :=
      (pow_lt_pow_left₀ hval hδ.le (by decide : (2:ℕ) ≠ 0)).trans_le hu
    have hw := (div_lt_iff₀' hc).mpr hu'
    rw [mul_comm 2, ← div_div] at hw ⊢
    linarith only [hw]
  exact (pow_lt_pow_left₀ hμ (by positivity) (by positivity : (2:ℕ)^(2^s) ≠ 0)).trans_le
    (power_rows hT (fun j h => (hj j h).1) (2^s) M B)

end Chowla.Extract
end
end

-- Chowla.Extract.Energy
/-! # Passing from a correlation to the mean of local Gowers powers

Average over all integer starts in the same padded range as the later
cube extraction. Since the test is multiplied by a zero-extended word,
every translated correlation has exactly the original value. This also
covers starts with negative quotient on their residue progression. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ}

/-- A short progression with integer start. -/
def slice (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (t : ℤ) := B (x + p * (j:ℤ) * t)

def localPair (K : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteCorrelation (window K) (slice p j x B) (slice p j x (C p))

def localPower (s K : ℕ) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteSupportGowersNorm s (window K) (slice p j x B) ^ (2^s)

private lemma card_starts (L N : ℕ) : (Ico (-(L:ℤ)) N).card = L+N := by
  rw [Int.card_Ico]
  omega

theorem shift_corr (hB : Supported N B) (C : ℤ → ℂ)
    {d : ℤ} (hd : 0 ≤ d) (hL : d ≤ L) :
    finiteCorrelation (window N) B C =
      (∑ x ∈ Ico (-(L:ℤ)) N, B (x+d) * star (C (x+d))) / (N:ℂ) := by
  let u (x : ℤ) := x - d
  have hi : Set.InjOn u (window N) := by
    intro x _ y _ h
    unfold u at h
    omega
  have hsub : (window N).image u ⊆ Ico (-(L:ℤ)) N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_Ico.mp hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hz (x : ℤ) (_ : x ∈ Ico (-(L:ℤ)) N) (hx : x ∉ (window N).image u) :
      B (x+d) * star (C (x+d)) = 0 := by
    rw [hB _ (fun h => hx (mem_image.mpr ⟨x+d,h,add_sub_cancel_right x d⟩)), zero_mul]
  have hw : (window N).card = N := by rw [window, Int.card_Ico]; omega
  rw [finiteCorrelation, expect_eq_sum_div_card, hw, ← sum_subset hsub hz, sum_image hi]
  simp only [u, sub_add_cancel]

theorem average_starts (hB : Supported N B) (hK : 0 < K) (hL : p*j*K ≤ L)
    (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (C p) =
      (∑ x ∈ Ico (-(L:ℤ)) N, localPair K B C p j x) / (N:ℂ) := by
  have hp : (window K).Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  unfold localPair finiteCorrelation slice
  rw [← expect_sum_comm, expect_div]
  refine (expect_const hp _).symm.trans (expect_congr rfl fun t ht => ?_)
  obtain ⟨ht₀,ht₁⟩ := mem_Ico.mp ht
  have hl : (p:ℤ) * j * t ≤ L := by
    have hu : (p:ℤ) * j * K ≤ L := by exact_mod_cast hL
    exact (mul_le_mul_of_nonneg_left ht₁.le (by positivity)).trans hu
  exact shift_corr hB (C p) (by positivity) hl

theorem mean_corr (S : Finset ℕ) (N : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x) =
      𝔼 p ∈ S, finiteCorrelation (window N) B (C p) := by
  rw [finiteCorrelation]
  conv_rhs =>
    unfold finiteCorrelation
    rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect]
  simp only [expect_eq_sum_div_card, Complex.star_def, map_div₀, map_sum, map_natCast]

/-- The affine upper bound on correlation is preserved by convex mixtures. -/
def Detects (s K : ℕ) (δ τ : ℝ) (F U : ℤ → ℂ) : Prop :=
  τ^(2^s) * ‖finiteCorrelation (window K) F U‖ ≤
    τ^(2^s) * δ + finiteSupportGowersNorm s (window K) F ^ (2^s)

theorem detects_of_direct (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    {F U : ℤ → ℂ} (hF : ∀ x ∈ window K, ‖F x‖ ≤ 1)
    (hU : ∀ x ∈ window K, ‖U x‖ ≤ 1)
    (hd : δ ≤ ‖finiteCorrelation (window K) F U‖ →
      τ ≤ finiteSupportGowersNorm s (window K) F) : Detects s K δ τ F U := by
  unfold Detects
  by_cases h : δ ≤ ‖finiteCorrelation (window K) F U‖
  · have hc := norm_finiteCorrelation_le
      (show (window K).Nonempty from ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩) F U hF hU
    exact (mul_le_of_le_one_right (by positivity) hc).trans
      ((pow_le_pow_left₀ hτ (hd h) _).trans (le_add_of_nonneg_left (by positivity)))
  · refine (mul_le_mul_of_nonneg_left (not_le.mp h).le (by positivity)).trans
      (le_add_of_nonneg_right ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ, pow_mul]
    exact sq_nonneg _

private lemma bounded_starts {α : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hN : 0 < N) (hL : L ≤ N)
    (F : ℤ → ℂ) (G : ℤ → ℝ)
    (hd : ∀ x ∈ Ico (-(L:ℤ)) N, α * ‖F x‖ ≤ α * δ + G x) :
    α * ‖(∑ x ∈ Ico (-(L:ℤ)) N, F x) / (N:ℂ)‖ ≤
      α * (2 * δ) + (∑ x ∈ Ico (-(L:ℤ)) N, G x) / (N:ℝ) := by
  rw [norm_div, Complex.norm_natCast, ← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr hN), add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_starts]
  refine add_le_add_left ?_ _
  have hc : ((L+N:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show L+N ≤ 2*N by omega)
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hα hδ)).trans_eq (by ring)

theorem energy_of_corr (hB : Supported N B)
    (hN : 0 < N) (hK : 0 < K) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hspan : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ S, ∀ j ∈ T, ∀ x ∈ Ico (-(L:ℤ)) N,
      Detects s K δ τ (slice p j x B) (slice p j x (C p)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K N L S T B := by
  let α := τ^(2^s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  let G (p j : ℕ) := (∑ x ∈ Ico (-(L:ℤ)) N, localPower s K B p j x) / (N:ℝ)
  have hu (p : ℕ) (hp : p ∈ S) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
      α * (2 * δ) + (𝔼 j ∈ T, G p j) := by
    have hstep (j : ℕ) (hj : j ∈ T) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
        α * (2 * δ) + G p j := by
      rw [average_starts hB hK (hspan _ hp _ hj) C]
      exact bounded_starts hα hδ hN hL (localPair K B C p j)
        (localPower s K B p j) (hd p hp j hj)
    have h := expect_le_expect hstep
    rwa [expect_const hT, expect_add_distrib, expect_const hT] at h
  rw [mean_corr] at hc
  have hz := mul_le_mul_of_nonneg_left
    (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hz
  have hw := hz.trans (expect_le_expect hu)
  rw [expect_add_distrib, expect_const hS] at hw
  change 2 * (α * δ) ≤ 𝔼 p ∈ S, 𝔼 j ∈ T, G p j
  linarith only [hw]

end Chowla.Extract
end
end

-- Chowla.Witness.Lift
/-! # Centered lifts of zero-extended words and their residue classes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.LinearForms

namespace Chowla.Witness

variable {N L p a M : ℕ} {f : ℤ → ℂ}

/-- The sequence along one residue class, on all integers. -/
def strand (p a : ℕ) (f : ℤ → ℂ) (i : ℤ) : ℂ := f (a + p * i)

/-- Use the centered representative also at negative shifts. -/
def placed (L : ℕ) (f : ℤ → ℂ) (x : ZMod L) : ℂ := f x.valMinAbs

theorem support_derivative (hf : Supported N f) (h : ℤ) :
    Supported N (multiplicativeDerivative f h) := by
  intro x hx
  simp [multiplicativeDerivative, hf x hx]

theorem strand_lower (ha : a < p) {i : ℤ} (hi : 0 ≤ (a : ℤ) + p * i) : 0 ≤ i := by
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (Int.natCast_nonneg p)
  rw [mul_neg_one] at h
  omega

theorem support_strand (hf : Supported N f) (ha : a < p) (hm : N ≤ a + p * M) :
    Supported M (strand p a f) := by
  intro i hi
  apply hf
  intro he
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp he
  apply hi
  apply Finset.mem_Ico.mpr
  refine ⟨strand_lower ha h₁, ?_⟩
  by_contra! hle
  have h := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg p)
  have he' : (N : ℤ) ≤ (a : ℤ) + p * (M : ℤ) := by exact_mod_cast hm
  exact not_le_of_gt h₂ (he'.trans (add_le_add le_rfl h))

theorem strand_supported (hf : Supported N f) (ha : a < p) :
    Supported N (strand p a f) :=
  support_strand hf ha ((Nat.le_mul_of_pos_left N (by omega : 0 < p)).trans (Nat.le_add_left _ _))

theorem strand_derivative (f : ℤ → ℂ) (p a : ℕ) (t : ℤ) :
    strand p a (multiplicativeDerivative f (p * t)) =
      multiplicativeDerivative (strand p a f) t := by
  funext x
  simp only [strand, multiplicativeDerivative, mul_add, add_assoc]

theorem window_fits (hL : 10 * N ≤ L) : Fits L (window N) := by
  refine fits_of_small ?_
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  rw [abs_of_nonneg hx₁]
  omega

variable [NeZero L]

theorem placed_eq (hf : Supported N f) (hL : 10 * N ≤ L) :
    placed L f = imageExtension (Int.castAddHom (ZMod L)) (window N) f := by
  rw [← (window_fits hL).restrict_lift]
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : x ∈ (window N).image (Int.castAddHom (ZMod L)) :=
      Finset.mem_image.mpr ⟨x.valMinAbs, hx, x.coe_valMinAbs⟩
    rw [restrictTo, ite_eq_left he]
    rfl
  · simp [placed, restrictTo, hf _ hx]

theorem centered_gap {x y : ZMod L} (hL : 10 * N ≤ L)
    (hx : x.valMinAbs ∈ window N) (hy : y.valMinAbs ∈ window N) :
    (y - x).valMinAbs = y.valMinAbs - x.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
  exact ⟨by omega, by omega⟩

theorem placed_derivative (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t =
      placed L (multiplicativeDerivative f t.valMinAbs) := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : (x + t).valMinAbs = x.valMinAbs + t.valMinAbs := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
      exact ⟨by omega, by omega⟩
    simp only [multiplicativeDerivative, placed, he]
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem placed_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : ¬ |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t = fun _ => 0 := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have ht' : (x + t).valMinAbs ∉ window N := by
      intro hy
      have he := centered_gap hL hx hy
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      exact ht (abs_lt.mpr ⟨by omega, by omega⟩)
    simp [multiplicativeDerivative, placed, hf _ ht']
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem strand_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p)
    {t : ZMod L} (ht : ¬ |(p : ℤ) * t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L (strand p a f)) t = fun _ => 0 := by
  funext x
  by_cases hx : (a : ℤ) + p * x.valMinAbs ∈ window N
  · have hy : (a : ℤ) + p * (x + t).valMinAbs ∉ window N := by
      intro hy
      have hm (u : ℤ) (hu : (a : ℤ) + p * u ∈ window N) : u ∈ window N := by
        obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hu
        have h := strand_lower ha h₀
        have hp := le_mul_of_one_le_left h (by omega : 1 ≤ (p : ℤ))
        exact Finset.mem_Ico.mpr ⟨h, by omega⟩
      have he := centered_gap hL (hm _ hx) (hm _ hy)
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      apply ht
      rw [he, mul_sub]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    simp [multiplicativeDerivative, placed, strand, hf _ hy]
  · simp [multiplicativeDerivative, placed, strand, hf _ hx]

end Chowla.Witness
end
end

-- Chowla.Direct.Hull
/-! # Closed mixtures of interval detectors

The bound on the pairing supplied by a direct estimate is affine in
the Gowers power. Its sublevel set in the test variable is closed and
convex in the topology of pointwise convergence.
-/

noncomputable section

open OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s M : ℕ} {δ τ : ℝ} {F U : ℤ → ℂ} {S : Set (ℤ → ℂ)}

theorem continuous_correlation (Q : Finset ℤ) (F : ℤ → ℂ) :
    Continuous (finiteCorrelation Q F) := by
  unfold finiteCorrelation
  simp only [Finset.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (continuous_apply x).star

theorem correlation_linear_right (Q : Finset ℤ) (F U V : ℤ → ℂ) (a b : ℝ) :
    finiteCorrelation Q F (a • U + b • V) =
      a • finiteCorrelation Q F U + b • finiteCorrelation Q F V := by
  simp only [finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.star_def,
    map_add, map_mul, Complex.conj_ofReal, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro _ _
  ring

/-- The same affine inequality passes to an arbitrary closed mixture. -/
theorem detects_hull (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, Detects s M δ τ F V) (hU : U ∈ closedConvexHull ℝ S) :
    Detects s M δ τ F U := by
  let α := τ ^ (2 ^ s)
  let R := α * δ + finiteSupportGowersNorm s (window M) F ^ (2 ^ s)
  let C := {W : ℤ → ℂ | α * ‖finiteCorrelation (window M) F W‖ ≤ R}
  have hc : IsClosed C :=
    isClosed_le (continuous_const.mul (continuous_correlation (window M) F).norm) continuous_const
  have hv : Convex ℝ C := by
    intro V hV W hW a b ha hb hab
    change α * ‖finiteCorrelation (window M) F V‖ ≤ R at hV
    change α * ‖finiteCorrelation (window M) F W‖ ≤ R at hW
    change α * ‖finiteCorrelation (window M) F (a • V + b • W)‖ ≤ R
    rw [correlation_linear_right]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hτ _)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hV ha, mul_le_mul_of_nonneg_left hW hb,
      congrArg (fun t : ℝ => t * R) hab]
  exact closedConvexHull_min (show S ⊆ C from fun V hV => hS V hV) hv hc hU

/-- Only equality on the tested window is needed. This accommodates a
short final progression, padded by a zero-extended first input. -/
theorem detects_of_direct_hull (hs : 0 < s) (hM : 0 < M) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hF : ∀ x ∈ window M, ‖F x‖ ≤ 1)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hU : ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M, F x ≠ 0 → V x = U x) :
    Detects s M δ τ F U := by
  obtain ⟨V,hV,he⟩ := hU
  have heq : finiteCorrelation (window M) F V = finiteCorrelation (window M) F U := by
    apply Finset.expect_congr rfl
    intro x hx
    by_cases h : F x = 0
    · simp [h]
    · rw [he x hx h]
  have hh := detects_hull hτ
    (fun W hW => detects_of_direct hs hM hδ hτ hF (hS W hW) (hd W hW)) hV
  unfold Detects at hh ⊢
  rwa [← heq]

end Chowla.Direct
end

-- Chowla.Witness.Iterate
/-! # Iteration of the coprime-direction replacement -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

section Powers

/-- Powers on the unit interval amplify an additive comparison error
    by at most the exponent. -/
theorem pow_le_error {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hδ : 0 ≤ δ) (h : x ≤ y + δ) (n : ℕ) :
    x ^ n ≤ y ^ n + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ (y ^ n + n * δ) * x := mul_le_mul_of_nonneg_right ih hx
      _ = y ^ n * x + n * δ * x := add_mul _ _ _
      _ ≤ y ^ n * (y + δ) + n * δ :=
        (add_le_add) (mul_le_mul_of_nonneg_left h (pow_nonneg hy _))
          (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hδ) hx')
      _ ≤ _ := by
        have hh := mul_le_of_le_one_left hδ (show y ^ n ≤ 1 from pow_le_one₀ hy hy')
        linarith only [hh]

/-- Number of squarings needed to replace one block of t steps. -/
def depth : ℕ → ℕ
  | 0 => 0
  | t + 1 => t + t + 1 + depth t + depth t

def cost : ℕ → ℝ
  | 0 => 0
  | t + 1 => cost t + (2 : ℝ) ^ depth t * (cost t + 2 ^ depth t)

theorem cost_nonneg (t : ℕ) : 0 ≤ cost t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost]
    positivity

theorem three_powers (t : ℕ) {x y z w δ : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hδ : 0 ≤ δ) (h₁ : x ^ (2 ^ (t + t + 1)) ≤ y + δ)
    (h₂ : y ^ (2 ^ depth t) ≤ z + cost t * δ)
    (h₃ : z ^ (2 ^ depth t) ≤ w + cost t * δ) :
    x ^ (2 ^ depth (t + 1)) ≤ w + cost (t + 1) * δ := by
  have he := pow_le_error (pow_nonneg hx _) (pow_le_one₀ hx hx') hy hy' hδ h₁ (2 ^ depth t)
  have h₄ : (x ^ (2 ^ (t + t + 1))) ^ (2 ^ depth t) ≤
      z + (cost t + 2 ^ depth t) * δ := by
    push_cast at he
    linarith only [he, h₂]
  have hh := cost_nonneg t
  have h₅ := pow_le_error (pow_nonneg (pow_nonneg hx _) _)
    (pow_le_one₀ (pow_nonneg hx _) (pow_le_one₀ hx hx'))
    hz hz' (by positivity) h₄ (2 ^ depth t)
  push_cast at h₅
  rw [depth, pow_add (2 : ℕ) (_ + _) (depth t), pow_add (2 : ℕ) _ (depth t),
    pow_mul, pow_mul, cost]
  linarith only [h₅, h₃]

end Powers

/-- A block of uniform directions, of the final order for t steps. -/
def block (G : Type*) [Fintype G] [Nonempty G] (t : ℕ) : List (Dir G) :=
  List.replicate (2 ^ t - 1) (full G)

theorem block_succ (t : ℕ) (R : List (Dir G)) :
    block G (t + 1) ++ R = block G t ++ (block G t ++ (full G :: R)) := by
  have h : 2 ^ (t + 1) - 1 = (2 ^ t - 1) + ((2 ^ t - 1) + 1) := by
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    rw [pow_succ]
    omega
  unfold block
  rw [h, List.replicate_add, List.replicate_add]
  simp only [List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]

variable {I : Type*} {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replacing a family of t repeated directions by 2^t − 1 independent
    uniform directions. R records all outer directions held in reserve. -/
theorem Mixing.iterate (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i) ++ R) f) ^ (2 ^ depth t) ≤
      box (block G t ++ R) f + cost t * (ε + 1 / S.card) := by
  induction t generalizing R with
  | zero => simp [block, depth, cost, Finset.expect_const hS]
  | succ t ih =>
    let A := fun i => List.replicate t (Q i)
    let U := block G t
    let T := full G :: R
    let δ := ε + 1 / S.card
    let Y := 𝔼 i ∈ S, 𝔼 j ∈ S, box (A i ++ (A j ++ T)) f
    let Z := 𝔼 j ∈ S, box (A j ++ (U ++ T)) f
    have hsecond : Y ^ (2 ^ depth t) ≤ Z + cost t * δ := by
      unfold Y Z
      rw [Finset.expect_comm]
      refine (avg_pow S hS (depth t) _).trans ?_
      have hpt (j : I) (_ : j ∈ S) :
          (𝔼 i ∈ S, box (A i ++ (A j ++ T)) f) ^ (2 ^ depth t) ≤
          box (A j ++ (U ++ T)) f + cost t * δ := by
        rw [box_perm (List.perm_append_comm_assoc (A j) U T)]
        exact ih (A j ++ T)
      refine (Finset.expect_le_expect hpt).trans_eq ?_
      rw [Finset.expect_add_distrib, Finset.expect_const hS]
    rw [block_succ]
    refine three_powers t ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hm.merge_suffix hε hS t R hf)
      hsecond (ih (U ++ T))
    · apply Finset.expect_nonneg
      intro i _
      exact box_nonneg (by simp [List.replicate_succ]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro i _
      apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp) f
    · exact Finset.expect_le hS fun _ _ => Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp [T]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · exact add_nonneg hε (by positivity)

/-- The final uniform box is exactly the ambient Gowers power. -/
theorem Mixing.concat (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    {t : ℕ} (ht : 0 < t) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i)) f) ^ (2 ^ depth t) ≤
      gowersNorm (2 ^ t - 1) f ^ (2 ^ (2 ^ t - 1)) + cost t * (ε + 1 / S.card) := by
  have hpow : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by decide) ht.ne'
  have he := hm.iterate hε hS t [] hf
  simpa only [List.append_nil, block, box_uniform_pow _ (Nat.sub_pos_of_lt hpow)] using he

end Chowla.Witness
end
end
