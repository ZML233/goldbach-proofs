import Mathlib
import Conjectures.Erdos.P436.C46Vertical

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

-- Chowla.Ascent.Compression
/-! # Row compression for one fixed choice of bins -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H N D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem compression (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p) (ht : 0 < t) (hN : 0 < N)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {K B ρ θ : ℝ} (hk : ∀ c, (Fixed.d b c:ℝ) * H / N ≤ K)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) +
        θ * ⌊Fixed.X b⌋₊ * (H * ρ / B) ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √(((2:ℝ)^Fintype.card ι)⁻¹) +
            √(√(8 * (K * ((2:ℝ)^Fintype.card ι)⁻¹ * ρ * Fixed.cap b / θ))) := by
  classical
  refine extract u t w b a hs hc hsize (by positivity) hθ.le ?_
  have hn : I u t (fun _ _ => (t:ℝ)⁻¹) ≤ 1 := by
    rw [I_const, mul_inv_cancel₀ (by positivity)]
  have hm : I u t (fun _ n => (t:ℝ)⁻¹ * ∑ v : Fin N,
      (w.W (n+v) * Fixed.L b (n+v)) / N) ≤ 1 :=
    (w.extend hs hc).block_mass u ht hN
  refine Ordinary.prime_stage (M := fun _ _ => ↥a.book) u t (fun _ _ => (t:ℝ)⁻¹)
    (label w b a) (Fixed.r b) Fin.val (lower w b)
    (messages w b a) (read w b a hsize) B K ρ θ (fun i => (b i).cap)
    (fun i => (b i).prime) (fun i t => hwide _ (mem_biUnion.mpr
      ⟨i, mem_univ _, t.property⟩)) (fun _ => Subtype.val_injective)
    hs.sep hN hsize hk (bdd_const _) (fun _ _ => by positivity) hn hB
    (fun _ _ => w.nonneg _) (fun _ _ => hw _) (fun i => (b i).U_le)
    ?_ hρ hθ ?_ (read_bound w b a hsize)
  · refine le_trans (le_of_eq (I_congr u t (fun X n _ _ => ?_))) hm
    exact congrArg (_ * ·) (sum_congr rfl (fun v _ => congrArg (· / (N:ℝ))
      (upper_at w b a X n v)))
  · intro z c
    rw [Fintype.card_coe]
    exact a.card_le_exp.trans (Real.exp_le_exp.mpr ha)

theorem input_le (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D)
    (hsize : ∀ c, D*H ≤ Fixed.d b c * H)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K : ℝ} (hk : ∀ c, (Fixed.d b c:ℝ) ≤ K * D)
    {f : Obs} (hf : UnitBound f) :
    input w b a u (D*t) hsize f ≤
      K^2 * (𝔼 c, err u t (pull (Fixed.d b c) f)
        (fun n => w.W n * Fixed.U b c n) a) := by
  rw [input_eq w b a u (D*t) hsize hf, mul_expect]
  refine expect_le_expect fun c _ => norm_rowLoss u ht hH hD (Fixed.d_pos b c)
    (hDd c) (hsize c) (hk c) (fun z => mul_nonneg (w.nonneg _) (Fixed.U_nonneg b c z))
    (w.row_bdd b c) (w.row_invariant hs hc c) a hf

end Chowla.Ascent.Packet
end
end

-- Chowla.Ascent.FixedStep
/-! # One simultaneous fit estimate at fixed bins -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem risk_extra (t : ℕ) :
    (𝔼 c, risk u t (fun z => w.W z * Fixed.U b c z) a) =
      risk u t (fun z => w.W z * Fixed.A b z) a := by
  let p := fun _ : Fixed.Choice b => (Fintype.card (Fixed.Choice b):ℝ)⁻¹
  let F := fun c z => w.W z * Fixed.U b c z
  have he : (fun z => w.W z * Fixed.A b z) = Haar.mixture p F := by
    funext z
    simp only [Fixed.A, expect_eq_sum_div_card, card_univ, div_eq_inv_mul, p, F,
      Haar.mixture, ← mul_sum]
    ring
  rw [he, ← risk_mixture u t p F a (w.row_bdd b)]
  simp only [expect_eq_sum_div_card, card_univ, p, F, div_eq_inv_mul, ← mul_sum]

theorem tendsto_rows (t : ℕ) :
    Tendsto (fun f => 𝔼 c, err u t (pull (Fixed.d b c) f)
      (fun z => w.W z * Fixed.U b c z) a) (fits u : Filter Obs)
      (𝓝 (risk u t (fun z => w.W z * Fixed.A b z) a)) := by
  rw [← risk_extra u w b a t]
  simp only [expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun c _ => tendsto_err_pull u t (Fixed.d_pos b c)
    (w.row_bdd b c) a)).div_const _

/-- One dictionary at the new length. The bound includes the whole
public period. The right-hand risk tests the old code against the
average extra mark from this fixed tuple of bins. -/
theorem fixed_step (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hD' : D = ⌊Fixed.X b⌋₊)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K B ρ θ R : ℝ} (hK : 0 ≤ K) (hk : ∀ c, (Fixed.d b c:ℝ) ≤ K * D)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B)
    (hR : Fixed.cap b ≤ R) :
    ∃ a' : Code (D*H),
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) + θ * D * (H * ρ / B) ∧
      √(risk u (D*t) (w.extend hs hc).W a') ≤
        K * √(risk u t (fun z => w.W z * Fixed.A b z) a) +
          2 * √(((2:ℝ)^Fintype.card ι)⁻¹) +
          √(√(8 * (K * ((2:ℝ)^Fintype.card ι)⁻¹ * ρ * R / θ))) := by
  have hsize (c) : D*H ≤ Fixed.d b c * H := Nat.mul_le_mul_right _ (hDd c)
  have hwin (c) : (Fixed.d b c:ℝ)*H / (↑(D*H):ℝ) ≤ K := by
    rw [Nat.cast_mul, div_le_iff₀ (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk c) (Nat.cast_nonneg _)
  obtain ⟨a', hcost, herr⟩ := Packet.compression u w b a hs hc hwide
    (Nat.mul_pos hD ht) (Nat.mul_pos hD hH) hsize hwin hB hw hρ hθ ha
  refine ⟨a', by rwa [← hD'] at hcost, ?_⟩
  let β := ((2:ℝ)^Fintype.card ι)⁻¹
  let E (r : ℝ) := √(√(8 * (K * β * ρ * r / θ)))
  have hE : E (Fixed.cap b) ≤ E R := by
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR ?_) hθ.le) (by norm_num)))
    unfold β
    positivity
  have hright := ((((tendsto_rows u w b a t).const_mul (K^2)).sqrt).add_const
    (2*√β)).add_const (E R)
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hright
  refine le_of_tendsto_of_tendsto (tendsto_err u (D*t) (w.extend hs hc).bdd a').sqrt hright ?_
  filter_upwards [eventually_unit u] with f hf
  exact (herr f hf).trans (add_le_add (add_le_add
    (Real.sqrt_le_sqrt (Packet.input_le u w b a hs hc ht hH hD hsize hDd hk hf)) le_rfl) hE)

end Chowla.Ascent
end
end

-- Chowla.Ascent.Remove
/-! # Removing the extra mark after averaging the fresh bins -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {H t m M : ℕ} (u : Cut) (w : Weight) (a : Code H)

theorem err_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1)^2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) {f : Obs} (hf : UnitBound f) :
    err u t f (fun z => w.W z * G z) a ≤ err u t f w.W a + 4 * √R := by
  let g (z : ℕ) := w.W z * |G z - 1|
  have h₁ : Haar.Depends m (fun z => G z - 1) := hG.map (· - 1)
  have hg : Haar.Depends M g := (w.periodic.of_dvd hw).mul ((h₁.of_dvd hm).map abs)
  have hL := Haar.mean_mul_abs_le M hw hm hc.symm w.periodic h₁ (w.mean_le u hw) hr
  have hsum : Bdd (fun _ n => ∑ i : Fin H, g (n+i)) :=
    bdd_sum univ (fun i : Fin H => fun _ n => g (n+i)) fun i _ => (hg.shift i).bdd
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  have hpt : I u t (blockLoss f (fun z => w.W z * G z) a) ≤
      I u t (blockLoss f w.W a) +
      4 * ((H:ℝ) * (t * Haar.mean M g)) := by
    rw [← Haar.I_eq_mean u t M hg, ← I_shiftSum u t H hg.bdd,
      ← I_const_mul u t _ hsum,
      ← I_add u t (blockLoss_bdd a hf.bdd w.bdd) ((bdd_const _).mul hsum)]
    refine I_mono u t (blockLoss_bdd (W := fun n => w.W n * G n) a hf.bdd hwg)
      ((blockLoss_bdd a hf.bdd w.bdd).add ((bdd_const 4).mul hsum)) ?_
    intro X n
    rw [blockLoss, blockLoss, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hx := mul_nonneg (w.nonneg (n+i)) (abs_nonneg (G (n+i)-1))
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (G (n+i)-1))
      (w.nonneg (n+i))) (letter_sq_le a hf X n i) (sq_nonneg _) hx
    unfold g
    linarith only [h]
  unfold err
  refine le_trans (div_le_div_of_nonneg_right hpt (by positivity)) ?_
  rw [add_div]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4)))
  exact le_of_eq (by unfold g; field_simp)

theorem risk_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1)^2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) :
    risk u t (fun z => w.W z * G z) a ≤ risk u t w.W a + 4 * √R := by
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  refine le_of_tendsto_of_tendsto
    (tendsto_err (W := fun n => w.W n * G n) u t hwg a)
    ((tendsto_err u t w.bdd a).add_const _) ?_
  exact (eventually_unit u).mono (fun _ hf => err_remove u w a hw hm hc hG hr ht hH hf)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
open StageBins

/-- The lower code is fixed before the fresh bins are sampled. -/
theorem risk_over_bins (hs : Separate s) (hc : (q s).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) {α : ℝ} (hα : budget s ≤ α) :
    (∑ x, prior s x * risk u t
      (fun z => w.W z * Fixed.A (chosen s x) z) a) ≤
        risk u t w.W a + 4 * √(Real.exp α - 1) := by
  let M := w.M * q s
  let : NeZero M := ⟨(Nat.mul_pos w.pos (q_pos s)).ne'⟩
  have hw : w.M ∣ M := dvd_mul_right _ _
  have hm : q s ∣ M := dvd_mul_left _ _
  let G := fun z => ∑ x, prior s x * Fixed.A (chosen s x) z
  let F := fun x z => w.W z * Fixed.A (chosen s x) z
  have he : Haar.mixture (prior s) F = fun z => w.W z * G z := by
    funext z
    simp only [Haar.mixture, G, F, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hF (x) : Bdd (fun _ z => F x z) := by
    let b := chosen s x
    have hu := bdd_expect univ
      (fun c : Fixed.Choice b => fun _ n => w.W n * Fixed.U b c n)
      (fun c _ => w.row_bdd b c)
    simpa only [F, b, Fixed.A, mul_expect] using hu
  rw [risk_mixture u t (prior s) F a hF, he]
  exact risk_remove u w a hw hm hc (hs.A_density hm).depends
    ((hs.variance_A hm).trans (sub_le_sub (Real.exp_le_exp.mpr hα) le_rfl)) ht hH

end Chowla.Ascent
end
end

-- Chowla.Sample.Rates
/-! # Geometric decay and per-stage losses -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem cmp_one (j : ℕ) : 1 ≤ cmp Q j := by
  have hu := a.uq
  unfold cmp
  split <;> exact Real.one_le_exp (by positivity)

theorem R_one (j : ℕ) : 1 ≤ R Q j := one_le_pow₀ (a.cmp_one j)

theorem B_one {B₀ : ℝ} (hb : 1 ≤ B₀) (j : ℕ) : 1 ≤ B Q B₀ j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact one_le_mul_of_one_le_of_one_le ih (one_le_pow₀ (a.R_one j))

theorem g_mono : Monotone (g Q) := by
  have hu := a.uq
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 13/10) hij) (by positivity)

theorem g_lo (j : ℕ) : u Q * √(u Q) ≤ g Q j := by
  apply le_trans _ (a.g_mono (Nat.zero_le j))
  rw [g,pow_zero,mul_one,Real.sqrt_eq_rpow]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le a.u1
    (show (1:ℝ)+1/2 ≤ 19/10 by norm_num))
  rw [Real.rpow_add a.uq,Real.rpow_one]

theorem ug (j : ℕ) : u Q ≤ g Q j := by
  have h : 1 ≤ √(u Q) := by simpa using Real.sqrt_le_sqrt a.u1
  exact (le_mul_of_one_le_right a.uq.le h).trans (a.g_lo j)

theorem g_hi (j : ℕ) : g Q (j+1) ≤ (2:ℝ)^j * log Q / 2 := by
  have h₁ : u Q ^ (19/10:ℝ) ≤ u Q^2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le a.u1 (show (19/10:ℝ) ≤ 2 by norm_num))
  have h₂ : u Q ^ (19/10:ℝ) * (13/10) ≤ log Q / 2 := by
    linarith only [h₁,a.tiny_log (show 2 ≤ 20 by decide),sq_nonneg (u Q)]
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/10)
    (by norm_num : (13/10:ℝ) ≤ 2) j
  rw [g,pow_succ]
  have hu := a.uq
  linarith only [mul_le_mul h₃ h₂ (by positivity) (by positivity)]

theorem g_exp (j : ℕ) : exp ((j:ℝ)/5) ≤ g Q j := by
  have h₁ : (1:ℝ)/5 ≤ log (13/10) := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (13/10:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : 1 ≤ (u Q)^(19/10:ℝ) := Real.one_le_rpow a.u1 (by norm_num)
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ (13/10:ℝ)^j) h₂)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) j)]

theorem g_h : u Q ^ 20 ≤ g Q (h Q) := by
  have hu := a.uq
  apply le_trans _ (a.g_exp _)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,Nat.cast_ofNat]
  linarith only [hlo Q]

theorem g_m : exp (20 * u Q) ≤ g Q (m Q) :=
  (exp_le_exp.mpr (by linarith only [mlo Q] : 20 * u Q ≤ (m Q:ℝ)/5)).trans (a.g_exp _)

theorem n8 : (n Q:ℝ)^8 ≤ u Q^16 := by
  rw [show (16:ℕ) = 2*8 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) a.nhi _

theorem sqrt_cost : 100*(k Q:ℝ) ≤ √(u Q) := by
  apply Real.le_sqrt (by positivity) a.uq.le |>.mpr
  have hh := pow_le_pow_left₀ (by positivity) a.khi 2
  linarith only [hh,a.small_pow (show 2 ≤ 12 by decide),sq_nonneg (log (u Q))]

theorem log_cmp (j : ℕ) : log (cmp Q j) ≤ 100 * (n Q:ℝ)^7 := by
  unfold cmp
  split <;> rw [log_exp]
  · linarith only [a.nlo,a.hu,le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem log_R (j : ℕ) : log (R Q j) ≤ g Q j / 20 := by
  rw [R,log_pow]
  by_cases hj : j < h Q
  · rw [cmp,ite_eq_left hj,log_exp]
    linarith only [a.g_lo j,mul_le_mul_of_nonneg_left a.sqrt_cost a.uq.le]
  · have h₁ : 2000 ≤ u Q ^ 4 := by
      linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    have h₂ : 2000 * u Q^16 ≤ u Q^20 := by
      rw [show (20:ℕ) = 4 + 16 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    have h₃ : log (cmp Q j) ≤ 100 * (n Q:ℝ)^7 := a.log_cmp _
    have h₄ := mul_le_mul a.k_le h₃ (log_nonneg (a.cmp_one _)) a.nq.le
    linarith only [h₄,a.n8,h₂,a.g_h,a.g_mono (le_of_not_gt hj)]

theorem log_B_stage {B₀ : ℝ} (hb : 1 ≤ B₀) (j : ℕ) : log (B Q B₀ j) ≤
    log B₀ + 200 * ((j:ℝ)*k Q) * (n Q:ℝ)^7 := by
  induction j with
  | zero => simp only [B_zero,Nat.cast_zero,zero_mul,mul_zero,add_zero,le_refl]
  | succ j ih =>
    rw [B_succ,log_mul (B_pos Q (by linarith only [hb] : 0 < B₀) _).ne'
      (pow_pos (R_pos ..) _).ne',log_pow,Nat.cast_ofNat,R,log_pow,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left (a.log_cmp j) (Nat.cast_nonneg (α := ℝ) (k Q))]

theorem log_B {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {j : ℕ} (hj : j ≤ m Q) :
    log (B Q B₀ j) ≤ 2 * exp (u Q / 4) := by
  have h₁ : log B₀ ≤ exp (u Q/4) := by
    have ht := Real.log_le_log (by linarith only [hb] : 0 < B₀) hb'
    rwa [cap₀,log_exp] at ht
  have h₂ : (j:ℝ)*k Q ≤ n Q := by exact_mod_cast (Nat.mul_le_mul_right (k Q) hj)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n Q:ℝ)^7 by positivity)
  linarith only [a.log_B_stage hb j,h₁,h₃,a.n8,a.tiny_pow (show 16 ≤ 20 by decide),
    exp_pos (u Q/4)]

theorem log_public {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {j : ℕ} (hj : j ≤ m Q) :
    log (20 * n Q * B Q B₀ j) ≤ log Q / 2 := by
  have hn := a.nq
  have hu : 8 * exp (u Q/4) ≤ log Q := by
    have hw : 8 ≤ exp (3 * u Q/4) := by
      linarith only [a.hu,add_one_le_exp (3 * u Q/4)]
    apply (mul_le_mul_of_nonneg_right hw (exp_pos (u Q/4)).le).trans
    rw [← exp_add,show 3 * u Q/4 + u Q/4 = u Q by ring,a.exp_u]
  have hb0 : 0 < B₀ := by linarith only [hb]
  rw [log_mul (by positivity) (B_pos _ hb0 _).ne', log_mul (by norm_num) hn.ne']
  have ht := a.tiny_pow (show 1 ≤ 20 by decide)
  rw [pow_one] at ht
  linarith only [a.log_B hb hb' hj,a.log_n,ht,a.small₁,a.hw,hu,
    Real.log_le_sub_one_of_pos (show 0 < (20:ℝ) by norm_num)]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Closure
/-! # The public period and the dictionary budget -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

/-- The new period is charged to half the available dictionary budget. -/
theorem public_cost {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    {j : ℕ} (hj : j < m Q) {H : ℕ} (hH : Q^(2^j) ≤ H) :
    20 * n Q * B Q B₀ (j+1) ≤ (H:ℝ) * rho Q (j+1) := by
  have hq : 0 < (Q:ℝ) := by linarith only [a.q1]
  have H₁ : (Q:ℝ)^(2^j) ≤ (H:ℝ) := by exact_mod_cast hH
  have H₂ : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) H₁
  have hb1 := B_pos Q (by linarith only [hb] : 0 < B₀) (j+1)
  have hn := a.nq
  have hl := log_le_log (by positivity) H₁
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat] at hl
  rw [← log_le_log_iff (by positivity) (mul_pos H₂ (rho_pos ..)),
    log_mul H₂.ne' (rho_pos ..).ne',rho,log_exp]
  have h₁ := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)) a.logQ.le
  linarith only [a.log_public hb hb' (Nat.succ_le_of_lt hj),hl,h₁,a.g_hi j]

theorem retained_cost (j : ℕ) : 2 * (R Q j)^2 * theta Q j * rho Q j ≤ rho Q (j+1) := by
  have hr := R_pos Q j
  have ht := theta_pos Q j
  have hp := rho_pos Q j
  rw [← log_le_log_iff (by positivity) (rho_pos ..),
    log_mul (by positivity) hp.ne',log_mul (by positivity) ht.ne',
    log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,
    theta,rho,rho,log_exp,log_exp,log_exp,g_succ]
  linarith only [a.hu,a.ug j,a.log_R j,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem closure {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    {j : ℕ} (hj : j < m Q) {D H N M : ℕ} (hN : N = D*H) (hH : Q^(2^j) ≤ H)
    (hp : log (2*(M:ℝ)) ≤ 10*n Q*D) :
    log (2*(M:ℝ)) + theta Q j * D * ((H:ℝ)*rho Q j / B Q B₀ j) ≤
      N*rho Q (j+1) / B Q B₀ (j+1) := by
  have hb0 : 0 < B₀ := by linarith only [hb]
  have hb1 := B_pos Q hb0 j
  have hb2 := B_pos Q hb0 (j+1)
  have hr := R_pos Q j
  have h₁ : 2 * log (2 * (M:ℝ)) * B Q B₀ (j+1) ≤ (N:ℝ)*rho Q (j+1) := by
    rw [hN,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hp hb2.le,
      mul_le_mul_of_nonneg_left (a.public_cost hb hb' hj hH) (Nat.cast_nonneg (α := ℝ) D)]
  have h₂ : 2 * (theta Q j * D * ((H:ℝ)*rho Q j / B Q B₀ j)) * B Q B₀ (j+1) ≤
      (N:ℝ)*rho Q (j+1) := by
    rw [B_succ,hN,Nat.cast_mul]
    calc
      _ = ((D:ℝ) * H) * (2 * (R Q j)^2 * theta Q j * rho Q j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (a.retained_cost j) (by positivity)
  rw [le_div_iff₀ hb2]
  linarith only [h₁,h₂]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Local
/-! # Estimates for the three errors of a single stage -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem late_denom : (u Q * log (u Q))^4 ≤ u Q^5 := by
  have h : log (u Q)^4 ≤ u Q := by
    linarith only [a.small_pow (show 4 ≤ 12 by decide),a.hu]
  have hu := a.uq
  rw [mul_pow,pow_succ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem beta_late : beta Q ≤ (late Q)^2 := by
  have hw := a.wq
  have hu := a.uq
  have h₁ : (1:ℝ)/2 ≤ log 2 := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : u Q ^ 5 ≤ ((2:ℝ)^k Q)^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [klo Q,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (k Q))]
  have h₃ : (u Q * log (u Q))^2 ≤ (2:ℝ)^k Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul]
    exact a.late_denom.trans h₂
  rw [beta,late,one_div,inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h₃

omit a in theorem beta_le (Q : ℕ) : beta Q ≤ 1 := by
  rw [beta,← one_div]
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

omit a in theorem exp_error {x y : ℝ} (hx : 0 ≤ x) (h : 2*x ≤ y) (hy : y ≤ 1) :
    exp x - 1 ≤ y := by
  have h₁ := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at h₂
  have h₃ : exp x ≤ 2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right (h.trans hy) (exp_pos x).le]
  linarith only [h₂,h,mul_le_mul_of_nonneg_left h₃ hx]

theorem slack_le (j : ℕ) : slack Q j ≤ 1 := by
  have h : early Q ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ a.w1)
  unfold slack
  split
  · exact h
  · exact a.late_early.trans h

theorem v_cost (j : ℕ) : 16 * k Q ≤ slack Q j ^ 4 * v Q (j * k Q) := by
  have hw := a.wq
  have hu := a.uq
  have hk : 0 < k Q := a.k_pos
  unfold slack v
  by_cases hj : j < h Q
  · rw [ite_eq_left hj,ite_eq_left (Nat.mul_lt_mul_of_pos_right hj hk),early]
    calc
      _ ≤ log (u Q)^2 := by
        linarith only [a.khi,mul_le_mul_of_nonneg_right a.hw hw.le,hw]
      _ = _ := by field_simp
  · have h₁ : ¬j * k Q < h Q * k Q :=
      not_lt_of_ge (Nat.mul_le_mul_right _ (le_of_not_gt hj))
    rw [ite_eq_right hj,ite_eq_right h₁,late,div_pow,one_pow,div_mul_eq_mul_div,
      one_mul,le_div_iff₀ (by positivity)]
    have h₂ : 16 * k Q ≤ u Q := by linarith only [a.khi,a.small₁,hw]
    apply (mul_le_mul h₂ a.late_denom (by positivity) hu.le).trans
    rw [← pow_succ']
    exact pow_le_pow_left₀ hu.le a.nlo _

theorem v_error (j : ℕ) : exp (8 * k Q / v Q (j * k Q)) - 1 ≤ slack Q j ^ 4 := by
  have hv : 0 < v Q (j * k Q) := zero_lt_one.trans_le (a.v_lo _)
  apply exp_error (by positivity) _ (pow_le_one₀ (a.slack_pos j).le (a.slack_le j))
  rw [← mul_div_assoc,div_le_iff₀ hv]
  linarith only [a.v_cost j]

theorem info (j : ℕ) : 8 * (L Q * beta Q * rho Q j * R Q j / theta Q j) ≤ late Q ^ 4 := by
  have ht := theta_pos Q j
  have hp := rho_pos Q j
  have hr := R_pos Q j
  have hu := a.uq
  have hw := a.wq
  have h₁ : 16 * rho Q j * R Q j * u Q^5 ≤ theta Q j := by
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_mul (by positivity) hr.ne',log_mul (by norm_num) hp.ne',log_pow,Nat.cast_ofNat,
      rho,theta,log_exp,log_exp]
    linarith only [a.hu,a.ug j,a.log_R j,a.small₁,hw,
      log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]
  have h₂ : 8 * (L Q * beta Q) ≤ 16 := by
    linarith only [mul_le_mul a.L_le (beta_le Q) (beta_pos Q).le (by norm_num)]
  rw [late,div_pow,one_pow,← mul_div_assoc,div_le_div_iff₀ ht (by positivity),one_mul]
  apply le_trans _ h₁
  have h₃ := mul_le_mul h₂ a.late_denom (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hp hr).le]

omit a in theorem root_loss {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y^4) : √(√x) ≤ y := by
  rw [Real.sqrt_le_iff,Real.sqrt_le_iff,← pow_mul]
  exact ⟨hy,sq_nonneg _,h⟩

theorem recurrence (ε : ℝ) (j : ℕ) :
    e Q ε (j+1) ≤ L Q * e Q ε j + 7 * slack Q j := by
  rw [e]
  have h₁ := root_loss (a.slack_pos j).le (a.v_error j)
  have h₂ := Real.sqrt_le_iff.mpr ⟨a.late_pos.le,a.beta_late⟩
  have h₃ := root_loss a.late_pos.le (a.info j)
  linarith only [mul_le_mul a.L_le h₁ (Real.sqrt_nonneg _) (by norm_num),
    h₂,h₃,a.late_slack j,a.slack_pos j]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Summation
/-! # Uniformly vanishing error over every intermediate dictionary -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem sum_slack_aux (j : ℕ) :
    ∑ t ∈ range j, slack Q t ≤ (min j (h Q) : ℕ) * early Q + (j:ℝ) * late Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ,slack]
    by_cases hj : j < h Q
    · rw [ite_eq_left hj,min_eq_left (Nat.succ_le_of_lt hj),Nat.cast_succ]
      rw [min_eq_left hj.le] at ih
      linarith only [ih,a.late_pos]
    · rw [ite_eq_right hj,min_eq_right (le_trans (le_of_not_gt hj) (Nat.le_succ _))]
      rw [min_eq_right (le_of_not_gt hj)] at ih
      linarith only [ih]

theorem sum_slack {j : ℕ} (hj : j ≤ m Q) :
    ∑ t ∈ range j, slack Q t ≤ 202 / log (u Q) := by
  have hw := a.wq
  have hu := a.uq
  have h₁ : (min j (h Q) : ℕ) * early Q ≤ 101 / log (u Q) := by
    have hh : ((min j (h Q):ℕ):ℝ) ≤ h Q := by exact_mod_cast min_le_right j (h Q)
    apply (mul_le_mul_of_nonneg_right (hh.trans a.hhi)
      (a.late_pos.le.trans a.late_early)).trans
    rw [early]
    field_simp
    exact le_rfl
  have h₂ : (j:ℝ)*late Q ≤ 101 / log (u Q) := by
    have hm : (j:ℝ) ≤ m Q := by exact_mod_cast hj
    apply (mul_le_mul_of_nonneg_right (hm.trans a.mhi) a.late_pos.le).trans
    rw [late]
    field_simp
    exact le_rfl
  apply (a.sum_slack_aux j).trans
  apply (add_le_add h₁ h₂).trans
  rw [← add_div]
  norm_num

theorem e_sum (ε : ℝ) (j : ℕ) :
    e Q ε j ≤ L Q ^ j * (√(ε/128) + 7 * ∑ t ∈ range j, slack Q t) := by
  have hL : 0 < L Q := zero_lt_one.trans_le (L_ge_one _)
  induction j with
  | zero => simp [e]
  | succ j ih =>
    apply (a.recurrence ε j).trans
    rw [sum_range_succ,pow_succ']
    have hs := mul_le_mul_of_nonneg_right (one_le_pow₀ (L_ge_one Q) (n := j+1))
      (a.slack_pos j).le
    rw [pow_succ'] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left ih hL.le]

theorem e_bound (ε : ℝ) {j : ℕ} (hj : j ≤ m Q) :
    e Q ε j ≤ 2 * (√(ε/128) + 1414 / log (u Q)) := by
  have hL : L Q ^ j ≤ 2 :=
    (pow_le_pow_right₀ (L_ge_one Q) hj).trans (by linarith only [a.L_m])
  have h₁ : 0 ≤ ∑ t ∈ range j, slack Q t :=
    sum_nonneg fun i _ => (a.slack_pos i).le
  apply (a.e_sum ε j).trans
  apply (mul_le_mul_of_nonneg_right hL (by positivity)).trans
  rw [show (1414:ℝ) = 7*202 by norm_num, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (a.sum_slack hj) (by norm_num)) _) (by norm_num)

end Large

theorem e_nonneg (Q : ℕ) (ε : ℝ) (j : ℕ) : 0 ≤ e Q ε j := by
  have hL : 0 < L Q := zero_lt_one.trans_le (L_ge_one _)
  induction j with
  | zero => exact sqrt_nonneg _
  | succ j ih =>
    rw [e]
    positivity

open scoped Topology

theorem e_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : ∀ᶠ Q in atTop, j Q ≤ m Q) :
    Tendsto (fun Q => e Q (ε Q) (j Q)) atTop (𝓝 0) := by
  have hw : Tendsto (fun Q => 1414 / log (u Q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_u_atTop
  have hh : Tendsto (fun Q => 2 * (√(ε Q / 128) + 1414 / log (u Q))) atTop (𝓝 0) := by
    simpa using (((hε.div_const 128).sqrt.add hw).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun Q => e_nonneg ..) ?_
  filter_upwards [large,hj] with Q a hi
  exact a.e_bound (ε Q) hi

theorem e_prefix {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun Q => e Q (ε Q) (h Q)) atTop (𝓝 0) :=
  e_tendsto hε (large.mono fun _ a => a.hm)

theorem e_end {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun Q => e Q (ε Q) (m Q)) atTop (𝓝 0) :=
  e_tendsto hε (Eventually.of_forall fun _ => le_rfl)

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Terminal
/-! # The final two scale costs -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
/-- A common second-moment bound for the suffix and prime band. -/
def radius (Q : ℕ) : ℝ := exp (200 * (n Q:ℝ)^8)

theorem radius_pos (Q : ℕ) : 0 < radius Q := exp_pos _
theorem radius_one (Q : ℕ) : 1 ≤ radius Q := Real.one_le_exp (by positivity)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

/-- The logarithmic width of any initial segment record is at most exp(2u). -/
theorem peak {H : ℝ} (hH : 0 < H) (hx : H ≤ X Q (h Q * k Q)) :
    log H ≤ exp (2*u Q) := by
  apply (log_le_log hH hx).trans
  rw [log_X]
  exact exp_le_exp.mpr (a.early_E le_rfl)

/-- A finite product of at most m suffix caps is well within the radius. -/
theorem suffix {ι : Type*} [Fintype ι] (t : ι → ℕ) (ht : Fintype.card ι ≤ m Q) :
    ∏ i, R Q (t i) ≤ radius Q := by
  have h₁ : (Fintype.card ι:ℝ) * k Q ≤ n Q := by
    rw [n,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n Q:ℝ)^7 by positivity)
  have h₃ : ∀ i, log (R Q (t i)) ≤ k Q * (100 * (n Q:ℝ)^7) := fun i => by
    rw [R,log_pow]
    exact mul_le_mul_of_nonneg_left (a.log_cmp _) (by positivity)
  rw [← log_le_log_iff (prod_pos (fun _ _ => R_pos ..)) (radius_pos _),
    log_prod (fun _ _ => (R_pos ..).ne'),radius,log_exp]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => h₃ i)).trans
  rw [card_univ,nsmul_eq_mul]
  linarith only [h₂,show 0 ≤ (n Q:ℝ)^8 by positivity]

theorem radius_log {P : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q)) :
    1 + 16 * log P ≤ radius Q := by
  have h₀ := log_le_log hp hx
  rw [log_X] at h₀
  have h₁ : exp (E Q (n Q)) ≤ exp (50 * (n Q:ℝ)^7) := exp_le_exp.mpr (a.late_E le_rfl)
  have h₂ : 1 ≤ exp (50 * (n Q:ℝ)^7) := Real.one_le_exp (by positivity)
  have h₃ : 17 ≤ exp (150 * (n Q:ℝ)^8) := by
    linarith only [add_one_le_exp (150 * (n Q:ℝ)^8),one_le_pow₀ a.n1 (n := 8)]
  apply le_trans (b := exp (150 * (n Q:ℝ)^8) * exp (50 * (n Q:ℝ)^7))
  · linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right h₃ (exp_pos (50*(n Q:ℝ)^7)).le]
  rw [← exp_add,radius,exp_le_exp]
  linarith only [pow_le_pow_right₀ a.n1 (show 7 ≤ 8 by decide)]

theorem prefix_saving : 480 * rho Q (h Q) * radius Q ≤ exp (-(u Q)) := by
  have h₁ : 1000 ≤ u Q ^ 4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
  have h₂ : 1000 * u Q ^ 16 ≤ u Q ^ 20 := by
    rw [show (20:ℕ) = 4 + 16 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hh := rho_pos Q (h Q)
  rw [← log_le_log_iff (mul_pos (mul_pos (by norm_num) hh) (radius_pos _)) (exp_pos _),
    log_mul (by positivity) (radius_pos _).ne',log_mul (by norm_num) hh.ne',
    rho,radius,log_exp,log_exp,log_exp]
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 480 by norm_num),
    a.hu,a.g_h,a.n8,h₂,le_self_pow₀ a.u1 (show (16:ℕ) ≠ 0 by decide)]

theorem end_saving : 8 * X Q (h Q * k Q)^7 * radius Q * rho Q (m Q) ≤ exp (-(u Q)) := by
  have h₁ : 20 * exp (2 * u Q) ≤ exp (20 * u Q) := by
    have hw : 20 ≤ exp (18 * u Q) := by
      linarith only [a.hu,add_one_le_exp (18 * u Q)]
    apply (mul_le_mul_of_nonneg_right hw (exp_pos (2*u Q)).le).trans
    rw [← exp_add, show 18*u Q + 2*u Q = 20*u Q by ring]
  have h₂ : exp (u Q/4) ≤ exp (2 * u Q) := exp_le_exp.mpr (by linarith only [a.hu])
  have h₃ := a.tiny_pow (show 16 ≤ 20 by decide)
  have hx := X_pos Q (h Q * k Q)
  have hr := radius_pos Q
  have hp := rho_pos Q (m Q)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) hp.ne',
    log_mul (by positivity) hr.ne',log_mul (by norm_num) (by positivity),
    log_pow,Nat.cast_ofNat,rho,radius,log_exp,log_exp,log_exp]
  linarith only [h₁,h₂,h₃,a.g_m,a.n8,a.hu,a.peak hx le_rfl,
    (add_one_le_exp) (2*u Q),log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

/-- Pointwise form of the first small quantity, without selecting a
particular suffix. -/
theorem prefix_loss {P C : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q))
    (hc : C ≤ radius Q) : rho Q (h Q) * (C + log (16*P)) ≤ exp (-(u Q)) := by
  have hr := radius_one Q
  have hl := a.radius_log hp hx
  have hcost : C + log (16*P) ≤ 480 * radius Q := by
    rw [log_mul (by norm_num) hp.ne']
    linarith only [hc,hl,hr,log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]
  apply le_trans _ a.prefix_saving
  linarith only [mul_le_mul_of_nonneg_left hcost (rho_pos Q (h Q)).le]

theorem record_loss {K : ℝ} (hk : 0 ≤ K) (hx : K ≤ X Q (h Q * k Q)) :
    2 * K^7 * rho Q (m Q) ≤ 1 := by
  have h₁ := pow_le_pow_left₀ hk hx 7
  have h₂ := mul_le_mul h₁ (radius_one Q) zero_le_one (pow_nonneg (X_pos ..).le _)
  have h₃ : exp (-(u Q)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr a.uq.le)
  linarith only [a.end_saving,h₃,
    mul_le_mul_of_nonneg_right h₂ (rho_pos Q (m Q)).le,
    mul_nonneg (pow_nonneg hk 7) (rho_pos Q (m Q)).le]

theorem end_loss {P K : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q))
    (hk : 1 ≤ K) (hy : K ≤ X Q (h Q * k Q)) :
    K^6 * log (16*P) * rho Q (m Q) ≤ exp (-(u Q)) := by
  have h : log (16*P) ≤ 8 * radius Q := by
    rw [log_mul (by norm_num) hp.ne', show (16:ℝ)=2^4 by norm_num, log_pow, Nat.cast_ofNat]
    linarith only [a.radius_log hp hx,radius_one Q,
      log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg hk₀ 6)
  have h₂ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hk (show 6 ≤ 7 by decide)).trans
    (pow_le_pow_left₀ hk₀ hy 7)) (radius_pos Q).le
  apply le_trans _ a.end_saving
  apply mul_le_mul_of_nonneg_right _ (rho_pos ..).le
  linarith only [h₁,h₂]

end Large

open scoped Topology

theorem saving_tendsto : Tendsto (fun Q => exp (-(u Q))) atTop (𝓝 0) := by
  simp only [exp_neg]
  exact (tendsto_exp_atTop.comp u_atTop).inv_tendsto_atTop

theorem prefix_eventually {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ Q in atTop,
    480 * rho Q (h Q) * radius Q ≤ δ^3 := by
  filter_upwards [large,saving_tendsto.eventually_le_const (pow_pos hδ 3)] with Q a ht
  exact a.prefix_saving.trans ht

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Fitting
/-! # Numerical input to the common lower and upper row fits -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

def level (Q : ℕ) (δ : ℝ) : ℝ := radius Q / δ
def slope (Q : ℕ) (B₀ δ : ℝ) : ℝ := δ^2 / (160 * B Q B₀ (h Q) * radius Q)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem rate {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Rows.Rate (B Q B₀ (h Q)) (radius Q) δ (level Q δ) (slope Q B₀ δ) := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope level
  refine ⟨hd, hd', (le_div_iff₀ hd).mpr ?_, ?_, by positivity, ?_⟩
  · rw [one_mul]
    exact hd'.trans (radius_one Q)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl

theorem room {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {H : ℕ}
    (hH : Q^(2^(h Q)) ≤ H) :
    18 ≤ (H:ℝ) * rho Q (h Q) / B Q B₀ (h Q) := by
  have hh : 0 < h Q := by
    have hhr : 0 < (h Q:ℝ) := by linarith only [a.hw,hlo Q]
    exact Nat.cast_pos.mp hhr
  have hprev : h Q - 1 < m Q := (Nat.sub_lt hh Nat.one_pos).trans_le a.hm
  have hH' : Q^(2^(h Q-1)) ≤ H :=
    (Nat.pow_le_pow_right (by have := a.q2; omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))).trans hH
  have hc := a.public_cost hb hb' hprev hH'
  rw [Nat.sub_add_cancel hh] at hc
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  rw [le_div_iff₀ hp]
  linarith only [hc,mul_le_mul_of_nonneg_right a.n1 hp.le,hp]

theorem rate_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ^3) (H : ℕ) :
    3 * ((H:ℝ) * rho Q (h Q) / B Q B₀ (h Q)) ≤ slope Q B₀ δ * H * δ := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) H)]

theorem pair_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ^3) {H : ℕ}
    (hH : Q^(2^(h Q)) ≤ H) {L : ℕ} (hl : 0 < L)
    (hc : log (2 * (L:ℝ)) ≤ (H:ℝ) * rho Q (h Q) / B Q B₀ (h Q)) :
    log ((L*L:ℕ):ℝ) + 18 ≤ slope Q B₀ δ * H * δ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul,log_mul hp.ne' hp.ne']
  linarith only [a.room hb hb' hH,hl',a.rate_cost hb hs H]

theorem upper_cost {B₀ : ℝ} (hb : 1 ≤ B₀) {P H K L : ℕ}
    (hH : H ≤ K) (hK : (K:ℝ) ≤ X Q (h Q * k Q)) (hl : 0 < L)
    (hc : log (2 * (L:ℝ)) ≤ ((P*H:ℕ):ℝ) * rho Q (m Q) / B Q B₀ (m Q)) :
    (K:ℝ)^6 * log L ≤ P := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul] at hl'
  have hr := rho_pos Q (m Q)
  have h₁ := hl'.trans (div_le_self (by positivity) (a.B_one hb _))
  have h₂ : log L ≤ P * (K:ℝ) * rho Q (m Q) := by
    apply h₁.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (by positivity)) hr.le
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K:ℝ)^6),
    mul_le_mul_of_nonneg_left (a.record_loss (Nat.cast_nonneg K) hK)
      (Nat.cast_nonneg (α := ℝ) P),Nat.cast_nonneg (α := ℝ) P]

theorem band_bound {P C : ℕ} (hp : 0 < P) (hx : (P:ℝ) ≤ X Q (n Q))
    (hcount : (P:ℝ) ≤ 8 * log P * C) :
    1 + (2*P:ℝ)/C ≤ radius Q := by
  have hc : (0:ℝ) < C := by
    apply Nat.cast_pos.mpr
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hcount
    exact (Nat.cast_pos.mpr hp).not_ge hcount
  apply le_trans _ (a.radius_log (Nat.cast_pos.mpr hp) hx)
  apply add_le_add_right
  rw [div_le_iff₀ hc]
  linarith only [hcount]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Prefix.Costs
/-! # Uniform numerical bounds for the prime-row comparison -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Scheduled

variable {Q P : ℕ} {B₀ ε : ℝ}

private def majorant (Q : ℕ) : ℝ := exp (5 * exp (u Q / 4))

private theorem majorant_sq (a : Large Q) : majorant Q ^ 2 ≤ (Q:ℝ) := by
  have hw : 10 ≤ exp (3 * u Q / 4) := by
    linarith only [a.hu, add_one_le_exp (3*u Q/4)]
  have he := mul_le_mul_of_nonneg_right hw (exp_pos (u Q/4)).le
  rw [← exp_add, show 3 * u Q / 4 + u Q / 4 = u Q by ring, a.exp_u] at he
  have hq : (0:ℝ) < Q := zero_lt_one.trans a.q1
  rw [← log_le_log_iff (by unfold majorant; positivity) hq, Real.log_pow,
    majorant, log_exp, Nat.cast_ofNat]
  linarith only [he]

private theorem u_le_majorant (a : Large Q) : u Q ≤ majorant Q := by
  unfold majorant
  linarith only [a.hu, add_one_le_exp (u Q / 4), add_one_le_exp (5 * exp (u Q / 4))]

private theorem majorant_le (a : Large Q) : majorant Q ≤ (Q:ℝ) :=
  (le_self_pow₀ (a.u1.trans (u_le_majorant a)) (show (2:ℕ) ≠ 0 by decide)).trans
    (majorant_sq a)

theorem log_prime_scale (a : Large Q) (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    log P ≤ exp (exp (u Q / 4)) := by
  have hn : (n Q:ℝ)^7 ≤ u Q ^ 14 := by
    rw [show (14:ℕ) = 2*7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) a.nhi 7
  refine (Real.log_le_log (Nat.cast_pos.mpr hp) hX).trans ?_
  rw [log_X]
  apply exp_le_exp.mpr
  linarith only [a.late_E (show n Q ≤ n Q from le_rfl), hn,
    a.tiny_pow (show 14 ≤ 20 by decide), (by positivity : 0 ≤ (n Q:ℝ)^7)]

private theorem product_bound (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    (B Q B₀ (h Q))^2 * log P ≤ majorant Q := by
  have hB : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
    rw [← log_le_log_iff (B_pos Q (zero_lt_one.trans_le hb) _) (exp_pos _), log_exp]
    exact a.log_B hb hb' a.hm
  refine (mul_le_mul_of_nonneg_left (log_prime_scale a hp hX) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (B_pos _ (zero_lt_one.trans_le hb) _).le hB 2) (exp_pos _).le).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add, majorant]
  exact congrArg exp (by ring)

/-- On the actual schedule the explicit prime-row cost conditions reduce
to upper and lower bounds for the single prime scale and the seed cap. -/
theorem costs (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hP : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hε : 20000000 ≤ ε^2 * u Q) :
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt (top a.ranges hP)
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
  have hB := a.B_one hb (h Q)
  have hqK : (Q:ℝ)^2 ≤ cutoff Q := by exact_mod_cast cutoff_lower a.ranges
  refine ⟨cutoff_large a.ranges, hP, ?_, hq, hqK, hB, ?_, ?_⟩
  · have h₁ : exp (exp (u Q / 4)) ≤ majorant Q :=
      exp_le_exp.mpr (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    exact (log_prime_scale a hp hX).trans ((h₁.trans (majorant_le a)).trans
      ((le_self_pow₀ a.q1.le (by decide : (2:ℕ) ≠ 0)).trans hqK))
  · have ht : 4 ≤ exp (3 * exp (u Q / 4)) := by
      linarith only [a.hu, add_one_le_exp (u Q/4), add_one_le_exp (3 * exp (u Q/4))]
    have he : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
      rw [← log_le_log_iff (zero_lt_one.trans_le hB) (exp_pos _), log_exp]
      exact a.log_B hb hb' a.hm
    refine (mul_le_mul ht he (zero_le_one.trans hB) (exp_pos _).le).trans
      (le_trans ?_ (majorant_le a))
    rw [← exp_add, majorant, show (3:ℝ)*exp (u Q/4) + 2*exp (u Q/4) = 5*exp (u Q/4) by ring]
  · have h := hε.trans (mul_le_mul_of_nonneg_left (u_le_majorant a) (sq_nonneg _))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (product_bound a hb hb' hp hX) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans (a.u1.trans (u_le_majorant a)))).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (majorant_sq a) (sq_nonneg _)

theorem costs_eventually (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
      cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
      Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  filter_upwards [large, u_atTop.eventually_ge_atTop (20000000 / ε^2)]
    with Q a hu B₀ P hb hb' hP hX
  exact costs a hb hb' hP hX ((div_le_iff₀ (pow_pos hε 2)).mp hu |>.trans_eq (mul_comm _ _))

end Scheduled

end Chowla.Prefix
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

namespace Chowla.Extract
open Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy.Row Chowla.Levels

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
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (lossConstant s) (by norm_num : (1:ℝ) < 2)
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

end Chowla.Extract
end
end

-- Chowla.Lift.Coordinates
/-! # Polynomial lifting in a fixed number of horizontal coordinates -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {d b : ℕ} {Q h T : ℝ}

def intPoly (d : ℕ) (a : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range (d+1), mono i (a i)

theorem intPoly_degree (d : ℕ) (a : ℕ → ℤ) : (intPoly d a).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (mono_degree i (a i)).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem intPoly_cast (d : ℕ) (a : ℕ → ℤ) :
    integerPart (intPoly d a) = series d (fun i => (a i:ℝ)) := by
  rw [integerPart,intPoly,← coe_mapRingHom,map_sum]
  simp [coe_mapRingHom,series,mono]

theorem intPoly_eval (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    (integerPart (intPoly d a)).eval t = rightEval d a t := by
  rw [intPoly_cast,series_eval]
  rfl

theorem rightEval_of_coeff {p : ℤ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    rightEval d p.coeff t = (integerPart p).eval t := by
  have h : (integerPart p).natDegree ≤ d := natDegree_map_le.trans hp
  have hc : (integerPart p).coeff = fun i => (p.coeff i:ℝ) := by
    ext i
    simp [integerPart]
  rw [← eval_of_coeff h,hc]
  rfl

def component (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :=
  series d (fun j => v a j i)

theorem component_degree (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :
    (component d v i a).natDegree ≤ d := series_degree _ _

theorem component_eval (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) (t : ℝ) :
    (component d v i a).eval t = vectorEval d (v a) t i := series_eval _ _ _

def inputCost (d : ℕ) := interpolation d * 2^d

theorem inputCost_ge (d : ℕ) : 1 ≤ inputCost d :=
  one_le_mul_of_one_le_of_one_le (interpolation_ge d) (one_le_pow₀ (by norm_num))

theorem floor_error (t : ℝ) : |t - (⌊t⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one t]

/-- A bounded real polynomial on the common window has small translated coefficients
at the integral basepoint. The extra power of two pays for the shift. -/
theorem horizontal_near {p : ℝ[X]} {r : ℤ[X]} {u : ℝ}
    (hq : 0 < Q) (hh : 2 ≤ h/Q) (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d)
    (he : ∀ t : ℝ, |t-u| ≤ h/Q → |b*p.eval t - (integerPart r).eval t| ≤ T^2)
    {i : ℕ} (hi : i ≤ d) :
    Near ((b:ℝ) * (taylor (⌊u⌋:ℝ) p).coeff i) (inputCost d * T^2 * (Q/h)^i) := by
  let g := C (b:ℝ)*p - integerPart r
  have hd : g.natDegree ≤ d := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hp) (natDegree_map_le.trans hr))
  have h0 : 0 < h := by linarith [(le_div_iff₀ hq).mp hh]
  have hg (t : ℝ) (ht : |t-(⌊u⌋:ℝ)| ≤ h/Q/2) : |g.eval t| ≤ T^2 := by
    have hu : |t-u| ≤ h/Q := by
      apply (abs_sub_le _ (⌊u⌋:ℝ) _).trans
      rw [abs_sub_comm (⌊u⌋:ℝ)]
      linarith [floor_error u]
    simpa only [g,Polynomial.eval_sub,eval_mul,eval_C] using he t hu
  have hm := translated_bound hd (by positivity) hg hi
  unfold g at hm
  rw [map_sub,taylor_mul,taylor_C,coeff_sub,coeff_C_mul,integer_taylor] at hm
  refine ⟨(taylor ⌊u⌋ r).coeff i,?_⟩
  calc
    _ ≤ interpolation d * T^2 / (h/Q/2)^i := (le_div_iff₀ (by positivity)).mpr hm
    _ = (interpolation d * 2^i) * T^2 * (Q/h)^i := by
      rw [div_pow,div_pow,div_pow]
      field_simp
    _ ≤ _ := by
      have := zero_lt_one.trans_le (interpolation_ge d)
      unfold inputCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
          (by positivity)) (by positivity)) (by positivity)

variable [Fintype ι] {B : Bracket ι} {E : Edges α} {x : α → ℝ}
  {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ}

theorem Raw.compatible (he : Raw B d b E x v z Q h T)
    (hq : 0 < Q) (hh : 2 ≤ h/Q) (hb : 0 < b) (hbt : (b:ℝ) ≤ T) (i : ι) :
    Compatible E x (component d v i) d b Q h (inputCost d * T^2) := by
  intro a l p q hp
  obtain ⟨c,D,⟨e⟩⟩ := he hp
  let u := h*x a/q
  refine ⟨⌊u⌋,?_,?_⟩
  · rw [abs_sub_comm]
    exact (floor_error u).trans (by linarith)
  intro j _ hj
  apply horizontal_near hq hh (edge_degree (component_degree d v i) _ _ _ _)
    (intPoly_degree d (fun j => c j i)) _ hj
  intro t ht
  rw [edge_eval,component_eval,component_eval,e.horizontal,intPoly_eval]
  simp only [Pi.add_apply,rightVector]
  have hT : 0 ≤ T := (Nat.cast_nonneg b).trans hbt
  calc
    _ = |(b:ℝ)*(e.e i).eval t| := by
      congr 1
      field_simp
      ring
    _ ≤ T^2 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg b),sq]
      exact mul_le_mul hbt (e.esmall t ht i) (abs_nonneg _) hT

end

section

open Filter ErdosGRH Chowla.PrimeTwist

variable {ι α : Type*} {I : Finset ι} {P : Finset ℕ} {d b₀ i n j : ℕ}
  {Y Q h K M T L a c N : ℝ}
  {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {S : Finset α}

def Coord (p : α → ℝ[X]) (x : α → ℝ) (S : Finset α) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ (b : ℕ) (τ : ℝ), 0 < b ∧ (b:ℝ) ≤ K ∧ |τ| ≤ K * Y^(d+1) ∧
    ∀ r ∈ S, Approx (p r) d b (h*x r) h τ K

def Coordinates (E : Edges α) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (P : Finset ℕ) (I : Finset ι) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ S : Finset α, Y * (P.card:ℝ)^2 / K ≤ countEdges E S S ∧
    ∀ i ∈ I, Coord (component d v i) x S d Y h K

theorem Coord.restrict {p : α → ℝ[X]} {S' : Finset α}
    (hC : Coord p x S d Y h K) (hy : 0 ≤ Y) (hK : K ≤ M) (hs : S' ⊆ S) :
    Coord p x S' d Y h M := by
  obtain ⟨b,τ,hb,hb',ht,h⟩ := hC
  refine ⟨b,τ,hb,hb'.trans hK,ht.trans (mul_le_mul_of_nonneg_right hK (by positivity)),?_⟩
  intro r hr
  obtain ⟨c,R,hR,he⟩ := h r (hs hr)
  exact ⟨c,R,hR,fun t ht => (he t ht).trans hK⟩

theorem add_coordinate [DecidableEq α] [DecidableEq ι] {i : ι} {K' : ℝ}
    (hy : 0 < Y) (hm : 0 < M) (hm' : M ≤ K') (hl : M*L ≤ K') (hK : K ≤ K')
    (hI : ∀ r ∈ I, Coord (component d v r) x S d Y h K)
    (hstep : Result (induced E S) x (component d v i) P d Y h L M) :
    Coordinates E x v P (insert i I) d Y h K' := by
  obtain ⟨V,b,τ,he,hb,hb',ht,hp⟩ := hstep
  rw [count_induced] at he
  refine ⟨V ∩ S,(div_le_div_of_nonneg_left (by positivity) hm hm').trans he,?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · refine ⟨b,τ,hb,hb'.trans hm',ht.trans
      (mul_le_mul_of_nonneg_right hl (by positivity)),?_⟩
    intro u hu
    obtain ⟨c,R,hR,hs⟩ := hp u (mem_inter.mp hu).1
    exact ⟨c,R,hR,fun t ht => (hs t ht).trans hl⟩
  exact (hI r hr).restrict hy.le hK inter_subset_right

theorem fixed_power (A : ℝ) : ∃ j : ℕ, ∀ T : ℝ, 2 ≤ T → A ≤ T^j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ) < 2)
  exact ⟨j,fun _ ht => hj.le.trans (pow_le_pow_left₀ (by norm_num) ht j)⟩

theorem inverse_gap (hN : 1 ≤ N) (hT : 0 < T) (ht : T ≤ N^c) (hc : c * (n:ℝ) ≤ a) :
    N^(-a) ≤ 1/T^n := by
  have hN' := zero_lt_one.trans_le hN
  rw [Real.rpow_neg hN'.le,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ hT.le ht n).trans (by
    rw [← Real.rpow_mul_natCast hN'.le]
    exact Real.rpow_le_rpow_of_exponent_le hN hc)

/-- Any fixed cost in T fits into a single Q by choosing a smaller exponent. -/
theorem eventually_power (hGRH : DirichletLNonvanishingRightOfHalf)
    (j : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q →
    Q ^ 3 ≤ Y → ∀ T : ℝ, 2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → A*T^j ≤ Q := by
  obtain ⟨hc,hc'⟩ := next_margin zero_lt_one j
  refine ⟨_,hc,?_⟩
  filter_upwards [eventually_scale hGRH,eventually_counts hGRH (eventually_afford hc' hA)]
    with Y hs hy
  intro Q hlo hup T ht ht'
  have hy' := hs Q hlo hup
  have hT : 0 < T := by linarith
  have h2 := hy Q hlo hup (1/T) Q (by positivity) hy'.qpos hy'.count (by
    rw [Real.rpow_neg hy'.npos.le,← one_div]
    exact one_div_le_one_div_of_le hT ht')
  rwa [one_div,inv_pow,div_inv_eq_mul] at h2

theorem power_lower (hT : 2 ≤ T) (hn : 0 < n) : T ≤ T^n := by
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ T) hn

theorem decrease_gap (hN : 1 ≤ N) (hc : c ≤ a) (ht : T ≤ N^c) :
    T ≤ N^a := ht.trans (Real.rpow_le_rpow_of_exponent_le hN hc)

theorem transition_size {A : ℝ}
    (hT : 2 ≤ T) (hA : A * inputCost d ≤ T^j) (ha : 0 < A)
    (i n : ℕ) :
    let M := A/(1/T^(i+1))^n
    let K := T^(i+j+(i+1)*n+2)
    0 < M ∧ M ≤ K ∧ M * (inputCost d*T^2) ≤ K ∧ T^i ≤ K := by
  have ht : 1 ≤ T := by linarith
  have h0 := zero_lt_one.trans_le ht
  let M := A/(1/T^(i+1))^n
  let K := T^(i+j+(i+1)*n+2)
  have hm : 0 < M := by unfold M; positivity
  have hl : 1 ≤ inputCost d * T^2 := one_le_mul_of_one_le_of_one_le
    (inputCost_ge d) (one_le_pow₀ ht)
  have hmk : M * (inputCost d * T^2) ≤ K := by
    unfold M K
    rw [one_div,inv_pow,div_inv_eq_mul,← pow_mul,pow_add T (i+j+(i+1)*n) 2,
      pow_add T (i+j) ((i+1)*n),
      pow_add T i j]
    calc
      _ = (A * inputCost d) * T^((i+1)*n) * T^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hA.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))) (by positivity))
        (by positivity)
  exact ⟨hm,(le_mul_of_one_le_right hm.le hl).trans hmk,hmk,
    pow_le_pow_right₀ ht (by omega)⟩

theorem induced_density [Fintype α] [DecidableEq α]
    (hp : Positions E x P Y Q) (ht : 2 ≤ T)
    (he : Y * (P.card:ℝ)^2 / T^n ≤ countEdges E S S) :
    1 / T^(n+1) * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤
      countEdges (induced E S) univ univ := by
  have h0 : 0 < T := by linarith
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  apply le_trans _ (next_density hsize (by positivity) he)
  have hm : 2 * T^n ≤ T^(n+1) := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  gcongr

theorem scale_height (hq : 1 ≤ Q) (hh : Q^20 ≤ h) (hL : L ≤ Q) :
    Q^5 * L ≤ h := by
  calc
    _ ≤ Q^5 * Q := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hq) _)
    _ = Q^6 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hq (show 6 ≤ 20 by decide)).trans hh

def Family.{u,v} (r d : ℕ) : Prop :=
  ∃ (j : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {h T : ℝ} {b₀ : ℕ}
        (I : Finset ι), I.card = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^a → Q^20 ≤ h →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T →
        (∀ i : ι, Compatible E x (component d v i) d b₀ Q h (inputCost d*T^2)) →
        Coordinates E x v (dyadicPrimes Q) I d Y h (T^j)

universe u v

theorem family_zero (d : ℕ) : Family.{u,v} 0 d := by
  refine ⟨1,1,zero_lt_one,Eventually.of_forall ?_⟩
  intro Y Q _ _ α ι inst dec ne E x v h T b₀ I hI _ _ ht _ _ he _ _ _
  rw [Finset.card_eq_zero.mp hI]
  refine ⟨univ,?_,by simp⟩
  rw [pow_one,div_le_iff₀' (by linarith : 0 < T)]
  exact he

theorem family_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {r : ℕ} (ih : Family.{u,v} r d) : Family.{u,v} (r+1) d := by
  obtain ⟨l,a,ha,hI⟩ := ih
  obtain ⟨A,n,b,hA,hb,hp⟩ := uniform_result.{u} hGRH d 1
  obtain ⟨j,hj⟩ := fixed_power (A*inputCost d)
  obtain ⟨c,hc,hcost⟩ := eventually_power hGRH 2
    (zero_lt_one.trans_le (inputCost_ge d))
  let e := min densityGap (b/((l+1:ℕ)+1:ℝ))
  have hgap := next_margin hb (l+1)
  let w := min a (min c e)
  refine ⟨l+j+(l+1)*n+2,w,lt_min ha (lt_min hc hgap.1),?_⟩
  filter_upwards [hI,hp,hcost,eventually_scale hGRH] with Y hprev hstep hpow hs
  intro Q hlo hup α ι inst dec ne E x v h T b₀ I hcard hpos hsym ht hT hh he h₀ h₀' hf
  classical
  have hN : (1:ℝ) ≤ (dyadicPrimes Q).card := by linarith [(hs Q hlo hup).n16]
  have hT' : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT'
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
  have hc' : (I.erase i).card = r := by rw [card_erase_of_mem hi,hcard,Nat.add_sub_cancel]
  obtain ⟨S,hS,hcoord⟩ := hprev Q hlo hup (I.erase i) hc' hpos hsym ht
    (decrease_gap hN (show w ≤ a from min_le_left _ _) hT) hh he h₀ h₀' hf
  have hW : w ≤ min c e := min_le_right _ _
  have hL := hpow Q hlo hup T ht (decrease_gap hN (hW.trans (min_le_left _ _)) hT)
  have hδ := inverse_gap hN hT₀ (decrease_gap hN (hW.trans (min_le_right _ _)) hT)
    hgap.2.le
  have hδ' : 1/T^(l+1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hT') (by positivity)
  have hden : (b₀:ℝ) ≤ 1/(1/T^(l+1))^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact h₀'.trans (power_lower ht (Nat.succ_pos _))
  have hcomp : Compatible (induced E S) x (component d v i) d b₀ Q h (inputCost d*T^2) :=
    fun {_ _ _ _} h => hf i (mem_induced.mp h).2.2
  have hresult := hstep Q hlo hup (hpos.sub (induced_le E S)) (hsym.induced S)
    (one_le_mul_of_one_le_of_one_le (inputCost_ge d) (one_le_pow₀ hT'))
    (scale_height hpos.hQ hh hL) hδ hδ' (induced_density hpos ht hS) h₀ hden
    (component_degree d v i) hcomp
  obtain ⟨hm,hm',hL',hk⟩ := transition_size ht (hj T ht) (zero_lt_one.trans_le hA) l n
  rw [← insert_erase hi]
  exact add_coordinate hpos.ypos hm hm' hL' hk hcoord hresult

theorem family (hGRH : DirichletLNonvanishingRightOfHalf)
    (r d : ℕ) : Family.{u,v} r d := by
  induction r with
  | zero => exact family_zero d
  | succ r ih => exact family_step hGRH ih

end

section

open Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T M K τ x₀ : ℝ} {d b b₀ n r : ℕ}
  {p : ℝ[X]} {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}

def roundedPart (b n : ℕ) (c : ℝ) (R : ℤ[X]) (j : ℕ) : ℤ :=
  (C ⌊(b:ℝ)*c⌋).coeff j + ((b/n:ℕ):ℤ)*R.coeff j

theorem rounded_eval {R : ℤ[X]} (hd : R.natDegree ≤ d) (hn : 0 < n) (hbn : n ∣ b)
    (c t : ℝ) :
    rightEval d (roundedPart b n c R) t =
      (⌊(b:ℝ)*c⌋:ℝ) + b * ((integerPart R).eval t / n) := by
  unfold roundedPart
  rw [right_add,coefficient_clear hn hbn,rightEval_of_coeff hd,
    rightEval_of_coeff (p := C ⌊(b:ℝ)*c⌋) (by simp)]
  simp [integerPart]

theorem Approx.adjust (hp : Approx p d n (h*x₀) h τ M) (hd : p.natDegree ≤ d)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hx : Y ≤ x₀)
    (hn : 0 < n) (hbn : n ∣ b) (hm : 0 < M) (ht : |τ| ≤ M * Y^(d+1)) :
    ∃ R : ℕ → ℤ, ∀ t : ℝ, |t-h*x₀| ≤ Z*h →
      |(b:ℝ)*p.eval t - rightEval d R t - ((b:ℝ)*τ/Y)*Y * Real.log (t/(h*x₀))| ≤
        b * (windowFactor d Z * M) + 1 := by
  obtain ⟨c,R,hR,he⟩ := hp
  have h0 : 0 < Y := by linarith
  have he' (s : ℝ) (hs : |s-h*x₀| ≤ h) :
      |deviation (resid p c R n) τ (h*x₀) s| ≤ M := by
    rw [resid_formula]
    exact he s hs
  refine ⟨roundedPart b n c R,?_⟩
  intro t hlt
  have her := enlarge_error (resid_degree c n hd hR) hh hz hy hx hm ht he' hlt
  rw [rounded_eval hR hn hbn,div_mul_cancel₀ _ h0.ne']
  have hie : (b:ℝ)*p.eval t -
      ((⌊(b:ℝ)*c⌋:ℝ) + b * ((integerPart R).eval t / n)) -
      (b:ℝ)*τ * Real.log (t/(h*x₀)) =
      b * deviation (resid p c R n) τ (h*x₀) t + ((b:ℝ)*c-⌊(b:ℝ)*c⌋) := by
    rw [resid_formula]
    ring
  rw [hie]
  refine (abs_add_le _ _).trans (add_le_add ?_ (floor_error _))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left her (Nat.cast_nonneg _)

/-- The same integral polynomial subtraction works on every retained comparison. -/
def Aligned (E : Edges α) (P : Finset ℕ) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (d b₀ : ℕ) (Y h Z K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b:ℝ) ≤ K ∧ b₀ ∣ b ∧ Y * (P.card:ℝ)^2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ K * Y^d) ∧ ∀ a ∈ S, ∀ t : ℝ, |t-h*x a| ≤ Z*h →
    ∀ i : ι, |vectorEval (2*d) (normalVector d b (v a) (R a)) t i -
      W i * Y * Real.log (t/(h*x a))| ≤ K

theorem common_denominator [Fintype ι] {n : ι → ℕ}
    (hb₀ : 0 < b₀) (hb₀' : (b₀:ℝ) ≤ T) (hn : ∀ i, 0 < n i)
    (hn' : ∀ i, (n i:ℝ) ≤ M) :
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ T * M^(Fintype.card ι) ∧ b₀ ∣ b ∧ ∀ i, n i ∣ b := by
  have ht := (Nat.cast_nonneg b₀).trans hb₀'
  refine ⟨b₀ * ∏ i, n i,Nat.mul_pos hb₀ (prod_pos fun i _ => hn i),?_,
    dvd_mul_right _ _,fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem n (mem_univ i)) _⟩
  rw [Nat.cast_mul,Nat.cast_prod]
  refine mul_le_mul hb₀' ?_ (by positivity) ht
  simpa only [prod_const,card_univ] using
    (prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (n i))
      (fun i _ => hn' i))

theorem align_budget (hm : 1 ≤ M) (hz : 0 < Z)
    (hb : (b:ℝ) ≤ T * M^r) (hT : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M^r * M) ≤ K) :
    M ≤ K ∧ (b:ℝ) ≤ K ∧ (b:ℝ)*M ≤ K ∧ b * (windowFactor d Z * M) + 1 ≤ K := by
  have hM := zero_lt_one.trans_le hm
  have h1 := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (n := r) hm)
  have h2 := one_le_mul_of_one_le_of_one_le h1 hm
  have hw := window_pos d hz
  have h3 : T * M^r * M ≤ K :=
    (le_mul_of_one_le_left (zero_le_one.trans h2) (by linarith : 1 ≤ windowFactor d Z + 1)).trans hk
  refine ⟨(le_mul_of_one_le_left hM.le h1).trans h3,
    hb.trans ((le_mul_of_one_le_right (zero_le_one.trans h1) hm).trans h3),
    (mul_le_mul_of_nonneg_right hb hM.le).trans h3,?_⟩
  apply le_trans _ hk
  linarith only [h2,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ windowFactor d Z * M)]

theorem Coordinates.align [Fintype ι]
    (hc : Coordinates E x v P univ d Y h M) (hp : Positions E x P Y Q)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hm : 1 ≤ M)
    (hb₀ : 0 < b₀) (hb₀' : (b₀:ℝ) ≤ T) (ht : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M^(Fintype.card ι) * M) ≤ K) :
    Aligned E P x v d b₀ Y h Z K := by
  obtain ⟨S,hS,hcoord⟩ := hc
  have hall : ∀ i, ∃ (n : ℕ) (τ : ℝ), 0 < n ∧ (n:ℝ) ≤ M ∧ |τ| ≤ M * Y^(d+1) ∧
      ∀ a ∈ S, Approx (component d v i a) d n (h*x a) h τ M :=
    fun i => hcoord i (mem_univ i)
  choose n τ hn hn' hτ ha using hall
  obtain ⟨b,hb,hb',hd,hd'⟩ := common_denominator hb₀ hb₀' hn hn'
  obtain ⟨hmk,hbk,hbmk,hb'k⟩ := align_budget hm (zero_lt_one.trans_le hz) hb' ht hk
  have hM := zero_lt_one.trans_le hm
  have hY := hp.ypos
  have hadj (a : α) (i : ι) : ∃ r : ℕ → ℤ, a ∈ S → ∀ t : ℝ, |t-h*x a| ≤ Z*h →
      |(b:ℝ)*(component d v i a).eval t - rightEval d r t -
        (b*τ i/Y)*Y*Real.log (t/(h*x a))| ≤ K := by
    by_cases h : a ∈ S
    · obtain ⟨r,hr⟩ := (ha i a h).adjust (component_degree _ _ _ _) hh hz hy
        (hp.scale a).1 (hn i) (hd' i) hM (hτ i)
      exact ⟨r,fun _ t ht => (hr t ht).trans hb'k⟩
    exact ⟨0,fun ha => (h ha).elim⟩
  choose r hr using hadj
  refine ⟨S,b,(fun a j i => r a i j),(fun i => b*τ i/Y),hb,hbk,hd,?_,?_,?_⟩
  · rw [div_le_iff₀' hM] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _))
  · intro i
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg b),abs_of_pos hY,div_le_iff₀ hY]
    have h1 := mul_le_mul_of_nonneg_left (hτ i) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    rw [← mul_assoc] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hbmk (by positivity : 0 ≤ Y^(d+1))).trans_eq
      (by rw [pow_succ,mul_assoc]))
  intro a ha' t hlt i
  have hh' := hr a i ha' t hlt
  rw [component_eval] at hh'
  rw [normalVector_eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rightVector,Nat.cast_one,div_one]
  exact hh'

end

end Poly
end
end Chowla.Lift
end
