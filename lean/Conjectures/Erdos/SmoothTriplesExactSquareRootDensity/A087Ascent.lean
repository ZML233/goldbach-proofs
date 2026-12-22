import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A042Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A068Sample

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Ascent.Word
/-! # Block codes and normalized ordinary risk -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy
namespace ArrayChowla.Ascent

/-- A bounded code with a deterministic finite dictionary. -/
structure Code (H : ℕ) where
  book : Finset (Fin H → ℝ)
  read : ℕ → ℕ → Fin H → ℝ
  mem : ∀ X n, read X n ∈ book
  bound : ∀ word ∈ book, ∀ i, |word i| ≤ 1

namespace Code

variable {H : ℕ} (a : Code H)

def cost : ℝ := Real.log (2 * (a.book.card : ℝ))

theorem card_pos : 0 < a.book.card := Finset.card_pos.mpr ⟨_, a.mem 0 0⟩
theorem card_le_exp : (a.book.card : ℝ) ≤ Real.exp a.cost := by
  have h : 0 < (a.book.card : ℝ) := by exact_mod_cast a.card_pos
  rw [cost, Real.exp_log (by positivity)]
  linarith

theorem abs_le (X n : ℕ) (i : Fin H) : |a.read X n i| ≤ 1 :=
  a.bound _ (a.mem X n) i

theorem bdd (i : Fin H) : Bdd (fun X n => a.read X n i) :=
  ⟨1, fun X n => a.abs_le X n i⟩

end Code

/-- A residue weight that is stable on multiplication by units. -/
structure Weight where
  M : ℕ
  pos : 0 < M
  W : ℕ → ℝ
  nonneg : ∀ z, 0 ≤ W z
  periodic : Haar.Depends M W
  invariant : ∀ d, Nat.Coprime d M → ∀ z, W (d*z) = W z
  mass : ∀ (u : Cut) (k : ℕ), I u k (fun _ n => W n) ≤ k

namespace Weight

variable (w : Weight)

instance : NeZero w.M := ⟨w.pos.ne'⟩

theorem bdd : Bdd (fun _ n => w.W n) := w.periodic.bdd

theorem mean_le (u : Cut) {m : ℕ} [NeZero m] (hd : w.M ∣ m) :
    Haar.mean m w.W ≤ 1 := by
  have h := w.mass u 1
  rw [Haar.I_eq_mean u 1 m (w.periodic.of_dvd hd), Nat.cast_one, one_mul] at h
  exact h

theorem mean_block (u : Cut) (k H : ℕ) :
    I u k (fun _ n => ∑ v : Fin H, w.W (n+v)) ≤ (k : ℝ)*H := by
  rw [I_sum u k univ (fun v : Fin H => fun _ n => w.W (n+v))
    (fun v _ => (w.periodic.shift v).bdd)]
  simp only [I_shift u k w.bdd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (w.mass u k) (Nat.cast_nonneg _)

end Weight

variable {H t : ℕ} (u : Cut)

def blockLoss (f : Obs) (W : ℕ → ℝ) (a : Code H) : Obs :=
  fun X n => ∑ i : Fin H, W (n+i) * (f X (n+i) - a.read X n i)^2

/-- Mean square loss normalized by both the cutoff and the block length. -/
def err (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  I u t (blockLoss f W a) / (t * (H : ℝ))

theorem err_eq_risk (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) :
    err u t f W a = Sample.risk u t H f W a.read / (t * (H : ℝ)) := rfl

variable {f : Obs} {W : ℕ → ℝ}

theorem blockLoss_bdd (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n)) :
    Bdd (blockLoss f W a) :=
  bdd_sum univ (fun i : Fin H => fun X n => W (n+i) * (f X (n+i) - a.read X n i)^2)
    (fun i _ => (hW.comp (· + i.val)).mul (((hf.comp (· + i.val)).sub (a.bdd i)).sq))

theorem blockLoss_nonneg (a : Code H) (f : Obs) (hW : ∀ z, 0 ≤ W z) (X n : ℕ) :
    0 ≤ blockLoss f W a X n :=
  sum_nonneg fun _ _ => mul_nonneg (hW _) (sq_nonneg _)

theorem err_nonneg (t : ℕ) (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n))
    (hW₀ : ∀ z, 0 ≤ W z) : 0 ≤ err u t f W a :=
  div_nonneg (I_nonneg u t (blockLoss_bdd a hf hW) (blockLoss_nonneg a f hW₀)) (by positivity)

theorem err_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ) (W : ι → ℕ → ℝ)
    (a : Code H) (hf : Bdd f) (hW : ∀ j, Bdd (fun _ n => W j n)) :
    (∑ j, w j * err u t f (W j) a) = err u t f (Haar.mixture w W) a := by
  have h (X n : ℕ) : blockLoss f (Haar.mixture w W) a X n =
      ∑ j, w j * blockLoss f (W j) a X n := by
    simp only [blockLoss, Haar.mixture, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  unfold err
  rw [show blockLoss f (Haar.mixture w W) a = _ from funext (fun X => funext (h X))]
  rw [I_sum u t univ (fun j X n => w j * blockLoss f (W j) a X n)
    (fun j _ => (bdd_const _).mul (blockLoss_bdd a hf (hW j))), sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [I_const_mul u t _ (blockLoss_bdd a hf (hW j)), mul_div_assoc]

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.FitLimit
/-! # Simultaneous refinement of the ordinary fit

Use one ultrafilter on bounded predictions which eventually satisfies
every fixed finite precision requirement. All codes are independent of
this choice. After taking the finite stage estimates, an ordinary fit
can satisfy all of the finitely many resulting bounds simultaneously.
-/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law
open scoped Topology
namespace ArrayChowla.Ascent

variable (u : Cut)

def prediction (j : ℕ) : Obs :=
  Classical.choose (exists_fit u j (show 0 < 1 / ((j:ℝ)+1) by positivity))

def fits : Ultrafilter Obs := u.U.map (prediction u)

theorem eventually_fit (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ f in (fits u : Filter Obs), Fit u b f δ := by
  change ∀ᶠ j in (u.U : Filter ℕ), Fit u b (prediction u j) δ
  filter_upwards [(eventually_ge_atTop b).filter_mono u.large,
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).filter_mono
      u.large] with j hj h
  have hfit : Fit u j (prediction u j) (1 / ((j:ℝ)+1)) :=
    Classical.choose_spec (exists_fit u j (show 0 < 1 / ((j:ℝ)+1) by positivity))
  exact (hfit.restrict hj).weaken (le_of_lt h)

theorem eventually_unit : ∀ᶠ f in (fits u : Filter Obs), UnitBound f :=
  (eventually_fit u 0 zero_lt_one).mono (fun _ h => h.bound)

/-- A finite family of ordinary statistics can be evaluated after
arbitrarily accurate fits. -/
def value (F : Obs → ℝ) : ℝ := limUnder (fits u : Filter Obs) F

theorem tendsto_value {F : Obs → ℝ} {C : ℝ} (hC : ∀ f, UnitBound f → |F f| ≤ C) :
    Tendsto F (fits u : Filter Obs) (𝓝 (value u F)) := by
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-C) C ∈ (fits u).map F := by
    change ∀ᶠ f in (fits u : Filter Obs), F f ∈ Set.Icc _ _
    exact (eventually_unit u).mono (fun f hf => abs_le.mp (hC f hf))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

variable {H : ℕ} {W : ℕ → ℝ} {f g : Obs}

def risk (t : ℕ) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  value u (fun f => err u t f W a)

theorem letter_sq_le (a : Code H) (hf : UnitBound f) (X n : ℕ) (i : Fin H) :
    (f X (n+i)-a.read X n i)^2 ≤ 4 := by
  rw [← sq_abs]
  have h := (abs_sub _ _).trans (add_le_add (hf X (n+i)) (a.abs_le X n i))
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)

theorem tendsto_err (t : ℕ) (hW : Bdd (fun _ n => W n)) (a : Code H) :
    Tendsto (fun f => err u t f W a) (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  obtain ⟨c, hc⟩ := hW
  have hc' : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  refine tendsto_value u (C := t * ((H:ℝ) * (c*4)) / (t * (H:ℝ))) fun f hf => ?_
  rw [err, abs_div, abs_of_nonneg (show 0 ≤ t * (H:ℝ) by positivity)]
  refine div_le_div_of_nonneg_right (I_abs_bound u t (fun X n => ?_)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (H:ℝ)*(c*4) = ∑ _i : Fin H, c*4 := by simp
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul (hc X (n+i)) (letter_sq_le a hf X n i) (sq_nonneg _) hc'

theorem risk_nonneg (t : ℕ) (hW : Bdd (fun _ n => W n)) (hW₀ : ∀ z, 0 ≤ W z)
    (a : Code H) : 0 ≤ risk u t W a := by
  refine ge_of_tendsto (tendsto_err u t hW a) ?_
  exact (eventually_unit u).mono (fun _ hf => err_nonneg u t a hf.bdd hW hW₀)

theorem risk_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ)
    (W : ι → ℕ → ℝ) (a : Code H) (hW : ∀ i, Bdd (fun _ n => W i n)) :
    (∑ i, w i * risk u t (W i) a) = risk u t (Entropy.Haar.mixture w W) a := by
  apply tendsto_nhds_unique (f := fun f => ∑ i, w i * err u t f (W i) a)
    (tendsto_finsetSum _ (fun i _ => (tendsto_err u t (hW i) a).const_mul (w i)))
  have hb : Bdd (fun _ n => Entropy.Haar.mixture w W n) :=
    bdd_sum univ (fun i _ n => w i * W i n) fun i _ => (bdd_const _).mul (hW i)
  apply (tendsto_err u t hb a).congr'
  exact (eventually_unit u).mono (fun _ hf => (err_mixture u t w W a hf.bdd hW).symm)

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Dilate
/-! # Refinement of predictions after a fixed dilation -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law
open scoped Topology
namespace ArrayChowla.Ascent

variable {H t d : ℕ} {W : ℕ → ℝ} {f g : Obs} (u : Cut)

private theorem abs_sq_diff {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(x-z)^2 - (y-z)^2| ≤ 4*|x-y| := by
  rw [sq_sub_sq, sub_sub_sub_cancel_right, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  linarith [(abs_sub _ _).trans (add_le_add hx hz),
    (abs_sub _ _).trans (add_le_add hy hz)]

theorem I_shiftSum (t H : ℕ) (hf : Bdd f) :
    I u t (fun X n => ∑ i : Fin H, f X (n+i)) = (H:ℝ) * I u t f := by
  rw [I_sum u t univ (fun i : Fin H => fun X n => f X (n+i))
    (fun i _ => hf.comp (· + i.val))]
  simp only [I_shift u t hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abs_err_sub (t : ℕ) (a : Code H) {C : ℝ} (hW : ∀ z, |W z| ≤ C)
    (hf : UnitBound f) (hg : UnitBound g) :
    |err u t f W a - err u t g W a| ≤
      (4*C*H / (t*(H:ℝ))) * I u t (fun X n => |f X n - g X n|) := by
  have hw : Bdd (fun _ n => W n) := ⟨C, fun _ n => hW n⟩
  have hC := (abs_nonneg _).trans (hW 0)
  have hfb := blockLoss_bdd a hf.bdd hw
  have hgb := blockLoss_bdd a hg.bdd hw
  let e : Obs := fun X n => |f X n - g X n|
  have he : Bdd e := (hf.bdd.sub hg.bdd).abs
  have hsum : Bdd (fun X n => ∑ i : Fin H, e X (n+i)) :=
    bdd_sum univ (fun i : Fin H => fun X n => e X (n+i))
      (fun i _ => he.comp (· + i.val))
  unfold err
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ t*(H:ℝ) by positivity),
    div_mul_eq_mul_div, ← I_sub u t hfb hgb, mul_assoc (4*C), ← I_shiftSum u t H he,
    ← I_const_mul u t _ hsum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_I_le u t (hfb.sub hgb)).trans ?_
  apply I_mono u t (hfb.sub hgb).abs ((bdd_const _).mul hsum)
  intro X n
  rw [blockLoss, blockLoss, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  refine le_trans (mul_le_mul (hW _) (abs_sq_diff (hf _ _) (hg _ _)
    (a.abs_le X n i)) (abs_nonneg _) hC) ?_
  unfold e
  exact le_of_eq (by ring)

def pull (d : ℕ) (f : Obs) : Obs := fun X n => L d * f X (d*n)

theorem pull_unit (d : ℕ) (hf : UnitBound f) : UnitBound (pull d f) := by
  intro X n
  rw [pull, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _)).trans (abs_L d)

theorem tendsto_pull_dist (t : ℕ) (hd : 0 < d) :
    Tendsto (fun f => I u t (fun X n => |pull d f X n - f X n|))
      (fits u : Filter Obs) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2)^2 / (4*((t:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 4*t*δ ≤ (ε/2)^2 := by
    rw [mul_comm _ δ, show δ = (ε/2)^2 / (4*((t:ℝ)+1)) from rfl, div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (sq_nonneg _)
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  filter_upwards [eventually_fit u (d*t) hδ, eventually_fit u t hδ] with f hf hg
  have h := hf.dilate hd
  have hn := I_nonneg u t (h.bound.bdd.sub hg.bound.bdd).abs (fun _ _ => abs_nonneg _)
  unfold pull
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (h.dist_le hg (half_pos hε).le he).trans_lt (half_lt_self hε)

/-- The same limiting error is obtained after pulling the target down
by any fixed positive divisor. No uniformity in the divisor is required. -/
theorem tendsto_err_pull (t : ℕ) (hd : 0 < d) (hW : Bdd (fun _ n => W n))
    (a : Code H) : Tendsto (fun f => err u t (pull d f) W a)
      (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  have h := tendsto_err u t hW a
  obtain ⟨C, hC⟩ := hW
  have he : Tendsto (fun f => err u t (pull d f) W a - err u t f W a)
      (fits u : Filter Obs) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (tendsto_pull_dist u t hd).const_mul (4*C*H / (t*(H:ℝ)))
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_unit u] with f hf
    rw [Real.norm_eq_abs]
    exact abs_err_sub u t a (fun n => hC 0 n) (pull_unit d hf) hf
  simpa only [sub_add_cancel, zero_add] using he.add h

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Extend
/-! # Raising the residue weight by a tuple of independent bins -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy
open scoped BigOperators
namespace ArrayChowla.Ascent.Weight

variable {ι : Type*} [Fintype ι] (w : Weight) {b : ι → Bin}

/-- The new weight uses the product of the old period and all bin primes. -/
def extend (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M) : Weight where
  M := w.M * Fixed.q b
  pos := Nat.mul_pos w.pos (Fixed.q_pos _)
  W := fun z => w.W z * Fixed.L b z
  nonneg := fun z => mul_nonneg (w.nonneg _) (Fixed.L_nonneg _ _)
  periodic := (w.periodic.of_dvd (dvd_mul_right _ _)).mul
    ((Fixed.L_dep b).of_dvd (dvd_mul_left _ _))
  invariant := by
    intro d hd z
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hd
    rw [w.invariant d h₁ z, (Fixed.L_flags b).mul
      (fun _ hp => h₂.symm.coprime_dvd_left (Fixed.prime_dvd_q b hp)) z]
  mass := by
    intro u k
    let : NeZero (w.M * Fixed.q b) := ⟨(Nat.mul_pos w.pos (Fixed.q_pos _)).ne'⟩
    have hL := hs.L_density (M := w.M * Fixed.q b) (dvd_mul_left _ _)
    have hm : w.M ∣ w.M * Fixed.q b := dvd_mul_right _ _
    have hw := w.periodic.of_dvd hm
    rw [Haar.I_eq_mean u k _ (hw.mul (hL.depends.of_dvd hL.divides)),
      Haar.mean_mul _ hm hL.divides hc.symm w.periodic hL.depends, hL.integral, mul_one]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (w.mean_le u hm)

theorem extend_bound {B R : ℝ} (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hw : ∀ z, w.W z ≤ B) (hR : Fixed.cap b ≤ R) (z : ℕ) :
    (w.extend hs hc).W z ≤ B * R^2 :=
  mul_le_mul (hw z) ((Fixed.L_le _ _).trans
    (pow_le_pow_left₀ (Fixed.cap_pos b).le hR 2))
    (Fixed.L_nonneg _ _) ((w.nonneg z).trans (hw z))

theorem d_dvd_q (b : ι → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q)
    (fun i _ => (b i).dvd_q _)

theorem row_invariant (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (c : Fixed.Choice b) (z : ℕ) :
    w.W (Fixed.d b c * z) * Fixed.U b c (Fixed.d b c * z) = w.W z * Fixed.U b c z := by
  rw [w.invariant _ (hc.coprime_dvd_left (d_dvd_q b c)), hs.U_mul c]

theorem row_bdd (b : ι → Bin) (c : Fixed.Choice b) :
    Bdd (fun _ n => w.W n * Fixed.U b c n) := by
  let : NeZero (Fixed.q b) := ⟨(Fixed.q_pos b).ne'⟩
  exact w.bdd.mul (Fixed.U_dep b c).bdd

/-- Total normalized incidence weight on the block. -/
theorem block_mass (u : Cut) {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    I u t (fun _ n => (t:ℝ)⁻¹ * ∑ v : Fin N, w.W (n+v) / N) ≤ 1 := by
  have hsum : Bdd (fun _ n => ∑ v : Fin N, w.W (n+v)) :=
    bdd_sum univ (fun v : Fin N => fun _ n => w.W (n+v))
      fun v _ => (w.periodic.shift v).bdd
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [I_const_mul u t _ (hsum.mul (bdd_const _)), I_mul_const u t hsum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (w.mean_block u t N) (by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

end ArrayChowla.Ascent.Weight
end
end

-- Chowla.Ascent.Pull
/-! # Pulling an upper row to the shorter block -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Erase
namespace ArrayChowla.Ascent

variable {H N d D : ℕ} {W : ℕ → ℝ} {f : Obs}

/-- Loss on a single row with the divisibility mark included. -/
def rowLoss (hd : 0 < d) (hsize : N ≤ d*H)
    (W : ℕ → ℝ) (a : Code H) (f : Obs) : Obs :=
  fun X n => ∑ v : Fin N, W (n+v) * mark d (n+v) *
    (f X (n+v) - L d * a.read X (base d n) (index hd hsize v))^2

theorem rowLoss_bdd (hd : 0 < d) (hsize : N ≤ d*H)
    (hw : Bdd (fun _ n => W n)) (a : Code H) (hf : Bdd f) :
    Bdd (rowLoss hd hsize W a f) :=
  bdd_sum univ (fun v : Fin N => fun X n => W (n+v) * mark d (n+v) *
    (f X (n+v) - L d * a.read X (base d n) (index hd hsize v))^2)
    (fun v _ => ((hw.comp (·+v.val)).mul (bdd_mark d v.val)).mul
      (((hf.comp (·+v.val)).sub ((bdd_const _).mul
        ((a.bdd (index hd hsize v)).comp (base d)))).sq))

theorem rowLoss_le (hd : 0 < d) (hsize : N ≤ d*H)
    (hw : ∀ z, 0 ≤ W z) (hinv : ∀ z, W (d*z) = W z)
    (a : Code H) (f : Obs) (X n : ℕ) (hn : 0 < n) :
    rowLoss hd hsize W a f X n ≤ d * blockLoss (pull d f) W a X (base d n) := by
  rw [rowLoss, blockLoss, mul_sum]
  refine sum_hits_le hd hn hsize _ _ (fun v h => ?_) (fun v h => ?_) (fun i => ?_)
  · simp [mark, h]
  · have he : n+v.val = d*(base d n + (index hd hsize v).val) := hit_position hd hn h
    have hs (x y : ℝ) : (x - L d * y)^2 = (L d * x - y)^2 := by
      rw [← show L d * (L d * x - y) = x - L d*y by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul], mul_pow, L_sq hd, one_mul]
    have hm : mark d (n+v.val) = d := ite_eq_left h
    simp only [hm]
    simp only [he, hinv, pull, hs]
    ring
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw _) (sq_nonneg _))

theorem I_rowLoss (u : Cut) (t : ℕ) (hd : 0 < d) (hD : D ≤ d)
    (hsize : N ≤ d*H) (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n))
    (hinv : ∀ z, W (d*z) = W z) (a : Code H) (hf : UnitBound f) :
    I u (D*t) (rowLoss hd hsize W a f) ≤
      (d:ℝ)^2 * I u t (blockLoss (pull d f) W a) := by
  have hF := blockLoss_bdd a (pull_unit d hf).bdd hb
  have hG := hF.comp (base d)
  have hbd := (bdd_const (d:ℝ)).mul hG
  refine le_trans (I_le u (D*t) (rowLoss_bdd hd hsize hb a hf.bdd)
    hbd (fun X n hn _ => rowLoss_le hd hsize hw hinv a f X n hn)) ?_
  refine le_trans (I_prefix u (Nat.mul_le_mul_right t hD) hbd fun X n =>
    mul_nonneg (Nat.cast_nonneg _) (blockLoss_nonneg a _ hw X (base d n))) ?_
  rw [I_const_mul u _ _ hG, I_base u t hd hF, sq, mul_assoc]

theorem norm_rowLoss (u : Cut) {t : ℕ}
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hd : 0 < d) (hDd : D ≤ d)
    (hsize : D*H ≤ d*H) {K : ℝ} (hk : (d:ℝ) ≤ K*D)
    (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n)) (hinv : ∀ z, W (d*z) = W z)
    (a : Code H) (hf : UnitBound f) :
    I u (D*t) (rowLoss hd hsize W a f) / ((↑(D*t) : ℝ)*↑(D*H)) ≤
      K^2 * err u t (pull d f) W a := by
  refine le_trans (div_le_div_of_nonneg_right
    (I_rowLoss u t hd hDd hsize hw hb hinv a hf) (by positivity)) ?_
  have hn := I_nonneg u t (blockLoss_bdd a (pull_unit d hf).bdd hb)
    (blockLoss_nonneg a _ hw)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hn)
      (by positivity)) ?_
  exact le_of_eq (by unfold err; push_cast; field_simp)

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Packet
/-! # Public residues and the tuple of row messages -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy
open scoped BigOperators
namespace ArrayChowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] {H N : ℕ}
  (w : Weight) (b : ι → Bin) (a : Code H)

abbrev Public := Fin (w.M * Fixed.q b)
abbrev Private := Fixed.Choice b → ↥a.book

def label (X n : ℕ) : Public w b × Private b a :=
  (⟨n % (w.M * Fixed.q b), Nat.mod_lt _ (Nat.mul_pos w.pos (Fixed.q_pos _))⟩,
    fun c => ⟨a.read X (base (Fixed.d b c) n), a.mem _ _⟩)

def messages (_ : Public w b) (c : Fixed.Choice b) (i : Private b a) : ↥a.book := i c

def read (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (_ : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) : ℝ :=
  L (Fixed.d b c) * x.val (index (Fixed.d_pos b c) (hsize c) v)

def lower (z : Public w b) (v : Fin N) : ℝ := w.W (z.val + v)

theorem read_bound (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (z : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) :
    |read w b a hsize z v c x| ≤ 1 := by
  rw [read, abs_mul, abs_L_eq (Fixed.d_pos b c), one_mul]
  exact a.bound x.val x.property _

theorem residue (X n v : ℕ) :
    (label w b a X n).1.val + v ≡ n + v [MOD w.M * Fixed.q b] :=
  (Nat.mod_modEq n (w.M * Fixed.q b)).add_right v

theorem upper_at (X n : ℕ) (v : Fin N) :
    lower w b (label w b a X n).1 v *
      Fixed.L b ((label w b a X n).1.val + v) = w.W (n+v) * Fixed.L b (n+v) :=
  congrArg₂ (· * ·) (w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _)))
    (Fixed.L_dep b _ _ ((residue w b a X n v).of_dvd (dvd_mul_left _ _)))

variable [DecidableEq ι]

def weights (N : ℕ) : Public w b → Fin N → Fixed.Choice b → ℝ :=
  incidence (Fixed.r b) Fin.val (lower w b)

theorem mass (hs : Fixed.Separate b) (X n : ℕ) (v : Fin N) :
    rowMass (weights w b N (label w b a X n).1 v) =
      (w.W (n+v) * Fixed.L b (n+v)) / N := by
  apply Eq.trans (incidence_mass (Fixed.r b) Fin.val (lower w b)
    (fun i => (b i).prime) hs.sep (label w b a X n).1 v)
  exact congrArg (· / (N:ℝ)) (upper_at w b a X n v)

theorem at_position (X n : ℕ) (v : Fin N) (c : Fixed.Choice b) :
    weights w b N (label w b a X n).1 v c =
      (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N *
        (w.W (n+v) * Fixed.U b c (n+v) * Erase.mark (Fixed.d b c) (n+v)) := by
  let y := (label w b a X n).1.val + v
  have hw : w.W y = w.W (n+v) :=
    w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _))
  have hq : y ≡ n+v.val [MOD Fixed.q b] :=
    (residue w b a X n v).of_dvd (dvd_mul_left _ _)
  have hu := Fixed.U_dep b c _ _ hq
  have hd := Haar.Depends.mark (Fixed.d b c) _ _ (hq.of_dvd (Weight.d_dvd_q b c))
  change (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N * w.W y *
    Erase.mark (Fixed.d b c) y * Fixed.U b c y = _
  rw [hw, hu, hd]
  ring

def input (u : Cut) (t : ℕ)
    (hsize : ∀ c, N ≤ Fixed.d b c * H) (f : Obs) : ℝ :=
  Ordinary.risk u t (fun _ _ => (t:ℝ)⁻¹) (label w b a) (weights w b N)
    (fun v X n => f X (n+v)) (readRows (messages w b a) (read w b a hsize))

theorem input_eq (u : Cut) (t : ℕ) (hsize : ∀ c, N ≤ Fixed.d b c * H) {f : Obs}
    (hf : UnitBound f) :
    input w b a u t hsize f = 𝔼 c : Fixed.Choice b,
      I u t (rowLoss (Fixed.d_pos b c) (hsize c)
        (fun z => w.W z * Fixed.U b c z) a f) / (t * (N:ℝ)) := by
  let F (c : Fixed.Choice b) := rowLoss (Fixed.d_pos b c) (hsize c)
    (fun z => w.W z * Fixed.U b c z) a f
  have hb (c) : Bdd (F c) :=
    rowLoss_bdd _ _ (w.row_bdd b c) _ hf.bdd
  rw [expect_eq_sum_div_card, ← sum_div, ← I_sum u t univ F (fun c _ => hb c)]
  have hs := bdd_sum univ F (fun c _ => hb c)
  rw [div_eq_mul_inv, div_eq_mul_inv, ← I_mul_const u t hs,
    ← I_mul_const u t (hs.mul (bdd_const _))]
  apply I_congr
  intro X n _ _
  simp only [at_position]
  simp only [readRows, Function.comp_apply, read, messages, F, rowLoss, label]
  rw [sum_comm]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
  rw [card_univ]
  ring

end ArrayChowla.Ascent.Packet
end
end

-- Chowla.Ascent.Output
/-! # Extracting the next ordinary code from the finite decoder -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy
open scoped BigOperators
namespace ArrayChowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H N : ℕ} (u : Cut) (t : ℕ)
  (w : Weight) (b : ι → Bin) (a : Code H)

theorem choice_card : Fintype.card (Fixed.Choice b) ≤ ⌊Fixed.X b⌋₊ := by
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  rw [(b i).card]
  exact (div_le_one (b i).x_pos).mp (b i).mass_le_one

/-- Normalized loss of a word determined by the packet labels. -/
theorem output_eq (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (Z : Public w b → Fin N → Private b a → ℝ) (a' : Code N)
    (ha : ∀ X n v, a'.read X n v = Z (label w b a X n).1 v (label w b a X n).2)
    {f : Obs} (hf : UnitBound f) :
    Ordinary.singleRisk u t (fun _ _ => (t:ℝ)⁻¹) (label w b a) (weights w b N)
      (fun v X n => f X (n+v)) Z = err u t f (w.extend hs hc).W a' := by
  have h := blockLoss_bdd a' hf.bdd (w.extend hs hc).bdd
  rw [err, div_eq_mul_inv, ← I_mul_const u t h]
  apply I_congr
  intro X n _ _
  simp only [mass w b a hs, ha, blockLoss, mul_sum, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [Weight.extend]
  rw [mul_inv]
  ring

omit [DecidableEq ι] in
theorem cost_le {M d : ℕ} (a' : Code N) (hM : 0 < M) {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hd : d ≤ ⌊Fixed.X b⌋₊)
    (h : (a'.book.card : ℝ) ≤ M * Real.exp (θ * (d * C))) :
    a'.cost ≤ Real.log (2 * (M:ℝ)) + θ * ⌊Fixed.X b⌋₊ * C := by
  have ha : (0:ℝ) < a'.book.card := by exact_mod_cast a'.card_pos
  rw [Code.cost, Real.log_le_iff_le_exp (by positivity), Real.exp_add,
    Real.exp_log (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← mul_assoc, mul_assoc θ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hC) hθ)) (by positivity)

open scoped Classical

theorem extract (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {C θ β J : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h : Ordinary.StageOutput u t (fun _ _ => (t:ℝ)⁻¹) (label w b a)
      (weights w b N) (messages w b a) (read w b a hsize) C θ β J) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) + θ * ⌊Fixed.X b⌋₊ * C ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √β + √(√(8 * J)) := by
  obtain ⟨S, _, hbound, hcost, he⟩ := h
  let p := Ordinary.labelMass u t (fun _ _ => (t:ℝ)⁻¹) (label w b a)
  let Z := decoded p (weights w b N) (messages w b a) (read w b a hsize) S
  let a' : Code N := {
    book := dictionary p (weights w b N) (messages w b a) (read w b a hsize) S
    read := fun X n v => Z (label w b a X n).1 v (label w b a X n).2
    mem := fun X n => decoded_mem_dictionary p _ _ _ _ _ _
    bound := hbound }
  refine ⟨a', cost_le b a' (Nat.mul_pos w.pos (Fixed.q_pos _)) hC hθ (choice_card b) ?_, ?_⟩
  · rw [show Fintype.card (Public w b) = _ from Fintype.card_fin _] at hcost
    exact hcost
  intro f hf
  rw [← output_eq u t w b a hs hc Z a' (fun _ _ _ => rfl) hf]
  exact he (fun v X n => f X (n+v)) (fun v => hf.bdd.comp (· + v.val))

end ArrayChowla.Ascent.Packet
end
end

-- Chowla.Ascent.Compression
/-! # Row compression for one fixed choice of bins -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy
open scoped BigOperators
namespace ArrayChowla.Ascent.Packet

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

end ArrayChowla.Ascent.Packet
end
end

-- Chowla.Ascent.FixedStep
/-! # One simultaneous fit estimate at fixed bins -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy
open scoped Topology BigOperators
namespace ArrayChowla.Ascent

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

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Remove
/-! # Removing the extra mark after averaging the fresh bins -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy
open scoped Topology BigOperators
namespace ArrayChowla.Ascent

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

end ArrayChowla.Ascent
end
end

-- Chowla.Sample.Envelope
/-! # Uniform slot bounds, early and late -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem early_E {i : ℕ} (hi : i ≤ h Q * k Q) : E Q i ≤ 2 * u Q := by
  have hw := a.wq
  have hb : (i:ℝ) ≤ 101 * log (u Q) * (6 * log (u Q)) := by
    apply le_trans (b := (h Q:ℝ) * k Q) (by exact_mod_cast hi)
    exact mul_le_mul a.hhi a.khi (by positivity) (by positivity)
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * log (u Q)^10)
    (fun t ht => by rw [v, ite_eq_left (lt_of_lt_of_le (mem_range.mp ht) hi)])
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold E
  linarith only [hs, a.small, a.hu]

theorem late_E {i : ℕ} (hi : i ≤ n Q) : E Q i ≤ 50 * (n Q:ℝ)^7 := by
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * (n Q:ℝ)^6)
    (fun t _ => mul_le_mul_of_nonneg_left (a.v_hi t) (by norm_num))
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (by positivity))
  unfold E
  linarith only [hs, a.nlo, a.hu, le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem log_n : log (n Q) ≤ 2*log (u Q) := by
  have ht := Real.log_le_log a.nq a.nhi
  rwa [Real.log_pow, Nat.cast_ofNat] at ht

theorem log_width : log (256 * (n Q:ℝ)^2) ≤ u Q := by
  have ht : log 256 ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hn := a.nq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  linarith only [ht,a.log_n,a.small₁,a.hw]

theorem cap {j : ℕ} (hj : j < m Q) :
    256*(n Q:ℝ)^2*log (X Q ((j+1)*k Q)) ≤ cmp Q j := by
  rw [log_X]
  have hn := a.nq
  rw [← Real.log_le_log_iff (by positivity) (cmp_pos ..),
    Real.log_mul (by positivity) (exp_pos _).ne', log_exp, cmp]
  split
  · next h₁ =>
      rw [log_exp]
      linarith only [a.early_E (Nat.mul_le_mul_right (k Q) (Nat.succ_le_of_lt h₁)),
        a.log_width,a.hu]
  · rw [log_exp]
    have ht : (j+1)*k Q ≤ n Q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    linarith only [a.late_E ht,a.log_width,a.nlo,a.hu,
      le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem X_zero : (Q:ℝ)^4 ≤ X Q 0 := by
  have hq : 0 < (Q:ℝ) := by linarith only [a.q1]
  have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h4 : 4 ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    linarith only [pow_le_pow_left₀ (by norm_num) h2 2]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..), Real.log_pow,
    Nat.cast_ofNat,log_X,E,sum_range_zero,add_zero,Real.exp_add,a.exp_u,mul_comm]
  exact mul_le_mul_of_nonneg_left h4 a.logQ.le

theorem ranges : Ranges Q where
  hQ := a.q2
  hn := a.n2
  hk := a.k_pos
  hv := a.v_lo
  base := by
    apply le_trans _ a.X_zero
    have h2 : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [sq]; gcongr) _
  large := by
    have h2 : (200:ℝ) ≤ Q := by exact_mod_cast (show 200 ≤ Q by have := a.hQ; omega)
    exact (pow_le_pow_left₀ (by norm_num) h2 _).trans a.X_zero
  wide := by
    apply le_trans _ a.X_zero
    convert pow_le_pow_left₀ (by positivity) a.n_le 4 using 1
    ring
  next := fun i => X_next (a.v_lo i)
  cap := fun _ h => a.cap h

end Large
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Rates
/-! # Geometric decay and per-stage losses -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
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
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Closure
/-! # The public period and the dictionary budget -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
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
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Loss
/-! # Rounding and single-slot losses -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem L_m : L Q ^ m Q ≤ 3/2 := by
  have hn := a.nq
  have h₁ : 1/3 ≤ log (3/2) := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (3/2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : log (1+1/(n Q:ℝ)^2) ≤ 1/(n Q:ℝ)^2 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/(n Q:ℝ)^2 by positivity)]
  rw [L,← log_le_log_iff (by positivity) (by norm_num),log_pow,log_pow,Nat.cast_succ]
  apply le_trans _ h₁
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hk : (1:ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  have hmk : (m Q:ℝ) * (k Q:ℝ) = n Q := by rw [n,Nat.cast_mul]
  have h₃ : (m Q:ℝ) * ((k Q:ℝ)+1) ≤ 2 * (n Q:ℝ) := by
    linarith only [hmk,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (m Q))]
  apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  field_simp
  linarith only [a.nlo,a.hu]

theorem L_le : L Q ≤ 3/2 :=
  (le_self_pow₀ (L_ge_one Q) (show m Q ≠ 0 from Nat.ne_of_gt a.m_pos)).trans a.L_m

theorem late_pos : 0 < late Q := one_div_pos.mpr (mul_pos a.uq a.wq)
theorem late_early : late Q ≤ early Q := by
  have hw := a.wq
  have hwu : log (u Q) ≤ u Q := by linarith only [a.small₁,hw]
  exact one_div_le_one_div_of_le (by positivity : 0 < log (u Q)^2)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hwu hw.le)
theorem late_slack (j : ℕ) : late Q ≤ slack Q j := by
  unfold slack
  split
  · exact a.late_early
  · exact le_rfl
theorem slack_pos (j : ℕ) : 0 < slack Q j := a.late_pos.trans_le (a.late_slack j)
end Large
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Local
/-! # Estimates for the three errors of a single stage -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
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
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Summation
/-! # Uniformly vanishing error over every intermediate dictionary -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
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

end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Terminal
/-! # The final two scale costs -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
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

end ArrayChowla.Sample.Schedule
end
end
