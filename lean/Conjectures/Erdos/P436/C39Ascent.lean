import Mathlib
import Conjectures.Erdos.P436.C31MarkedArithmetic
import Conjectures.Erdos.P436.C34Sample
import Conjectures.Erdos.P436.C35Prefix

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

-- Chowla.Entropy.Average
/-! # Passing from second moments to weighted first moments -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable (M : ℕ) [NeZero M] {f : ℕ → ℝ}

theorem mean_abs_sq_le (f : ℕ → ℝ) : (mean M (fun z => |f z|))^2 ≤ second M f := by
  let c := mean M (fun z => |f z|)
  have h := mean_nonneg M (fun z => sq_nonneg (|f z| - c))
  simp only [sub_sq, sq_abs] at h
  rw [mean_add, mean_sub, mean_mul_const, mean_const_mul, mean_const] at h
  unfold second
  unfold c at h
  linarith

theorem mean_abs_le {R : ℝ} (h : mean M (fun z => (f z)^2) ≤ R) :
    mean M (fun z => |f z|) ≤ √R :=
  Real.le_sqrt_of_sq_le ((mean_abs_sq_le M f).trans h)

/-- A weight on a coprime period of mass at most one can be inserted
without loss. -/
theorem mean_mul_abs_le {m n : ℕ} {w : ℕ → ℝ}
    (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hw : Depends m w) (hf : Depends n f)
    (hW : mean M w ≤ 1) {R : ℝ} (h : mean M (fun z => (f z)^2) ≤ R) :
    mean M (fun z => w z * |f z|) ≤ √R := by
  rw [mean_mul M hm hn hc hw (hf.map abs)]
  exact (mul_le_of_le_one_left (mean_nonneg M (fun z => abs_nonneg (f z))) hW).trans
    (mean_abs_le M h)

/-- Second moment for an arbitrary prior on primes. -/
theorem variance_primes {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ M)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (hn : ∑ p, w p = 1)
    {δ : ℝ} (hδ : ∀ p, w p * p.val ≤ δ) :
    mean M (fun z => ((∑ p, w p * mark p.val z) - 1)^2) ≤ δ := by
  have hc : Pairwise (fun p q : P => p.val.Coprime q.val) :=
    fun p q h => (Nat.coprime_primes (hp _ p.property) (hp _ q.property)).mpr
      (fun he => h (Subtype.ext he))
  have hF (p : P) := mark_density (hd _ p.property)
  have hv := (density_mixture (dvd_refl M) (fun p => hd _ p.property) hw hn hF).variance
  change mean M (fun z => (mixture w (fun p => mark p.val) z - 1)^2) ≤ δ
  rw [hv, sub_le_iff_le_add, add_comm]
  refine second_mixture_le hc hw hn hF (fun p => ?_)
  exact le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((hF p).second_le (mark_le _))) (hw p)) (hδ p)

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.BandMean
/-! # Weighted mixtures of top prime bands -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable {ι : Type*} [Fintype ι]

/-- The atom of a prime in the mixture of uniform prime bands. -/
def atom (w : ι → ℝ) (P : ι → ℕ) (p : ℕ) : ℝ :=
  ∑ i, w i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)

theorem atom_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : ι → ℕ) (p : ℕ) :
    0 ≤ atom w P p :=
  sum_nonneg fun i _ => mul_nonneg (hw i)
    (expect_nonneg fun q _ => by split <;> norm_num)

theorem atom_sum {T : Finset ℕ} (w : ι → ℝ) {P : ι → ℕ}
    (hT : ∀ i, primes (P i) ⊆ T) (f : ℕ → ℝ) :
    (∑ p : T, atom w P p.val * f p.val) = ∑ i, w i * (𝔼 q ∈ primes (P i), f q) := by
  rw [sum_coe_sort T (fun p => atom w P p * f p)]
  simp only [atom, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun q hq => ?_
  simp [hT i hq]

/-- Erasure of the top mark follows from a bound on mixture atoms. -/
theorem variance_bands {M : ℕ} [NeZero M] {P : ι → ℕ}
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {δ : ℝ} (hδ : ∀ p, atom w P p * p ≤ δ) :
    mean M (fun z => ((∑ i, w i * markMean (P i) 0 z) - 1)^2) ≤ δ := by
  let T := univ.biUnion (fun i => primes (P i))
  have hT (i : ι) : primes (P i) ⊆ T := fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
  have hsum : ∑ p : T, atom w P p.val = 1 := by
    simpa only [mul_one, expect_const (hne _), hn] using atom_sum w hT (fun _ => 1)
  have hp (p : ℕ) (h : p ∈ T) : Nat.Prime p := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (mem_primes.mp hi).2
  have hdiv (p : ℕ) (h : p ∈ T) : p ∣ M := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact hd i p hi
  have he (z : ℕ) : ∑ i, w i * markMean (P i) 0 z =
      ∑ p : T, atom w P p.val * Erase.mark p.val z :=
    (atom_sum w hT (fun p => Erase.mark p z)).symm
  simp only [he]
  exact variance_primes M hp hdiv (fun p => atom_nonneg hw P p.val) hsum
    (fun p => hδ p.val)

/-- Earlier bins may affect the scale in an arbitrary way within the
stated factor-two window. -/
theorem variance_last {M : ℕ} [NeZero M] (s : Slot) (P : ι × s.Label → ℕ)
    (X : ι → ℝ) (hX : ∀ j, 1 ≤ X j)
    (hx : ∀ j i, (200 : ℝ)^4 * 2 ≤ (s.bin i).x ∧ X j ≤ (s.bin i).x)
    (hP : ∀ j i, (P (j,i) : ℝ) ≤ X j * (s.bin i).x ∧
      X j * (s.bin i).x < 2 * (P (j,i) : ℝ))
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    mean M (fun z => ((∑ i, (w i.1 * s.prior i.2) * markMean (P i) 0 z) - 1)^2)
      ≤ 512 / s.V := by
  refine variance_bands hd hne (fun i => mul_nonneg (hw i.1) (s.prior_nonneg i.2)) ?_ ?_
  · simp only [Fintype.sum_prod_type, ← mul_sum, s.prior_sum, mul_one, hn]
  intro p
  simp only [atom, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  rw [sum_mul]
  apply le_trans _ (show (∑ j, w j * (512 / s.V)) ≤ 512 / s.V by rw [← sum_mul, hn, one_mul])
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Bins.top_prime_atom s (fun i => P (j,i)) (hX j) (hx j) (hP j) p) (hw j)

end Chowla.Entropy.Haar
end
end

-- Chowla.Ascent.Word
/-! # Block codes and normalized ordinary risk -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
namespace Chowla.Ascent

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

end Chowla.Ascent
end
end

-- Chowla.Ascent.Extend
/-! # Raising the residue weight by a tuple of independent bins -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Weight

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

end Chowla.Ascent.Weight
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
open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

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

end Chowla.Ascent
end
end

-- Chowla.Ascent.Dilate
/-! # Refinement of predictions after a fixed dilation -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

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

end Chowla.Ascent
end
end

-- Chowla.Ascent.Pull
/-! # Pulling an upper row to the shorter block -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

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

end Chowla.Ascent
end
end

-- Chowla.Ascent.Packet
/-! # Public residues and the tuple of row messages -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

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

end Chowla.Ascent.Packet
end
end

-- Chowla.Ascent.Output
/-! # Extracting the next ordinary code from the finite decoder -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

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

end Chowla.Ascent.Packet
end
end

-- Chowla.Lift.Induction
/-! # Fixed-parameter induction from scalar comparisons to polynomial comparisons -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {a : α → ℤ} {k b b' : ℕ}
  {Y Q h L T M T' M' : ℝ}

def join (k b' : ℕ) (a : ℤ) (R : ℤ[X]) := R + C (b':ℤ) * mono (k+1) a

theorem join_degree {R : ℤ[X]} (hR : R.natDegree ≤ k) (b' : ℕ) (z : ℤ) :
    (join k b' z R).natDegree ≤ k+1 :=
  (natDegree_add_le _ _).trans (max_le (hR.trans (Nat.le_succ k))
    ((natDegree_C_mul_le _ _).trans (mono_degree _ _)))

theorem join_eval (k b' : ℕ) (z : ℤ) (R : ℤ[X]) (t : ℝ) :
    (integerPart (join k b' z R)).eval t = (integerPart R).eval t + b' * (z * t^(k+1)) := by
  simp [integerPart,join,mono]

def accumulated (k : ℕ) (M M' : ℝ) := 2 * price (k+1) M * M'

theorem pair_bound {v w B : ℝ} (hb : 0 < b) (hm : 1 ≤ M') (hB : 0 ≤ B)
    (hv : |v| ≤ M' * B) (hw : |w| ≤ B) :
    |v / b + w| ≤ 2 * B * M' := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : |v / b| ≤ |v| := by
    have hnn : |(b:ℝ)| = (b:ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
    rw [abs_div,hnn]
    exact div_le_self (abs_nonneg _) hb1
  exact (abs_add_le _ _).trans ((add_le_add (h1.trans hv)
    (hw.trans (le_mul_of_one_le_left hB hm))).trans (le_of_eq (by ring)))

theorem Descends.reconstruct (hs : Descends S E x f g a k b Y Q h L M T)
    (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M') (hb' : 0 < b')
    {u : α} (hu : u ∈ S)
    (hr : Approx (reduced S (k+1) b f g a u) k b' (h*x u) h T' (M' * (price (k+1) M * L))) :
    Approx (f u) (k+1) (b*b') (h*x u) h (T'/b + T) (accumulated k M M' * L) := by
  obtain ⟨c,R,hdeg,herr⟩ := hr
  have hb := hs.bpos
  have hcost := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  refine ⟨c/b,join k b' (a u) R,join_degree hdeg _ _,?_⟩
  intro t ht
  have h1 := herr t ht
  rw [reduced_eval hu] at h1
  have h2 := hs.correction u hu t (by linarith)
  have h3 := pair_bound hb hm' (mul_pos hcost hl).le h1 h2
  rw [join_eval,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by unfold accumulated; ring)))
  congr 1
  field_simp
  ring

theorem accumulated_ge (k : ℕ) (hm : 1 ≤ M) (hm' : 1 ≤ M') :
    M' ≤ accumulated k M M' := by
  have h := hm.trans (price_le (k+1) hm)
  exact le_mul_of_one_le_left (zero_le_one.trans hm') (by linarith)

theorem Descends.combine (hs : Descends S E x f g a k b Y Q h L M T)
    (hy : 1 ≤ Y) (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (P : Finset ℕ) (hr : Result (induced E S) x (reduced S (k+1) b f g a) P
      k Y h (price (k+1) M * L) M') :
    Result E x f P (k+1) Y h L (accumulated k M M') := by
  obtain ⟨V,b',T',hv,hb',hb'',ht',hf⟩ := hr
  rw [count_induced] at hv
  have hp := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  have hY := zero_lt_one.trans_le hy
  have hM := zero_lt_one.trans_le hm'
  refine ⟨V ∩ S,b*b',T'/b+T,?_,Nat.mul_pos hs.bpos hb',?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hM (accumulated_ge k hm hm')).trans hv
  · rw [Nat.cast_mul]
    apply mul_le_mul _ hb'' (Nat.cast_nonneg _) (by positivity)
    linarith [hs.ble,price_le (k+1) hm]
  · have h1 : |T'| ≤ M' * (price (k+1) M * L * Y^((k+1)+1)) := by
      rw [← mul_assoc M']
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_succ _))
        (by positivity))
    exact (pair_bound hs.bpos hm' (by positivity) h1 hs.size).trans
      (le_of_eq (by unfold accumulated; ring))
  intro u hu
  obtain ⟨hu',hu⟩ := mem_inter.mp hu
  exact hs.reconstruct hh hl hm hm' hb' hu (hf u hu')

end

open Chowla.PrimeTwist
universe u

variable {Y Q δ M M' : ℝ} {k : ℕ}

/-- The extra factor M in the lower bound on h pays for all future scale changes.
A single spare power of Q will absorb it uniformly. -/
def Works (k : ℕ) (Y Q δ M : ℝ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α}
    {x : α → ℝ} {f : α → ℝ[X]} {h L : ℝ}, Positions E x P Y Q → Balanced E →
    δ * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤ countEdges E univ univ →
    1 ≤ L → Q^4 * (M * L) ≤ h → (∀ r, (f r).natDegree ≤ k) → Compatible E x f k 1 Q h L →
    Result E x f P k Y h L M

theorem work_zero (ht : Top.{u} Y Q δ M 1) (hm : 1 ≤ M) : Works.{u} 0 Y Q δ M := by
  intro α inst dec ne E x f h L hp hsym hc hL _ hf _
  have hq := hp.qpos
  have hphi : Phase E (fun _ => 0) 1 (1/(10*Q^(3*1))) := by
    intro a l p q _
    apply Near.of_abs
    simp only [mul_zero,sub_zero,abs_zero]
    positivity
  obtain ⟨S,_,_,_,_,_,hedge,_,_⟩ := ht hp hsym le_rfl hc hphi
  have hY := hp.ypos
  have hM := zero_lt_one.trans_le hm
  have hl := zero_lt_one.trans_le hL
  refine ⟨S,1,0,le_trans (le_of_eq (by ring)) hedge,by decide,by simpa using hm,?_,?_⟩
  · rw [abs_zero]; positivity
  intro r _
  refine ⟨(f r).coeff 0,0,by simp,?_⟩
  intro t _
  have he : (f r).eval t = (f r).coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_le_zero (hf r),eval_C]
  simp [integerPart,he,mul_nonneg hM.le hl.le]

theorem work_step (hy : 12 ≤ Y) (ht : Top.{u} Y Q δ M (k+1))
    (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (ih : Works.{u} k Y Q (1/(2*M)) M') :
    Works.{u} (k+1) Y Q δ (accumulated k M M') := by
  intro α inst dec ne E x f h L hp hsym he hL hh hf hc
  have hY := hp.ypos
  have hQ := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hM := zero_lt_one.trans_le hm
  have hprice := hm.trans (price_le (k+1) hm)
  have hprice0 := zero_lt_one.trans_le hprice
  have hp' : price (k+1) M * M' ≤ accumulated k M M' := by
    unfold accumulated
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hm')
  have hn : 10 ≤ accumulated k M M' := by
    have hn' := (le_mul_of_one_le_right hprice0.le hm').trans hp'
    linarith [price_ge (k+1) hm]
  have hh' : Q^4 * (10*L) ≤ h := by
    apply le_trans _ hh
    gcongr
  obtain ⟨S,b,g,a,T,hs,hd⟩ := ht.step hp hsym hy hL hh' hm he hf hc
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  have hnext := next_density hsize hM hs
  have hscale : Q^4 * (M' * (price (k+1) M * L)) ≤ h := by
    apply le_trans _ hh
    rw [← mul_assoc M',mul_comm M']
    gcongr
  have hout := ih (hp.sub (induced_le E S)) (hsym.induced S) hnext
    (one_le_mul_of_one_le_of_one_le hprice hL) hscale hd.degree hd.comparison
  exact hd.combine hp.hY (lt_of_lt_of_le (by positivity) hh') hl hm hm' (dyadicPrimes Q) hout

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.UniformPoly
/-! # Polynomial logarithmic lifting with uniformity over all changing data -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

/-- One application in terms of the cost bound M. -/
theorem eventually_top (hGRH : DirichletLNonvanishingRightOfHalf)
    (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ,
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → ∀ δ : ℝ,
      ((dyadicPrimes Q).card:ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
      Top.{u} Y Q δ (A/δ^1024) k := by
  obtain ⟨A,hA,hs⟩ := scalar.{u} hGRH k hk
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with Y hy
  intro Q hq hu δ hd hd' α inst dec ne E x φ H hp he hH hc hφ
  have hh := hy Q hq hu hp he hH hd hd' hc hφ
  unfold Scalar at hh
  rwa [one_div (A/δ^1024),inv_div]

/-- A uniform induction result, including a polynomial allowance on the
input height. -/
def Uniform (k : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ δ : ℝ, ((dyadicPrimes Q).card:ℝ)^(-a) ≤ δ → δ ≤ 1 →
      Works.{u} k Y Q δ (A/δ^n)

theorem uniform_zero (hGRH : DirichletLNonvanishingRightOfHalf) : Uniform.{u} 0 := by
  obtain ⟨A,hA,hs⟩ := eventually_top.{u} hGRH 1 (by decide)
  refine ⟨A,1024,densityGap,hA,by unfold densityGap; positivity,?_⟩
  filter_upwards [hs,eventually_scale hGRH] with Y hy hc
  intro Q hq hu δ hd hd'
  have hδ := density_pos (hc _ hq hu).npos hd
  exact @work_zero.{u} Y Q δ (A/δ^1024) (@hy Q hq hu δ hd hd')
    (one_le_loss hA hδ hd' 1024)

def totalCost (k : ℕ) (A B : ℝ) (n : ℕ) :=
  2 * expense (k+1) * A^2 * (B * (2*A)^n)

def totalPower (n : ℕ) := 1024 * (2+n)

theorem total_cost_eq {A B δ : ℝ} (k n : ℕ) :
    accumulated k (A/δ^1024) (B / (1/(2*(A/δ^1024)))^n) =
      totalCost k A B n / δ^(totalPower n) := by
  unfold accumulated price totalCost totalPower
  rw [one_div, inv_pow, div_inv_eq_mul,← mul_div_assoc, div_pow, div_pow,
    pow_mul, pow_add, div_mul_eq_div_div]
  ring

theorem total_cost_ge {A B : ℝ} (k n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ totalCost k A B n := by
  have he := (by norm_num : (1:ℝ) ≤ 10).trans (expense_lb (k+1)).1
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) he) (one_le_pow₀ hA))
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith)))

theorem uniform_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {k : ℕ} (ih : Uniform.{u} k) : Uniform.{u} (k+1) := by
  obtain ⟨B,n,a,hB,ha,hrec⟩ := ih
  obtain ⟨A,hA,hnext⟩ := eventually_top.{u} hGRH (k+1) (Nat.succ_pos _)
  let b := min densityGap (a/((1024:ℕ)+1:ℝ))
  have hgap := next_margin ha 1024
  refine ⟨totalCost k A B n,totalPower n,b,total_cost_ge k n hA hB,hgap.1,?_⟩
  have hA' := zero_lt_one.trans_le hA
  have hshrink := eventually_shrink hgap.2 (by positivity : (0:ℝ) < 2*A)
  filter_upwards [hrec,hnext,eventually_scale hGRH,eventually_counts hGRH hshrink]
    with Y hr ht hs hl
  intro Q hq hu δ hd hd'
  have hy := hs _ hq hu
  have hδ := density_pos hy.npos hd
  have h1 := gap_mono (by linarith [hy.n16]) (show b ≤ densityGap from min_le_left _ _) hd
  let M := A/δ^1024
  have hM : 1 ≤ M := one_le_loss hA hδ hd' _
  have hbnd (r : ℝ) (hr : 1 ≤ r) : 0 < 1/(2*r) ∧ 1/(2*r) ≤ 1 := by
    have htwo : 1 ≤ 2*r := by linarith only [hr]
    have hpos := zero_lt_one.trans_le htwo
    exact ⟨one_div_pos.mpr hpos, (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using htwo)⟩
  have h2 : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*M) := by
    apply (hl Q hq hu δ hδ hd).trans
    unfold M
    exact le_of_eq (by field_simp)
  have finish (r : ℝ) (hr₁ : 1 ≤ r) (htop : Top.{u} Y Q δ r (k+1))
      (hr₂ : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*r)) :
      Works.{u} (k+1) Y Q δ (accumulated k r (B / (1/(2*r))^n)) := by
    obtain ⟨hrp,hrle⟩ := hbnd r hr₁
    exact @work_step.{u} Y Q δ r (B / (1/(2*r))^n) k (by linarith only [hy.y16])
      htop hr₁ (one_le_loss hB hrp hrle n) (@hr Q hq hu _ hr₂ hrle)
  rw [← total_cost_eq]
  exact @finish M hM (@ht Q hq hu δ h1 hd') h2

theorem uniform (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) : Uniform.{u} k := by
  induction k with
  | zero => exact uniform_zero hGRH
  | succ k ih => exact uniform_step hGRH ih

end

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

def UniformResult (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        Result E x f P k Y h E₀ (A/δ^n)

theorem uniform_result (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    UniformResult.{u} k D := by
  obtain ⟨A,n,a,hA,ha,h⟩ := uniform.{u} hGRH k
  let b := min a (1/((n:ℝ)+1))
  have hA0 := zero_lt_one.trans_le hA
  have hb : 0 < b := lt_min ha (by positivity)
  have hb' : b*(n:ℝ) < 1 := by
    have h1 : b ≤ 1/((n:ℝ)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcost := eventually_afford hb' hA0
  refine ⟨A,n+D,b,hA,hb,?_⟩
  filter_upwards [h,eventually_scale hGRH,eventually_counts hGRH hcost]
    with Y hY hs hQ
  intro Q hlo hup P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb₀ hb' hf hc
  have hsc := hs Q hlo hup
  have hq := hp.qpos
  have hδ := density_pos hsc.npos hd
  have hl := zero_lt_one.trans_le hE
  have hd1 := gap_mono (by linarith [hsc.n16]) (show b ≤ a from min_le_left _ _) hd
  have hm : A/δ^n ≤ Q := hQ Q hlo hup δ Q hδ hq hsc.count hd
  have ht : Q^4 * (A/δ^n * E₀) ≤ h := by
    calc
      _ ≤ Q^4 * (Q*E₀) := by gcongr
      _ = Q^5 * E₀ := by ring
      _ ≤ h := hh
  have hr := hY Q hlo hup δ hd1 hd' hp hsym he hE ht
    (clear_degree hf b₀) (clear_input hc)
  have hM := zero_lt_one.trans_le (one_le_loss hA hδ hd' n)
  apply (clear_output hb₀ hp.ypos hl hM hr).mono hp.ypos hl (by positivity)
  exact (mul_le_mul_of_nonneg_left hb' hM.le).trans (le_of_eq (by
    rw [div_mul_div_comm,mul_one,pow_add]))

end

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Lipschitz
/-! # Polynomial logarithmic lifting on the prescribed graph -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist ErdosGRH
universe u

def SmoothConclusion {α : Type*} (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Smooth (f a) k b (h*x a) h Y T (M*L)

/-- The polynomial lifting theorem. All choices, including the common
denominator and the surviving vertices, are independent of the enlargement
and derivative order. -/
theorem polynomial (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        SmoothConclusion E x f P k Y h E₀ (A/δ^n) := by
  obtain ⟨A,n,a,hA,ha,ht⟩ := uniform_result.{u} hGRH k D
  refine ⟨A,n,a,hA,ha,?_⟩
  filter_upwards [ht,eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  obtain ⟨S,b,T,hc',hpos,hle,hT,hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  exact ⟨S,b,T,hc',hpos,hle,hT,fun i hi => (hg i hi).toSmooth (hf i) h2 hp.ypos
    (hp.scale i).1 (by positivity) hT⟩

/-- Lipschitz form used for passage to an abelian phase on integer rows. -/
theorem lipschitz (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    LipschitzTheorem.{u} k D := by
  obtain ⟨A,n,a,hA,ha,ht⟩ := polynomial.{u} hGRH k D
  have hF : 1 ≤ lipFactor k := le_max_left _ _
  refine ⟨lipFactor k * A,n,a,one_le_mul_of_one_le_of_one_le hF hA,ha,?_⟩
  filter_upwards [ht,eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hy := hp.ypos
  obtain ⟨S,b,T,hc',hpos,hle,hT,hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  have hle' : A/δ^n ≤ lipFactor k * A/δ^n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h0.le hF) (by positivity)
  refine ⟨S,b,T,(div_le_div_of_nonneg_left (by positivity) (by positivity) hle').trans hc',
    hpos,hle.trans hle',hT.trans ?_,?_⟩
  · gcongr
  intro i hi
  rw [mul_div_assoc,mul_assoc]
  exact (hg i hi).toLocal h2 (by linarith [(hs Q hq hu).y16]) (hp.scale i).1 (by positivity)

end Poly
end
end Chowla.Lift
end

-- Chowla.Prefix.Sample
/-! # Specialization to the initial truncated divisor weights -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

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

end Chowla.Prefix
end
end

-- Chowla.Prefix.Candidate
/-! # From initial segment arithmetic and the fitted records to a common prime band

Only the row error depends on the fitted messages. All other requirements
come from the initial segment arithmetic, the numerical scales and the common fit.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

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

end Chowla.Prefix
end
end

-- Chowla.Prefix.Refinement
/-! # Fixing the fit after all scale choices

The prime-row records may still depend on the refined fit. The conclusion
chooses a single fit and all its records at the same time. Arbitrarily
small tolerances are allowed because the modulus is fixed first.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Filter
open Chowla.Entropy.StageBins (Label)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ e : ℝ} {u : Cut} {N : ℕ}
  (hw : Sample.SeedWeights A U V δ Q)

/-- Fitted messages with an explicit count and mean error. -/
def Messages (u : Cut) (B e : ℝ) (Y : Obs) : Prop :=
  ∃ (σ : Label s → Type) (_ : ∀ a, Fintype (σ a))
    (R : Combine.Records (G.family (ofWeights hw)) B σ),
    (∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P) ∧ R.meanBefore u Y ≤ e

/-- Any eventual bound for the messages in the fit limit yields a candidate
with an actual ordinary prediction. -/
theorem candidate_of_eventual (hN : N ≤ K) (hε : 0 < ε) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (he : ∀ᶠ Y in (Ascent.fits u : Filter Obs), G.Messages hw u B e Y) :
    Combine.Candidate u ε N e := by
  let t := ε / ((3*K).factorial : ℝ)
  have hm : (0:ℝ) < (3*K).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*K).factorial : ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit := Ascent.eventually_fit u (K*P*32) (pow_pos ht 2)
  obtain ⟨Y, hf, σ, hσ, R, hrecord, herr⟩ := (hfit.and he).exists
  have htime (a : Label s) : G.T a * P * 32 ≤ K * P * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le a).trans (G.length a)))
  exact G.candidate hw R hN hδ hbudget hc hrecord hf htime ht.le hprec herr

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Schedule
/-! # Prefix costs on the ordinary schedule

The initial segment reciprocal budget goes to zero uniformly over all choices of
bins. The cap is the product of the stage caps with the initial cap.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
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

end Chowla.Prefix
end
end
