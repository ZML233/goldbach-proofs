import Mathlib
import Conjectures.Erdos.P436.C27Combine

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

-- Chowla.LocalSieve.Prime
/-! # Spacing of the nontrivial prime frequencies -/

noncomputable section
noncomputable section

open Finset Chowla.Law
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The prime character of index a. -/
def root (p a : ℕ) : ℂ := e ((a : ℝ) / p)

private abbrev Index (P : ℕ) :=
  (p : primes P) × ↥((range p.val).erase 0)

private def frequency {P : ℕ} (i : Index P) : ℝ := (i.2.val : ℝ) / i.1.val

private theorem fraction_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a < p) (hb : b < q) (ha₀ : a ≠ 0) (k : ℤ)
    (h : (a : ℤ)*q - b*p - k*p*q = 0) : p = q ∧ a = b := by
  have hd : (p : ℤ) ∣ (a : ℤ)*q := ⟨b+k*q, by linarith only [h]⟩
  have hd' : p ∣ a*q := by exact_mod_cast hd
  have hnp : ¬ p ∣ a := fun h => ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) h)
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd').resolve_left hnp)
  subst q
  have he : (a : ℤ) - b = p*k := by
    apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linarith only [h]
  have hmod : b ≡ a [MOD p] := Nat.modEq_iff_dvd.mpr ⟨k,he⟩
  exact ⟨rfl,(hmod.eq_of_lt_of_lt hb ha).symm⟩

private theorem prime_spacing (P : ℕ) :
    Spaced (4*(P : ℝ)^2) (frequency (P := P)) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ hne k
  obtain ⟨⟨_,hp⟩,hp'⟩ := mem_primes.mp p.property
  obtain ⟨⟨_,hq⟩,hq'⟩ := mem_primes.mp q.property
  obtain ⟨ha₀,ha⟩ := mem_erase.mp a.property
  have hb := mem_range.mp (mem_erase.mp b.property).2
  let num := (a.val : ℤ)*q.val - b.val*p.val - k*p.val*q.val
  have hnum : num ≠ 0 := by
    intro he
    obtain ⟨hpq,hab⟩ := fraction_eq hp' hq' (mem_range.mp ha) hb ha₀ k he
    have h : p = q := Subtype.ext hpq
    subst q
    exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hab)))
  have hnum' := abs_pos.mpr hnum
  have hn : (1 : ℝ) ≤ |(num : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |num| by omega)
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp'.pos
  have hq₀ : (0 : ℝ) < q.val := by exact_mod_cast hq'.pos
  have hfrac : (num : ℝ) = ((p.val : ℝ)*q.val) *
      ((a.val : ℝ)/p.val - (b.val : ℝ)/q.val - k) := by
    unfold num
    push_cast
    field_simp
  have hu : (p.val : ℝ)*q.val ≤ 4*(P : ℝ)^2 := by
    have hb' : (p.val : ℝ)*q.val ≤ 2*(P : ℝ)*(2*P) :=
      by exact_mod_cast Nat.mul_le_mul hp.le hq.le
    linarith only [hb']
  rw [hfrac, abs_mul, abs_of_pos (mul_pos hp₀ hq₀)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- The finite large sieve over all prime denominators in one dyadic band.
The zero frequency is omitted for each prime. -/
theorem prime_sieve (P : ℕ) {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ p : primes P, ∑ a ∈ (range p.val).erase 0,
      ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2) ≤
      (32*(N : ℝ) + 64*(P : ℝ)^2) * ∑ n ∈ range N, ‖f n‖^2 := by
  have h := large_sieve (by positivity) (prime_spacing P) hN f
  rw [Fintype.sum_sigma, show (16:ℝ) * (4*(P:ℝ)^2) = 64 * P^2 by ring] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_coe_sort ((range p.val).erase 0)
    (fun a => ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2)).symm

end Chowla.LocalSieve
end
end

-- Chowla.Law.Jensen
noncomputable section
open Finset
noncomputable section
namespace Chowla.Law

variable {D : Type*} [Fintype D] [Nonempty D] {H : ℕ}
variable {u : Cut} {b : ℕ} {V f g : Obs} {C t : ℝ}

def waveWord (V f : Obs) (X n : ℕ) (i : Fin H) : ℝ :=
  V X (n + i.val) * f X (n + i.val)

def waveMax (W : D → Fin H → ℂ) (V f : Obs) : Obs := fun X n =>
  ‖waveSum (W (waveIndex W (waveWord V f X n))) (waveWord V f X n)‖

theorem waveMax_nonneg (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    0 ≤ waveMax W V f X n :=
  norm_nonneg _

theorem norm_waveSum_le_waveMax (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (d : D) :
    ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ waveMax W V f X n :=
  norm_le_waveIndex W (waveWord V f X n) d

theorem waveMax_le_iff (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (A : ℝ) :
    waveMax W V f X n ≤ A ↔
    ∀ d, ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ A :=
  ⟨fun h d => (norm_waveSum_le_waveMax W V f X n d).trans h,
    fun h => h (waveIndex W (waveWord V f X n))⟩

def waveTest (W : D → Fin H → ℂ) (V f : Obs) (i : Fin H) : Obs := fun X n =>
  V X (n + i.val) * selectedWave W (waveWord V f X n) i

theorem abs_waveTest_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (i : Fin H) (X n : ℕ) :
    |waveTest W V f i X n| ≤ |V X (n + i.val)| := by
  rw [waveTest, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W (waveWord V f X n) i).trans (hW _ i))

private theorem waveTest_sum (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    ∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n =
    ∑ i : Fin H, waveWord V g X n i * selectedWave W (waveWord V f X n) i := by
  refine sum_congr rfl fun i _ => ?_
  rw [waveTest, mul_left_comm, ← mul_assoc]
  rfl

theorem waveMax_eq_sum (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    waveMax W V f X n = ∑ i : Fin H, f X (n + i.val) * waveTest W V f i X n := by
  rw [waveTest_sum, sum_mul_selectedWave_self]
  rfl

theorem abs_sum_waveTest_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    |∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n| ≤ waveMax W V g X n := by
  rw [waveTest_sum]
  exact (abs_sum_mul_selectedWave_le W (waveWord V f X n) (waveWord V g X n)).trans
    (norm_waveSum_le_waveMax W V g X n _)

theorem waveMax_sub_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, (f X (n + i.val) - g X (n + i.val)) * waveTest W V f i X n := by
  simp only [sub_mul, sum_sub_distrib]
  rw [waveMax_eq_sum W V f]
  exact sub_le_sub_left ((le_abs_self _).trans (abs_sum_waveTest_le W V f g X n)) _

theorem Bdd.waveTest (hV : Bdd V) (W : D → Fin H → ℂ) (f : Obs) (i : Fin H) :
    Bdd (waveTest W V f i) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun d => ‖W d i‖)).bddAbove
  exact (hV.comp (· + i.val)).mul (g := fun X n => selectedWave W (waveWord V f X n) i)
    ⟨C, fun X n => (abs_selectedWave_le W (waveWord V f X n) i).trans (hC ⟨_, rfl⟩)⟩

theorem Bdd.waveMax (hV : Bdd V) (hf : Bdd f) (W : D → Fin H → ℂ) :
    Bdd (waveMax W V f) := by
  rw [show Law.waveMax W V f =
    (fun X n => ∑ i : Fin H, f X (n + i.val) * Law.waveTest W V f i X n) from
      funext fun X => funext (waveMax_eq_sum W V f X)]
  exact bdd_sum univ (fun i X n => f X (n + i.val) * Law.waveTest W V f i X n)
    (fun i _ => (hf.comp (· + i.val)).mul (hV.waveTest W f i))

theorem waveMax_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (X n : ℕ) :
    waveMax W V f X n ≤ ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val)| := by
  rw [waveMax_eq_sum]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

private theorem waveMax_sub_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine (waveMax_sub_le W V f g X n).trans (sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

theorem abs_waveMax_sub_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    |waveMax W V f X n - waveMax W V g X n| ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine abs_le.mpr ⟨?_, waveMax_sub_le_sum W hW V f g X n⟩
  rw [neg_le, neg_sub]
  simpa only [abs_sub_comm (g X _) (f X _)] using waveMax_sub_le_sum W hW V g f X n

theorem waveMax_neg (W : D → Fin H → ℂ) (V f : Obs) :
    waveMax W V (fun X n => -f X n) = waveMax W V f := by
  funext X n
  have h (d : D) :
      ‖waveSum (W d) (fun i => V X (n + i.val) * -f X (n + i.val))‖ =
      ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ := by
    simp only [waveSum, mul_neg, Complex.ofReal_neg, neg_mul, sum_neg_distrib, norm_neg]
  apply le_antisymm
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [h]
    exact norm_waveSum_le_waveMax W V f X n d
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [← h]
    exact norm_waveSum_le_waveMax W V (fun X n => -f X n) X n d

theorem abs_I_waveMax_sub_le (u : Cut) (b : ℕ) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Bdd V) (hf : Bdd f) (hg : Bdd g) :
    |I u b (waveMax W V f) - I u b (waveMax W V g)| ≤
      H * I u b (fun X n => |V X n| * |f X n - g X n|) := by
  let A : Obs := fun X n => |V X n| * |f X n - g X n|
  let T : Fin H → Obs := fun i X n => A X (n + i.val)
  have hA : Bdd A := hV.abs.mul (hf.sub hg).abs
  have hT : ∀ i ∈ univ, Bdd (T i) := fun i _ => hA.comp (· + i.val)
  have hdiff := (hV.waveMax hf W).sub (hV.waveMax hg W)
  rw [← I_sub u b (hV.waveMax hf W) (hV.waveMax hg W)]
  refine (abs_I_le u b hdiff).trans ((I_mono u b hdiff.abs (bdd_sum univ T hT)
    (abs_waveMax_sub_le W hW V f g)).trans ?_)
  rw [I_sum u b univ T hT]
  simp only [T, I_shift u b hA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

theorem exterior_waveTest (W : D → Fin H → ℂ) (hV : Reads ∅ V)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f)
    (i : Fin H) : Exterior {↑i.val} (waveTest W V f i) := by
  have hshift (j : Fin H) : Exterior {(i.val : ℚ)} (fun X n => V X (n + j.val)) := by
    have hbase : Reads ∅ (fun X n => V X (n + j.val)) := by simpa using hV.shift j.val
    exact hbase.base
  have hword : ∀ j : Fin H, Exterior {↑i.val} (fun X n => waveWord V f X n j) :=
    fun j => (hshift j).mul (hE.shift_of_differences i.val (mem_range.mpr i.isLt)
      j.val (mem_range.mpr j.isLt))
  exact (hshift i).mul (Exterior.selected_wave_real hword W i)

theorem Fit.wave_jensen (hf : Fit u b f (t^2)) (ht : 0 < t) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Reads ∅ V) (hC : ∀ X n, |V X n| ≤ C)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f) :
    I u b (waveMax W V f) ≤ I u b (waveMax W V u.y) +
      H * (t^2 * (b * C^2) + t^2) / (2*t) := by
  let R : Fin H → Obs := fun i X n =>
    (f X (n + i.val) - u.y X (n + i.val)) * waveTest W V f i X n
  have hR : ∀ i ∈ univ, Bdd (R i) := fun i _ =>
    ((hf.bound.bdd.comp (· + i.val)).sub (u.bdd_y.comp (· + i.val))).mul (hV.bdd.waveTest W f i)
  have htest (i : Fin H) : I u b (R i) ≤ (t^2 * (b * C^2) + t^2) / (2*t) := by
    have h := hf.test i.val (exterior_waveTest W hV hE i)
      (fun X n => (abs_waveTest_le W hW V f i X n).trans (hC X _)) ht
    have he : (fun X n => (u.y X (n + i.val) - f X (n + i.val)) * waveTest W V f i X n) =
        (fun X n => (-1) * R i X n) := by
      funext X n
      simp only [R, neg_one_mul, ← neg_mul, neg_sub]
    rw [he, I_const_mul u b _ (hR i (mem_univ i)), neg_one_mul, abs_neg] at h
    exact (le_abs_self _).trans h
  rw [add_comm, ← sub_le_iff_le_add, ← I_sub u b (hV.bdd.waveMax hf.bound.bdd W)
    (hV.bdd.waveMax u.bdd_y W)]
  refine (I_mono u b ((hV.bdd.waveMax hf.bound.bdd W).sub (hV.bdd.waveMax u.bdd_y W))
    (bdd_sum univ R hR) (waveMax_sub_le W V f u.y)).trans ?_
  rw [I_sum u b univ R hR]
  refine (sum_le_card_nsmul univ (fun i => I u b (R i))
    ((t^2 * (b * C^2) + t^2) / (2*t)) (fun i _ => htest i)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]

end Chowla.Law
end
end

-- Chowla.Law.Reduction
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators

def Recovery (u : Cut) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ P : ℕ, N ≤ P ∧
    ∃ (C : Obs) (D : Finset (Fin P → ℝ)) (g : Obs),
      UnitBound C ∧ Slides P C D ∧
      Real.log D.card ≤ η * (primes P).card ∧
      Fit u 2 g (η^2) ∧ recoveryCost u P g C ≤ η

def Detection (u : Cut) (s : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i j, ‖W i j‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2 ∧
          ∀ X n, |unmarked P s C X n| ≤ ε + K/P * waveMax W (fun _ _ => 1) C X n

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs} {t η : ℝ}

theorem recovery_triangle (u : Cut) (P : ℕ)
    (hf : UnitBound f) (hg : UnitBound g) (hC : UnitBound C) :
    recoveryCost u P f C ≤ I u 2 (fun X n => |f X n - g X n|) + recoveryCost u P g C := by
  unfold recoveryCost
  by_cases hp : (primes P).Nonempty
  · rw [← expect_const hp (I _ _ _), ← expect_add_distrib]
    apply expect_le_expect
    intro p hp
    have h := hC.bdd.comp (p*·)
    rw [← I_add _ _ (hf.bdd.sub hg.bdd).abs (hg.bdd.sub h).abs]
    exact I_mono _ _ (hf.bdd.sub h).abs ((hf.bdd.sub hg.bdd).abs.add (hg.bdd.sub h).abs)
      fun X n => abs_sub_le _ _ _
  simp only [not_nonempty_iff_eq_empty.mp hp, expect_empty, add_zero]
  exact I_nonneg _ _ (hf.bdd.sub hg.bdd).abs fun X n => abs_nonneg _

def diffs (s : Finset ℕ) : Finset ℚ :=
  (s ×ˢ s).image (fun a => (a.1:ℚ) - a.2)

theorem refine_prediction (s : Finset ℕ) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hg : Fit u 2 g (η^2)) (hC : UnitBound C)
    (hc : recoveryCost u P g C ≤ η) :
    ∃ f : Obs, Fit u (4*P) f (t^2) ∧ Exterior (diffs s) f ∧
        Exterior (diffs (range P)) f ∧ recoveryCost u P f C ≤ 4*η := by
  obtain ⟨f,hf,hE⟩ := exists_fit_away u (4*P) (diffs s ∪ diffs (range P)) (pow_pos ht 2)
  refine ⟨f,hf,hE.mono subset_union_left,hE.mono subset_union_right,?_⟩
  have h := ((hf.restrict (show 2 ≤ 4*P by omega)).weaken
    (pow_le_pow_left₀ ht.le htη 2)).dist_le hg
    (by linarith : 0 ≤ 3*η) (by push_cast; nlinarith [sq_nonneg η])
  linarith only [recovery_triangle u P hf.bound hg.bound hC,h,hc]

theorem test_cost_le (P : ℕ) (hP : 0 < P) (ht : 0 < t)
    (h : t * (8*(P:ℝ)^3+1) ≤ η) :
    (P:ℝ) * (t^2 * ((↑(2*P:ℕ):ℝ) * (2 * (P:ℝ))^2) + t^2) / (2*t) ≤
    η * P^2 := by
  push_cast
  calc
    _ = ((P:ℝ) / 2) * (t * (8*(P:ℝ)^3+1)) := by field_simp; ring
    _ ≤ ((P:ℝ) / 2) * η := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hη := (show 0 < t * (8*(P:ℝ)^3+1) by positivity).trans_le h
      have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
      rw [mul_comm η]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le

theorem Fit.wave_prediction {D : Type*} [Fintype D] [Nonempty D]
    (hf : Fit u (4*P) f (t^2)) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hb : t * (8*(P:ℝ)^3+1) ≤ η)
    (hE : Exterior (diffs (range P)) f)
    (hC : UnitBound C) (hc : recoveryCost u P f C ≤ 4*η)
    (W : D → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2) :
    I u (2*P) (waveMax W (markMean P) C) ≤ 16*η*P^2 := by
  have hj := (hf.restrict (show 2*P ≤ 4*P by omega)).wave_jensen ht W hW
    (reads_markMean P) (markMean_bound P) hE
  have h₀ : I u (2*P) (waveMax W (markMean P) f) ≤ 2*η*P^2 := by
    linarith only [hj, hw, test_cost_le P hP ht hb]
  have hn : Bdd (fun X n => -f X n) := by
    simpa only [neg_one_mul] using (bdd_const (-1)).mul hf.bound.bdd
  have hdiff := abs_I_waveMax_sub_le u (2*P) W hW (reads_markMean P).bdd hC.bdd hn
  simp only [waveMax_neg, abs_of_nonneg (markMean_nonneg P _ _), sub_neg_eq_add] at hdiff
  have h₁ := mul_le_mul_of_nonneg_left (hf.recoverMean ht hP hC) (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  have h₂ := mul_le_mul_of_nonneg_left
    (show recoveryCost u P f C + 3*t ≤ 7*η by linarith only [hc, htη])
    (show 0 ≤ 2*(P:ℝ)^2 by positivity)
  linarith only [h₀, (le_abs_self _).trans hdiff, h₁, h₂]

end Chowla.Law
end
end

-- Chowla.Prefix.Basic
/-! # Finite initial segment data

The outer label is the initial segment of bins. Its conditional label includes the
initial divisor and all the chosen primes. Different conditional labels may
have the same divisor. They will share their entire dictionary record.

The ordinary law is normalized by the original cutoff. For an initial segment with
time parameter `T`, errors up to `16 * T` are divided by `T`.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- The arithmetic data prior to sampling the final prime. -/
structure Family (B : Type*) (ι : B → Type*) [Fintype B] [∀ b, Fintype (ι b)] (P : ℕ) where
  q : B → ℝ
  w : ∀ b, ι b → ℝ
  H : B → ℕ
  T : B → ℕ
  d : ∀ b, ι b → ℕ
  U : ∀ b, ι b → ℕ → ℝ
  W : B → ℕ → ℝ
  M : ℕ
  hM : 0 < M
  q_nonneg : ∀ b, 0 ≤ q b
  w_nonneg : ∀ b i, 0 ≤ w b i
  q_sum : ∑ b, q b = 1
  w_sum : ∀ b, ∑ i, w b i = 1
  T_pos : ∀ b, 0 < T b
  T_le : ∀ b, T b ≤ H b
  d_lo : ∀ b i, T b ≤ d b i
  d_hi : ∀ b i, d b i ≤ 3 * T b
  U_nonneg : ∀ b i n, 0 ≤ U b i n
  U_mod : ∀ b i x y, x ≡ y [MOD M] → U b i x = U b i y
  U_d : ∀ b i n, U b i (d b i * n) = U b i n
  U_p : ∀ p ∈ primes P, ∀ b i n, U b i (p * n) = U b i n
  W_nonneg : ∀ b n, 0 ≤ W b n
  W_le : ∀ b n, W b n ≤ ∑ i, w b i * (Erase.mark (d b i) n * U b i n)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- The full initial segment weight before truncating the initial divisor law. -/
def full (b : B) (n : ℕ) : ℝ :=
  ∑ i, A.w b i * (Erase.mark (A.d b i) n * A.U b i n)

/-- Mean weight after dividing out the chosen divisors. -/
def R (n : ℕ) : ℝ :=
  ∑ b, A.q b * ∑ i, A.w b i * A.U b i n

/-- Clamp the common prediction to the unit interval. The clipping error
is paid by the distance of `R` from one. -/
def prediction (C : B → Obs) : Obs := fun X n =>
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (L (A.d b i) * C b X (A.d b i * n))))

/-- Ordinary error averaged over the initial segment and over the final prime. -/
def cost (u : Cut) (f : Obs) (C : B → Obs) : ℝ :=
  ∑ b, A.q b * ((𝔼 p ∈ primes P, I u (16*A.T b)
    (fun X n => A.W b n * |f X n - C b X (p*n)|)) / (A.T b : ℝ))

theorem prediction_unit (C : B → Obs) : UnitBound (A.prediction C) :=
  fun _ _ => abs_clip _

theorem d_pos (b : B) (i : ι b) : 0 < A.d b i :=
  (A.T_pos b).trans_le (A.d_lo b i)

theorem H_pos (b : B) : 0 < A.H b := (A.T_pos b).trans_le (A.T_le b)

theorem U_bdd (b : B) (i : ι b) : Bdd (fun _ n => A.U b i n) := by
  have h : Reads ∅ (fun _ n => A.U b i n) := by
    convert Reads.residue (J := ∅) A.M A.hM (A.U b i) using 1
    exact funext fun _ => funext fun n => A.U_mod b i _ _ (Nat.mod_modEq n A.M).symm
  exact h.bdd

theorem full_bdd (b : B) : Bdd (fun _ n => A.full b n) :=
  bdd_sum univ
    (fun i _ n => A.w b i * (Erase.mark (A.d b i) n * A.U b i n))
    fun i _ => (bdd_const _).mul ((bdd_mark _ 0).mul (A.U_bdd b i))

theorem W_bdd (b : B) : Bdd (fun _ n => A.W b n) := by
  obtain ⟨c, hc⟩ := A.full_bdd b
  refine ⟨c, fun X n => ?_⟩
  rw [abs_of_nonneg (A.W_nonneg b n)]
  exact (A.W_le b n).trans ((le_abs_self _).trans (hc X n))

theorem R_bdd : Bdd (fun _ n => A.R n) :=
  bdd_sum univ (fun b _ n => A.q b * ∑ i, A.w b i * A.U b i n)
    fun b _ => (bdd_const _).mul <|
      bdd_sum univ (fun i _ n => A.w b i * A.U b i n)
        fun i _ => (bdd_const _).mul (A.U_bdd b i)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Weights
/-! # Mass of the initial segment weights

Multiplication invariance of the extra factor suffices for the marked mass
calculation. This avoids an additional coprimality requirement when using a
common period containing the initial divisor data.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Entropy.Haar

variable {α : Type*} [Fintype α]

theorem bdd_weighted (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    Bdd (fun X n => ∑ i, w i * G i X n) :=
  bdd_sum univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))

theorem I_weighted (u : Cut) (k : ℕ) (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    I u k (fun X n => ∑ i, w i * G i X n) = ∑ i, w i * I u k (G i) := by
  rw [I_sum u k univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))]
  exact sum_congr rfl fun i _ => I_const_mul u k (w i) (hG i)

/-- The mark and the extra factor have the same total mass as the extra
factor alone, even when the modulus of that factor is not minimal. -/
theorem I_mark_inv (u : Cut) (k : ℕ) {d M : ℕ} [NeZero M] {U : ℕ → ℝ}
    (hd : 0 < d) (hU : Depends M U) (h : ∀ n, U (d*n) = U n) :
    I u k (fun _ n => Erase.mark d n * U n) = k * Haar.mean M U := by
  let : NeZero d := ⟨hd.ne'⟩
  have hmod : Depends (d*M) (fun n => Erase.mark d n * U n) :=
    ((Depends.mark d).of_dvd (dvd_mul_right d M)).mul (hU.of_dvd (dvd_mul_left M d))
  rw [I_eq_mean u k (d*M) hmod]
  have hs := I_eq_mean u (d*1) (d*M) hmod
  have he :
      I u (d*1) (fun _ n => Erase.mark d n * U n) = (d:ℝ) * Haar.mean M U := by
    simp only [Erase.mark, ite_mul, zero_mul]
    rw [I_dilate u 1 (fun _ n => (d:ℝ) * U n) hd]
    simp only [h, I_const_mul u 1 _ hU.bdd, I_eq_mean u 1 M hU, Nat.cast_one, one_mul]
  rw [he, mul_one] at hs
  exact congrArg ((k:ℝ) * ·) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hs.symm)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

instance : NeZero A.M := ⟨A.hM.ne'⟩

theorem R_mod : Depends A.M A.R := by
  intro x y hxy
  unfold R
  simp only [fun b i => A.U_mod b i x y hxy]

theorem full_mass (u : Cut) (k : ℕ) (b : B)
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) : I u k (fun _ n => A.full b n) = k := by
  have hb (i : ι b) : Bdd (fun _ n => Erase.mark (A.d b i) n * A.U b i n) :=
    (bdd_mark _ 0).mul (A.U_bdd b i)
  unfold full
  rw [I_weighted u k (A.w b) _ hb]
  have hm (i : ι b) := I_mark_inv u k (A.d_pos b i) (U := A.U b i) (M := A.M)
    (A.U_mod b i) (A.U_d b i)
  simp only [hm, hU, mul_one, ← sum_mul, A.w_sum b, one_mul]

/-- A coarse uniform bound depending only on the period suffices because
the fitting tolerance can be chosen after the period. -/
theorem U_cap (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) (b : B) (i : ι b) (n : ℕ) :
    A.U b i n ≤ (A.M : ℝ) := by
  have he := hU b i
  rw [Haar.mean, Fintype.expect_eq_sum_div_card, ZMod.card,
    div_eq_iff (Nat.cast_ne_zero.mpr A.hM.ne'), one_mul] at he
  have hn : A.U b i n = A.U b i (n : ZMod A.M).val :=
    A.U_mod b i _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  rw [hn]
  exact (single_le_sum (f := fun z : ZMod A.M => A.U b i z.val)
    (fun _ _ => A.U_nonneg b i _) (mem_univ (n : ZMod A.M))).trans_eq he

theorem R_distance (u : Cut) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : Haar.mean A.M (fun n => (A.R n - 1)^2) ≤ ε^2) :
    I u 2 (fun _ n => |A.R n - 1|) ≤ 2*ε := by
  have h := I_dist_sq_le u 2 A.R_bdd (bdd_const 1)
  unfold sqerr at h
  rw [I_eq_mean u 2 A.M (A.R_mod.map fun x => (x-1)^2), Nat.cast_ofNat] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, hm]

/-- The total cost of restoring the truncated weight is controlled by its
mass deficit. This statement allows every bounded error, including errors
depending on the entire initial segment observation. -/
theorem restore (u : Cut) (b : B) {ε : ℝ}
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1)
    (hmod : Depends A.M (A.W b)) (hW : 1 - ε ≤ Haar.mean A.M (A.W b))
    {e : Obs} (he : Bdd e) (he' : ∀ X n, e X n ≤ 2) :
    I u (16*A.T b) (fun X n => A.full b n * e X n) / (A.T b : ℝ) ≤
      I u (16*A.T b) (fun X n => A.W b n * e X n) / (A.T b : ℝ) + 32*ε := by
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hT,
    ← I_sub u _ ((A.full_bdd b).mul he) ((A.W_bdd b).mul he)]
  have hg := (A.full_bdd b).sub (A.W_bdd b)
  refine (I_mono u _ (((A.full_bdd b).mul he).sub ((A.W_bdd b).mul he))
    (hg.mul (bdd_const 2)) ?_).trans ?_
  · intro X n
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (he' X n) (sub_nonneg.mpr (A.W_le b n))
  · rw [I_mul_const u _ hg, I_sub u _ (A.full_bdd b) (A.W_bdd b), A.full_mass u _ b hU,
      I_eq_mean u _ A.M hmod]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hW hT.le]

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Slice
/-! # Pulling back one initial segment divisor

The marked cost on an initial segment of length `16 * T` dominates the cost on the
multiples of `d` through `2 * d`. After division the extra weight is unchanged.
Covariance of a finite-accuracy fit accounts for the remaining sign.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t c : ℝ} {f : Obs} {C : B → Obs}

/-- Error under a single upper prediction, before introducing the initial segment divisor. -/
def rowError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) : Obs :=
  fun X n => |f X n - C b X (p*n)|

/-- Error after pulling back by one initial segment divisor and correcting the sign. -/
def localError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) (i : ι b) : Obs := fun X n =>
  A.U b i n * |f X n - L (A.d b i) * C b X (A.d b i * (p*n))|

omit [Fintype B] in
theorem rowError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    Bdd (rowError f C p b) :=
  (hf.bdd.sub ((hC b).bdd.comp (p * ·))).abs

theorem localError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ)
    (b : B) (i : ι b) : Bdd (A.localError f C p b i) :=
  (A.U_bdd b i).mul
    (hf.bdd.sub ((bdd_const _).mul ((hC b).bdd.comp (fun n => A.d b i * (p*n))))).abs

private theorem cov_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F) (b : B) (i : ι b) :
    I u 2 (fun X n => A.U b i n * |f X (A.d b i * n) - L (A.d b i) * f X n|) ≤
      c * (3*t) := by
  have hcov := hf.covariance (b := 2) (A.d_pos b i) (by
    have := A.d_hi b i
    have := hF b
    omega)
  have h₁ := hf.bound.bdd.comp (A.d b i * ·)
  have h₂ := (bdd_const (L (A.d b i))).mul hf.bound.bdd
  have hd := (h₁.sub h₂).abs
  refine (I_mono u 2 ((A.U_bdd b i).mul hd) ((bdd_const c).mul hd)
    (fun X n => mul_le_mul_of_nonneg_right (hcap b i n) (abs_nonneg _))).trans ?_
  rw [I_const_mul u 2 _ hd]
  apply mul_le_mul_of_nonneg_left _ hc
  have hs := I_dist_sq_le u 2 h₁ h₂
  rw [Nat.cast_ofNat] at hs
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs, hcov, sq_nonneg t]

/-- Mark restriction and dilation, with the precise normalization cost. -/
theorem slice (u : Cut) (b : B) (i : ι b) {e : Obs} (he : Bdd e)
    (he₀ : ∀ X n, 0 ≤ e X n) :
    I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) ≤
      I u (16*A.T b) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) /
        (A.T b : ℝ) := by
  have hd := A.d_pos b i
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  have h := I_prefix u (show A.d b i * 2 ≤ 16*A.T b from by have := A.d_hi b i; omega)
    (((bdd_mark (A.d b i) 0).mul (A.U_bdd b i)).mul he)
    (fun X n => mul_nonneg (mul_nonneg (Erase.mark_nonneg _ _) (A.U_nonneg b i n)) (he₀ X n))
  simp only [Nat.add_zero] at h
  have eq :
      I u (A.d b i * 2) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) =
        (A.d b i : ℝ) * I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) := by
    simp only [Erase.mark, ite_mul, zero_mul, mul_assoc]
    rw [I_dilate u 2 (fun X n => (A.d b i : ℝ) * (A.U b i n * e X n)) hd]
    simp only [A.U_d]
    exact I_const_mul _ _ _ ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
  rw [le_div_iff₀ hT, mul_comm]
  refine le_trans ?_ h
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.d_lo b i))
    (I_nonneg u 2 ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
      (fun _ n => mul_nonneg (A.U_nonneg b i n) (he₀ _ _)))

private theorem sign_change {d : ℕ} (hd : 0 < d) (x y : ℝ) :
    |x - L d * y| = |L d * x - y| := by
  calc
    _ = |L d * (x - L d * y)| := by rw [abs_mul, abs_L_eq hd, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]

/-- The cost for one hidden label is paid by the corresponding marked
upper error and by a single covariance term. -/
theorem local_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F)
    (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) (i : ι b) :
    I u 2 (A.localError f C p b i) ≤ c * (3*t) +
      I u (16*A.T b) (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * rowError f C p b X n) / (A.T b : ℝ) := by
  have he := rowError_bdd hf.bound hC p b
  have h₁ := (A.U_bdd b i).mul ((hf.bound.bdd.comp (A.d b i * ·)).sub
    ((bdd_const (L (A.d b i))).mul hf.bound.bdd)).abs
  have h₂ := (A.U_bdd b i).mul (he.comp (A.d b i * ·))
  refine le_trans ?_ (add_le_add (A.cov_bound hf ht hc hcap hF b i)
    (A.slice u b i he (fun _ _ => abs_nonneg _)))
  rw [← I_add u 2 h₁ h₂]
  apply I_mono u 2 (A.localError_bdd hf.bound hC p b i) (h₁.add h₂)
  intro X n
  rw [localError, rowError, ← mul_add, sign_change (A.d_pos b i),
    abs_sub_comm (f X (A.d b i * n)), mul_left_comm p (A.d b i)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (A.U_nonneg b i n)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Dictionary
/-! # Reading all initial segment dilations from a short dictionary

A record stores one common residue and three consecutive sliding words for
every bin initial segment and possible divisor. The cardinality of the conditional
label type does not enter the estimate.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

private abbrev Record (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) :=
  Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))

private def record (K : ℕ) (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (X n : ℕ) : A.Record K D :=
  (⟨n % A.M, Nat.mod_lt _ A.hM⟩, fun b d k =>
    ⟨word (P*A.H b) (C b) X ((d.val+1)*n + k.val*(P*A.H b)), hD b X _⟩)

private def divisorIndex (hK : ∀ b, A.H b ≤ K) (b : B) (i : ι b) : Fin (3*K) :=
  ⟨A.d b i - 1, by
    have := A.d_pos b i
    have := A.d_hi b i
    have := (A.T_le b).trans (hK b)
    omega⟩

private def blockIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin 3 :=
  ⟨(A.d b i * v.val) / (P * A.H b), by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP (A.H_pos b))]
    calc
      A.d b i * v.val < A.d b i * P := Nat.mul_lt_mul_of_pos_left v.isLt (A.d_pos b i)
      _ ≤ (3 * A.H b) * P := Nat.mul_le_mul_right P <|
        (A.d_hi b i).trans (Nat.mul_le_mul_left _ (A.T_le b))
      _ = 3 * (P * A.H b) := by ring⟩

private def slotIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin (P*A.H b) :=
  ⟨(A.d b i * v.val) % (P * A.H b), Nat.mod_lt _ (Nat.mul_pos hP (A.H_pos b))⟩

private def decode (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (z : A.Record K D) (v : Fin P) : ℝ :=
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i (z.1.val + v.val) *
    (L (A.d b i) * (z.2 b (A.divisorIndex hK b i) (A.blockIndex hP b i v)).val
      (A.slotIndex hP b i v))))

private theorem decode_record (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) (X n : ℕ) :
    A.decode hP hK (A.record K hD X n) = word P (A.prediction C) X n := by
  funext v
  unfold decode word prediction
  apply congrArg clip
  refine sum_congr rfl fun b _ => congrArg (A.q b * ·) (sum_congr rfl fun i _ => ?_)
  dsimp only [record, divisorIndex, blockIndex, slotIndex, word]
  rw [A.U_mod b i _ _ ((Nat.mod_modEq n A.M).add_right v.val), Nat.sub_add_cancel (A.d_pos b i),
    Nat.add_assoc, Nat.div_add_mod', ← Nat.mul_add]

/-- Three sliding words per possible dilation suffice. No factor involving
the number of choices of the hidden labels occurs. -/
theorem slides_count (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      S.card ≤ A.M * ∏ b, (D b).card ^ (9*K) := by
  classical
  let S := univ.image (A.decode (D := D) hP hK)
  refine ⟨S, fun X n => mem_image.mpr ⟨A.record K hD X n, mem_univ _,
    A.decode_record hP hK hD X n⟩, ?_⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  change Fintype.card (Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  exact le_of_eq (congrArg (A.M * ·) (prod_congr rfl fun b _ => by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, show 3 * (3*K) = 9*K by omega]))

theorem slides_log (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      Real.log S.card ≤ Real.log A.M + ∑ b, 9 * (K : ℝ) * Real.log (D b).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_count hP hK hD
  have hs₀ : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_, hS 0 0⟩)
  have hM : 0 < (A.M : ℝ) := Nat.cast_pos.mpr A.hM
  have hd (b : B) : 0 < ((D b).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (D b).Nonempty from ⟨_, hD b 0 0⟩)
  have hn (b : B) (_ : b ∈ univ) : ((D b).card : ℝ) ^ (9*K) ≠ 0 :=
    (pow_pos (hd b) _).ne'
  refine ⟨S, hS, (Real.log_le_log hs₀ (Nat.cast_le (α := ℝ) |>.mpr hs)).trans_eq ?_⟩
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_mul hM.ne' (prod_ne_zero_iff.mpr hn), Real.log_prod hn]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- A numerical version of the initial segment budget. One power of the largest
initial segment length remains in reserve after the words are assembled. -/
theorem slides_budget (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hK₀ : 0 < K) (hB : Fintype.card B ≤ K)
    (hM : Real.log A.M ≤ (K : ℝ)^3) (hN : (K : ℝ)^4 ≤ (primes P).card)
    (hL : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      (K : ℝ) * Real.log S.card ≤ 10 * (primes P).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_log hP hK hD
  refine ⟨S, hS, (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_⟩
  let N : ℝ := (primes P).card
  have hpos : (0:ℝ) < K := Nat.cast_pos.mpr hK₀
  have hm : (K:ℝ) * Real.log A.M ≤ N :=
    (mul_le_mul_of_nonneg_left hM hpos.le).trans ((by ring : (K:ℝ) * K^3 = K^4).le.trans hN)
  have hc : (K:ℝ) * (∑ b, 9 * (K:ℝ) * Real.log (D b).card) ≤ 9 * N := by
    apply le_of_mul_le_mul_left _ hpos
    simp only [mul_sum]
    calc
      _ ≤ ∑ _b : B, 9 * N := sum_le_sum fun b _ => by
        convert mul_le_mul_of_nonneg_left (hL b) (by norm_num : (0:ℝ) ≤ 9) using 1
        ring
      _ = Fintype.card B * (9 * N) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (K:ℝ) * (9 * N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by unfold N; positivity)
  rw [mul_add]
  exact (add_le_add hm hc).trans_eq (by unfold N; ring)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Seed
/-! # The prior of the initial divisor

The full initial count is exactly the mixture of divisibility marks with
probabilities proportional to the reciprocal divisor. The mass deficit in
the ordinary initial estimate transfers to any common multiple of its period.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Divisors

/-- The initial divisor data from the first dictionary construction. -/
structure Seed (Q : ℕ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  pos : 0 < Q
  window : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  positive : 0 < mass A

namespace Seed

variable {Q : ℕ} (S : Seed Q)

abbrev Letter := ↥S.A
def prior (d : S.Letter) : ℝ := (d.val : ℝ)⁻¹ / mass S.A
def weight (n : ℕ) : ℝ := W S.A S.U S.V n
def uncut (n : ℕ) : ℝ := w S.A n / mass S.A

theorem d_pos (d : S.Letter) : 0 < d.val := S.pos.trans_le (S.window _ d.property).1

theorem d_dvd (d : S.Letter) : d.val ∣ (2*Q).factorial :=
  Nat.dvd_factorial (S.d_pos d) (S.window _ d.property).2.le

theorem prior_nonneg (d : S.Letter) : 0 ≤ S.prior d :=
  div_nonneg (by positivity) S.positive.le

theorem prior_sum : ∑ d, S.prior d = 1 := by
  unfold prior
  rw [← sum_div, sum_coe_sort S.A (fun d => (d:ℝ)⁻¹)]
  exact div_self S.positive.ne'

theorem weight_period : Haar.Depends (2*Q).factorial S.weight :=
  fun _ _ h => W_modEq S.pos S.window S.U S.V h

theorem uncut_period : Haar.Depends (2*Q).factorial S.uncut :=
  fun _ _ h => congrArg (· / mass S.A) (w_modEq S.pos S.window h)

theorem weight_nonneg (n : ℕ) : 0 ≤ S.weight n := W_nonneg _ _ _ _

theorem weight_le (n : ℕ) : S.weight n ≤ S.uncut n := W_le _ _ _ _

theorem weight_mul {d : ℕ} (hd : d.Coprime (2*Q).factorial) (n : ℕ) :
    S.weight (d*n) = S.weight n := W_coprime S.pos S.window S.U S.V hd n

theorem uncut_eq (n : ℕ) :
    S.uncut n = ∑ d : S.Letter, S.prior d * Erase.mark d.val n := by
  rw [uncut, w_nat, ← sum_coe_sort S.A (fun d => if d ∣ n then (1:ℝ) else 0), sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hd := S.d_pos d
  have hm := S.positive
  by_cases h : d.val ∣ n
  · simp only [prior, Erase.mark, ite_eq_left h]
    field_simp
  · simp [prior, Erase.mark, h]

variable {M : ℕ} [NeZero M]

theorem uncut_mean (hd : (2*Q).factorial ∣ M) : Haar.mean M S.uncut = 1 := by
  have he (d : S.Letter) := Haar.mean_mark M ((S.d_dvd d).trans hd)
  rw [show S.uncut = (fun n => ∑ d : S.Letter, S.prior d * Erase.mark d.val n)
    from funext S.uncut_eq, Haar.mean_sum M _ (fun d n => S.prior d * Erase.mark d.val n)]
  simp only [Haar.mean_const_mul, he, mul_one, S.prior_sum]

/-- Only the initial loss estimate on the unit grid is needed. -/
theorem weight_mass {u : Cut} {ε : ℝ} (hd : (2*Q).factorial ∣ M)
    (hloss : I u 1 (fun _ n => S.uncut n - S.weight n) ≤ ε) :
    1 - ε ≤ Haar.mean M S.weight := by
  have hp : Haar.Depends M (fun n => S.uncut n - S.weight n) := fun x y h =>
    congrArg₂ (· - ·) (S.uncut_period.of_dvd hd x y h) (S.weight_period.of_dvd hd x y h)
  rw [Haar.I_eq_mean u 1 M hp, Nat.cast_one, one_mul, Haar.mean_sub, S.uncut_mean hd] at hloss
  linarith only [hloss]

end Seed

end Chowla.Prefix
end
end

-- Chowla.Erase.Waves
/-! # Unmarking the largest wave pairing

The maximizing wave is selected from the unweighted word alone.
A single real array per possible word is therefore enough, regardless
of the size of the finite wave family.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}
variable {J : Type*} [Fintype J] [Nonempty J]

lemma primeGap_same_row (hs : (primes P).Nonempty) (a : ℕ → ℝ) (X n : ℕ) :
    (P : ℝ) * primeGap P (fun _ => a) n =
      ∑ i : Fin P, (markMean P X (n+i.val) - 1) * a i.val := by
  rw [primeGap, expect_comm]
  calc
    _ = ∑ v ∈ range P, 𝔼 p ∈ primes P, (Erase.mark p (n+v) - 1) * a v := by
      simpa only [card_range] using card_mul_expect (range P)
        (fun v => 𝔼 p ∈ primes P, (Erase.mark p (n+v) - 1) * a v)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [← expect_mul, expect_sub_distrib, expect_const hs, markMean]

namespace WaveCode

/-- Test the real supporting wave for a dictionary entry. Only the
amplitude is clipped, to allow unused entries outside the unit ball. -/
def array (W : J → Fin P → ℂ) (d : ↥D) (_p v : ℕ) : ℝ :=
  if h : v < P then
    clip (d.val ⟨v,h⟩) * selectedWave W d.val ⟨v,h⟩
  else 0

lemma abs_array (W : J → Fin P → ℂ) (hW : ∀ j i, ‖W j i‖ ≤ 1)
    (d : ↥D) (p : ℕ) (_hp : p ∈ primes P) (v : ℕ) (hv : v ∈ range P) :
    |array W d p v| ≤ 1 := by
  rw [array, dite_eq_left (mem_range.mp hv), abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W _ _).trans (hW _ _))).trans (abs_clip _)

/-- Pick the observed word, without any residue information in the entry. -/
def pick (hD : Slides P C D) (X n : ℕ) : ↥D := ⟨word P C X n, hD X n⟩

lemma array_pick (W : J → Fin P → ℂ) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) (i : Fin P) :
    array W (pick hD X n) 0 i.val =
      C X (n+i.val) * waveTest W (fun _ _ => 1) C i X n := by
  rw [array, dite_eq_left i.isLt]
  have hw : (waveWord (fun _ _ => 1) C X n : Fin P → ℝ) = word P C X n := by
    funext i
    exact one_mul _
  simp only [pick, word, clip_eq_of_abs_le_one (hC _ _), waveTest, hw, one_mul]

lemma gap_support (hs : (primes P).Nonempty) (W : J → Fin P → ℂ)
    (hC : UnitBound C) (hD : Slides P C D) (X n : ℕ) :
    waveMax W (fun _ _ => 1) C X n - waveMax W (markMean P) C X n ≤
      (P:ℝ) * |primeGap P (array W (pick hD X n)) n| := by
  let g : Obs := fun X n => markMean P X n * C X n
  have hg : waveMax W (fun _ _ => 1) g X n = waveMax W (markMean P) C X n := by
    have hw : (waveWord (fun _ _ => 1) g X n : Fin P → ℝ) = waveWord (markMean P) C X n := by
      funext i
      exact one_mul _
    simp only [waveMax, hw]
  rw [← hg]
  apply (waveMax_sub_le W (fun _ _ => 1) C g X n).trans
  calc
    _ = -((P : ℝ) * primeGap P (array W (pick hD X n)) n) := by
      have hr : array W (pick hD X n) = (fun _ => array W (pick hD X n) 0) := rfl
      rw [hr, primeGap_same_row hs _ X n, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [array_pick W hC hD]
      dsimp only [g]
      ring
    _ ≤ _ := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)

end WaveCode

/-- Integral comparison of unnormalized maxima. The price only involves
the number of words, independently of the number of waves. -/
theorem I_waveMax_sub_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) - I u b (waveMax W (markMean P) C) ≤
      P * (b * Erase.price (primes P).card D.card t) := by
  have h₁ := (bdd_const 1).waveMax hC.bdd W
  have hm : Bdd (markMean P) := ⟨2*P, markMean_bound P⟩
  have h₂ := hm.waveMax hC.bdd W
  have hA := WaveCode.abs_array (D := D) W hW
  have hG := (bdd_primeGap hP hs hA (WaveCode.pick hD)).abs
  rw [← I_sub u b h₁ h₂]
  apply (I_mono u b (h₁.sub h₂) ((bdd_const (P : ℝ)).mul hG)
    (WaveCode.gap_support hs W hC hD)).trans
  rw [I_const_mul u b _ hG]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := I_abs_primeGap u b hP hs hA (WaveCode.pick hD) ht ht'
  rw [Fintype.card_coe] at he
  exact he

/-- The normalized form of the unmarking estimate for wave maxima. -/
theorem I_waveMax_one_le_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) / P ≤ I u b (waveMax W (markMean P) C) / P +
      b * Erase.price (primes P).card D.card t := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp, mul_comm _ (P : ℝ)]
  exact I_waveMax_sub_markMean u b hP hs hC hD W hW ht ht'

end Chowla.Law
end
end

-- Chowla.Law.Criterion
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs}
  {t η r ε K : ℝ} {D : Finset (Fin P → ℝ)}

def correlation (u : Cut) (s : Finset ℕ) : ℝ :=
  I u 1 (fun X n => ∏ h ∈ s, u.y X (n+h))

theorem unmarked_small {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) C) ≤ 16*η*P^2)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hK : 0 < K) (h : ∀ X n, |unmarked P s C X n| ≤
       ε + K/P * waveMax W (fun _ _ => 1) C X n) :
    |I u (2*P) (unmarked P s C)| ≤ (2*ε + 18*K*η)*P := by
  have hdiff := I_waveMax_sub_markMean u (2*P) hP hne hC hD W hW hr hr'
  push_cast at hdiff
  have h₁ : I u (2*P) (waveMax W (fun _ _ => 1) C) ≤ 18*η*P^2 := by
    have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg (P:ℝ))
    linarith only [hdiff, hw, hp']
  have hb := bdd_unmarked P s hC
  have hv := (bdd_const 1).waveMax hC.bdd W
  have ha := (bdd_const (K/P)).mul hv
  apply (abs_I_le _ _ hb).trans
  apply (I_mono u (2*P) hb.abs ((bdd_const ε).add ha) h).trans
  rw [I_add _ _ (bdd_const ε) ha, I_const, I_const_mul _ _ _ hv, Nat.cast_mul, Nat.cast_ofNat]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K/P by positivity))).trans
  exact le_of_eq (by field_simp)

theorem marked_small (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card ((2*P+2) * D.card^(2*s.sup id + 1)) r ≤ η)
    (hu : |I u (2*P) (unmarked P s C)| ≤ (2*ε + 18*K*η)*P) :
    |I u (2*P) (marked P s C) / (P:ℝ)| ≤ 2*ε + (18*K+2)*η := by
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < P)]
  have hm := I_marked_sub_unmarked u s hP hne hC hD hr hr'
  have h := abs_sub_abs_le_abs_sub (I u (2*P) (marked P s C)) (I u (2*P) (unmarked P s C))
  have hb := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  linarith only [h,hm,hu,hb]

theorem bound_at_scale {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hη : 0 < η) (hg : Fit u 2 g (η^2)) (hcost : recoveryCost u P g C ≤ η)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hp' : Erase.price (primes P).card ((2*P+2) * D.card^(2*s.sup id + 1)) r ≤ η)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2)
    (hK : 0 < K)
    (h : ∀ X n, |unmarked P s C X n| ≤ ε + K/P * waveMax W (fun _ _ => 1) C X n) :
    |correlation u s| ≤ 2*ε + (5*s.card + 18*K + 2)*η := by
  let t := η / (8*(P:ℝ)^3 + 1)
  have ht : 0 < t := by unfold t; positivity
  have htη : t ≤ η :=
    div_le_self hη.le (le_add_of_nonneg_left (by positivity))
  have hb : t * (8*(P:ℝ)^3 + 1) ≤ η :=
    (div_mul_cancel₀ _ (by positivity : 8*(P:ℝ)^3 + 1 ≠ 0)).le
  obtain ⟨f,hf,hfS,hfP,hc⟩ := refine_prediction s hP ht htη hg hC hcost
  have hpred := hf.wave_prediction hP ht htη hb hfP hC hc W hW hw
  have hclear := unmarked_small hP hne hC hD W hW hpred hr hr' hp hK h
  have hmark := marked_small hP hne hC hD hr hr' hp' hclear
  have hl := (hf.restrict (show 1 ≤ 4*P by omega)).products ht s
    (Exterior.shift_of_differences hfS)
  have ha := product_recovery u s hP hne hf.bound hC
  have ha' := (abs_sub_abs_le_abs_sub _ _).trans ha
  have hl' := (abs_sub_abs_le_abs_sub _ _).trans hl
  have h₁ := mul_le_mul_of_nonneg_left htη (Nat.cast_nonneg s.card : (0:ℝ) ≤ _)
  have h₂ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s.card : (0:ℝ) ≤ _)
  unfold correlation
  push_cast at hl'
  linarith only [hmark, ha', hl', h₁, h₂]

end Chowla.Law
end
end

-- Chowla.Sample.Start
noncomputable section
open Filter Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H B b r : ℕ}
    {f g : Obs} {θ U V δ ε η : ℝ} {u : Cut}

def risk (u : Cut) (b H : ℕ) (f : Obs) (W₀ : ℕ → ℝ)
    (a : ℕ → ℕ → Fin H → ℝ) : ℝ :=
  I u b (fun X n => ∑ i : Fin H, W₀ (n+i) * (f X (n+i) - a X n i)^2)

private theorem risk_le (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g)
    (A : Finset ℕ) (U V : ℝ) (a : ℕ → ℕ → Fin H → ℝ)
    (ha : ∀ X n i, |a X n i| ≤ 1) (e : ℝ)
    (he : ∀ᶠ X in atTop, ∀ n, (∑ i : Fin H, W A U V (n+i:ℕ) * (g X (n+i) - a X n i)^2) ≤ e) :
    risk u b H f (fun n => W A U V n) a ≤
      2*H * I u b (fun X n => W A U V n * (f X n - g X n)^2) + b * (2*e) := by
  let E : Obs := fun X n => W A U V n * (f X n - g X n)^2
  let T := fun (i : Fin H) (X n : ℕ) => E X (n+i)
  let Z := fun (i : Fin H) (X n : ℕ) => W A U V (n+i:ℕ) * (f X (n+i) - a X n i)^2
  have hE : Bdd E := (bdd_W A U V).mul (hf.bdd.sub hg.bdd).sq
  have hT (i : Fin H) (_ : i ∈ univ) : Bdd (T i) := hE.comp (· + i.val)
  have hZ (i : Fin H) (_ : i ∈ univ) : Bdd (Z i) :=
    ((bdd_W A U V).comp (· + i.val)).mul
      ((hf.bdd.comp (· + i.val)).sub ⟨1, fun X n => ha X n i⟩).sq
  refine (I_eventually_le u b (bdd_sum univ Z hZ)
      (((bdd_const 2).mul (bdd_sum univ T hT)).add (bdd_const (2*e))) ?_).trans_eq ?_
  · filter_upwards [he] with X heX n
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (heX n) (by norm_num : (0:ℝ) ≤ 2)) _)
    dsimp only [Z,T,E]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hs (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
      nlinarith only [sq_nonneg (x + z - 2*y)]
    apply (mul_le_mul_of_nonneg_left (hs _ (g X (n+i)) _) (W_nonneg ..)).trans_eq
    ring
  · rw [I_add _ _ ((bdd_const 2).mul (bdd_sum univ T hT)) (bdd_const _),
      I_const_mul _ _ _ (bdd_sum univ T hT), I_const, I_sum _ _ _ _ hT]
    have eT (i : Fin H) : I u b (T i) = I u b E := I_shift _ _ hE i.val
    simp only [eT, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, E]
    ring

theorem finite_start {K : ℕ} {code : ℕ → ℕ → Fin K} (h : Setup A D J Q H) (hg : Fit u b g ε) (hp : PublicAt code J g r) (hk : K ≤ H)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) :
    ∃ book : Finset (Fin H → ℝ), ∃ a : ℕ → ℕ → Fin H → ℝ,
      (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
      book.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*slots A D H U θ) ∧
      ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
        risk u (Q*b) H f (fun n => W A U V n) a ≤
          2*H*(4*Q*(δ+ε) + discarded u b A D J U V / mass A) +
          Q*b * (8*H * ((J.card:ℝ)^2 / (U * θ^J.card))) := by
  obtain ⟨book,a,hm,hw,hc,he⟩ := sparse_dictionary h hg.bound hp hk hU hθ hθ' V
  refine ⟨book,a,hm,hw,hc,?_⟩
  intro f δ B hf hB
  refine (risk_le u (Q*b) hf.bound (unit_clean A D J U hg.bound) A U V a
    (fun X n => hw _ (hm X n)) _ he).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (clean_error h hf hg hB hU V) (by positivity))
    (le_of_eq (by push_cast; ring))

end Chowla.Sample
end
end

-- Chowla.Sample.Scale
/-! # Scales for the initial word count -/

noncomputable section
open Filter Real Finset Chowla.Divisors
noncomputable section
namespace Chowla.Sample

def growth (t : ℝ) (Q : ℕ) : ℝ := exp (t * log (log Q)^2)

def allowance (Q : ℕ) : ℝ := (log Q)^(1/5:ℝ) * log (log Q)

theorem growth_pos (t : ℝ) (Q : ℕ) : 0 < growth t Q := exp_pos _

theorem growth_neg (t : ℝ) (Q : ℕ) : growth (-t) Q = (growth t Q)⁻¹ := by
  rw [growth, growth, neg_mul, exp_neg]

theorem growth_add (t s : ℝ) (Q : ℕ) : growth (t+s) Q = growth t Q * growth s Q := by
  rw [growth, growth, growth, add_mul, exp_add]

theorem growth_mul (t : ℝ) (Q k : ℕ) : growth ((k:ℝ)*t) Q = (growth t Q)^k := by
  rw [growth, growth, mul_assoc, exp_nat_mul]

theorem log_atTop : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem iterLog_atTop : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

theorem growth_eventually {t : ℝ} (ht : 0 < t) (C : ℝ) :
    ∀ᶠ Q : ℕ in atTop, C ≤ growth t Q := by
  exact ((tendsto_exp_atTop.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp iterLog_atTop).const_mul_atTop
    ht))).eventually_ge_atTop C

theorem mask_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, growth (-t) Q < 1 := by
  filter_upwards [iterLog_atTop.eventually_gt_atTop 0] with Q hQ
  rw [growth, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)

theorem log_le_growth {t C : ℝ} (ht : 0 < t) (hc : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, C * log Q ≤ growth t Q := by
  filter_upwards [iterLog_atTop.eventually_ge_atTop 1, log_atTop.eventually_gt_atTop 0,
    iterLog_atTop.eventually_ge_atTop (log C),
    (iterLog_atTop.const_mul_atTop ht).eventually_ge_atTop 2] with Q hu hL hC hm
  rw [growth, ← log_le_iff_le_exp (mul_pos hc hL), log_mul hc.ne' hL.ne']
  nlinarith only [hC, mul_le_mul_of_nonneg_right hm (zero_le_one.trans hu)]

private theorem allowance_small :
    ∀ᶠ Q : ℕ in atTop, allowance Q ≤ log Q / 4 := by
  have small := isLittleO_log_rpow_atTop (show (0:ℝ) < 4/5 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (show (0:ℝ) < 1/4 by norm_num))] with Q hL h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at h
  unfold allowance
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.rpow_pos_of_pos hL _).le).trans_eq
  rw [mul_left_comm, ← Real.rpow_add hL]
  norm_num
  ring

theorem growth_le_allowance {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, log (growth t Q) ≤ allowance Q := by
  have small := isLittleO_log_rpow_atTop (show (0:ℝ) < 1/5 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0, iterLog_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (inv_pos.mpr ht))] with Q hL hu hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at hs
  rw [growth, log_exp, allowance, sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu.le
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) ht.le).trans_eq
  rw [mul_inv_cancel_left₀ ht.ne']

/-- The public label is negligible after multiplication by the cap. -/
theorem public_eventually {t C : ℝ} (ht : 0 < t) (hc : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, ∀ B : ℝ, 0 < B → log B ≤ 2*allowance Q →
      C * log Q * B * growth t Q ≤ Q := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually_ge_atTop (8*log C), allowance_small,
    growth_le_allowance ht, eventually_gt_atTop (0:ℕ),
    log_atTop.eventually (Real.isLittleO_log_id_atTop.bound
      (show (0:ℝ) < 1/8 by norm_num))] with Q hL hC ha hg hQ₀ hl
  intro B hB hb
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast hQ₀
  have hpos := growth_pos t Q
  apply (Real.log_le_log_iff (by positivity) hQ).mp
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity) hB.ne',
    Real.log_mul hc.ne' hL.ne']
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hL] at hl
  linarith only [hC,ha,hg,hb,hl,le_abs_self (log (log Q))]

private theorem mass_le_two {A : Finset ℕ} {D J Q H} (h : Setup A D J Q H) :
    mass A ≤ 2 := by
  have sub : A ⊆ range (2*Q) := fun d hd => mem_range.mpr (h.hA d hd).2
  have hc : (A.card:ℝ) ≤ 2*Q := by exact_mod_cast (card_le_card sub).trans_eq (card_range _)
  have hp : (0:ℝ) < Q := by exact_mod_cast h.hQ
  apply (sum_le_card_nsmul A (fun d : ℕ => (d:ℝ)⁻¹) ((Q:ℝ)⁻¹) (fun d hd =>
    by simpa only [one_div] using one_div_le_one_div_of_le hp (Nat.cast_le.mpr (h.hA d hd).1))).trans
  rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hp]
  exact hc

theorem cap_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, ∀ A D J H, Setup A D J Q H →
      log (1 / mass A) ≤ allowance Q →
      1 ≤ growth t Q / mass A ∧ log (growth t Q / mass A) ≤ 2*allowance Q := by
  filter_upwards [growth_le_allowance ht, growth_eventually ht 2] with Q hL hG
  intro A D J H h hm
  refine ⟨(one_le_div h.hm).mpr ((mass_le_two h).trans hG), ?_⟩
  rw [log_div one_ne_zero h.hm.ne', log_one] at hm
  rw [log_div (growth_pos ..).ne' h.hm.ne']
  linarith only [hm,hL]

end Chowla.Sample
end
end
