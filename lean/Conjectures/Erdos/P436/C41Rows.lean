import Mathlib
import Conjectures.Erdos.P436.C37Transport
import Conjectures.Erdos.P436.C39Ascent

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

-- Chowla.Gram.Harmonic
/-! # Four simultaneous removals on harmonic windows

Use one weight function dominated by the reciprocal masses for both
families. Uniform norm bounds on all finite windows avoid any assumptions
about summability outside the lower levels.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f a b : Word} {X Y ε δ : ℝ} {h k : ℕ}

structure Bands (s : Finset ι) (P : ι → Finset ℕ) (w : ι → ℝ) : Prop where
  prime : ∀ i ∈ s, ∀ p ∈ P i, Nat.Prime p
  nonempty : ∀ i ∈ s, (P i).Nonempty
  small : ∀ i ∈ s, mass (P i) ≤ 1
  disjoint : Set.PairwiseDisjoint (↑s) P
  weight : ∀ i ∈ s, w i ≤ mass (P i)

/-- The real centered mark. -/
def gap (R : Finset ℕ) (n : ℕ) : ℝ := mark R n - 1

def timesGap (R : Finset ℕ) (a : Word) : Word := fun n => a n * gap R n

/-- Off-diagonal harmonic estimate for products of two tests. -/
def OffDiagonal (W : Waves) (X : ℝ) (h : ℕ) (R T : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ a b : Word, InWindow X 4 a → InWindow X 4 b →
    W.Aligned h 1 a → W.Aligned h 1 b →
    ‖ip (fun n => ((gap R n * gap T n : ℝ) : ℂ))
      (fun n => b n * conj (a n))‖ ≤ δ

/-- A complete common window for all the tests. -/
def window (X : ℝ) : Finset ℕ :=
  (Iic ⌈X*16⌉₊).filter (fun n => X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16)

lemma mem_window {n : ℕ} : n ∈ window X ↔ X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
  rw [window, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Iic.mpr (by exact_mod_cast h.2.trans (Nat.le_ceil _)), h⟩⟩

lemma window_bound (hx : 0 < X) : Window (window X) 256 where
  positive := by
    intro n hn
    have hl := (mem_window.mp hn).1
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero h
    simp [this] at hl
    exact hx.not_ge hl
  ratio := by
    intro n hn m hm
    have hr : (n:ℝ) ≤ 256*m := by linarith [(mem_window.mp hn).2,(mem_window.mp hm).1]
    exact_mod_cast hr

lemma on_window (ha : InWindow X 4 a) (n : ℕ) (hn : n ∉ window X) : a n = 0 := by
  by_contra h
  apply hn
  rw [mem_window]
  have hh := ha n h
  norm_num at hh
  exact hh

lemma mark_nonneg (R : Finset ℕ) (n : ℕ) : 0 ≤ mark R n := by
  have hm : 0 ≤ mass R := sum_nonneg fun p _ => by positivity
  exact mul_nonneg (inv_nonneg.mpr hm) (sum_nonneg fun p _ => by split <;> norm_num)

/-- The diagonal estimate costs at most three times the elementary
multiplicative diameter bound. -/
lemma gap_square {S R : Finset ℕ} (hS : Window S 256) (hp : ∀ p ∈ R, Nat.Prime p)
    (hr : R.Nonempty) (hb : mass R ≤ 1) :
    mass R * (∑ n ∈ S, gap R n ^ 2 / (n:ℝ)) ≤ 768 := by
  have hm := mass_pos hp hr
  have hu := hS.second_moment hp
  have hh := hS.harmonic
  norm_num at hu hh
  simp only [← one_div] at hh
  calc
    _ ≤ mass R * ∑ n ∈ S, (mark R n ^ 2 / (n:ℝ) + 1 / (n:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) hm.le
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (by unfold gap; linarith only [mark_nonneg R n]) (Nat.cast_nonneg _)
    _ ≤ mass R * ((mass R)⁻¹ ^ 2 * (256 * mass R * mass R + 256 * mass R) + 256) := by
      rw [sum_add_distrib]
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hh) hm.le
    _ = 512 * mass R + 256 := by field_simp; ring
    _ ≤ 768 := by linarith

def harmonicWeight (n : ℕ) : ℝ := (n:ℝ)⁻¹

lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonicWeight n := inv_nonneg.mpr (Nat.cast_nonneg _)

lemma pair_timesGap (R : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight f (timesGap R a) =
      ip (fun n => f n * ((mark R n:ℂ)-1)) a := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,gap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul,map_sub,map_one,Complex.conj_ofReal]
  ring

lemma pair_two_gaps (R T : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight (timesGap R a) (timesGap T b) =
      ip (fun n => ((gap R n * gap T n : ℝ) : ℂ)) (fun n => b n * conj (a n)) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma diagonal {R : Finset ℕ} {v : ℝ} (hx : 0 < X) (hh : 0 < h)
    (hp : ∀ p ∈ R, Nat.Prime p) (hr : R.Nonempty) (hb : mass R ≤ 1)
    (hv : v ≤ mass R) (ha : W.Aligned h 1 a) :
    v * ‖pair (window X) harmonicWeight (timesGap R a) (timesGap R a)‖ ≤ 768 := by
  apply le_trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [norm_pair_self (fun n _ => harmonic_nonneg n)]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mass_pos hp hr).le)
    (gap_square (window_bound hx) hp hr hb)
  intro n _
  rw [harmonicWeight, ← div_eq_inv_mul, timesGap, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
    (Nat.cast_nonneg _)

def Valid (W : Waves) (R : Finset ℕ) (X : ℝ) (h : ℕ) (v : Word) : Prop :=
  ∃ a, InWindow X 4 a ∧ W.Aligned h 1 a ∧ v = timesGap R a

lemma witness (W : Waves) (R : Finset ℕ) (X ε : ℝ) (h : ℕ) (f : Word) :
    ∃ v, Valid W R X h v ∧
      (¬Removes W f R X h ε → ε ≤ ‖pair (window X) harmonicWeight f v‖) := by
  by_cases hr : Removes W f R X h ε
  · exact ⟨timesGap R 0, ⟨0, fun n hn => (hn rfl).elim,
      (Waves.Aligned.zero W h).mono zero_le_one,rfl⟩, fun h => (h hr).elim⟩
  · unfold Removes at hr
    push Not at hr
    obtain ⟨a,k,hk,hw,ha,hfail⟩ := hr
    have hk' : 0 < k := zero_lt_one.trans_le hk
    have hs := ha.scale (inv_nonneg.mpr hk'.le)
    rw [inv_mul_cancel₀ hk'.ne'] at hs
    refine ⟨timesGap R (k⁻¹ • a), ⟨_,hw.scale _,hs,rfl⟩, fun _ => ?_⟩
    rw [pair_timesGap R (hw.scale _), ip_real_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk'.le), le_inv_mul_iff₀ hk']
    exact hfail.le

/-- Control the exceptional bands for one level and one family. -/
theorem harmonic_control (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hx : 0 < X) (hh : 0 < h)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ) :
    Control s w ε (100 * (768 + δ * ∑ i ∈ s, w i)) (fun i => Removes W f (P i) X h ε) := by
  refine control_of_pair (Valid := fun i => Valid W (P i) X h)
    (f := f) (S := window X) hw hδ (by norm_num) (by norm_num)
    (fun n _ => harmonic_nonneg n) ?_ ?_ ?_ (fun i _ => witness W (P i) X ε h f)
  · simpa only [harmonicWeight, ← div_eq_inv_mul] using hf _ (window_bound hx)
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact diagonal hx hh (hp.prime i hi) (hp.nonempty i hi) (hp.small i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,wb,hb,rfl⟩
    rw [pair_two_gaps _ _ wa]
    exact ho i hi j hj hne a b wa wb ha hb

/-- Four estimates with a single index. No comparison factor between
the two masses is needed after taking a common lower weight. -/
theorem four_of_offdiag (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : 0 < X) (hh : 0 < h) (hy : 0 < Y) (hk : 0 < k)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w)
    (opx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ)
    (oqx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (Q i) (Q j) δ)
    (opy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (P i) (P j) δ)
    (oqy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (Q i) (Q j) δ)
    (hb : 4 * (100 * (768 + δ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε :=
  select_four hw he (harmonic_control hw hδ hx hh hf hp opx)
    (harmonic_control hw hδ hx hh hf hq oqx)
    (harmonic_control hw hδ hy hk hf hp opy) (harmonic_control hw hδ hy hk hf hq oqy) hb

end Chowla.Gram
end
end

-- Chowla.Gram.Moments
/-! # Complete-period mean and variance of a prime-divisor mark -/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels.Band

variable {p q : ℕ} {P : Finset ℕ}

/-- An unnormalized indicator for use in the reciprocal-mass convention. -/
def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma hit_nonneg (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> norm_num

lemma hit_periodic (p : ℕ) : Periodic (hit p) p := by
  intro n
  simp [hit]

lemma pm_hit (hp : 0 < p) : periodMean p (hit p) = 1 / (p:ℝ) := by
  rw [periodMean,sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [hit]
  · intro n hn hne
    exact ite_eq_right (fun h => (mem_range.mp hn).not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hne) h))

private lemma pm_hit_mul (hp : ∀ p ∈ P, Nat.Prime p) (h : p ∈ P) (k : q ∈ P) :
    periodMean (modulus P) (fun z => hit p z * hit q z) ≤
      (1 / (p:ℝ)) * (1 / (q:ℝ)) + (if p = q then 1 / (p:ℝ) else 0) := by
  have hpos := (hp p h).pos
  by_cases he : p = q
  · subst q
    have heq : (fun z => hit p z * hit p z) = hit p := by
      funext z
      simp only [hit]
      split <;> simp
    rw [heq,pm_multiple (modulus_pos hp) (dvd_modulus h) (hit_periodic p),pm_hit hpos,
      ite_eq_left rfl]
    exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes (hp p h) (hp q k)).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => hit p z * hit q z) (p*q) := by
      intro z
      simp only [hit, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    have hq := (hp q k).pos
    rw [pm_multiple (modulus_pos hp) hd hh, pm_independent hpos hq hc
      (hit_periodic p) (hit_periodic q), pm_hit hpos, pm_hit hq, ite_eq_right he, add_zero]

lemma mark_periodic (P : Finset ℕ) : Periodic (mark P) (modulus P) := by
  intro z
  simp only [mark]
  congr 1
  exact sum_congr rfl fun p hp => by simp [← Nat.dvd_add_iff_left (dvd_modulus hp)]

lemma gap_periodic (P : Finset ℕ) : Periodic (gap P) (modulus P) := by
  intro z
  simp only [gap,mark_periodic P z]

lemma pm_mark (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (mark P) = 1 := by
  change periodMean (modulus P) (fun z => (mass P)⁻¹ * ∑ p ∈ P, hit p z) = _
  rw [pm_mul,pm_sum]
  have hh : (∑ p ∈ P, periodMean (modulus P) (hit p)) = mass P :=
    sum_congr rfl fun p h => (pm_multiple (modulus_pos hp) (dvd_modulus h)
      (hit_periodic p)).trans (pm_hit (hp p h).pos)
  rw [hh,inv_mul_cancel₀ (mass_pos hp hs).ne']

lemma pm_mark_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => mark P z ^ 2) ≤ 1 + 1 / mass P := by
  have hm := mass_pos hp hs
  have hx (z : ℕ) : mark P z ^ 2 =
      (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, hit p z * hit q z := by
    change ((mass P)⁻¹ * ∑ p ∈ P, hit p z) ^ 2 = _
    rw [mul_pow,sq (∑ p ∈ P, _), sum_mul_sum]
  simp_rw [hx]
  rw [pm_mul, pm_sum (modulus P) P (fun p z => ∑ q ∈ P, hit p z * hit q z)]
  calc
    _ ≤ (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, ((1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then 1 / (p:ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum (modulus P) P (fun q z => hit p z * hit q z)]
      exact sum_le_sum fun q k => pm_hit_mul hp h k
    _ = (mass P)⁻¹ ^ 2 * (mass P * mass P + mass P) := by
      simp only [mass, sum_add_distrib, sum_mul_sum]
      congr 2
      exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by field_simp

lemma pm_gap_abs (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => |gap P z|) ≤ 2 := by
  have h (z : ℕ) : |gap P z| ≤ mark P z + 1 := by
    rw [gap]
    simpa only [abs_of_nonneg (mark_nonneg P z),abs_one] using abs_sub (mark P z) 1
  refine (pm_mono h).trans ?_
  rw [pm_add _ (mark P) (fun _ => 1), pm_mark hp hs, pm_const (modulus_pos hp)]
  norm_num

lemma pm_gap_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => gap P z ^ 2) ≤ 1 / mass P := by
  have he (z : ℕ) : gap P z ^ 2 = mark P z^2 + ((-2)*mark P z + 1) := by
    unfold gap
    ring
  simp_rw [he]
  rw [pm_add, pm_add, pm_mul, pm_const (modulus_pos hp), pm_mark hp hs]
  linarith only [pm_mark_sq hp hs]

end Chowla.Gram
end
end

-- Chowla.Gram.Product
noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram
open Levels Levels.Harmonic

variable {W V : Waves} {a b : Word} {H : ℕ}

def product (a b : Word) : Word := fun n => b n * conj (a n)

lemma product_cut (a b : Word) (l r : ℕ) :
    cut l r (product a b) = product (cut l r a) (cut l r b) := by
  funext n
  simp only [cut,product]
  split <;> simp

def products (W : Waves) : Waves where
  atoms := {x | ∃ a ∈ W.atoms, ∃ b ∈ W.atoms, x = product a b}
  zero := ⟨0,W.zero,0,W.zero, by funext n; simp [product]⟩
  rotate := by
    rintro _ z hz ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,z • b,W.rotate z hz hb, by funext n; simp [product,mul_assoc]⟩
  neg := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,-b,W.neg hb, by funext n; simp [product]⟩
  restrict := by
    rintro _ l r ⟨a,ha,b,hb,rfl⟩
    exact ⟨cut l r a,W.restrict _ _ ha,cut l r b,W.restrict _ _ hb,product_cut ..⟩
  dilate_mem := by
    rintro _ p hp ⟨a,ha,b,hb,rfl⟩
    exact ⟨dilate p a,W.dilate_mem hp ha,dilate p b,W.dilate_mem hp hb,rfl⟩
  bound := by
    rintro _ ⟨a,ha,b,hb,rfl⟩ n
    rw [product,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.bound hb n)).trans (W.bound ha n)

private lemma hull_lift (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hm : ∀ x ∈ W.atoms, T x ∈ V.hull) (ha : a ∈ W.hull) :
    T a ∈ V.hull := by
  have hs : W.atoms ⊆ T ⁻¹' V.hull := fun x hx => hm x hx
  have hv : Convex ℝ (T ⁻¹' V.hull) := by
    intro x hx y hy s t h₁ h₂ h₃
    change T _ ∈ V.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy h₁ h₂ h₃
  exact closedConvexHull_min hs hv (isClosed_closedConvexHull.preimage hc) ha

lemma product_hull (ha : a ∈ W.hull) (hb : b ∈ W.hull) :
    product a b ∈ (products W).hull := by
  refine hull_lift (fun x => product x b) ?_ ?_ ?_ ha
  · apply continuous_pi
    intro n
    unfold product
    fun_prop
  · intro s t x y
    funext n
    simp only [product, Pi.add_apply, Pi.smul_apply, Complex.real_smul, map_add,
      map_mul,Complex.conj_ofReal]
    ring
  intro x hx
  refine hull_lift (product x) ?_ ?_ ?_ hb
  · apply continuous_pi
    intro n
    unfold product
    fun_prop
  · intro s t y z
    funext n
    simp only [product, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  exact fun y hy => Waves.mem_hull ⟨x,hx,y,hy,rfl⟩

lemma product_aligned (ha : W.Aligned H 1 a) (hb : W.Aligned H 1 b) :
    (products W).Aligned H 1 (product a b) where
  nonneg := zero_le_one
  at_zero := by simp [product,hb.at_zero]
  read := by
    intro i
    obtain ⟨x,hx,he⟩ := ha.read i
    obtain ⟨y,hy,hf⟩ := hb.read i
    rw [product_cut,he,hf,one_smul,one_smul]
    exact ⟨_,product_hull hx hy,(one_smul ℝ _).symm⟩

lemma product_window {X r : ℝ} (ha : InWindow X r a) (b : Word) :
    InWindow X r (product a b) := by
  intro n hn
  apply ha n
  intro hz
  exact hn (by simp [product,hz])

structure Net (W : Waves) (H : ℕ) (D : Finset Word) (ρ : ℝ) : Prop where
  nonempty : D.Nonempty
  nonneg : 0 ≤ ρ
  bound : ∀ d ∈ D, ∀ v ∈ range H, ‖d v‖ ≤ 1
  approx : ∀ z : ℕ, ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ v ∈ range H, ‖a (z+v) - d v‖ ≤ ρ

theorem Net.products {D : Finset Word} {ρ : ℝ} (hn : Net W H D ρ) :
    ∃ E : Finset Word, E.card ≤ D.card^2 ∧ Net (Gram.products W) H E (2*ρ) := by
  classical
  let E := (D ×ˢ D).image (fun x => product x.1 x.2)
  refine ⟨E, card_image_le.trans (by rw [card_product,sq]), ?_⟩
  refine ⟨(hn.nonempty.product hn.nonempty).image _,by have := hn.nonneg; positivity,?_,?_⟩
  · intro d hd v hv
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    simp only [product, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn.bound b hb v hv)).trans (hn.bound a ha v hv)
  · rintro z _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨x,hx,ex⟩ := hn.approx z a ha
    obtain ⟨y,hy,ey⟩ := hn.approx z b hb
    refine ⟨product x y, mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,?_⟩
    intro v hv
    have he : product a b (z+v) - product x y v =
        (b (z+v)-y v)*conj (a (z+v)) + y v * conj (a (z+v)-x v) := by
      rw [product,product,map_sub]
      ring
    rw [he,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound ha _)).trans (ey v hv)
    · rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn.bound y hy v hv)).trans (ex v hv)

end Chowla.Gram
end
end

-- Chowla.Gram.Rows
/-! # Prime rows in blocks of arbitrary length

A prime much larger than the block gives a sparse row, while a prime
smaller than the block gives a row of bounded mass. The same estimate
covers both using the first moment and a pointwise bound.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum row row_mod row_sum)
open Levels Levels.Band

variable {H p : ℕ} {P : Finset ℕ} {T α t : ℝ} {a : Word}

private lemma mark_total (hp : 0 < p) (H z : ℕ) :
    ∑ v ∈ range H, Erase.mark p (z+v) ≤ (H:ℝ)+p := by
  have hf : Periodic (fun i => Erase.mark p (z+i)) p := by
    intro i
    simp [Erase.mark, ← Nat.add_assoc]
  have hb := range_bound hp hf (fun i => Erase.mark_nonneg p _) H
  rwa [periodMean,Erase.sum_mark_comm hp,div_self (by positivity : (p:ℝ) ≠ 0),mul_one] at hb

private lemma row_majorant (hh : 0 < H) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (p z : ℕ) :
    ‖row H p a z‖ * (H:ℝ) ≤ ∑ v ∈ range H, (Erase.mark p (z+v)+1)*T := by
  rw [row,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ (by positivity)]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun v hv => ?_
  rw [norm_mul]
  apply mul_le_mul _ (ha v hv) (norm_nonneg _) (by have := Erase.mark_nonneg p (z+v); positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_of_nonneg (Erase.mark_nonneg p _),norm_one]

lemma row_uniform (hh : 0 < H) (hp : 0 < p) (ht : 0 ≤ T)
    (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (z : ℕ) :
    ‖row H p a z‖ ≤ (2 + (p:ℝ)/H)*T := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  apply (row_majorant hh ha p z).trans
  rw [← sum_mul, sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hle := mul_le_mul_of_nonneg_right
    (add_le_add_left (mark_total hp H z) (H:ℝ)) ht
  apply hle.trans
  exact le_of_eq (by field_simp; ring)

lemma row_first (hh : 0 < H) (hp : 0 < p) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) :
    ∑ z ∈ range p, ‖row H p a z‖ ≤ (p:ℝ)*(2*T) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  rw [sum_mul]
  apply (sum_le_sum fun z _ => row_majorant hh ha p z).trans
  rw [sum_comm]
  simp only [← sum_mul, sum_add_distrib, Erase.sum_mark hp, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma gap_expansion (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (n : ℕ) :
    (gap P n : ℂ) =
      ∑ p ∈ P, (weight P p:ℂ) * ((Erase.mark p n:ℂ)-1) := by
  have he (p : ℕ) (h : p ∈ P) :
      weight P p * Erase.mark p n = (mass P)⁻¹ * hit p n := by
    have hpos := (hp p h).pos
    simp only [weight, Erase.mark, hit]
    split
    · field_simp
    · simp
  have hr : (gap P n : ℝ) = ∑ p ∈ P, weight P p * (Erase.mark p n - 1) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_weight hp hs,gap]
    rw [sum_congr rfl he,← mul_sum]
    rfl
  exact_mod_cast hr

/-- An upper bound for the cost of changing one residue after averaging
over H positions. -/
def RowSize (P : Finset ℕ) (H : ℕ) (α : ℝ) : Prop :=
  ∀ p ∈ P, weight P p * (2 + (p:ℝ) / H) ≤ α

lemma rowSize_of_reciprocals (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : ∀ p ∈ P, (2/(p:ℝ) + 1/(H:ℝ)) / mass P ≤ α) :
    RowSize P H α := by
  intro p h
  have hh := (hp p h).pos
  apply le_trans _ (ha p h)
  unfold weight
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_add]
  have he : (mass P)⁻¹ * (p:ℝ)⁻¹ * ((p:ℝ) * (H:ℝ)⁻¹) = (mass P)⁻¹ * (H:ℝ)⁻¹ := by
    rw [mul_assoc, ← mul_assoc (p:ℝ)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]
  rw [he]
  exact le_of_eq (by ring)

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Price for a dictionary of cardinality d and a clipped coefficient of size T. -/
def rowPrice (d : ℕ) (α T t : ℝ) := 2*Real.log (4*(d:ℝ))/t + 4*t*α*T^2

/-- Maximal unnormalized sum over a whole sliding block. -/
theorem gap_max (hh : 0 < H) (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (A : D → Word) (ha : ∀ d, ∀ v ∈ range H, ‖A d v‖ ≤ T) :
    periodMean (modulus P) (fun z =>
      maximum (fun d => ∑ v ∈ range H, (gap P (z+v):ℂ) * A d v)) ≤
      H * rowPrice (Fintype.card D) α T t := by
  let F (d : D) (p z : ℕ) := (weight P p:ℂ) * row H p (A d) z
  have hf (d p z) : ‖F d p z‖ = weight P p * ‖row H p (A d) z‖ := by
    unfold F
    rw [norm_mul,Complex.norm_of_nonneg (weight_nonneg _ _)]
  have hb (d : D) (p : ℕ) (h : p ∈ P) (z : ℕ) : ‖F d p z‖ ≤ α*T := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (row_uniform hh (hp p h).pos hT (ha d) z)
      (weight_nonneg _ _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsize p h) hT
  have hm (d : D) (p : ℕ) (h : p ∈ P) :
      ∑ z ∈ range p, ‖F d p z‖ ≤ (p:ℝ) * (weight P p * (2*T)) := by
    simp only [hf, ← mul_sum]
    rw [mul_left_comm (p:ℝ)]
    exact mul_le_mul_of_nonneg_left (row_first hh (hp p h).pos (ha d)) (weight_nonneg _ _)
  have hx := maximal (b := fun p => weight P p * (2*T)) hp (mul_nonneg hα hT) ht ht' F
    (fun d p _ z => by simp only [F,row_mod])
    (fun d p h => by simp only [F, ← mul_sum, row_sum H (hp p h).pos, mul_zero]) hb hm
  rw [← sum_mul,sum_weight hp hs,one_mul] at hx
  have he (z : ℕ) (d : D) : ∑ p ∈ P, F d p z =
      (∑ v ∈ range H, (gap P (z+v):ℂ) * A d v) / (H:ℂ) := by
    simp only [F,row, gap_expansion hp hs, mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
    simp only [sum_mul,mul_assoc]
  simp_rw [he, Erase.maximum_div_nat] at hx
  rw [← sum_div, div_right_comm] at hx
  rw [periodMean,rowPrice,mul_comm (H:ℝ)]
  apply (div_le_iff₀ (by positivity : 0 < (H:ℝ))).mp
  exact hx.trans_eq (by ring)

end Chowla.Gram
end
end

-- Chowla.Gram.Envelope
/-! # A deterministic sliding envelope for two independent periods

For each fixed value of the second period, truncate its coefficients at
T. The lost mass is controlled by the second moment rather than the
largest occupancy of a cell.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum maximum_nonneg norm_le_maximum)
open Levels Levels.Harmonic

variable {H q : ℕ} {P : Finset ℕ} {T ρ : ℝ} {W : Waves} {D : Finset Word}

/-- Truncated real coefficient. -/
def trim (T x : ℝ) := if |x| ≤ T then x else 0

lemma abs_trim (h : 0 ≤ T) (x : ℝ) : |trim T x| ≤ T := by
  unfold trim
  split
  · assumption
  · rwa [abs_zero]

lemma trim_error (ht : 0 < T) (x : ℝ) : |x-trim T x| ≤ x^2/T := by
  unfold trim
  split
  · rw [sub_self,abs_zero]
    positivity
  · rename_i h
    rw [sub_zero, le_div_iff₀ ht, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)

def defect (ρ T x : ℝ) : ℝ := ρ * |x| + x^2/T

lemma defect_nonneg (hρ : 0 ≤ ρ) (ht : 0 ≤ T) (x : ℝ) : 0 ≤ defect ρ T x := by
  unfold defect
  positivity

lemma discrepancy_term {a d : ℂ} (hd : ‖d‖ ≤ 1) (had : ‖a-d‖ ≤ ρ)
    (ht : 0 < T) (g x : ℝ) :
    ‖((g*x:ℝ):ℂ) * conj a - (g:ℂ) * ((trim T x:ℂ) * conj d)‖ ≤ |g| * defect ρ T x := by
  have he : ((g*x:ℝ):ℂ) * conj a - (g:ℂ) * ((trim T x:ℂ) * conj d) =
      (g:ℂ) * (conj (a-d) * x + ((x-trim T x:ℝ):ℂ) * conj d) := by
    rw [map_sub,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right had (abs_nonneg _)
  · rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (trim_error ht _)

lemma corr_range (f a : Word) {z l r H : ℕ} (hl : z ≤ l+1) (hr : r < z+H) :
    corr f a (Ioc l r) = ∑ v ∈ range H, f (z+v) * conj (cut l r a (z+v)) := by
  have hh : Ioc l r ⊆ Ico z (z+H) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega
  calc
    _ = ∑ n ∈ Ioc l r, f n * conj (cut l r a n) :=
      sum_congr rfl fun n hn => by rw [cut,ite_eq_left (mem_Ioc.mp hn)]
    _ = ∑ n ∈ Ico z (z+H), f n * conj (cut l r a n) := by
      exact sum_subset hh fun n _ hn => by simp [cut,show ¬(l < n ∧ n ≤ r) from
        fun hh => hn (mem_Ioc.mpr hh)]
    _ = _ := by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

variable [Nonempty D]

/-- The maximum is taken after both periods are revealed. -/
def main (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) (b : ℕ → ℝ) (x y : ℕ) : ℝ :=
  maximum (fun d : D => ∑ v ∈ range H, (gap P (x+v):ℂ) *
    ((trim T (b (y+v)):ℂ) * conj (d.val v)))

def error (P : Finset ℕ) (H : ℕ) (ρ T : ℝ) (b : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ v ∈ range H, |gap P (z+v)| * defect ρ T (b (z+v))

def envelope (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (ρ T : ℝ) (b : ℕ → ℝ) (z : ℕ) :=
  main P H D T b z z + error P H ρ T b z

lemma envelope_nonneg (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T) (b : ℕ → ℝ) (z : ℕ) :
    0 ≤ envelope P H D ρ T b z :=
  (add_nonneg) (maximum_nonneg _) <| sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (defect_nonneg hρ ht _)

/-- A pointwise inequality for every atom, including arbitrary cutoffs. -/
theorem envelope_bound (hn : Net W H D ρ) (ht : 0 < T)
    (P : Finset ℕ) (b : ℕ → ℝ) (z : ℕ) :
    Sliding.Envelope W (fun n => ((gap P n * b n : ℝ):ℂ)) z H (envelope P H D ρ T b z) := by
  intro a ha l r hl hr
  obtain ⟨d,hd,hclose⟩ := hn.approx z _ (W.restrict l r ha)
  rw [corr_range _ _ hl hr]
  let A (v : ℕ) := ((gap P (z+v)*b (z+v):ℝ):ℂ) * conj (cut l r a (z+v))
  let B (v : ℕ) := (gap P (z+v):ℂ) * ((trim T (b (z+v)):ℂ) * conj (d v))
  have h₁ : ‖∑ v ∈ range H, B v‖ ≤ main P H D T b z z :=
    norm_le_maximum (fun w : D => ∑ v ∈ range H, (gap P (z+v):ℂ) *
      ((trim T (b (z+v)):ℂ) * conj (w.val v))) (⟨d,hd⟩ : D)
  have h₂ : ‖∑ v ∈ range H, (A v - B v)‖ ≤ error P H ρ T b z :=
    (norm_sum_le _ _).trans <| sum_le_sum fun v hv =>
      discrepancy_term (hn.bound d hd v hv) (hclose v hv) ht _ _
  change ‖∑ v ∈ range H, A v‖ ≤ _
  have he : (∑ v ∈ range H, A v) =
      (∑ v ∈ range H, B v) + ∑ v ∈ range H, (A v - B v) := by
    rw [sum_sub_distrib,add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

lemma main_periodic_left (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) (b : ℕ → ℝ) (y : ℕ) :
    Periodic (fun x => main P H D T b x y) (modulus P) := by
  intro n
  simp only [main,Nat.add_right_comm n (modulus P),gap_periodic P _]

lemma main_periodic_right (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) {b : ℕ → ℝ} (hb : Periodic b q) (x : ℕ) :
    Periodic (main P H D T b x) q := by
  intro n
  simp only [main,Nat.add_right_comm n q,hb _]

lemma envelope_periodic (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (ρ T : ℝ) {b : ℕ → ℝ} (hb : Periodic b q) :
    Periodic (envelope P H D ρ T b) (modulus P*q) := by
  have h₁ : Periodic (gap P) (modulus P*q) := by
    simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic P).nsmul q
  have h₂ : Periodic b (modulus P*q) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using hb.nsmul (modulus P)
  intro n
  simp only [envelope, main, error, Nat.add_right_comm n (modulus P*q), h₁ _,h₂ _]

end Chowla.Gram
end
end

-- Chowla.Rows.Pullback
/-! # Pullback of the true dictionary word and covariance loss -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l M m F : ℕ} {u : Cut} {B C τ : ℝ} {W Z : ℕ → ℝ}
variable {Y : Obs} {a : Block H}

theorem pull_coord (he : 0 < e) (hn : N ≤ e*H) (hi : ∀ n, Z (e*n) = Z n)
    (a : Block H) (Y : Obs) (X n : ℕ) (v : Fin N) :
    rowWeight e Z (n+v.val) * (pull he hn a X n v - view N Y X n v)^2 =
      Erase.mark e (n+v.val) *
        (Z (origin e n + (index he hn v).val) *
          (a X (origin e n) (index he hn v) -
            divided H e Y X (origin e n) (index he hn v))^2) := by
  by_cases hh : e ∣ n+v.val
  · unfold rowWeight pull view divided
    simp only [index]
    have hs (x y : ℝ) : (L e*x-y)^2 = (x-L e*y)^2 := by
      have h : x-L e*y = L e*(L e*x-y) := by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq he, one_mul]
      rw [h, mul_pow, L_sq he, one_mul]
    rw [hit_identity he hh, hi, hs, mul_assoc]
  simp [rowWeight, Erase.mark, hh]

theorem pull_err (u : Cut) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hl : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (ha : One a) (hy : UnitBound Y) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      (e:ℝ) * (3 * err u l Z a (divided H e Y)) := by
  have hd := one_divided H he hy
  have hm : Bdd fun _ n => Erase.mark e n := by simpa using bdd_mark e 0
  let D (i : Fin H) : Obs := fun X n => Z (n+i.val)*(a X n i - divided H e Y X n i)^2
  have hd' (i) : Bdd (D i) :=
    (hz.comp (· + i.val)).mul ((ha.bdd i).sub (hd.bdd i)).sq
  have hp (i X n) : 0 ≤ D i X n := mul_nonneg (hz0 _) (sq_nonneg _)
  rw [err_expect u k (show Bdd fun _ n => rowWeight e Z n from hm.mul hz)
      (one_pull he hn ha) (one_view hy N),
    err_expect u l hz ha hd]
  have hc := expect_quotient he hn hN hH hl (fun i => I u l (D i))
    (fun i => I_nonneg u l (hd' i) (hp i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg e : (0:ℝ) ≤ e))
  rw [mul_expect]
  refine expect_le_expect fun v _ => ?_
  refine le_trans (le_of_eq ?_) (slice_bound u he hkl v.val
    (hd' (index he hn v)) (hp (index he hn v)))
  exact I_congr u k fun X n _ _ => pull_coord he hn hi a Y X n v

theorem divided_err (hy : Fit u F Y τ) (he : 0 < e) (hH : 0 < H) (hl : e*l ≤ F)
    (hz : Bdd fun _ n => Z n) (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) :
    err u l Z (view H Y) (divided H e Y) ≤ C * (4*τ) := by
  have : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  let G : Obs := fun X n => (Y X (e*n) - L e*Y X n)^2
  have hg : Bdd G := ((hy.bound.bdd.comp (e * ·)).sub
    ((bdd_const (L e)).mul hy.bound.bdd)).sq
  have hs (X n i) : (view H Y X n i - divided H e Y X n i)^2 = G X (n+i.val) := by
    have heq : view H Y X n i - divided H e Y X n i =
        -L e * (Y X (e*(n+i.val)) - L e*Y X (n+i.val)) := by
      rw [neg_mul, mul_sub, ← mul_assoc (L e) (L e), ← sq, L_sq he, one_mul, neg_sub]
      rfl
    rw [heq, mul_pow, neg_sq, L_sq he, one_mul]
  rw [err_expect u l hz (one_view hy.bound H) (one_divided H he hy.bound)]
  simp_rw [hs]
  refine le_trans (expect_le_expect (g := fun _ => C*(4*τ)) ?_) (Fintype.expect_const _).le
  intro i _
  have hi := hg.comp (· + i.val)
  refine le_trans (I_mono u l ((hz.comp (· + i.val)).mul hi) ((bdd_const C).mul hi)
    (fun _ _ => mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))) ?_
  rw [I_const_mul _ _ _ hi, I_shift u l hg]
  exact mul_le_mul_of_nonneg_left (hy.covariance he hl) hc

theorem true_err (hy : Fit u F Y τ) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hs : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hl : e*l ≤ F) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) (ha : One a) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      6*(e:ℝ) * (err u l Z a (view H Y) + C*(4*τ)) := by
  apply (pull_err u he hn hN hH hs hkl hz hz0 hi ha hy.bound).trans
  have htri := err_triangle u l hz hz0 ha (one_divided H he hy.bound) (one_view hy.bound H)
  have hdiv := divided_err hy he hH hl hz hc hb
  have hp : 0 ≤ (e:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left htri hp, mul_le_mul_of_nonneg_left hdiv hp]

end Chowla.Rows
end
end

-- Chowla.Rows.Transfer
/-! # Passing the fitted row from one auxiliary weight to another -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N M H e m : ℕ} [NeZero M] {W Z S : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def full (W Z S : ℕ → ℝ) (n : ℕ) := W n * (1 + Z n + S n)

def out (e : ℕ) (W S : ℕ → ℝ) (n : ℕ) := rowWeight e W n * (1 + S n)

theorem Geometry.w_bdd (g : Geometry M N H e m W B) : Bdd fun _ n => W n :=
  (g.depends.of_dvd g.base).bdd

theorem Geometry.full_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) : Bdd fun _ n => full W Z S n :=
  g.w_bdd.mul (((bdd_const 1).add hz.depends.bdd).add hs.depends.bdd)

theorem Geometry.full_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (n) : 0 ≤ full W Z S n :=
  mul_nonneg (g.nonneg _) (add_nonneg (add_nonneg zero_le_one (hz.nonneg _)) (hs.nonneg _))

theorem Geometry.out_bdd (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ) :
    Bdd fun _ n => out e W S n := g.mark_bdd.mul ((bdd_const 1).add hs.depends.bdd)

theorem Geometry.out_nonneg (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (n) : 0 ≤ out e W S n :=
  mul_nonneg (g.mark_nonneg _) (add_nonneg zero_le_one (hs.nonneg _))

theorem Geometry.err_out (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (out e W S) a b =
      err u k (rowWeight e W) a b + err u k (tilt e W S) a b := by
  rw [← err_add u k g.mark_bdd (g.tilt_bdd hs) ha hb]
  congr 1
  funext n
  simp [out, tilt, mul_add]

theorem Geometry.err_full (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (rowWeight e (full W Z S)) a b =
      err u k (tilt e W Z) a b + err u k (out e W S) a b := by
  rw [← err_add u k (g.tilt_bdd hz) (g.out_bdd hs) ha hb]
  congr 1
  funext n
  unfold full out tilt rowWeight
  ring

/-- Both fitting operations use the same inequality. The first has a single
reference word. The second has a separate reference word at each composite
divisor. -/
theorem Geometry.transfer (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {Y : Block N} (hy : One Y) {E : ℝ}
    (htrain : err u k (tilt e W Z) (select A a) (select A b) ≤
      8 * err u k (tilt e W Z) (select A b) Y + 8 * E) :
    err u k (out e W S) (select A a) Y ≤
      32 * (err u k (rowWeight e (full W Z S)) (select A b) Y + E) + 138 * k * δ := by
  have ha := one_select h a
  have hb := one_select h b
  have hz' := (abs_le.mp (g.change u k hz hr hc h a b)).1
  have hs' := (abs_le.mp (g.change u k hs hr hc h a b)).2
  have ht := err_triangle u k (g.out_bdd hs) (g.out_nonneg hs) ha hy hb
  have hp := err_nonneg u k (g.out_bdd hs) (g.out_nonneg hs) hb hy
  rw [g.err_out hs u k ha hb] at ht
  rw [g.err_full hz hs u k hb hy]
  linarith only [htrain, hz', hs', ht, hp]

/-- Lift all entries of the finite lower dictionary to the coordinates of
a divisibility row. Only the locations at hits matter. -/
def liftWords (he : 0 < e) (hn : N ≤ e*H) (A : ι → Fin H → ℝ) (a : ι) (v : Fin N) :=
  L e * A a (index he hn v)

omit [Fintype ι] [Nonempty ι] in
theorem lift_one {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (he : 0 < e) (hn : N ≤ e*H) (a : ι) (v : Fin N) :
    |liftWords he hn A a v| ≤ 1 := by
  rw [liftWords, abs_mul, abs_L_eq he, one_mul]
  exact h _ _

theorem Geometry.fit (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {u : Cut} {k l F : ℕ} {Y : Obs} {τ C : ℝ} (hy : Fit u F Y τ)
    (hkl : k ≤ e*l) (hl : e*l ≤ F)
    (hi : ∀ n, full W Z S (e*n) = full W Z S n)
    (hC : 0 ≤ C) (hbound : ∀ n, full W Z S n ≤ C)
    {E : ℝ} (htrain : err u k (tilt e W Z) (select (liftWords g.divisor g.short A) a)
      (pull g.divisor g.short (select A b)) ≤
        8 * err u k (tilt e W Z) (pull g.divisor g.short (select A b)) (view N Y) + 8 * E) :
    err u k (out e W S) (select (liftWords g.divisor g.short A) a) (view N Y) ≤
      32 * (6 * (e:ℝ) * (err u l (full W Z S) (select A b) (view H Y) + C*(4*τ)) + E) +
        138 * k * δ := by
  have h₁ := g.transfer u k hz hs hr hc (lift_one h g.divisor g.short)
    a (fun X n => b X (origin e n)) (one_view hy.bound N) htrain
  have h₂ := true_err hy g.divisor g.short g.positive g.length g.long hkl hl
    (g.full_bdd hz hs) (g.full_nonneg hz hs) hi hC hbound (one_select h b)
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl)
    (by norm_num)) le_rfl)

end Chowla.Rows
end
end

-- Chowla.Rows.Band
/-! # Estimates for the new prime band and for a prime omitted from it -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {M P p : ℕ} [NeZero M]

def top (P n : ℕ) := markMean P 0 n

theorem top_flags (P) : Flags (primes P) (top P) := by
  intro x y he
  exact expect_congr rfl fun p hp => by simp [Erase.mark, he _ hp]

theorem top_nonneg (P n) : 0 ≤ top P n := markMean_nonneg _ _ _

theorem top_le (P n) : top P n ≤ 2*(P:ℝ) := (le_abs_self _).trans (markMean_bound _ _ _)

theorem other_flags (P p) : Flags ((primes P).erase p) (otherMark P p) := by
  intro x y he
  refine expect_congr rfl fun q hq => ?_
  by_cases h : q = p
  · simp [h]
  simp [Erase.mark, h, he q (mem_erase.mpr ⟨h,hq⟩)]

theorem other_nonneg (P p n) : 0 ≤ otherMark P p n :=
  expect_nonneg fun _ _ => ite_nonneg le_rfl (Erase.mark_nonneg _ _)

theorem other_le (P p n) : otherMark P p n ≤ top P n := by
  refine expect_le_expect fun q _ => ?_
  split
  · exact Erase.mark_nonneg _ _
  exact le_rfl

theorem other_eq (hp : p ∈ primes P) (n) :
    otherMark P p n = top P n - Erase.mark p n / (primes P).card := by
  have he (q : ℕ) : (if q = p then 0 else Erase.mark q n) =
      Erase.mark q n - (if q = p then Erase.mark p n else 0) := by
    split
    · rename_i h
      simp [h]
    simp
  unfold otherMark top markMean
  simp only [he, expect_sub_distrib]
  congr 1
  rw [expect_eq_sum_div_card]
  simp [hp]

theorem top_density (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    Density M M (top P) := by
  refine ⟨dvd_refl _, (top_flags P).depends hd, top_nonneg P, ?_⟩
  have he : Haar.mean M (top P) = 𝔼 p ∈ primes P, Haar.mean M (Erase.mark p) :=
    expect_comm univ (primes P) (fun z : ZMod M => fun q => Erase.mark q z.val)
  rw [he]
  exact (expect_congr rfl (fun q hq => mean_mark M (hd q hq))).trans (expect_const hne _)

theorem top_second (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (top P) ≤ 1 + (2*P:ℝ)/(primes P).card := by
  let w (_ : primes P) : ℝ := ((primes P).card : ℝ)⁻¹
  have hpos : (0:ℝ) < (primes P).card := by exact_mod_cast card_pos.mpr hne
  have hw : ∑ p, w p = 1 := by simp [w, nsmul_eq_mul, hpos.ne']
  have he (n) : top P n = ∑ p : primes P, w p * Erase.mark p.val n := by
    rw [sum_coe_sort (primes P) (fun p => ((primes P).card:ℝ)⁻¹ * Erase.mark p n),
      ← mul_sum, inv_mul_eq_div]
    exact expect_eq_sum_div_card _ _
  rw [add_comm, ← sub_le_iff_le_add, ← (top_density hne hd).variance]
  simp_rw [he]
  apply variance_primes M (fun _ h => (mem_primes.mp h).2) hd
    (fun _ => by unfold w; positivity) hw
  intro q
  unfold w
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_primes.mp q.property).1.2.le) hpos.le

theorem other_mean (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    Haar.mean M (otherMark P p) = 1 - 1 / ((primes P).card:ℝ) := by
  rw [funext (other_eq hp)]
  simp only [div_eq_mul_inv]
  rw [mean_sub, mean_mul_const, mean_mark M (hd p hp), (top_density ⟨p,hp⟩ hd).integral]

theorem other_second (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (otherMark P p) ≤ 1 + (2*P:ℝ)/(primes P).card :=
  le_trans (mean_mono M fun _ =>
    pow_le_pow_left₀ (other_nonneg _ _ _) (other_le _ _ _) 2)
    (top_second ⟨p,hp⟩ hd)

end Chowla.Rows
end
end

-- Chowla.Rows.Setting
/-! # Arithmetic hypotheses for a fixed initial segment and suffix -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J : Type*} [Fintype J]

/-- All quantities refer to a single fixed tuple of suffix bins.
The common period M is used only for integration. Only the old
modulus m and the suffix modulus enter the public record. -/
structure Setting (M P H m : ℕ) [NeZero M] (b : J → Bin) (W : ℕ → ℝ)
    (B R δ : ℝ) : Prop where
  length : 8 ≤ H
  large : H < P
  separate : Fixed.Separate b
  band : (primes P).Nonempty
  band_missing : 1 / ((primes P).card:ℝ) ≤ δ
  band_bound : 1 + (2*P:ℝ)/(primes P).card ≤ R
  cap : Fixed.cap b ≤ R
  lo : ∀ c, P ≤ Fixed.d b c
  hi : ∀ c, Fixed.d b c ≤ 3*P
  lower : ∀ p ∈ Fixed.S b, H < p
  upper : ∀ p ∈ Fixed.S b, p < P
  base_dvd : m ∣ M
  suffix_dvd : Fixed.q b ∣ M
  prime_dvd : ∀ p ∈ primes P, p ∣ M
  suffix_cop : ∀ p ∈ Fixed.S b, m.Coprime p
  prime_cop : ∀ p ∈ primes P, m.Coprime p
  depends : Depends m W
  nonneg : ∀ n, 0 ≤ W n
  bound : ∀ n, W n ≤ B
  average : Haar.mean M W ≤ 1
  Wd : ∀ c n, W (Fixed.d b c * n) = W n
  Wp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n

namespace Setting

variable {M P H m p : ℕ} [NeZero M] {b : J → Bin} {W : ℕ → ℝ}
variable {B R δ : ℝ} (s : Setting M P H m b W B R δ)
include s

theorem H_pos : 0 < H := by have := s.length; omega
theorem P_pos : 0 < P := s.H_pos.trans s.large
theorem m_pos : 0 < m := Nat.pos_of_dvd_of_pos s.base_dvd (NeZero.pos _)
theorem B_nonneg : 0 ≤ B := (s.nonneg 0).trans (s.bound _)
theorem R_nonneg : 0 ≤ R := (Fixed.cap_pos b).le.trans s.cap
theorem δ_nonneg : 0 ≤ δ := le_trans (by positivity) s.band_missing

theorem suffix_div {r : ℕ} (hr : r ∈ Fixed.S b) : r ∣ M :=
  (Fixed.prime_dvd_q _ hr).trans s.suffix_dvd

omit s [NeZero M] in
theorem d_dvd (b : J → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  Finset.prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q) (fun i _ => Erase.dvd_modulus (c i).property)

theorem prime_suffix (hp : p ∈ primes P) {r : ℕ} (hr : r ∈ Fixed.S b) : p.Coprime r :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (Fixed.prime b hr)).mpr
    ((s.upper r hr).trans_le (mem_primes.mp hp).1.1).ne'

theorem composite_prime (c : Fixed.Choice b) (hp : p ∈ primes P) :
    (Fixed.d b c).Coprime p :=
  Nat.Coprime.prod_left fun i _ =>
    (s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)).symm

theorem old_composite (c : Fixed.Choice b) : m.Coprime (Fixed.d b c) :=
  Nat.Coprime.prod_right fun i _ =>
    s.suffix_cop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)

theorem composite (c : Fixed.Choice b) : Geometry M (P*H) H (Fixed.d b c) m W B := by
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, Fixed.d_pos b c, s.H_pos,
    Nat.mul_le_mul_right _ (s.lo c), ?_, s.base_dvd, (d_dvd b c).trans s.suffix_dvd,
    (s.old_composite c).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (s.hi c)

theorem prime (hp : p ∈ primes P) : Geometry M (P*H) H p m W B := by
  obtain ⟨⟨hp₁, hp₂⟩, hprime⟩ := mem_primes.mp hp
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, hprime.pos, s.H_pos,
    Nat.mul_le_mul_right _ hp₁, ?_, s.base_dvd, s.prime_dvd p hp,
    (s.prime_cop p hp).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem U_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (Fixed.U b c) R δ := by
  have h := s.separate.U_density s.suffix_dvd c
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (h.second_le (Fixed.U_le b c)).trans s.cap⟩, Fixed.off b c, Fixed.U_flags b c,
    fun _ hu => Fixed.prime _ (Fixed.off_subset b c hu),
    fun _ hu => s.lower _ (Fixed.off_subset b c hu),
    fun _ hu => s.length.trans (s.lower _ (Fixed.off_subset b c hu)).le,
    fun _ hu => (s.separate.off_coprime c hu).symm,
    fun _ hu => s.suffix_cop _ (Fixed.off_subset b c hu),
    fun _ hu => s.suffix_div (Fixed.off_subset b c hu)⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem V_aux [DecidableEq J] (hp : p ∈ primes P) :
    Auxiliary M H p m (Fixed.V b) R δ := by
  have h := s.separate.V_density s.suffix_dvd
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (s.separate.second_V s.suffix_dvd).trans s.cap⟩, Fixed.S b, s.separate.V_flags,
    fun _ hu => Fixed.prime _ hu, s.lower, fun _ hu => s.length.trans (s.lower _ hu).le,
    fun _ hu => s.prime_suffix hp hu, s.suffix_cop, fun _ hu => s.suffix_div hu⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem top_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (top P) R δ := by
  have h := top_density s.band s.prime_dvd
  have hl (p) (hp : p ∈ primes P) := s.large.trans_le (mem_primes.mp hp).1.1
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (top_second s.band s.prime_dvd).trans s.band_bound⟩, primes P, top_flags P,
    fun _ hu => (mem_primes.mp hu).2, hl, fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => s.composite_prime c hu, s.prime_cop, s.prime_dvd⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem other_aux (hp : p ∈ primes P) :
    Auxiliary M H p m (otherMark P p) R δ := by
  have h := other_mean hp s.prime_dvd
  have hl (r) (hr : r ∈ (primes P).erase p) :=
    s.large.trans_le (mem_primes.mp (mem_of_mem_erase hr)).1.1
  refine ⟨⟨other_nonneg _ _, ?_, ?_,
    (other_second hp s.prime_dvd).trans s.band_bound⟩, (primes P).erase p, other_flags P p,
    fun _ hu => (mem_primes.mp (mem_of_mem_erase hu)).2, hl,
    fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => (Nat.coprime_primes (mem_primes.mp hp).2
      (mem_primes.mp (mem_of_mem_erase hu)).2).mpr (mem_erase.mp hu).1.symm,
    fun _ hu => s.prime_cop _ (mem_of_mem_erase hu),
    fun _ hu => s.prime_dvd _ (mem_of_mem_erase hu)⟩
  · rw [h]
    exact sub_le_sub le_rfl s.band_missing
  rw [h]
  exact sub_le_self _ (by positivity)

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Record
/-! # The common public record

For a prime query at a site v, the decoder reconstructs the row residue from
the hypothesis that the site is a hit. The record itself stores no such
prime or residue. All dictionary ties use one fixed rule.
-/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {J α β : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

abbrev Alphabet (β : Type*) (m : ℕ) (b : J → Bin) := β × Fin (m * Fixed.q b)

def trainD (b : J → Bin) (W : ℕ → ℝ) (c : Fixed.Choice b) :=
  tilt (Fixed.d b c) W (Fixed.U b c)

def trainP (b : J → Bin) (W : ℕ → ℝ) (p : ℕ) (c : Fixed.Choice b) :=
  tilt p W (Erase.mark (Fixed.d b c))

namespace Setting

variable (s : Setting M P H m b W B R δ)

theorem public_pos (s : Setting M P H m b W B R δ) : 0 < m * Fixed.q b :=
  Nat.mul_pos s.m_pos (Fixed.q_pos _)

/-- The stored upper word and the public starting residue. -/
def record (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ) :
    Alphabet β m b :=
  (z X n, ⟨n % (m * Fixed.q b), Nat.mod_lt _ s.public_pos⟩)

theorem record_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n) :
    (s.record z X n).2.val ≡ n [MOD m * Fixed.q b] := by
  simp [record, Nat.ModEq]

theorem D_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) :
    Depends (m * Fixed.q b) (trainD b W c) :=
  (((Depends.mark _).of_dvd ((d_dvd b c).trans (dvd_mul_left _ m))).mul
    (s.depends.of_dvd (dvd_mul_right _ _))).mul
    ((Fixed.U_dep b c).of_dvd (dvd_mul_left _ m))

theorem P_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) (p : ℕ) :
    Depends (p * (m * Fixed.q b)) (trainP b W p c) :=
  (((Depends.mark _).of_dvd (dvd_mul_right _ _)).mul
    (s.depends.of_dvd ((dvd_mul_right _ (Fixed.q b)).trans (dvd_mul_left _ p)))).mul
    ((Depends.mark _).of_dvd (((d_dvd b c).trans (dvd_mul_left _ m)).trans
      (dvd_mul_left _ p)))

theorem prime_public (s : Setting M P H m b W B R δ) (hp : p ∈ primes P) :
    p.Coprime (m * Fixed.q b) := by
  refine (s.prime_cop p hp).symm.mul_right ?_
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun q hq => ?_
  exact s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ _, hq⟩)

def query (s : Setting M P H m b W B R δ) (d : Alphabet β m b)
    (hp : p ∈ primes P) (v : ℕ) : ℕ :=
  (Nat.chineseRemainder (s.prime_public hp) (p - v % p) d.2.val).val

theorem query_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ)
    (hp : p ∈ primes P) (v : ℕ) (hv : p ∣ n+v) :
    s.query (s.record z X n) hp v ≡ n [MOD p * (m * Fixed.q b)] := by
  have he : p ∣ (p - v % p) + v := by
    rw [dvd_at_remainder, Nat.sub_add_cancel (Nat.mod_lt _ (mem_primes.mp hp).2.pos).le]
  have h : p - v % p ≡ n [MOD p] :=
    Nat.ModEq.add_right_cancel' v ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hs := (Nat.chineseRemainder (s.prime_public hp) (p - v % p)
    (s.record z X n).2.val).prop
  exact (Nat.modEq_and_modEq_iff_modEq_mul (s.prime_public hp)).mp
    ⟨hs.1.trans h, hs.2.trans (s.record_mod z X n)⟩

variable [Fintype α] [Nonempty α]

/-- The two lifted dictionaries. -/
def Dwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (c : Fixed.Choice b) :=
  liftWords (s.composite c).divisor (s.composite c).short A

def Pwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (hp : p ∈ primes P) :=
  liftWords (s.prime hp).divisor (s.prime hp).short A

/-- The fitted composite label and its block. -/
def Dletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : α :=
  best (fun a => distance (trainD b W c) d.2.val (s.Dwords A c a) (U d.1))

def Dword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : Fin (P*H) → ℝ :=
  s.Dwords A c (s.Dletter A U d c)

def Dblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) : Block (P*H) :=
  fun X n => s.Dword A U (s.record z X n) c

variable [DecidableEq J]

def Pletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) : α :=
  best (fun a => objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a))

def Pword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) :
    Fin (P*H) → ℝ :=
  s.Pwords A hp (s.Pletter A U d hp n)

def Pblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) : Block (P*H) :=
  fun X n => s.Pword A U (s.record z X n) hp n

/-- This decoder uses only the record, the queried prime and the queried site. -/
def decode (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (p : ℕ) (v : Fin (P*H)) : ℝ :=
  if hp : p ∈ primes P then s.Pword A U d hp (s.query d hp v.val) v else 0

include s
variable {A : α → Fin H → ℝ} (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β)

theorem decodes (h : ∀ a i, |A a i| ≤ 1) :
    Combine.Decodes P H B W (s.record z) (s.decode A U) := by
  constructor
  · intro d p hp v
    rw [decode, dite_eq_left hp]
    exact lift_one h (s.prime hp).divisor (s.prime hp).short _ _
  refine ⟨fun d v => W (d.2.val + v.val), fun d v => ⟨s.nonneg _,s.bound _⟩, ?_⟩
  intro X n v
  exact s.depends _ _ (((s.record_mod z X n).of_dvd (dvd_mul_right _ _)).add_right _)

theorem decode_hit (A : α → Fin H → ℝ) (X n : ℕ)
    (hp : p ∈ primes P) (v : Fin (P*H)) (hv : p ∣ n+v.val) :
    s.decode A U (s.record z X n) p v = s.Pblock A U z hp X n v := by
  have he := s.query_mod z X n hp v.val hv
  let d := s.record z X n
  have hh (a) :
      objective (trainP b W p) (s.query d hp v.val) (s.Dword A U d) (s.Pwords A hp a) =
      objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a) := by
    refine expect_congr rfl fun c _ => expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.P_dep c p _ _ (he.add_right i.val))
  rw [decode, dite_eq_left hp]
  unfold Pblock Pword Pletter
  rw [funext hh]

omit [DecidableEq J] in
theorem Dbest (A : α → Fin H → ℝ) (X n : ℕ) (c : Fixed.Choice b) (a : α) :
    distance (trainD b W c) n (s.Dblock A U z c X n) (U (z X n)) ≤
      distance (trainD b W c) n (s.Dwords A c a) (U (z X n)) := by
  have he (w : Fin (P*H) → ℝ) : distance (trainD b W c) n w (U (z X n)) =
      distance (trainD b W c) (s.record z X n).2.val w (U (z X n)) := by
    refine expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.D_dep c _ _ ((s.record_mod z X n).symm.add_right i.val))
  rw [he, he (s.Dwords A c a)]
  exact best_le (fun a => distance (trainD b W c) (s.record z X n).2.val
    (s.Dwords A c a) (U (z X n))) a

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Weights
/-! # Bounds and identities for the reference weights -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)
variable {J : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

def maxWeight (P : ℕ) (B R : ℝ) : ℝ := B*(1 + R + 5*P)

/-- Lower measure after the choices inside a fixed suffix have been averaged. -/
def lowerW [DecidableEq J] (b : J → Bin) (W : ℕ → ℝ) (P n : ℕ) : ℝ :=
  W n * (1 + Fixed.A b n + Fixed.V b n + top P n)

def upperW (b : J → Bin) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  W n * Fixed.L b n

namespace Setting
variable (s : Setting M P H m b W B R δ)
include s

theorem cap_nonneg : 0 ≤ maxWeight P B R := by
  have := s.B_nonneg
  have := s.R_nonneg
  unfold maxWeight
  positivity

theorem fullD_mul (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) (Fixed.d b c*n) = full W (Fixed.U b c) (top P) n := by
  rw [full, s.Wd, s.separate.U_mul, (top_flags P).mul (fun _ h => (s.composite_prime c h).symm)]
  rfl

theorem fullD_bound (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) n ≤ maxWeight P B R := by
  have ht := top_nonneg P n
  have hu := Fixed.U_nonneg b c n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith [(Fixed.U_le b c n).trans s.cap, top_le P n, Nat.cast_nonneg (α := ℝ) P]

theorem trainD_bdd (c : Fixed.Choice b) : Bdd fun _ n => trainD b W c n :=
  (s.composite c).tilt_bdd (s.U_aux c)

theorem trainD_nonneg (c : Fixed.Choice b) (n) : 0 ≤ trainD b W c n :=
  (s.composite c).tilt_nonneg (s.U_aux c) n

theorem trainP_bdd (hp : p ∈ primes P) (c : Fixed.Choice b) :
    Bdd fun _ n => trainP b W p c n :=
  (s.prime hp).mark_bdd.mul
    <| ((Depends.mark _).of_dvd ((d_dvd b c).trans s.suffix_dvd)).bdd

theorem trainP_nonneg (hp : p ∈ primes P) (c : Fixed.Choice b) (n) :
    0 ≤ trainP b W p c n := mul_nonneg ((s.prime hp).mark_nonneg _) (Erase.mark_nonneg _ _)

theorem errD_nonneg (c : Fixed.Choice b) {N : ℕ} {Y a : Block N} (u : Cut) (k : ℕ)
    (ha : One a) (hy : One Y) : 0 ≤ err u k (trainD b W c) a Y :=
  err_nonneg u k (s.trainD_bdd c) (s.trainD_nonneg c) ha hy

omit [NeZero M] s in
theorem prime_swap (c : Fixed.Choice b) (n) :
    (𝔼 p ∈ primes P, trainP b W p c n) = tilt (Fixed.d b c) W (top P) n := by
  unfold trainP tilt rowWeight top markMean
  rw [← expect_mul, ← expect_mul]
  ring

theorem W_bdd : Bdd fun _ n => W n := (s.depends.of_dvd s.base_dvd).bdd

theorem upper_bdd : Bdd fun _ n => upperW b W n :=
  s.W_bdd.mul ((Fixed.L_dep b).of_dvd s.suffix_dvd).bdd

theorem upper_nonneg (n) : 0 ≤ upperW b W n :=
  mul_nonneg (s.nonneg _) (Fixed.L_nonneg _ _)

variable [DecidableEq J]

theorem fullP_mul (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) (p*n) = full W (Fixed.V b) (otherMark P p) n := by
  have hc (r) (hr : r ∈ (primes P).erase p) : r.Coprime p :=
    (Nat.coprime_primes (mem_primes.mp (mem_of_mem_erase hr)).2 (mem_primes.mp hp).2).mpr
      (mem_erase.mp hr).1
  rw [full, s.Wp p hp, s.separate.V_flags.mul (fun _ h => (s.prime_suffix hp h).symm),
    (other_flags P p).mul hc]
  rfl

theorem V_le (n) : Fixed.V b n ≤ 3*(P:ℝ) := by
  unfold Fixed.V
  refine (expect_le_expect (g := fun _ => (3:ℝ)*P) ?_).trans_eq (Fintype.expect_const _)
  intro c _
  unfold Erase.mark
  split
  · exact_mod_cast s.hi c
  positivity

theorem fullP_bound (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) n ≤ maxWeight P B R := by
  have ht := other_nonneg P p n
  have hv := (s.V_aux hp).nonneg n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith only [s.V_le n, (other_le P p n).trans (top_le P n), s.R_nonneg]

omit [NeZero M] s in
theorem A_nonneg (n) : 0 ≤ Fixed.A b n :=
  expect_nonneg fun _ _ => Fixed.U_nonneg _ _ _

theorem V_nonneg (n) : 0 ≤ Fixed.V b n :=
  (s.separate.V_density s.suffix_dvd).nonneg n

theorem lower_bdd : Bdd fun _ n => lowerW b W P n := by
  have hA := bdd_expect univ (fun c _ n => Fixed.U b c n)
    (fun c _ => (s.U_aux c).depends.bdd)
  have hV := ((s.separate.V_density s.suffix_dvd).depends.of_dvd s.suffix_dvd).bdd
  have ht := (top_flags P).depends s.prime_dvd
  exact s.W_bdd.mul ((((bdd_const 1).add hA).add hV).add ht.bdd)

theorem lower_nonneg (n) : 0 ≤ lowerW b W P n :=
  mul_nonneg (s.nonneg _) (add_nonneg (add_nonneg
    (add_nonneg zero_le_one (A_nonneg (b := b) n)) (s.V_nonneg n)) (top_nonneg _ _))

theorem lowerD (n) :
    (𝔼 c, full W (Fixed.U b c) (top P) n) ≤ lowerW b W P n := by
  simp only [full, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  unfold lowerW Fixed.A
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (s.V_nonneg n)) le_rfl)
    (s.nonneg n)

theorem lowerP (p n) : full W (Fixed.V b) (otherMark P p) n ≤ lowerW b W P n := by
  refine mul_le_mul_of_nonneg_left ?_ (s.nonneg n)
  linarith only [A_nonneg (b := b) n, other_le P p n]

theorem upperD (n) :
    (𝔼 c, trainD b W c n) = upperW b W n := by
  rw [upperW, s.separate.L_eq, mul_expect]
  refine expect_congr rfl fun c _ => ?_
  unfold trainD tilt rowWeight
  ring

omit [NeZero M] s in
theorem trainP_avg (p n) : (𝔼 c, trainP b W p c n) = tilt p W (Fixed.V b) n := by
  unfold trainP tilt Fixed.V
  rw [mul_expect]

end Setting
end Chowla.Rows
end
end

-- Chowla.Transport.Reduction
/-! # Transport through one graded quotient

The test budget, global denominator and list size are independent of
the prime, the residue and the local factors. All affine and section
bounds are local to this single quotient. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G] [Fintype ι]
  {L : Action G} {B U V : Subgroup G} {loc loc' out : Bound G}
  {P T W J D l : ℕ} {H E Q K : ℝ} {d : ι → ℕ}

theorem Layer.step (A : Layer U V ι) (hb : B ≤ V)
    (hd : ∀ i, d i ≤ J) (hl : 0 < l) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T W)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hw : W < P) (hs : ((2:ℝ)^J+1)*W*Q < H)
    (hq : (↑(D*l^(J+1):ℕ):ℝ)*expanded J (Fintype.card ι) K E ≤ Q)
    (hU : ∀ p ∈ primes P, ∀ b : Fin p, ∀ g ∈ U, L p b g ∈ U)
    (hact : ∀ p ∈ primes P, ∀ b : Fin p, ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      Triangle d p l K f ∧ ∀ g ∈ U, A.proj (L p b g) = f (A.proj g))
    (hproj : ∀ a ∈ U, ∀ r ∈ U, loc a r → Smooth d H E (A.proj a) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ OnGrid q (A.proj r))
    (hlift : ∀ x y : ι → ℝ, Smooth d (P*H) (expanded J (Fintype.card ι) K E) x →
      ∀ q : ℕ, 0 < q → q ≤ D*l^(J+1) → OnGrid q y → out (A.lift x) (A.lift y))
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : G, loc a r → out x y →
      loc' ((L p b x)⁻¹ * a) (r * (L p b y)⁻¹)) :
    Step L B U V loc loc' out P T (Fintype.card ι * (D*l^(J+1)))
      (choicesCost (Fintype.card ι) (D*l^(J+1)) (expanded J (Fintype.card ι) K E)) := by
  classical
  intro g hg
  let M := D * l^(J+1)
  let E' := expanded J (Fintype.card ι) K E
  have hsmall : W*Q ≤ H := by
    have hwq := mul_nonneg (Nat.cast_nonneg (α := ℝ) W) hQ
    linarith only [hs, mul_nonneg (show 0 ≤ (2:ℝ)^J by positivity) hwq]
  obtain ⟨F, hF, hfc, htests⟩ := tests_outside (M := M) (A.proj g) hd hrec hH hQ hsmall
  let S := ((choices M E' (A.proj g)).image (A.candidates g)).filter fun z => out z.1 z.2
  refine ⟨F, hF, hfc, S, (card_filter_le _ _).trans (card_image_le.trans
    (card_choices M E' (A.proj g))), ?_, ?_⟩
  · intro z hz
    obtain ⟨hz,hout⟩ := mem_filter.mp hz
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    exact ⟨hout, A.candidate_mem hg r⟩
  intro p hp hgood b a ha r hr hloc hrem
  obtain ⟨f, hf, hf'⟩ := hact p hp b
  have hxy : f (A.proj g) = A.proj a + A.proj r :=
    (hf' g hg).symm.trans ((A.rem_iff ha (hU p hp b g hg) hr).mp (hb hrem))
  obtain ⟨has, q, hpos, hqd, hgrid⟩ := hproj a ha r hr hloc
  obtain ⟨y, hy, hx, hfx, hfy⟩ := hf.pullback hd hl hk he hpos hqd hp hH hw hs hq
    (htests p hp hgood) hxy has hgrid
  have hpos' := Nat.mul_pos hpos (pow_pos hl (J+1))
  have hbound : q*l^(J+1) ≤ M := Nat.mul_le_mul_right _ hqd
  have hout := hlift _ _ hx _ hpos' hbound hy
  have hPH : (1:ℝ) ≤ P*H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ P by omega)) hH
  have hmem : y ∈ choices M E' (A.proj g) := mem_choices hpos' hbound hy (hx.abs hPH)
  have hb' := A.residue (hU p hp b) hf' ha hr hfx hfy
  exact ⟨A.candidates g y, mem_filter.mpr ⟨mem_image_of_mem _ hmem, hout⟩,
    hb'.1, hb'.2, hres p hp b a r _ _ hloc hout⟩

end Chowla.Transport
end
end
