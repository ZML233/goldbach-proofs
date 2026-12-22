import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A036Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A039Gram

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Gram.Moments
/-! # Complete-period mean and variance of a prime-divisor mark -/

noncomputable section
noncomputable section
open Finset Function

namespace ArrayChowla.Gram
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

end ArrayChowla.Gram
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

namespace ArrayChowla.Gram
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

end ArrayChowla.Gram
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

namespace ArrayChowla.Gram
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

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Mean
/-! # Averaging over the two independent periods after clipping -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {T ρ α t B C : ℝ}
  {W : Waves} {D : Finset Word} {b : ℕ → ℝ}

lemma pm_defect (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean q (fun y => defect ρ T (b y)) ≤ ρ*B + C/T := by
  unfold defect
  rw [pm_add,pm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl hρ) ?_
  conv_lhs => simp only [div_eq_mul_inv]
  rw [pm_mul',← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hu ht

lemma pm_error (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) (H : ℕ) :
    periodMean (modulus P*q) (error P H ρ T b) ≤ H * (2 * (ρ*B + C/T)) := by
  let f := fun z => |gap P z|
  let g := fun z => defect ρ T (b z)
  have hf : Periodic f (modulus P) := fun z => congrArg abs (gap_periodic P z)
  have hg : Periodic g q := fun z => congrArg (defect ρ T) (hb z)
  have hp' : Periodic (fun z => f z * g z) (modulus P*q) := by
    have hh : Periodic f (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using hf.nsmul q
    have hh' : Periodic g (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using hg.nsmul (modulus P)
    exact fun z => congrArg₂ (· * ·) (hh z) (hh' z)
  change periodMean _ (fun z => ∑ v ∈ range H, f (z+v) * g (z+v)) ≤ _
  rw [pm_sum _ _ (fun v z => f (z+v) * g (z+v))]
  have he (v : ℕ) : periodMean (modulus P*q) (fun z => f (z+v) * g (z+v)) =
      periodMean (modulus P) f * periodMean q g :=
    (pm_shift hp' v).trans (pm_independent (modulus_pos hp) hq hc hf hg)
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pm_gap_abs hp hs) (pm_defect hρ ht hl hu)
      (pm_nonneg fun _ => defect_nonneg hρ ht _) (by norm_num)) (Nat.cast_nonneg _)

/-- Error in units of the block length. The last two parameters bound
the first absolute moment and the second moment of the other factor. -/
def blockPrice (d : ℕ) (α ρ T t B C : ℝ) :=
  rowPrice d α T t + 2 * (ρ*B+C/T)

lemma pm_main [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    periodMean (modulus P*q) (fun z => main P H D T b z z) ≤
      H * rowPrice D.card α T t := by
  rw [pm_split (modulus_pos hp) hq hc (main P H D T b)
    (main_periodic_left P H D T b) (main_periodic_right P H D T hb)]
  apply le_trans _ (pm_const hq ((H:ℝ) * rowPrice D.card α T t)).le
  refine pm_mono fun y => ?_
  have ha (d : D) (v : ℕ) (hv : v ∈ range H) :
      ‖(trim T (b (y+v)) : ℂ) * conj (d.val v)‖ ≤ T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hn.bound d.val d.property v hv)).trans
      (abs_trim hT _)
  simpa only [Fintype.card_coe,main] using gap_max hh hp hs hα hsize hT ht ht'
    (fun (d : D) v => (trim T (b (y+v)) : ℂ) * conj (d.val v)) ha

lemma pm_envelope [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean (modulus P*q) (envelope P H D ρ T b) ≤
      H * blockPrice D.card α ρ T t B C := by
  unfold envelope
  rw [pm_add,blockPrice,mul_add]
  exact add_le_add (pm_main hn hh hp hs hq hc hb hα hsize hT ht ht')
    (pm_error hp hs hq hc hb hn.nonneg hT hl hu H)

/-- Supply a nonnegative periodic sliding envelope on all starts.
This form also allows weighted averages over auxiliary residues. -/
def HasEnvelope (W : Waves) (H : ℕ) (f : Word) (q : ℕ) (u : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ z, 0 ≤ M z) ∧ Periodic M q ∧ (∀ z, Sliding.Envelope W f z H (M z)) ∧
    periodMean q M ≤ H*u

theorem independent_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q)
      (blockPrice D.card α ρ T t B C) := by
  let _ : Nonempty D := hn.nonempty.to_subtype
  exact ⟨envelope P H D ρ T b, envelope_nonneg P H D hn.nonneg hT.le b,
    envelope_periodic P H D ρ T hb, envelope_bound hn hT P b,
    pm_envelope hn hh hp hs hq hc hb hα hsize hT.le ht ht' hl hu⟩

/-- A pair of disjoint prime bands, as used on the two lower levels. -/
theorem two_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty) (hd : Disjoint P Q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    HasEnvelope W H (fun n => ((gap P n * gap Q n : ℝ):ℂ)) (modulus P*modulus Q)
      (blockPrice D.card α ρ T t 2 (1 / mass Q)) :=
  independent_envelope hn hh hp hs (modulus_pos hq) (coprime_moduli hp hq hd)
    (gap_periodic Q) hα hsize hT ht ht' (pm_gap_abs hq hs') (pm_gap_sq hq hs')

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Sliding
/-! # Transfer from a complete period to a harmonic window

Count all sliding starts, avoiding a coprimality condition between the
block length and the period. The two subwindows have centers X/2 and
2X and radius three.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {W : Waves} {f a : Word} {X u : ℝ}

lemma HasEnvelope.mono {v : ℝ} (he : HasEnvelope W H f q u) (h : u ≤ v) :
    HasEnvelope W H f q v := by
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  exact ⟨M,hm,hp,hb,hv.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

lemma HasEnvelope.nonneg (he : HasEnvelope W H f q u) (hh : 0 < H) : 0 ≤ u := by
  obtain ⟨M,hm,_,_,hv⟩ := he
  exact nonneg_of_mul_nonneg_right ((pm_nonneg hm).trans hv) (by positivity : 0 < (H:ℝ))

lemma HasEnvelope.use_sliding (he : HasEnvelope W H f q u) (hh : 0 < H) (hq : 0 < q)
    (hX : (q:ℝ) ≤ X/16) : Sliding.Estimate W f X H (4*u) := by
  have hu := he.nonneg hh
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  refine ⟨M,hm,fun z _ => hb z,?_⟩
  intro x hx _
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hx' : 0 ≤ x := by linarith
  have hsub : points x (2*x) ⊆ range ⌈2*x⌉₊ :=
    fun n hn => mem_range.mpr ((mem_Ico.mp hn).2)
  calc
    _ ≤ ∑ z ∈ range ⌈2*x⌉₊, M z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hm z)
    _ ≤ (↑⌈2*x⌉₊ + (q:ℝ)) * periodMean q M := range_bound hq hp hm _
    _ ≤ 4*x * ((H:ℝ) * u) := by
      have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*x by positivity)
      exact mul_le_mul (by linarith) hv (pm_nonneg hm) (by positivity)
    _ = _ := by ring

private lemma split_at_center (hx : 0 < X) (ha : InWindow X 4 a) (hz : a 0 = 0) :
    ∃ l r : ℕ, a = cut 0 l a + cut l r a ∧
      InWindow (X/2) 3 (cut 0 l a) ∧ InWindow (2*X) 3 (cut l r a) := by
  let l := ⌊X⌋₊
  let r := ⌈X*16⌉₊
  have hxl : (l:ℝ) ≤ X := Nat.floor_le hx.le
  have hxr : X*16 ≤ (r:ℝ) := Nat.le_ceil _
  have hle : l ≤ r := by exact_mod_cast (show (l:ℝ) ≤ r by linarith)
  have hw (n : ℕ) (hn : a n ≠ 0) : X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
    have h := ha n hn
    norm_num at h
    exact h
  refine ⟨l,r,?_,?_,?_⟩
  · rw [← cut_split (Nat.zero_le _) hle]
    funext n
    by_cases hn : a n = 0
    · simp [cut,hn]
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ hz))
    have hu : n ≤ r := by exact_mod_cast (hw n hn).2.trans hxr
    rw [cut,ite_eq_left ⟨hp,hu⟩]
  · intro n hn
    have h : (0 < n ∧ n ≤ l) ∧ a n ≠ 0 := by
      by_cases h : 0 < n ∧ n ≤ l
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : (n:ℝ) ≤ l := by exact_mod_cast h.1.2
    norm_num
    constructor <;> linarith [(hw n h.2).1]
  · intro n hn
    have h : (l < n ∧ n ≤ r) ∧ a n ≠ 0 := by
      by_cases h : l < n ∧ n ≤ r
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : X < (n:ℝ) := Nat.lt_of_floor_lt h.1.1
    norm_num
    constructor <;> linarith [(hw n h.2).2]

/-- Explicit loss for harmonic mass over the two subwindows. -/
theorem HasEnvelope.aligned (he : HasEnvelope W (3*H) f q u) (hh : 0 < H) (hq : 0 < q)
    (hqX : (q:ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X)
    (ha : InWindow X 4 a) (hc : W.Aligned H 1 a) :
    ‖ip f a‖ ≤ 3072*u := by
  have hu := he.nonneg (by positivity)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨l,r,heq,h₁,h₂⟩ := split_at_center hx ha hc.at_zero
  have hu₁ := (he.use_sliding (by positivity) hq (X := X/2) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem 0 l) le_rfl h₁
  have hu₂ := (he.use_sliding (by positivity) hq (X := 2*X) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem l r) le_rfl h₂
  have heq' : ip f a = ip f (cut 0 l a) + ip f (cut l r a) := by
    rw [ip, ip, ip, ← (ip_summable f h₁.finite).tsum_add (ip_summable f h₂.finite)]
    refine tsum_congr fun n => ?_
    conv_lhs => rw [heq,Pi.add_apply,map_add,mul_add,add_div]
  rw [heq']
  exact (norm_add_le _ _).trans (by linarith only [hu₁,hu₂])

end ArrayChowla.Gram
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

namespace ArrayChowla.Gram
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

end ArrayChowla.Gram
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

namespace ArrayChowla.Gram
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
  have hh : 0 < h := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<3*R^9) h₁)
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<3*R^9) h₂)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hc.center
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hc.center'
  exact four_of_offdiag hw (by positivity) he hx hh hy hk hf hp hq
    (large_off hp hl hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hq hl' hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hp hl hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    (large_off hq hl' hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    hb

end ArrayChowla.Gram
end
end

-- Chowla.Erase.Law
/-! # Prime deletion in an ordinary cutoff law

The entire dictionary may depend on the cutoff. At a given position the
selector may read all the residues before choosing the dictionary entry.
The cost comes from the cardinality bound and from the time mass.
-/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace ArrayChowla.Law

/-- The normalized discrepancy on a single real array. -/
def primeGap (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 p ∈ primes P, 𝔼 v ∈ range P, (Erase.mark p (n+v) - 1) * A p v

lemma primeGap_abs (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    |primeGap P A n| =
      ‖Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n‖ := by
  have he : (primeGap P A n : ℂ) =
      Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n := by
    simp only [primeGap, expect_eq_sum_div_card, Erase.discrepancy, Erase.row,
      card_range, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [← he, Complex.norm_real, Real.norm_eq_abs]

variable {P : ℕ} {D : Type*} {t : ℝ}

lemma primeGap_bound (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : ℕ → ℕ → ℝ} (hA : ∀ p ∈ primes P, ∀ v ∈ range P, |A p v| ≤ 1) (n : ℕ) :
    |primeGap P A n| ≤ 3 := by
  rw [primeGap_abs]
  apply Erase.norm_discrepancy_three hP hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
  intro p hp v hv
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hA p hp v hv

lemma bdd_primeGap (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : D → ℕ → ℕ → ℝ} (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) : Bdd (fun X n => primeGap P (A (pick X n)) n) :=
  ⟨3, fun X n => primeGap_bound hP hs (hA (pick X n)) n⟩

/-- Real prime deletion, uniform in a cutoff-dependent dictionary. -/
theorem I_abs_primeGap_family (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : ℕ → D → ℕ → ℕ → ℝ}
    (hA : ∀ X d, ∀ p ∈ primes P, ∀ v ∈ range P, |A X d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |primeGap P (A X (pick X n)) n|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t := by
  let : Nonempty D := ⟨pick 0 0⟩
  let f : Obs := fun X n => |primeGap P (A X (pick X n)) n|
  have hf : Bdd f := by
    refine ⟨3, fun X n => ?_⟩
    rw [abs_abs]
    exact primeGap_bound hP hs (hA _ _) n
  change I u b f ≤ _
  by_cases hb : b = 0
  · subst b
    rw [I_congr u 0 (g := fun _ _ => 0) (fun X n hn hx => by omega), I_zero]
    simp
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  let S := primes P
  let q := Erase.modulus S
  let c := Erase.price S.card (Fintype.card D) t
  have hmul : Tendsto (fun X => b*X) (u.U : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hb') tendsto_id).mono_left u.large
  have hq := (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).comp hmul
  have hT : Tendsto (fun X => (b : ℝ) * ((1 + (q : ℝ) / ((b*X : ℕ) : ℝ)) * c))
      (u.U : Filter ℕ) (𝓝 ((b : ℝ) * c)) := by
    simpa only [Function.comp_apply, add_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul_const c).const_mul (b : ℝ)
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) hT
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  let G (d : D) (p v : ℕ) : ℂ := A X d p v
  have hg : Erase.Bounded P S G := by
    intro d p hp v hv
    simp only [G, Complex.norm_real, Real.norm_eq_abs]
    exact hA X d p hp v hv
  have he : raw b f X = b * mean (b*X)
      (fun n => ‖Erase.discrepancy P S (G (pick X n)) n‖) := by
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb'
    simp only [raw, f, primeGap_abs, S, G, mean, Nat.cast_mul]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Erase.adaptive_ordinary_bound hP
    (fun p hp => (mem_primes.mp hp).2) hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
    hg (pick X) ht ht' (Nat.mul_pos hb' hX)) (Nat.cast_nonneg _)

/-- Real prime deletion for any selector, including selectors observing the full sample. -/
theorem I_abs_primeGap (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : D → ℕ → ℕ → ℝ}
    (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |𝔼 p ∈ primes P, 𝔼 v ∈ range P,
      (Erase.mark p (n+v) - 1) * A (pick X n) p v|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t :=
  I_abs_primeGap_family u b hP hs (A := fun _ => A) (fun _ => hA) pick ht ht'

end ArrayChowla.Law
end
end

-- Chowla.Erase.Words
/-! # Removing the prime mark on products of sliding words

For a fixed shift set, all required positions lie in a bounded number
of consecutive blocks. The time cutoff for each prime is recovered from
a single integer threshold. Clipping makes unused dictionary entries harmless.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace ArrayChowla.Law

variable {P : ℕ} {s : Finset ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}

/-- Clipping has no effect on an actual unit-bounded observation. -/
lemma clip_eq_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [clip, min_eq_right hi, max_eq_right lo]

namespace SlideCode

lemma cutoff_exists (P X n : ℕ) : ∃ k, n ≤ k * X ∨ 2 * P ≤ k :=
  ⟨2*P, Or.inr le_rfl⟩

/-- Ceiling of the time, truncated at the upper end of the prime band.
The definition also applies for a zero cutoff. -/
def cutoff (P X n : ℕ) : Fin (2*P+2) :=
  ⟨Nat.find (cutoff_exists P X n), by
    have h := Nat.find_min' (cutoff_exists P X n)
      (show n ≤ 2 * P * X ∨ 2 * P ≤ 2 * P from Or.inr le_rfl)
    omega⟩

lemma cutoff_le {p : ℕ} (hp : p ∈ primes P) (X n : ℕ) :
    (cutoff P X n).val ≤ p ↔ n ≤ p * X := by
  change Nat.find (cutoff_exists P X n) ≤ p ↔ _
  constructor
  · intro h
    rcases Nat.find_spec (cutoff_exists P X n) with he | he
    · exact he.trans (Nat.mul_le_mul_right X h)
    · exact ((mem_primes.mp hp).1.2.not_ge (he.trans h)).elim
  · exact fun h => Nat.find_min' (cutoff_exists P X n) (Or.inl h)

/-- Blocks needed for all positions `v+p*h`. -/
abbrev Blocks (s : Finset ℕ) := Fin (2*s.sup id + 1)

abbrev Code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :=
  Fin (2*P+2) × (Blocks s → ↥D)

lemma card_code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :
    Fintype.card (Code s D) = (2*P+2) * D.card^(2*s.sup id + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

def choose (s : Finset ℕ) (hD : Slides P C D) (X n : ℕ) : Code s D :=
  (cutoff P X n, fun k => ⟨word P C X (n + k.val * P), hD X (n + k.val * P)⟩)

def letter (hP : 0 < P) (d : Code s D) (j : ℕ) : ℝ :=
  if h : j / P < 2 * s.sup id + 1 then
    clip ((d.2 ⟨j / P,h⟩).val ⟨j % P, Nat.mod_lt j hP⟩)
  else 0

lemma abs_letter (hP : 0 < P) (d : Code s D) (j : ℕ) :
    |letter hP d j| ≤ 1 := by
  unfold letter
  split
  · exact abs_clip _
  simp

lemma position_lt (hP : 0 < P) {p v h : ℕ} (hp : p ∈ primes P)
    (hv : v ∈ range P) (hh : h ∈ s) :
    (v + p*h) / P < 2 * s.sup id + 1 := by
  refine (Nat.div_lt_iff_lt_mul hP).mpr ?_
  have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le
    (show h ≤ s.sup id from le_sup (f := id) hh)
  have hv' := mem_range.mp hv
  rw [show (2 * s.sup id + 1)*P = P + 2*P*s.sup id by ring]
  omega

lemma letter_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n j : ℕ) (hj : j / P < 2 * s.sup id + 1) :
    letter hP (choose s hD X n) j = C X (n+j) := by
  unfold letter
  rw [dite_eq_left hj]
  change clip (C X (n + (j / P) * P + j % P)) = _
  rw [clip_eq_of_abs_le_one (hC _ _), Nat.add_assoc, Nat.mul_comm,
    Nat.add_comm (P * (j/P)), Nat.mod_add_div]

/-- Every prime reads the same blocks and the same time threshold. -/
def array (hP : 0 < P) (d : Code s D) (p v : ℕ) : ℝ :=
  (if d.1.val ≤ p then (P:ℝ) / p else 0) *
    ∏ h ∈ s, letter hP d (v+p*h)

lemma abs_array (hP : 0 < P) (d : Code s D) (p : ℕ) (hp : p ∈ primes P)
    (v : ℕ) (_hv : v ∈ range P) :
    |array hP d p v| ≤ 1 := by
  rw [array, abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_letter _ _ _))).trans ?_
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (mem_primes.mp hp).1.1) (Nat.cast_nonneg _)
  simp

lemma array_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) {p v : ℕ} (hp : p ∈ primes P) (hv : v ∈ range P) :
    array hP (choose s hD X n) p v = factor P p X n * step s C p v X n := by
  have ht : (choose s hD X n).1.val ≤ p ↔ n ≤ p*X := cutoff_le hp X n
  rw [array, if_congr ht rfl rfl, factor, step]
  apply congrArg (fun w : ℝ => (if n ≤ p * X then (P:ℝ) / p else 0) * w)
  refine prod_congr rfl fun h hh => ?_
  rw [letter_choose hP hC hD _ _ _ (position_lt hP hp hv hh), Nat.add_assoc]

lemma primeGap_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) :
    primeGap P (array hP (choose s hD X n)) n =
      marked P s C X n - unmarked P s C X n := by
  rw [primeGap, marked, unmarked, ← expect_sub_distrib]
  refine expect_congr rfl fun p hp => ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun v hv => ?_
  rw [array_choose hP hC hD X n hp hv, sub_mul, one_mul]

end SlideCode

/-- The unmarking estimate for a fixed finite pattern of sites. -/
theorem I_marked_sub_unmarked (u : Cut) (s : Finset ℕ) (hP : 0 < P)
    (hs : (primes P).Nonempty) (hC : UnitBound C) (hD : Slides P C D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    |I u (2*P) (marked P s C) - I u (2*P) (unmarked P s C)| ≤
      (2 * P : ℝ) * Erase.price (primes P).card
        ((2*P+2) * D.card^(2*s.sup id + 1)) t := by
  have h := I_abs_primeGap u (2*P) hP hs
    (A := SlideCode.array (s := s) (D := D) hP)
    (SlideCode.abs_array hP) (SlideCode.choose s hD) ht ht'
  change I u (2*P) (fun X n => |primeGap P
    (SlideCode.array hP (SlideCode.choose s hD X n)) n|) ≤ _ at h
  simp only [SlideCode.primeGap_choose hP hC hD, SlideCode.card_code,
    Nat.cast_mul, Nat.cast_ofNat] at h
  have h₁ := bdd_marked P s hC
  have h₂ := bdd_unmarked P s hC
  rw [← I_sub _ _ h₁ h₂]
  exact (abs_I_le u (2*P) (h₁.sub h₂)).trans h

end ArrayChowla.Law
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
namespace ArrayChowla.Law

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

end ArrayChowla.Law
end
end
