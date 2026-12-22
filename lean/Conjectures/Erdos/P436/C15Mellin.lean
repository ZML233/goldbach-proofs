import Mathlib
import Conjectures.Erdos.P436.C09Subdirect
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C018PrimeTwist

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

-- Chowla.Forbidden.Selection
/-! # Hitting non-coprime products of at most two primes -/

noncomputable section
open Finset
namespace Chowla.Forbidden

variable {P : Finset ℕ}

private lemma coprime_of_avoid (hp : ∀ p ∈ P, Nat.Prime p)
    {B : Finset ℕ} {p q : ℕ} (ha : p ∈ insert 1 P) (hb : q ∈ insert 1 P)
    (hx : p ∈ B) (hy : q ∉ B.erase 1) : Nat.Coprime p q := by
  rcases mem_insert.mp ha with rfl | h
  · exact Nat.coprime_one_left _
  rcases mem_insert.mp hb with rfl | g
  · exact Nat.coprime_one_right _
  apply (Nat.coprime_primes (hp _ h) (hp _ g)).2
  rintro rfl
  exact hy (mem_erase.mpr ⟨(hp _ h).ne_one,hx⟩)

/-- If no two offending products are coprime, the prime factors of any
one offending product hit all of them. The dummy label 1 is never deleted. -/
theorem hit (hp : ∀ p ∈ P, Nat.Prime p) (bad : ℕ → Prop)
    (hex : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p*q) → bad (r*s) → Nat.Coprime (p*q) (r*s) → False) :
    ∃ B : Finset ℕ, B.card ≤ 2 ∧ 1 ∉ B ∧
      ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P, r ∉ B → s ∉ B → ¬bad (r*s) := by
  by_cases ha : ∃ p ∈ insert 1 P, ∃ q ∈ insert 1 P, bad (p*q)
  · obtain ⟨p,hp',q,hq,hb⟩ := ha
    let B : Finset ℕ := {p,q}
    refine ⟨B.erase 1,card_erase_le.trans ?_,notMem_erase _ _,?_⟩
    · exact (card_insert_le p {q}).trans (by simp)
    intro r hr s hs hx hy ht
    apply hex p hp' q hq r hr s hs hb ht
    have aux (v : ℕ) (hv : v ∈ insert 1 P) (hu : v ∉ B.erase 1) :
        Nat.Coprime (p*q) v :=
      (coprime_of_avoid hp hp' hv (by simp [B]) hu).mul_left
        (coprime_of_avoid hp hq hv (by simp [B]) hu)
    exact (aux r hr hx).mul_right (aux s hs hy)
  refine ⟨∅,by simp,by simp,?_⟩
  exact fun r hr s hs _ _ ht => ha ⟨r,hr,s,hs,ht⟩

/-- Combine finite lists of forbidden labels for any family of tests on
a pair. A test is allowed to have the label 1 in either place. -/
theorem combine {ι : Type*} (A : Finset ι) {k : ℕ} (f : ι → ℕ → ℕ → Prop)
    (h : ∀ i ∈ A, ∃ B : Finset ℕ, B.card ≤ k ∧ 1 ∉ B ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q) :
    ∃ B : Finset ℕ, B.card ≤ k*A.card ∧ 1 ∉ B ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q := by
  classical
  choose! b hb using h
  refine ⟨A.biUnion b,card_biUnion_le.trans ?_,?_,?_⟩
  · exact (sum_le_card_nsmul A _ k (fun i hi => (hb i hi).1)).trans (by
      change A.card*k ≤ k*A.card
      rw [Nat.mul_comm])
  · intro hu
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hu
    exact (hb i hi).2.1 hx
  intro i hi p hp q hq hx hy
  exact (hb i hi).2.2 p hp q hq (fun h' => hx (mem_biUnion.mpr ⟨i,hi,h'⟩))
    (fun h' => hy (mem_biUnion.mpr ⟨i,hi,h'⟩))

end Chowla.Forbidden
end

-- Chowla.Forbidden.Coordinates
/-! # A horizontal functional on slow and rational coefficient arrays -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Real Chowla.Subdirect
open scoped TensorProduct
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ} {p r W B : ℝ}
  (e : Basis (Fin d) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L)

theorem repr_form :
    realForm χ x = ∑ j, (e.baseChange ℝ).repr x j * (χ (e j):ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.baseChange_apply,realForm_tmul,one_mul]

theorem denominator (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r) :
    (arrayDenominator (fun j => χ (e j)):ℝ) ≤ exp (d*r) := by
  rw [arrayDenominator,Nat.cast_prod,Real.exp_nat_mul]
  calc
    _ ≤ ∏ _j : Fin d, exp r := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
      ((rationalLogHeight_le_iff _ _).mp (hr j)).2
    _ = _ := by simp

theorem form_grid (hm : 0 < m)
    (hx : ∀ j, ∃ a : ℤ, (e.baseChange ℝ).repr x j = (a:ℝ) / m) :
    ∃ a : ℤ, ((m * arrayDenominator (fun j => χ (e j)) : ℕ) : ℝ) * realForm χ x = a := by
  choose z hz using hx
  let v (j : Fin d) := χ (e j)
  refine ⟨∑ j, z j * clearedArray v j,?_⟩
  rw [repr_form e,Nat.cast_mul,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (clearedArray v j : ℝ) = (arrayDenominator v : ℝ) * (v j:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (clearedArray_cast v j)
  rw [Int.cast_mul,he,hz]
  dsimp only [v]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem form_slow (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r)
    (hw : 0 ≤ W)
    (hx : ∀ j, |(e.baseChange ℝ).repr x j| * W ≤ exp p) :
    |realForm χ x| * W ≤ d * (exp p * exp r) := by
  rw [repr_form e]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin d, exp p * exp r := by
      refine sum_le_sum fun j _ => ?_
      have hc : |(χ (e j):ℝ)| ≤ exp r := by
        let q := χ (e j)
        have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
        have hnum : |(q.num:ℝ)| ≤ exp r := by
          simpa using ((rationalLogHeight_le_iff _ _).mp (hr j)).1
        change |(q:ℝ)| ≤ exp r
        rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
        exact (div_le_self (abs_nonneg _) hden).trans hnum
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul (hx j) hc (abs_nonneg _) (exp_nonneg _)
    _ = _ := by simp

def terms (s : ℕ) : ℕ := (s+1)*2^s

def loss (s : ℕ) (p : ℝ) : ℝ :=
  (p + p*(p+2)^30) + (terms s + p + p + (p+2)^30)

theorem loss_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → loss s p ≤ (p+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := (X + Polynomial.C 2)^30
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((X + X*R) + (Polynomial.C (terms s) + X + X + R))
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [loss,X,R,Polynomial.eval₂_pow] using h p hp

lemma loss_controls {p : ℝ} {d : ℕ} {M : ℝ} (s : ℕ) (hp : 0 ≤ p)
    (hd : (d:ℝ) ≤ p)
    (hm : M ≤ exp p * exp (d*(p+2)^30)) :
    M ≤ exp (loss s p) ∧
    M * (terms s * (d*(exp p * exp ((p+2)^30)))) ≤ exp (loss s p) := by
  have hr : 0 ≤ (p+2)^30 := by positivity
  have hM' : M ≤ exp (p+p*(p+2)^30) := by
    rw [exp_add]
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hd hr)) (exp_nonneg _))
  have ht : (terms s:ℝ) ≤ exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hd' : (d:ℝ) ≤ exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  constructor
  · exact hM'.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  rw [loss,exp_add]
  refine mul_le_mul hM' ?_ (by positivity) (exp_nonneg _)
  calc
    _ ≤ exp (terms s) * (exp p * (exp p * exp ((p+2)^30))) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity) (exp_nonneg _)
    _ = _ := by simp only [exp_add,mul_assoc]

lemma doubled {Q t : ℝ} {q b u h : ℕ} (hQ : 0 < Q) (hq : Q ≤ (q:ℝ))
    (hb : u ≤ q*b) (hu : q*b < u+h)
    (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) : |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' : 0 < (q:ℝ) := hQ.trans_le hq
  have hb' : (u:ℝ) ≤ (q:ℝ)*b := by exact_mod_cast hb
  have hu' : (q:ℝ)*b < (u:ℝ)+h := by exact_mod_cast hu
  have hs : |(u:ℝ)/q - b| ≤ (h:ℝ)/Q := by
    rw [show (u:ℝ)/q - b = ((u:ℝ)-(q:ℝ)*b)/q by field_simp,
      abs_div,abs_of_pos hq',abs_of_nonpos (sub_nonpos.mpr hb')]
    exact (div_le_div_of_nonneg_right (by linarith : -((u:ℝ)-(q:ℝ)*b) ≤ h) hq'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hQ hq)
  rw [two_mul]
  exact (abs_sub_le t ((u:ℝ)/q) b).trans (add_le_add ht hs)

end Chowla.Forbidden
end
end

-- Chowla.Mellin.Double
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Mellin

variable {α β : Type*} (I : Finset α) (T : Finset β)
  (w : α → ℝ) (e : α → β → ℂ) (f : β → ℂ)

def dataKernel (p q : β) : ℂ :=
  ∑ i ∈ I, (w i : ℂ) * e i p * conj (e i q)

def waveKernel (i j : α) : ℂ :=
  ∑ p ∈ T, e i p * conj (e j p)

theorem energy_expansion :
    ((∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2 : ℝ) : ℂ) =
      ∑ v ∈ T ×ˢ T, f v.1 * conj (f v.2) * dataKernel I w e v.1 v.2 := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,map_mul,sum_mul_sum,dataKernel]
  simp only [mul_sum]
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem kernel_identity :
    (∑ v ∈ T ×ˢ T, ‖dataKernel I w e v.1 v.2‖^2) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖waveKernel T e i j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',dataKernel,waveKernel,map_sum,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem weighted_gram (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) :
    (∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2)^2 ≤
      (T.card:ℝ)^2 * ∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖waveKernel T e i j‖^2 := by
  let G (v : β × β) := dataKernel I w e v.1 v.2
  have h : |∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2| ≤ ∑ v ∈ T ×ˢ T, ‖G v‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,energy_expansion]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hf _ h₁)).trans (hf _ h₂))
  rw [← kernel_identity,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  simpa [G,sq (T.card:ℝ)] using
    sum_mul_sq_le_sq_mul_sq (T ×ˢ T) (fun _ => (1:ℝ)) (fun v => ‖G v‖)

theorem scaled_gram (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) (b : α → ℝ) (r : ℝ) :
    (∑ i ∈ I, (r * ‖∑ p ∈ T, f p * e i p‖ * b i)^2)^2 ≤
      (r * T.card)^2 * ∑ i ∈ I, (b i)^2 *
        ∑ j ∈ I, (b j)^2 * (r * ‖waveKernel T e i j‖)^2 := by
  have h := mul_le_mul_of_nonneg_left (weighted_gram I T (fun i => (b i)^2) e f hf)
    (sq_nonneg (r^2))
  simp only [mul_sum] at h
  convert h using 1
  · rw [← mul_pow]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Chowla.Mellin
end

-- Chowla.Mellin.Nodes
/-! # A finite Mellin grid with an exact partition of unity -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

def node (m j : ℕ) : ℝ := 256 * π * j / m

variable {m k l : ℕ}

private theorem node_eval (m k l j : ℕ) :
    osc (time (k,l)) (node m j) =
      (Complex.exp (2 * (π:ℂ) * Complex.I / m)^k /
       Complex.exp (2 * (π:ℂ) * Complex.I / m)^l)^j := by
  rw [osc, node, time, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_sub, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem node_sum (hk : k < m) (hl : l < m) :
    (∑ j ∈ range m, osc (time (k,l)) (node m j)) =
      if k = l then (m:ℂ) else 0 := by
  by_cases h : k = l
  · simp [time, h, osc]
  rw [ite_eq_right h]
  simp_rw [node_eval]
  let z := Complex.exp (2 * (π:ℂ) * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hne : z^k / z^l ≠ 1 :=
    fun he => h (hz.pow_inj hk hl ((div_eq_one_iff_eq
      (pow_ne_zero l (Complex.exp_ne_zero _))).mp he))
  have hp : (z^k/z^l)^m = 1 := by
    rw [div_pow, pow_right_comm z k m, pow_right_comm z l m, hz.pow_eq_one]
    simp
  exact (mul_eq_zero.mp ((geom_sum_mul (z^k/z^l) m).trans
    (by rw [hp, sub_self]))).resolve_right (sub_ne_zero.mpr hne)

theorem node_sum_dual (hk : k < m) (hl : l < m) :
    wave m (node m k - node m l) = if k = l then (m:ℂ) else 0 := by
  rw [← node_sum hk hl]
  refine sum_congr rfl fun j _ => ?_
  rw [osc, osc, node, node, node, time]
  congr 1
  push_cast
  ring

theorem node_kernel (hk : k < m) (hl : l < m) :
    fejer m (node m k - node m l) = if k = l then (m:ℝ)^2 else 0 := by
  rw [fejer, node_sum_dual hk hl]
  split <;> simp

theorem kernel_sum (m : ℕ) (x : ℝ) :
    (∑ j ∈ range m, fejer m (x - node m j)) = (m:ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← grid_sum_osc, osc_sub]
  rw [sum_comm, grid, sum_product]
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, ∑ j ∈ range m, osc (time (k,l)) x *
        conj (osc (time (k,l)) (node m j))) = (m:ℂ) := by
    rw [sum_eq_single_of_mem k hk, ← mul_sum, ← map_sum,
      node_sum (mem_range.mp hk) (mem_range.mp hk)]
    · simp [time, osc]
    intro l hl hne
    rw [← mul_sum, ← map_sum, node_sum (mem_range.mp hk) (mem_range.mp hl)]
    simp [Ne.symm hne]
  rw [sum_congr rfl he, sum_const, card_range]
  simp [nsmul_eq_mul, sq]

theorem coeff_energy (m : ℕ) (w : ℕ → ℂ) (hw : ∀ j ∈ range m, ‖w j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series (range m) w (node m) (time z)‖ ^ 2 ≤ (m:ℝ)^3 := by
  refine (grid_norm_sq_le m hw (node m)).trans ?_
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, fejer m (node m k - node m l)) = (m:ℝ)^2 := by
    rw [sum_eq_single_of_mem k hk, node_kernel (mem_range.mp hk) (mem_range.mp hk)]
    · simp
    intro l hl hne
    rw [node_kernel (mem_range.mp hk) (mem_range.mp hl), ite_eq_right hne.symm]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Chowla.Mellin
end

-- Chowla.Mellin.Tail
/-! # Tail of the finite Mellin kernel -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

variable {m j : ℕ} {x Q : ℝ}

private theorem lower_osc_wide (hx : |x| ≤ 128*π + 16) :
    |x| / 512 ≤ ‖osc (1 / 128) x - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |x * (1 / 128) / 2| = |x| / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hp : 1 / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  let a := x * (1 / 128) / 2
  have ha : |a| = |x| / 256 := hs
  by_cases h : |a| ≤ π/2
  · have hsin := Real.mul_abs_le_abs_sin h
    change _ ≤ 2 * |Real.sin a|
    linarith only [ha, hsin, mul_le_mul_of_nonneg_right hp (abs_nonneg a), abs_nonneg x]
  have hu : |π - (|a|)| ≤ π/2 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_three]
  have hsin := Real.mul_abs_le_abs_sin hu
  rw [Real.sin_pi_sub] at hsin
  have hsa : |Real.sin (|a|)| = |Real.sin a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [hsa] at hsin
  change _ ≤ 2 * |Real.sin a|
  linarith only [ha, hsin, hx, Real.pi_gt_three, le_abs_self (π - |a|),
    mul_le_mul_of_nonneg_right hp (abs_nonneg (π - |a|))]

theorem wave_decay_wide (m : ℕ) (hx : |x| ≤ 128*π + 16) :
    ‖wave m x‖ * |x| ≤ 1024 := by
  have hmul : ‖wave m x‖ * ‖osc (1 / 128) x - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_osc, one_pow, norm_one]
    norm_num
  linarith only [mul_le_mul_of_nonneg_left (lower_osc_wide hx) (norm_nonneg (wave m x)), hmul]

theorem node_bounds (hj : j < m) : 0 ≤ node m j ∧ node m j ≤ 256*π := by
  have hm : 0 < m := by omega
  unfold node
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (by positivity))⟩

theorem scaled_bound (m : ℕ) (hQ : 1 ≤ Q) :
    LocalBound (range m) (fun i => (i:ℝ)/Q) (2*Q) := by
  intro a
  have hq : 0 < Q := by linarith
  let U := (range m).filter (fun i : ℕ => a ≤ (i:ℝ)/Q ∧ (i:ℝ)/Q ≤ a+1)
  have hsub : U ⊆ Icc ⌈a*Q⌉₊ (⌈a*Q⌉₊ + ⌊Q⌋₊) := by
    intro i hi
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hi
    have hle := Nat.ceil_le.mpr ((le_div_iff₀ hq).mp hl)
    refine mem_Icc.mpr ⟨hle, Nat.sub_le_iff_le_add'.mp ?_⟩
    apply Nat.le_floor
    rw [Nat.cast_sub hle]
    linarith [(div_le_iff₀ hq).mp hu, Nat.le_ceil (a*Q)]
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hi : U.card ≤ ⌊Q⌋₊ + 1 := by omega
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hq.le]

private theorem far_node (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16) (hj : j < m)
    (h : Q ≤ (m:ℝ) * |x - node m j|) :
    fejer m (x - node m j) ≤ (2048 * m / Q)^2 *
      tailWeight (m * x / (256*π*Q) - j/Q) := by
  have hm : 0 < m := by omega
  have hq : 0 < Q := by linarith
  have hb := node_bounds hj
  have hd : |x - node m j| ≤ 128*π + 16 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have he : |(m:ℝ) * x / (256*π*Q) - j/Q| =
      m * |x - node m j| / (256*π*Q) := by
    rw [show (m:ℝ)*x / (256*π*Q) - j/Q = m*(x-node m j)/(256*π*Q) by
      unfold node; field_simp, abs_div, abs_mul, abs_of_pos (by positivity :
        (0:ℝ) < 256*π*Q), abs_of_pos (by positivity : (0:ℝ) < m)]
  rw [fejer, tailWeight, he, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  let w := ‖wave m (x - node m j)‖
  have hw : 0 ≤ w := norm_nonneg _
  have hd' : (m:ℝ) * |x - node m j| / (256*π*Q) ≤
      (m:ℝ) * |x - node m j| / Q :=
    div_le_div_of_nonneg_left (by positivity) hq
      (by nlinarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hd' 1) hw).trans ?_
  rw [mul_add, mul_one, ← mul_div_assoc, le_div_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_left (wave_decay_wide m hd) (Nat.cast_nonneg (α := ℝ) m)]

theorem far_mass (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16) (m : ℕ) :
    (∑ j ∈ (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|),
       fejer m (x - node m j)) ≤ 33554432 * (m:ℝ)^2 / Q := by
  let a : ℝ := m * x / (256*π*Q)
  have hq : 0 < Q := by linarith
  calc
    _ ≤ ∑ j ∈ (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|),
        (2048 * m / Q)^2 * tailWeight (a - j/Q) := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj, h⟩ := mem_filter.mp hj
          exact far_node hQ hx (mem_range.mp hj) h
    _ ≤ ∑ j ∈ range m, (2048 * m / Q)^2 * tailWeight (a - j/Q) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro i _ _; unfold tailWeight; positivity)
    _ ≤ (2048 * m / Q)^2 * (4 * (2*Q)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((scaled_bound m hQ).sum_tail a) (by positivity)
    _ = _ := by field_simp; ring

end Chowla.Mellin
end

-- Chowla.Mellin.Smoothing
/-! # Mellin smoothing and exact finite adjoint -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

/-- Interpolation in logarithmic coordinates. -/
def smooth (m : ℕ) (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  (∑ j ∈ range m, v j * (fejer m (x - node m j) : ℂ)) / (m:ℂ)^2

variable {m : ℕ} {v : ℕ → ℂ} {x Q : ℝ}

theorem smooth_norm (m : ℕ) (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) (x : ℝ) :
    ‖smooth m v x‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm, smooth]
  rw [smooth, norm_div, norm_pow, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul, ← kernel_sum m x]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact mul_le_of_le_one_left (fejer_nonneg _ _) (hv j hj)

theorem smooth_close (hm : 0 < m) (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1)
    (he : ∀ j ∈ range m, (m:ℝ) * |x - node m j| < Q → v j = b) :
    ‖b - smooth m v x‖ ≤ 67108864 / Q := by
  have hq : 0 < Q := by linarith
  let F := fun j => (b - v j) * (fejer m (x - node m j) : ℂ)
  have heq : b - smooth m v x = (∑ j ∈ range m, F j) / (m:ℂ)^2 := by
    dsimp only [F]
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, ← Complex.ofReal_sum, kernel_sum,
      Complex.ofReal_pow, Complex.ofReal_natCast, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))]
    rfl
  let R := (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|)
  have hr : (∑ j ∈ R, F j) = ∑ j ∈ range m, F j := by
    refine sum_subset (filter_subset _ _) fun j hj h' => ?_
    have hl : (m:ℝ) * |x - node m j| < Q := lt_of_not_ge fun h =>
      h' (mem_filter.mpr ⟨hj, h⟩)
    simp [F, he j hj hl]
  rw [heq, ← hr, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ R, 2 * fejer m (x - node m j) := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      dsimp only [F]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans <| by linarith [hv j (mem_filter.mp hj).1])
        (fejer_nonneg _ _)
    _ ≤ 2 * (33554432 * (m:ℝ)^2 / Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (far_mass hQ hx m) (by norm_num)
    _ = _ := by ring

variable {ι : Type*}

theorem norm_sum_product_sq_le (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ n ∈ S, a n * b n‖^2 ≤
      (∑ n ∈ S, ‖a n‖^2) * (∑ n ∈ S, ‖b n‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun n => a n * b n)) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- The discrete interpolation identity only uses the first `m` harmonics. -/
theorem adjoint (m : ℕ) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (v : ℕ → ℂ) :
    (∑ n ∈ S, a n * smooth m v (f n)) =
      (∑ z ∈ grid m, series S a f (time z) *
        conj (series (range m) (fun j => conj (v j)) (node m) (time z))) / (m:ℂ)^2 := by
  rw [grid_series, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [smooth, ← mul_div_assoc, mul_sum, mul_assoc, starRingEnd_self_apply]

theorem adjoint_bound (hm : 0 < m) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (h : ∑ z ∈ grid m, ‖series S a f (time z)‖^2 ≤ m*E^2) :
    ‖∑ n ∈ S, a n * smooth m v (f n)‖ ≤ E := by
  rw [adjoint, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have hc := coeff_energy m (fun j => conj (v j)) (by
    intro j hj; rw [Complex.norm_conj]; exact hv j hj)
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_sum_product_sq_le (grid m) (fun z => series S a f (time z))
    (fun z => conj (series (range m) (fun j => conj (v j)) (node m) (time z)))).trans ?_
  simp_rw [Complex.norm_conj]
  refine (mul_le_mul h hc (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Chowla.Mellin
end

-- Chowla.Mellin.Basic
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

def tagged (S T : Finset ℕ) (j n : ℕ) : ℂ :=
  signalAt n * (Levels.Band.ν S j n : ℂ) * (Levels.Band.mark T n : ℂ)

structure Windows {ι : Type*} (A : Finset ι) (B : ι → Finset ℕ) (X : ℝ) : Prop where
  disjoint : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)
  convex : ∀ i ∈ A, (B i : Set ℕ).OrdConnected
  bounds : ∀ i ∈ A, ∀ n ∈ B i, X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*X

def CharBound (ι : Type*) (S T : Finset ℕ) (j : ℕ) (X Q K τ E : ℝ) : Prop :=
  ∀ (A : Finset ι) (B : ι → Finset ℕ), Windows A B X → A.card * Q^5 ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ K → ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖) ≤ X*E

end Chowla.Mellin
end

-- Chowla.Mellin.Intervals
/-! # Disjoint intervals as one test with few boundary points -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ}

def block (X C : ℝ) : Finset ℕ := Icc ⌈X/4⌉₊ ⌊C*X⌋₊

theorem mem_block {n : ℕ} {C : ℝ} (h : 0 ≤ C*X) :
    n ∈ block X C ↔ X/4 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*X := by
  rw [block, mem_Icc, Nat.ceil_le, Nat.le_floor_iff h]

theorem block_pos {n : ℕ} {C : ℝ} (hX : 0 < X) (hn : n ∈ block X C) :
    0 < n := by
  have h : X/4 ≤ (n:ℝ) := Nat.ceil_le.mp (mem_Icc.mp hn).1
  exact_mod_cast (show (0:ℝ) < n by linarith)

theorem block_size (hX : 0 < X) (C : ℝ) (hC : 0 ≤ C) :
    ((block X C).card:ℝ) ≤ C*X := by
  have h : 0 < ⌈X/4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (block X C).card ≤ ⌊C*X⌋₊ := by
    rw [block, Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

theorem Windows.subset (h : Windows A B X) (hX : 0 < X) {i} (hi : i ∈ A) :
    B i ⊆ block X 8 := by
  intro n hn
  obtain ⟨hl, hu⟩ := h.bounds i hi n hn
  exact (mem_block (by positivity)).mpr ⟨by linarith, by linarith⟩

/-- A single signed sum representing all the absolute interval sums. -/
def test (A : Finset ι) (B : ι → Finset ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ A, if n ∈ B i then c i else 0

theorem Windows.norm_test (h : Windows A B X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (n : ℕ) : ‖test A B c n‖ ≤ 1 := by
  classical
  unfold test
  by_cases hn : ∃ i ∈ A, n ∈ B i
  · obtain ⟨i, hi, hn⟩ := hn
    rw [sum_eq_single_of_mem i hi, ite_eq_left hn]
    · exact hc i
    intro j hj hne
    exact ite_eq_right fun hjn => disjoint_left.mp (h.disjoint j hj i hi hne) hjn hn
  rw [sum_eq_zero (fun i hi => ite_eq_right (show n ∉ B i from fun h' => hn ⟨i,hi,h'⟩))]
  simp

theorem Windows.choose_test (h : Windows A B X) (hX : 0 < X) (a : ℕ → ℂ) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖∑ n ∈ block X 8, a n * test A B c n‖ = ∑ i ∈ A, ‖∑ n ∈ B i, a n‖ := by
  let z := fun i => ∑ n ∈ B i, a n
  let c := fun i => conj (z i) / (‖z i‖:ℂ)
  refine ⟨c, fun i => ?_, ?_⟩
  · by_cases hz : z i = 0
    · simp [c,hz]
    simp [c, div_self (norm_ne_zero_iff.mpr hz)]
  have hc (i : ι) : z i * c i = (‖z i‖:ℂ) := by
    by_cases hz : z i = 0
    · simp [hz]
    dsimp only [c]
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
  have he (i : ι) (hi : i ∈ A) :
      (∑ n ∈ block X 8, a n * (if n ∈ B i then c i else 0)) = (‖z i‖:ℂ) := by
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    rw [show (block X 8).filter (fun n => n ∈ B i) = B i by
      ext n; simpa using and_iff_right_of_imp (show n ∈ B i → n ∈ block X 8 from
        fun hn => h.subset hX hi hn)]
    exact hc i
  simp only [test, mul_sum]
  rw [sum_comm, sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

def edge (F : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if h : F.Nonempty then
    Icc (F.min' h - d) (F.min' h + d) ∪ Icc (F.max' h - d) (F.max' h + d)
  else ∅

theorem card_edge (F : Finset ℕ) (d : ℕ) : (edge F d).card ≤ 4*d + 2 := by
  rw [edge]; split
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  simp

theorem edge_stable {F : Finset ℕ} {d n y : ℕ} (h : (F:Set ℕ).OrdConnected)
    (hn : n ∉ edge F d) (hny : n ≤ y+d) (hyn : y ≤ n+d) :
    n ∈ F ↔ y ∈ F := by
  by_cases hf : F.Nonempty
  · rw [edge, dite_eq_left hf] at hn
    have H (k : ℕ) : k ∈ F ↔ F.min' hf ≤ k ∧ k ≤ F.max' hf :=
      ⟨fun hk => ⟨min'_le _ _ hk, le_max' _ _ hk⟩,
       fun hk => h.out (min'_mem _ _) (max'_mem _ _) hk⟩
    rw [H n, H y]
    simp only [mem_union, mem_Icc] at hn
    omega
  simp [Finset.not_nonempty_iff_eq_empty.mp hf]

def edges (A : Finset ι) (B : ι → Finset ℕ) (Q : ℝ) : Finset ℕ :=
  A.biUnion (fun i => edge (B i) ⌊16*Q^2⌋₊)

theorem edges_size (hQ : 1 ≤ Q) (hs : A.card * Q^5 ≤ X) :
    ((edges A B Q).card:ℝ) ≤ 66 * X / Q^3 := by
  have hq : 0 < Q := by linarith
  have hc : (edges A B Q).card ≤ A.card * (4*⌊16*Q^2⌋₊ + 2) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ => card_edge _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  have hd : 4 * (⌊16*Q^2⌋₊:ℝ) + 2 ≤ 66*Q^2 := by
    nlinarith [Nat.floor_le (show 0 ≤ 16*Q^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg A.card)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem Windows.stable (h : Windows A B X) (c : ι → ℂ) {n y : ℕ}
    (hn : n ∉ edges A B Q) (hny : |(n:ℝ) - y| ≤ 16*Q^2) :
    test A B c n = test A B c y := by
  have h1 : n ≤ y + ⌊16*Q^2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : y ≤ n
    · apply Nat.le_floor
      rw [Nat.cast_sub hl]; exact (le_abs_self _).trans hny
    omega
  have h2 : y ≤ n + ⌊16*Q^2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : n ≤ y
    · apply Nat.le_floor
      rw [Nat.cast_sub hl, ← neg_sub]; exact (neg_le_abs _).trans hny
    omega
  refine sum_congr rfl fun i hi => ?_
  have he : n ∉ edge (B i) ⌊16*Q^2⌋₊ := fun he => hn (mem_biUnion.mpr ⟨i,hi,he⟩)
  simp only [edge_stable (h.convex i hi) he h1 h2]

end Chowla.Mellin
end

-- Chowla.Mellin.Localization
/-! # Localization on disjoint subintervals by finite Mellin samples -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ} {m : ℕ}

/-- Translate the whole support away from the cut of the Mellin circle. -/
def pos (X : ℝ) (n : ℕ) := 128*π + (Real.log n - Real.log X)

theorem pos_bound (hX : 0 < X) {n : ℕ} (hn : n ∈ block X 8) :
    |pos X n - 128*π| ≤ 16 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast block_pos hX hn
  obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
  rw [pos, add_sub_cancel_left, abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact (log_sub_le hX hn').trans ((div_le_iff₀ hn').mpr (by linarith))
  exact (log_sub_le hn' hX).trans ((div_le_iff₀ hX).mpr (by linarith))

theorem common_node (hX : 0 < X) (hQ : 1 ≤ Q) (hm : X ≤ m*Q)
    {n y j : ℕ} (hn : n ∈ block X 8) (hy : y ∈ block X 8)
    (hnj : m * |pos X n - node m j| < Q) (hyj : m * |pos X y - node m j| < Q) :
    |(n:ℝ) - y| ≤ 16*Q^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast block_pos hX hn
  have hy' : (0:ℝ) < y := by exact_mod_cast block_pos hX hy
  have hnm := ((mem_block (by positivity)).mp hn).2
  have hym := ((mem_block (by positivity)).mp hy).2
  have hlog : m * |Real.log n - Real.log y| ≤ 2*Q := by
    rw [show Real.log n - Real.log y = (pos X n - node m j) - (pos X y - node m j)
      by unfold pos; ring]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg m)).trans ?_
    linarith
  refine (abs_sub_le_log hn' hy' hnm hym).trans ?_
  calc
    _ ≤ 8 * (m * Q) * |Real.log n - Real.log y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (abs_nonneg _)
    _ ≤ 16*Q^2 := by linarith only [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ Q)]

/-- Label each grid node by the value of the test at any incident integer. -/
theorem Windows.labels (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hm : X ≤ m*Q) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ v : ℕ → ℂ, (∀ j ∈ range m, ‖v j‖ ≤ 1) ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q →
        ‖test A B c n - smooth m v (pos X n)‖ ≤ 67108864 / Q := by
  classical
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have H (j : ℕ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q → m * |pos X n - node m j| < Q →
      w = test A B c n := by
    by_cases he : ∃ y ∈ block X 8, m * |pos X y - node m j| < Q
    · obtain ⟨y,hy,hj⟩ := he
      refine ⟨test A B c y, h.norm_test hc _, fun n hn he hnj => ?_⟩
      exact (h.stable c he (common_node hX hQ hm hn hy hnj hj)).symm
    exact ⟨0, by simp, fun n hn _ hnj => (he ⟨n, hn, hnj⟩).elim⟩
  let v := fun j => (H j).choose
  have hv : ∀ j ∈ range m, ‖v j‖ ≤ 1 := fun j _ => (H j).choose_spec.1
  refine ⟨v, hv, fun n hn he => ?_⟩
  exact smooth_close hp hQ (pos_bound hX hn) hv (h.norm_test hc _)
    (fun j _ => (H j).choose_spec.2 n hn he)

theorem sq_error (hX : 0 < X) (hQ : 1 ≤ Q) (hs : A.card * Q^5 ≤ X)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 2)
    (he : ∀ n ∈ block X 8, n ∉ edges A B Q → ‖g n‖ ≤ 67108864 / Q) :
    ∑ n ∈ block X 8, ‖g n‖^2 ≤ 10^18 * X / Q^2 := by
  have hq : 0 < Q := by linarith
  let E := edges A B Q
  calc
    _ ≤ ∑ n ∈ block X 8, ((67108864 / Q)^2 + if n ∈ E then 4 else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · exact (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2).trans (by linarith [sq_nonneg (67108864 / Q)])
      · rename_i h'
        rw [add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (he n hn h') 2
    _ ≤ (8*X) * (67108864 / Q)^2 + (66 * X / Q^3) * 4 := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hs' : ((block X 8).filter (fun n => n ∈ E)) ⊆ E :=
        fun _ h => (mem_filter.mp h).2
      exact add_le_add (mul_le_mul_of_nonneg_right (block_size hX _ (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs')).trans
          (edges_size hQ hs)) (by norm_num))
    _ ≤ _ := by
      field_simp
      linarith

/-- From a weighted spectral estimate to maximal interval sums. -/
theorem Windows.localize (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hs : A.card * Q^5 ≤ X) (hm : X ≤ m*Q) (a : ℕ → ℂ) {U E : ℝ}
    (hU : 0 ≤ U) (hE : 0 ≤ E)
    (ha : ∑ n ∈ block X 8, ‖a n‖^2 ≤ X*U^2)
    (hd : ∑ z ∈ grid m, ‖series (block X 8) a (pos X) (time z)‖^2 ≤ m*E^2) :
    (∑ i ∈ A, ‖∑ n ∈ B i, a n‖) ≤ E + 10^9 * X * U / Q := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have hq : 0 < Q := by linarith
  obtain ⟨c,hc,he⟩ := h.choose_test hX a
  obtain ⟨v,hv,hv'⟩ := h.labels hX hQ hm hc
  let g := fun n => test A B c n - smooth m v (pos X n)
  have hg (n : ℕ) : ‖g n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h.norm_test hc n, smooth_norm m hv (pos X n)]
  have hv'' := sq_error hX hQ hs hg hv'
  have he' : ‖∑ n ∈ block X 8, a n * g n‖ ≤ 10^9 * X * U / Q := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (norm_sum_product_sq_le _ a g).trans
      ((mul_le_mul ha hv'' (by positivity) (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  rw [← he, show (∑ n ∈ block X 8, a n * test A B c n) =
      (∑ n ∈ block X 8, a n * smooth m v (pos X n)) +
      ∑ n ∈ block X 8, a n * g n by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by unfold g; ring]
  exact (norm_add_le _ _).trans (add_le_add (adjoint_bound hp _ a _ hv hE hd) he')

end Chowla.Mellin
end

-- Chowla.Mellin.Energy
/-! # Weighted Mellin mean squares on the finite grid -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Complex (norm_conj)

theorem shifted_grid_tail (m : ℕ) (τ : ℝ) :
    ∑ z ∈ grid m, tailWeight (τ + time z) ≤ 131072 * (m : ℝ) := by
  rw [grid, sum_product]
  calc
    _ ≤ ∑ _k ∈ range m, (131072 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ l ∈ range m, 16384 * tailWeight ((128*τ + k) - l) := by
          refine sum_le_sum fun l _ => ?_
          have he : τ + time (k,l) = ((128*τ + k) - l) / 128 := by rw [time]; ring
          rw [he]
          unfold tailWeight
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), ← mul_div_assoc, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg (128*τ + k - l)]
        _ ≤ 131072 := by
          rw [← mul_sum]
          linarith [(range_localBound m).sum_tail (128*τ + k)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem nat_localBound (S : Finset ℕ) : LocalBound S (fun n => (n:ℝ)) 2 := by
  intro a
  let m := S.sup id + 1
  have hs : S ⊆ range m :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    (range_localBound m a)

theorem weighted_energy (S : Finset ℕ) (w : ℕ → ℂ) {Y : ℝ} {m : ℕ}
    (hY : 0 < Y) (hm : Y ≤ (m:ℝ))
    (hS : ∀ n ∈ S, Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y) :
    ∑ z ∈ grid m, ‖series S w (fun i => Real.log i) (time z)‖^2 ≤
      10^9 * (m:ℝ)^2 * ∑ n ∈ S, ‖w n‖^2 := by
  let c := (5121 * (m:ℝ))^2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let F := fun i j : ℕ => ‖w i‖^2 * (c * tailWeight ((i:ℝ)-j))
  have hF : (∑ i ∈ S, ∑ j ∈ S, F i j) ≤ 10^9 * (m:ℝ)^2 * ∑ n ∈ S, ‖w n‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [F]
    rw [← mul_sum, ← mul_sum, mul_comm _ (‖w i‖^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((nat_localBound S).sum_tail (i:ℝ)) hc).trans ?_
    dsimp only [c]
    nlinarith [sq_nonneg (m:ℝ)]
  let f := fun i : ℕ => Real.log i
  have heq : (∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2) =
      ‖∑ z ∈ grid m, series S w f (time z) * conj (series S w f (time z))‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq, grid_series]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i)/2 := by
      refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_mul, norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      refine (mul_le_mul_of_nonneg_left (kernel_decay_on_scale hY hm (hS i hi) (hS j hj))
        (by positivity : (0:ℝ) ≤ ‖w i‖ * ‖w j‖)).trans ?_
      have htail : tailWeight ((j:ℝ)-i) = tailWeight ((i:ℝ)-j) := by
        rw [tailWeight, tailWeight, abs_sub_comm]
      dsimp only [F]
      rw [htail]
      have hw : ‖w i‖ * ‖w j‖ ≤ (‖w i‖^2 + ‖w j‖^2) / 2 := by
        nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
      refine (mul_le_mul_of_nonneg_right hw (mul_nonneg hc (tailWeight_nonneg _))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => F j i)]
      linarith only [hF]

end Chowla.Mellin
end

-- Chowla.Mellin.GridEstimate
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.Mellin

variable {m : ℕ} {Y U Q : ℝ}

theorem row_bound (hQ : 0 < Q) (hU : 1 ≤ U) (hY : 0 < Y)
    (b a : ℕ × ℕ → ℝ) (τ : ℝ)
    (ha : ∀ z ∈ grid m, 0 ≤ a z)
    (hp : ∀ z ∈ grid m, a z ≤ 10^7 * Q * (1/(1+|τ + time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, (b z)^2 ≤ (8*Y/U^4)^2)
    (he : ∑ z ∈ grid m, (b z)^2 ≤ 10^10 * (m:ℝ) * Y^2 * U^2) :
    ∑ z ∈ grid m, (b z)^2 * (a z)^2 ≤ 10^25 * Q^2 * (m:ℝ) * Y^2 / U^6 := by
  have hu := zero_lt_one.trans_le hU
  calc
    _ ≤ ∑ z ∈ grid m, (10^7 * Q)^2 * 2 *
        ((8*Y/U^4)^2 * tailWeight (τ + time z) + (b z)^2 / U^8) := by
      refine sum_le_sum fun z hz => ?_
      have hh := pow_le_pow_left₀ (ha _ hz) (hp _ hz) 2
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
      let A := 1/(1+|τ + time z|)
      have hz' : A^2 = tailWeight (τ + time z) := by
        simp only [A, tailWeight, div_pow, one_pow]
      rw [mul_pow, ← hz']
      have hg : (A + 1/U^4)^2 ≤ 2*(A^2 + (1/U^4)^2) := by
        nlinarith [sq_nonneg (A - 1/U^4)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
        (sq_nonneg _)).trans ?_
      rw [show ((1:ℝ) / U^4)^2 = 1/U^8 by ring]
      have h₁ := mul_le_mul_of_nonneg_right (hl _ hz) (sq_nonneg A)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left h₁
        ((b z)^2 / U^8)) (by positivity : 0 ≤ (10^7*Q)^2 * 2))
      exact le_of_eq (by ring)
    _ ≤ (10^7*Q)^2 * 2 * ((8*Y/U^4)^2 * (131072*m) +
          (10^10 * (m:ℝ) * Y^2 * U^2) / U^8) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (shifted_grid_tail m τ) (sq_nonneg _))
        (div_le_div_of_nonneg_right he (by positivity))) (by positivity)
    _ ≤ _ := by
      field_simp
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hU (n:=2))
        (Nat.cast_nonneg (α := ℝ) m)
      linarith [Nat.cast_nonneg (α := ℝ) m]

theorem grid_estimate {β : Type*} {T : Finset β} {r : ℝ}
    (hQ : 0 < Q) (hU : 1 ≤ U) (hY : 0 < Y) (hm : (m:ℝ) ≤ 2*Y)
    (hr : 0 ≤ r) (hcard : r * T.card ≤ 2*Q)
    (f : β → ℂ) (e : ℕ × ℕ → β → ℂ) (b : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ T, ‖f p‖ ≤ 1)
    (hp : ∀ i ∈ grid m, ∀ z ∈ grid m, r * ‖waveKernel T e i z‖ ≤
      10^7 * Q * (1/(1+|-time i + time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, (b z)^2 ≤ (8*Y/U^4)^2)
    (he : ∑ z ∈ grid m, (b z)^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2)) :
    ∑ i ∈ grid m, (r * ‖∑ p ∈ T, f p * e i p‖ * b i)^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
  have hu := zero_lt_one.trans_le hU
  have he' : ∑ z ∈ grid m, (b z)^2 ≤ 10^10 * (m:ℝ) * Y^2 * U^2 := by
    refine he.trans ?_
    have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ m * (Y*U^2))
    linarith [show (0:ℝ) ≤ m*Y^2*U^2 by positivity]
  have hsum : (∑ i ∈ grid m, (b i)^2 *
        ∑ z ∈ grid m, (b z)^2 * (r * ‖waveKernel T e i z‖)^2) ≤
      (10^10 * (m:ℝ) * Y^2 * U^2) * (10^25 * Q^2 * (m:ℝ) * Y^2 / U^6) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (row_bound hQ hU hY b (fun z => r * ‖waveKernel T e i z‖) (-time i)
        (fun _ _ => by positivity) (hp i hi) hl he') (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  refine (scaled_gram (grid m) T e f hf b r).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2)
    (by positivity)).trans ?_
  field_simp
  nlinarith [sq_nonneg (m:ℝ)]

end Chowla.Mellin
end

-- Chowla.Mellin.Factors
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open MarkedArithmetic Levels.Band

variable {Y Q P H X : ℝ} {S T : Finset ℕ} {q j : ℕ}

def shortMark (T : Finset ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  (mass T)⁻¹ * ∑ p ∈ T, if p ∣ n ∧ n / p ∈ block Y 4 then (1:ℝ) else 0

def coeff (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  signalAt n * χ n * (ν S j n:ℂ) * osc τ (Real.log n)

def extended (S T : Finset ℕ) (Y : ℝ) (j : ℕ)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  coeff S j χ τ n * (shortMark T Y n:ℂ)

def primeSum (T : Finset ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ p ∈ T, χ p * osc τ (Real.log p)

def rotatedSum (T : Finset ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ p ∈ T, rot p * χ p * osc τ (Real.log p)

def cofactor (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ n ∈ block Y 4, coeff S j χ τ n

omit σ₀ in
theorem nu_nonneg (S : Finset ℕ) (j n : ℕ) : 0 ≤ ν S j n := by
  have h : 0 ≤ mass S := sum_nonneg (fun _ _ => by positivity)
  refine mul_nonneg (by positivity : 0 ≤ (mass S)⁻¹ ^ j) ?_
  exact sum_nonneg (fun _ _ => by split <;> simp)

omit σ₀ in
theorem shortMark_bounds (T : Finset ℕ) (Y : ℝ) (n : ℕ) :
    0 ≤ shortMark T Y n ∧ shortMark T Y n ≤ mark T n := by
  have h : 0 ≤ mass T := sum_nonneg (fun _ _ => by positivity)
  refine ⟨mul_nonneg (inv_nonneg.mpr h) (sum_nonneg (fun _ _ => by split <;> simp)),
    mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (inv_nonneg.mpr h)⟩
  split_ifs <;> norm_num
  tauto

theorem coeff_bound (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (j : ℕ)
    (τ : ℝ) {n : ℕ} (_hn : 0 < n) : ‖coeff S j χ τ n‖ ≤ ν S j n := by
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_osc,
    mul_one, abs_of_nonneg (nu_nonneg _ _ _)]
  exact mul_le_of_le_one_left (nu_nonneg _ _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) (signalAt_bound _)).trans (χ.norm_le_one _))

theorem extended_bound (χ : DirichletCharacter ℂ q) (S T : Finset ℕ) (Y : ℝ)
    (j : ℕ) (τ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖extended S T Y j χ τ n‖ ≤ ν S j n * mark T n := by
  obtain ⟨hl,hu⟩ := shortMark_bounds T Y n
  rw [extended, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  exact mul_le_mul (coeff_bound χ S j τ hn) hu hl (nu_nonneg _ _ _)

theorem extended_eq (hT : BandBounds T P Q H) (hY : 0 < Y)
    (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {n : ℕ} (hn : Q*Y ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*(Q*Y)) :
    extended S T Y j χ τ n = tagged S T j n * χ n * (n:ℂ)^((τ:ℂ)*Complex.I) := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  have hn' : n ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp ((mul_pos hq hY).trans_le hn.1))
  have he : shortMark T Y n = mark T n := by
    unfold shortMark mark
    congr 1
    refine sum_congr rfl fun p hp => ?_
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd]
      refine ite_eq_left ⟨hd, ?_⟩
      have hpos : (0:ℝ) < p := Nat.cast_pos.mpr (hT.prime p hp).pos
      obtain ⟨hp₁,hp₂⟩ := hT.span p hp
      have he : (p:ℝ) * (↑(n/p):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
      rw [mem_block (by positivity)]
      constructor
      · apply le_of_mul_le_mul_left _ hpos
        rw [he]
        nlinarith [hn.1]
      apply le_of_mul_le_mul_left _ hpos
      rw [he]
      nlinarith [hn.2]
    simp [hd]
  rw [extended, he, tagged, coeff, osc_log_nat τ hn']
  ring
end Chowla.Mellin
end

-- Chowla.Mellin.Products
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open MarkedArithmetic Levels.Band

variable {Y Q P H D X : ℝ} {S T : Finset ℕ} {q j : ℕ}

omit σ₀ in
theorem nu_mul (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) (j n : ℕ) :
    ν S j (p*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) p := by
    refine Nat.Coprime.prod_left fun i _ => ?_
    apply (Nat.coprime_primes (hS.prime _ (v i).property) (hT.prime _ hp)).mpr
    exact fun he => disjoint_left.mp hd (v i).property (he.symm ▸ hp)
  simp only [hc.dvd_mul_left]

theorem coeff_mul (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) {n : ℕ} (hn : 0 < n)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    coeff S j χ s (p*n) = (rot p * χ p * osc s (Real.log p)) * coeff S j χ s n := by
  have hp' := (hT.prime _ hp).pos
  rw [coeff, act p hp, nu_mul hS hT hd hp, Nat.cast_mul, map_mul,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity), osc_add, coeff]
  ring

omit σ₀ in
theorem shortMark_sum (hT : BandBounds T P Q H) (hY : 0 < Y) (f : ℕ → ℂ) :
    (∑ n ∈ block (Q*Y) 8, f n * (shortMark T Y n:ℂ)) =
      ((mass T:ℂ))⁻¹ * ∑ p ∈ T, ∑ k ∈ block Y 4, f (p*k) := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  simp only [shortMark, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [mul_left_comm (f _ : ℂ) ((mass T:ℂ))⁻¹, ← mul_sum]
  congr 1
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  symm
  have hp' := (hT.prime p hp).pos
  refine sum_bij (fun k _ => p*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    refine mem_filter.mpr ⟨?_,dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left k hp']⟩
    obtain ⟨hl,hu⟩ := hT.span p hp
    obtain ⟨h1,h2⟩ := (mem_block (by positivity)).mp hk
    rw [mem_block (by positivity), Nat.cast_mul]
    exact ⟨by linarith [mul_le_mul hl h1 (by positivity) (by positivity)],
      by linarith [mul_le_mul hu.le h2 (by positivity) (by positivity)]⟩
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hp' he
  intro n hn
  obtain ⟨_,hd,hk⟩ := mem_filter.mp hn
  exact ⟨n/p,hk,Nat.mul_div_cancel' hd⟩

theorem shortMark_factor (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    (∑ n ∈ block (Q*Y) 8, extended S T Y j χ s n) =
      ((mass T:ℂ))⁻¹ * rotatedSum T χ s * cofactor S Y j χ s := by
  unfold extended
  rw [shortMark_sum hT hY, rotatedSum, cofactor, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [coeff_mul act hS hT hd hp (block_pos hY hn)]

theorem transform_factor (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (τ t : ℝ) :
    ‖series (block (Q*Y) 8) (extended S T Y j χ τ) (pos (Q*Y)) t‖ =
      (mass T)⁻¹ * ‖rotatedSum T χ (τ+t)‖ * ‖cofactor S Y j χ (τ+t)‖ := by
  have he : series (block (Q*Y) 8) (extended S T Y j χ τ) (pos (Q*Y)) t =
      osc t (128*Real.pi - Real.log (Q*Y)) *
      ∑ n ∈ block (Q*Y) 8, extended S T Y j χ (τ+t) n := by
    rw [series, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show pos (Q*Y) n = (128*Real.pi - Real.log (Q*Y)) + Real.log n by unfold pos; ring,
      osc_add]
    simp only [extended, coeff, osc_add_left]
    ring
  rw [he, shortMark_factor act hS hT hd hY, norm_mul, norm_osc, one_mul, norm_mul, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.mass_pos.le]

theorem coeff_series (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q)
    (τ t : ℝ) :
    cofactor S Y j χ (τ+t) =
      series (block Y 4) (coeff S j χ τ) (fun i => Real.log i) t := by
  simp only [cofactor, coeff, osc_add_left, series, mul_assoc]

end Chowla.Mellin
end

-- Chowla.Mellin.Prime
/-! # Prime polynomial estimate normalized by reciprocal mass -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin
open MarkedArithmetic Levels.Band PrimeTwist Filter

variable {S T : Finset ℕ} {P Q H X U : ℝ}

theorem card_bounds (hT : BandBounds T P Q H) :
    Q / H ≤ (T.card:ℝ) ∧ (mass T)⁻¹ * T.card ≤ 2*Q := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  have h := hT.mass_pos
  constructor
  · calc
      _ ≤ Q * mass T := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hT.mass hq.le
      _ ≤ ∑ _p ∈ T, (1:ℝ) := by
        rw [mass, mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hp' := (hT.prime p hp).pos
        rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
        exact (hT.span p hp).1
      _ = _ := by simp
  rw [inv_mul_le_iff₀ h]
  calc
    _ = ∑ _p ∈ T, (1:ℝ) := by simp
    _ ≤ mass T * (2*Q) := by
      rw [mass, sum_mul]
      refine sum_le_sum fun p hp => ?_
      have hp' := (hT.prime p hp).pos
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact (hT.span p hp).2.le

theorem card_power_bound (hT : BandBounds T P Q H) (hU : 0 < U)
    (hH : H ≤ U) (hQ : U^7 ≤ Q) :
    (T.card:ℝ)^((2:ℝ)/3) ≤ (T.card:ℝ) / U^2 := by
  have h₀ : 0 < H := zero_lt_one.trans_le hT.hpos
  have hc : U^6 ≤ (T.card:ℝ) := by
    refine le_trans ?_ (card_bounds hT).1
    rw [le_div_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ) ≤ U^6)).trans
      (by rw [← pow_succ]; exact hQ)
  have hc₃ : U^2 ≤ (T.card:ℝ)^((1:ℝ)/3) := by
    have he : (U^6)^((1:ℝ)/3) = U^2 := by
      rw [← Real.rpow_natCast_mul hU.le]
      norm_num
    exact he.ge.trans (Real.rpow_le_rpow (by positivity) hc (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc₃ (by positivity :
    (0:ℝ) ≤ (T.card:ℝ)^((2:ℝ)/3))).trans ?_
  have hc' : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hc
  rw [← Real.rpow_add hc', show (2:ℝ)/3 + 1/3 = 1 by norm_num, Real.rpow_one]

/-- Normalized prime polynomial estimate uniformly through polynomial heights. -/
theorem prime_bound (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ {P Q H U : ℝ}, BandBounds (dyadicPrimes Q) P Q H →
      0 < U → H ≤ U → U^7 ≤ Q → Real.log X ^ 44 ≤ Q → Q ≤ X →
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X^C → ∀ (χ : DirichletCharacter ℂ q) (s : ℝ),
        |s| ≤ X^C → (mass (dyadicPrimes Q))⁻¹ * ‖primeSum (dyadicPrimes Q) χ s‖ ≤
          10^7 * Q * (1 / (1 + |s|) + 1 / U^2) := by
  filter_upwards [eventually_norm_twisted_prime_expansion hGRH C hC] with X hX
  intro P Q H U hT hU hH hQ hL hQ' q _ hq χ s hs
  let T := dyadicPrimes Q
  have hm : 0 < mass T := hT.mass_pos
  have hx : 0 < Q := by linarith [hT.ple,hT.ppos]
  have he : primeSum T χ s = ∑ p ∈ T, χ p * (p:ℂ)^((s:ℂ)*Complex.I) := by
    refine sum_congr rfl fun p hp => ?_
    rw [osc_log_nat s (hT.prime p hp).ne_zero]
  have hp : ‖primeSum T χ s‖ ≤
      (T.card:ℝ) * (96 / (1 + |s|) + 576000 / U^2) := by
    rw [he, mul_add]
    refine (hX Q hL hQ' q hq χ s hs).trans (add_le_add ?_ ?_)
    · split
      · exact le_of_eq (by dsimp only [T]; ring)
      positivity
    refine (mul_le_mul_of_nonneg_left (card_power_bound hT hU hH hQ)
      (by norm_num : (0:ℝ) ≤ 576000)).trans ?_
    exact le_of_eq (by dsimp only [T]; ring)
  refine (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hm.le)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (card_bounds hT).2 (by positivity :
      (0:ℝ) ≤ 96 / (1 + |s|) + 576000 / U^2)).trans ?_
  field_simp
  nlinarith [abs_nonneg s, sq_nonneg U]

end Chowla.Mellin
end

-- Chowla.Mellin.Finite
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Levels.Band MarkedArithmetic

variable {S T : Finset ℕ} {P D H Q Y U τ : ℝ} {q j m : ℕ} {ι : Type*}

theorem cofactor_energy (hY : 0 < Y) (hm : Y ≤ (m:ℝ)) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2) :
    ∑ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2) := by
  have hs (n : ℕ) (hn : n ∈ block Y 4) : Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y := by
    obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
    constructor <;> linarith
  simp_rw [coeff_series]
  refine (weighted_energy _ _ hY hm hs).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ hmom) (by positivity))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (coeff_bound χ S j τ
    (block_pos hY hi)) _

theorem windowed_character (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 1 ≤ Y) (hU : 1 ≤ U) (hQ : U^2 ≤ Q)
    (hm : Y ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*Y)
    (χ : DirichletCharacter ℂ q)
    (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2)
    (hw : ∑ n ∈ block (Q*Y) 8, (ν S j n * mark T n)^2 ≤ (Q*Y)*U^2)
    (hp : ∀ i ∈ grid m, ∀ z ∈ grid m,
      (mass T)⁻¹ * ‖primeSum T (1 : DirichletCharacter ℂ 1) (time i - time z)‖ ≤
      10^7 * Q * (1/(1+|time i - time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖ ≤ 8*Y/U^4)
    {A : Finset ι} {B : ι → Finset ℕ}
    (win : Windows A B (Q*Y)) (hs : A.card * Q^5 ≤ Q*Y) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
      (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ (Q*Y)*(10^20/U) := by
  have hq := hT.ppos.trans hT.ple
  have hq' := zero_lt_one.trans_le hq
  have hy := zero_lt_one.trans_le hY
  have hu := zero_lt_one.trans_le hU
  let a := extended S T Y j χ τ
  have ha : ∑ n ∈ block (Q*Y) 8, ‖a n‖^2 ≤ Q*Y*U^2 := by
    refine le_trans (sum_le_sum fun n hn => ?_) hw
    exact pow_le_pow_left₀ (norm_nonneg _) (extended_bound χ S T Y j τ
      (block_pos (mul_pos hq' hy) hn)) 2
  have he : ∑ z ∈ grid m, ‖series (block (Q*Y) 8) a (pos (Q*Y)) (time z)‖^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
    dsimp only [a]
    simp_rw [transform_factor act hS hT hd hy]
    let e (z : ℕ × ℕ) (p : ℕ) := osc (τ + time z) (Real.log p)
    refine grid_estimate hq' hU hy hm' (inv_nonneg.mpr hT.mass_pos.le)
      (card_bounds hT).2 (fun p => rot p * χ p) e
      (fun z => ‖cofactor S Y j χ (τ + time z)‖) ?_ ?_
      (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hl z hz) 2)
      (cofactor_energy hy hm χ τ hmom)
    · intro p _
      rw [norm_mul,norm_rot,one_mul]
      exact χ.norm_le_one _
    intro i hi z hz
    have hker : waveKernel T e i z =
        primeSum T (1 : DirichletCharacter ℂ 1) (time i - time z) := by
      refine sum_congr rfl fun p _ => ?_
      dsimp only [e]
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ← osc_sub_left, add_sub_add_left_eq_sub]
    rw [hker, neg_add_eq_sub, abs_sub_comm]
    exact hp i hi z hz
  have hx : Q*Y ≤ m*Q := by rw [mul_comm Q]; exact mul_le_mul_of_nonneg_right hm hq'.le
  refine le_trans ?_ ((win.localize (by positivity) hq hs hx a hu.le (by positivity :
    0 ≤ 10^16 * (Q*Y)/U) ha he).trans ?_)
  · apply le_of_eq
    exact sum_congr rfl fun i hi => congrArg norm
      (sum_congr rfl fun n hn => (extended_eq hT hy S j χ τ (win.bounds i hi n hn)).symm)
  field_simp
  linarith

end Chowla.Mellin
end
