import Mathlib
import Conjectures.Erdos.P436.A03Cells
import Conjectures.Erdos.P436.Lattice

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

-- AffineElliott.MaximalBlocks
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def BlockNear (C : ℝ) (x a m : ℕ) :=
  ∃ y ∈ Ico a (a+m), |(x:ℝ)-y| ≤ C*m

def AdmissibleBlock (I : Finset ℕ) (H : ℕ) (C : ℝ) (x a m : ℕ) :=
  0 < m ∧ H ≤ m ∧ Ico a (a+m) ⊆ I ∧ BlockNear C x a m

def blockBand (C : ℝ) (a m : ℕ) :=
  Ico (a - (⌈C⌉₊+2)*m) (a + (⌈C⌉₊+2)*m)

def bandFactor (C : ℝ) : ℝ := 2 * ((⌈C⌉₊:ℝ) + 2)

theorem bandFactor_pos (C : ℝ) : 0 < bandFactor C := by
  unfold bandFactor
  positivity

theorem blockBand_card (C : ℝ) (a m : ℕ) :
    ((blockBand C a m).card : ℝ) ≤ bandFactor C * m := by
  unfold blockBand bandFactor
  rw [Nat.card_Ico]
  have h : a + (⌈C⌉₊+2)*m - (a - (⌈C⌉₊+2)*m) ≤ 2 * ((⌈C⌉₊+2)*m) := by omega
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using
    (Nat.cast_le (α := ℝ)).mpr h

theorem blockBand_contains {C : ℝ} {a m b n x : ℕ}
    (h : BlockNear C x b n) (hn : n ≤ m)
    (hint : ∃ z ∈ Ico b (b+n), z ∈ Ico a (a+m)) : x ∈ blockBand C a m := by
  obtain ⟨y, hy, hxy⟩ := h
  obtain ⟨z, hz, hz'⟩ := hint
  rw [mem_Ico] at hy hz hz'
  have hl : |(x:ℝ)-y| ≤ (↑(⌈C⌉₊*m):ℝ) := by
    rw [Nat.cast_mul]
    exact hxy.trans (mul_le_mul (Nat.le_ceil _) (Nat.cast_le.mpr hn) (by positivity) (by positivity))
  have hx1 : y ≤ x+⌈C⌉₊*m := by
    exact_mod_cast (show (y:ℝ) ≤ x+↑(⌈C⌉₊*m) by linarith [(abs_le.mp hl).1])
  have hx2 : x ≤ y+⌈C⌉₊*m := by
    exact_mod_cast (show (x:ℝ) ≤ y+↑(⌈C⌉₊*m) by linarith [(abs_le.mp hl).2])
  rw [blockBand, mem_Ico, add_mul, two_mul]
  omega

theorem nearby_weak_bound {C μ : ℝ} (hμ : 0 ≤ μ) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (I S : Finset ℕ)
    (hw : ∀ x ∈ S, ∃ a m, BlockNear C x a m ∧ Ico a (a+m) ⊆ I ∧
      μ*m ≤ ∑ t ∈ Ico a (a+m), p t) :
    μ * S.card ≤ bandFactor C * ∑ t ∈ I, p t := by
  induction S using Finset.strongInductionOn generalizing I with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · choose! a m ha using hw
      obtain ⟨x, hx, hmax⟩ := exists_max_image S m hS
      let J := Ico (a x) (a x+m x)
      let T := S ∩ blockBand C (a x) (m x)
      have hT : T ⊆ S := inter_subset_left
      have hxT : x ∈ T := by
        obtain ⟨y, hy, _⟩ := (ha x hx).1
        exact mem_inter.mpr ⟨hx, blockBand_contains (ha x hx).1 le_rfl ⟨y, hy, hy⟩⟩
      have hss : S \ T ⊂ S :=
        (ssubset_iff_of_subset sdiff_subset).mpr ⟨x, hx, fun h => (mem_sdiff.mp h).2 hxT⟩
      have hJ : J ⊆ I := (ha x hx).2.1
      have hrec : μ * (S \ T).card ≤ bandFactor C * ∑ t ∈ I \ J, p t := by
        apply ih _ hss
        intro y hy
        obtain ⟨hy, hyT⟩ := mem_sdiff.mp hy
        obtain ⟨hnear, hsub, hsum⟩ := ha y hy
        refine ⟨a y, m y, hnear, fun t ht => mem_sdiff.mpr ⟨hsub ht, ?_⟩, hsum⟩
        exact fun htJ => hyT (mem_inter.mpr ⟨hy,
          blockBand_contains hnear (hmax y hy) ⟨t, ht, htJ⟩⟩)
      have hmain : μ * T.card ≤ bandFactor C * ∑ t ∈ J, p t := by
        calc
          _ ≤ μ * (bandFactor C * m x) :=
            mul_le_mul_of_nonneg_left
              ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
                (blockBand_card C (a x) (m x))) hμ
          _ = bandFactor C * (μ * m x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ha x hx).2.2 (bandFactor_pos _).le
      have h := add_le_add hrec hmain
      rw [← mul_add, ← mul_add, ← Nat.cast_add, card_sdiff_add_card_eq_card hT, sum_sdiff hJ] at h
      exact h
    · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (bandFactor_pos _).le (sum_nonneg fun t _ => hp t)

def localValues (I : Finset ℕ) (H : ℕ) (C : ℝ) (F : ℕ → ℕ → ℝ) (x : ℕ) : Set ℝ :=
  insert 0 {r | ∃ a m, AdmissibleBlock I H C x a m ∧ F a m = r}

def localSup (I : Finset ℕ) (H : ℕ) (C : ℝ) (F : ℕ → ℕ → ℝ) (x : ℕ) :=
  sSup (localValues I H C F x)

variable {I : Finset ℕ} {H : ℕ} {C : ℝ} {F : ℕ → ℕ → ℝ} {x : ℕ}

theorem zero_mem_localValues : 0 ∈ localValues I H C F x := Set.mem_insert _ _

theorem localValues_le {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L) :
    ∀ r ∈ localValues I H C F x, r ≤ L := by
  rintro r (rfl | ⟨a,m,hm,rfl⟩)
  · exact hL
  · exact h a m hm

theorem localSup_le {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L) :
    localSup I H C F x ≤ L :=
  csSup_le ⟨0, zero_mem_localValues⟩ (localValues_le hL h)

theorem localSup_nonneg {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L) :
    0 ≤ localSup I H C F x :=
  le_csSup ⟨L, fun _ hr => localValues_le hL h _ hr⟩ zero_mem_localValues

theorem localSup_ge {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L)
    {a m : ℕ} (ha : AdmissibleBlock I H C x a m) : F a m ≤ localSup I H C F x :=
  le_csSup ⟨L, fun _ hr => localValues_le hL h _ hr⟩
    (Set.mem_insert_of_mem _ ⟨a,m,ha,rfl⟩)

theorem localSup_witness {δ : ℝ} (hδ : 0 ≤ δ) (h : δ < localSup I H C F x) :
    ∃ a m, AdmissibleBlock I H C x a m ∧ δ < F a m := by
  obtain ⟨r, hr, hx⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_localValues⟩ h
  rcases hr with rfl | ⟨a,m,ha,rfl⟩
  · exact (not_lt.mpr hδ hx).elim
  · exact ⟨a,m,ha,hx⟩

theorem localSup_sum_bound {δ L μ : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hμ : 0 < μ)
    (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (h : ∀ x ∈ I, ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L)
    (hbig : ∀ x ∈ I, ∀ a m, AdmissibleBlock I H C x a m → δ < F a m →
      μ*m ≤ ∑ t ∈ Ico a (a+m), p t) :
    (∑ x ∈ I, localSup I H C F x) ≤ I.card * δ + L * bandFactor C / μ * ∑ t ∈ I, p t := by
  let S := I.filter fun x => δ < localSup I H C F x
  have hS : S ⊆ I := filter_subset _ _
  have hweak : μ * S.card ≤ bandFactor C * ∑ t ∈ I, p t := by
    apply nearby_weak_bound hμ.le p hp
    intro x hx
    obtain ⟨hx, hhigh⟩ := mem_filter.mp hx
    obtain ⟨a,m,ha,hf⟩ := localSup_witness hδ hhigh
    exact ⟨a,m,ha.2.2.2,ha.2.2.1,hbig x hx a m ha hf⟩
  rw [← sum_sdiff hS]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ δ fun x hx => le_of_not_gt fun he =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he⟩)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hδ
  · refine (sum_le_card_nsmul _ _ L fun x hx => localSup_le hL (h x (hS hx))).trans ?_
    rw [nsmul_eq_mul, div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith [mul_le_mul_of_nonneg_left hweak hL]

end
end AffineElliott
end

-- AffineElliott.KernelTaylor
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {d k : ℕ} {u : ℝ}

def kernelCoeff : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | d+1, l+1 => kernelCoeff d (l+1) + kernelCoeff (d+1) l

theorem kernelCoeff_nonneg (d l : ℕ) : 0 ≤ kernelCoeff d l := by
  induction d generalizing l with
  | zero => cases l <;> simp [kernelCoeff]
  | succ d ih =>
    induction l with
    | zero => simp [kernelCoeff]
    | succ l h => rw [kernelCoeff]; exact add_nonneg (ih _) h

theorem kernelCoeff_ge (d l : ℕ) : 1 ≤ kernelCoeff (d+1) l := by
  induction l with
  | zero => simp [kernelCoeff]
  | succ l ih =>
    rw [kernelCoeff]
    exact ih.trans (le_add_of_nonneg_left (kernelCoeff_nonneg _ _))

def kernelTrunc (d k : ℕ) (u : ℝ) := ∑ l ∈ range k, kernelCoeff d l * (-u)^l

def invKernel (d : ℕ) (u : ℝ) := (1+u)⁻¹ ^ d

theorem invKernel_step (d : ℕ) (hu : |u| ≤ 1/2) :
    invKernel (d+1) u = invKernel d u + (-u)*invKernel (d+1) u := by
  have h : 1+u ≠ 0 := by linarith [(abs_le.mp hu).1]
  unfold invKernel
  rw [pow_succ]
  field_simp
  ring

theorem kernelTrunc_step (d k : ℕ) (u : ℝ) :
    kernelTrunc (d+1) (k+1) u = kernelTrunc d (k+1) u + (-u)*kernelTrunc (d+1) k u := by
  rw [kernelTrunc,kernelTrunc,kernelTrunc,sum_range_succ',sum_range_succ' (n:=k)
    (f:=fun l => kernelCoeff d l * (-u)^l)]
  simp only [kernelCoeff,add_mul,sum_add_distrib]
  rw [add_right_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [pow_succ]
  ring

theorem invKernel_norm (d : ℕ) (hu : |u| ≤ 1/2) : |invKernel d u| ≤ 2^d := by
  rw [invKernel,abs_pow,abs_inv]
  have h : 1/2 ≤ |1+u| := by linarith [(abs_le.mp hu).1,le_abs_self (1+u)]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [← one_div,div_le_iff₀ (by linarith : 0 < |1+u|)]; linarith) _

theorem inverse_power_taylor (d k : ℕ) (hu : |u| ≤ 1/2) :
    |invKernel d u - kernelTrunc d k u| ≤ 2^(d+k) * |u|^k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp [invKernel,kernelTrunc]
    | succ k =>
      rw [kernelTrunc,sum_range_succ']
      simp only [kernelCoeff,zero_mul,sum_const_zero,pow_zero,one_mul,zero_add,invKernel,
        sub_self,abs_zero]
      positivity
  | succ d ih =>
    induction k with
    | zero => simpa [kernelTrunc] using invKernel_norm (d+1) hu
    | succ k h =>
      rw [invKernel_step d hu,kernelTrunc_step,add_sub_add_comm,← mul_sub]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_neg]
      apply (add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left h (abs_nonneg _))).trans_eq
      rw [show d+(k+1)=d+1+k by omega,show d+1+(k+1)=(d+1+k)+1 by omega,
        pow_succ (2:ℝ),pow_succ |u|]
      ring

theorem kernelTaylor_fin (d k : ℕ) (hu : |u| ≤ 1/2) :
    |invKernel d u - ∑ l : Fin k, kernelCoeff d l.val * (-u)^l.val| ≤ 2^(d+k) * |u|^k := by
  simpa only [kernelTrunc,← Fin.sum_univ_eq_sum_range] using inverse_power_taylor d k hu

end
end AffineElliott
end

-- AffineElliott.ScaledTaylor
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {v t : Fin k → ℝ} {x X : ℝ}

def logCoeff (v t : Fin k → ℝ) (X : ℝ) (d : ℕ) (l : Fin k) :=
  (-1:ℝ)^l.val * kernelCoeff (d+1) l.val * (moment v t l / X^l.val)

def scaledKernel (v t : Fin k → ℝ) (d : ℕ) (x : ℝ) :=
  ∑ i, t i * invKernel (d+1) (v i/x)

def taylorCost (v : Fin k → ℝ) (d : ℕ) :=
  k*amplification v * 2^(d+1+k) * (shiftRadius v)^k

theorem taylorCost_nonneg (v : Fin k → ℝ) (d : ℕ) : 0 ≤ taylorCost v d := by
  have h := zero_le_one.trans (amplification_ge v)
  have u := zero_le_one.trans (shiftRadius_ge v)
  unfold taylorCost
  positivity

theorem logCoeff_abs (v t : Fin k → ℝ) (hx : 0 < X) (d : ℕ) (l : Fin k) :
    |logCoeff v t X d l| = kernelCoeff (d+1) l.val * (|moment v t l|/X^l.val) := by
  rw [logCoeff,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (kernelCoeff_nonneg _ _),abs_div,abs_pow,abs_of_pos hx]

theorem logCoeff_ge (v t : Fin k → ℝ) (hx : 0 < X) (d : ℕ) (l : Fin k) :
    |moment v t l|/X^l.val ≤ |logCoeff v t X d l| := by
  rw [logCoeff_abs v t hx]
  exact le_mul_of_one_le_left (by positivity) (kernelCoeff_ge d _)

theorem polynomial_collect (v t : Fin k → ℝ) (hx : 0 < X) (x : ℝ) (d : ℕ) :
    (∑ i, t i * ∑ l : Fin k, kernelCoeff (d+1) l.val * (-(v i/x))^l.val) =
      ∑ l, (X/x)^l.val * logCoeff v t X d l := by
  simp only [mul_sum,logCoeff,moment,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  rw [div_pow,← neg_div,div_pow,neg_eq_neg_one_mul (v i),mul_pow]
  have h : X^l.val ≠ 0 := by positivity
  field_simp

theorem scaled_taylor (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (t : Fin k → ℝ) (d : ℕ) :
    |scaledKernel v t d x - ∑ l, (X/x)^l.val * logCoeff v t X d l| ≤
      taylorCost v d * momentSize v t X / X := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hp := zero_lt_one.trans_le h₀
  have hR := zero_lt_one.trans_le (shiftRadius_ge v)
  have hB := momentSize_nonneg v t hp.le
  have hA := zero_lt_one.trans_le (amplification_ge v)
  rw [scaledKernel,← polynomial_collect _ _ hp,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ (amplification v * momentSize v t X * 2^(d+1+k) *
    shiftRadius v ^ k / X) ?_).trans_eq ?_
  · intro i _
    have hk : 0 < k := Fin.pos i
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul (sized_heights hv h₀ t i) (kernelTaylor_fin (d+1) k
      (shiftRadius_half hX hx i)) (abs_nonneg _) (by positivity)).trans
    have he : |v i/x| ≤ shiftRadius v / X := by
      rw [abs_div,abs_of_pos (hp.trans_le hx)]
      exact div_le_div₀ hR.le (shiftRadius_bound v i) hp hx
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) he k) (by positivity)) (by positivity)).trans_eq ?_
    rw [div_pow,show X^k = X^(k-1)*X by rw [← pow_succ,Nat.sub_add_cancel hk]]
    field_simp
  · rw [nsmul_eq_mul,card_univ,Fintype.card_fin,taylorCost]
    ring

def kernelCost (k d : ℕ) := ∑ l : Fin k, kernelCoeff (d+1) l.val

theorem polynomial_bound (v t : Fin k → ℝ) (hX : 0 < X) (hx : X ≤ x) (d : ℕ) :
    |∑ l, (X/x)^l.val * logCoeff v t X d l| ≤ kernelCost k d * momentSize v t X := by
  rw [kernelCost,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,abs_pow,logCoeff_abs v t hX]
  have he : |X/x| ≤ 1 := by rw [abs_of_pos (div_pos hX (hX.trans_le hx)),div_le_one (hX.trans_le hx)]; exact hx
  apply (mul_le_of_le_one_left (mul_nonneg (kernelCoeff_nonneg _ _) (by positivity))
    (pow_le_one₀ (abs_nonneg _) he)).trans
  exact mul_le_mul_of_nonneg_left (momentSize_bound _ _ hX _) (kernelCoeff_nonneg _ _)

end
end AffineElliott
end

-- AffineElliott.LogDerivatives
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {x X L U V : ℝ}
  {I : Finset ℕ}

def logMultiplier (d : ℕ) := (-1:ℝ)^d * d.factorial

def logSlope (v t : Fin k → ℝ) (d : ℕ) (x : ℝ) :=
  logMultiplier d * ∑ i, t i / (x+v i)^(d+1)

theorem logMultiplier_ge (d : ℕ) : 1 ≤ |logMultiplier d| := by
  simp only [logMultiplier,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast Nat.factorial_pos d

theorem logMultiplier_next (d : ℕ) :
    logMultiplier (d+1) = logMultiplier d * (-(d+1:ℝ)) := by
  rw [logMultiplier,logMultiplier,Nat.factorial_succ,pow_succ]
  push_cast
  ring

theorem logPhase_deriv (ha : Forms a b) (t : Fin k → ℝ)
    (hp : ∀ i, 0 < x + beta a b i) :
    HasDerivAt (logPhase a b t) (logSlope (beta a b) t 0 x) x := by
  simp only [logSlope,logMultiplier,pow_zero,Nat.factorial_zero,Nat.cast_one,
    mul_one,one_mul,zero_add,pow_one]
  apply HasDerivAt.fun_sum
  intro i _
  have h : (0:ℝ) < a i := Nat.cast_pos.mpr (ha.2.1 i)
  have he : a i*x+(b i:ℝ) = a i*(x + beta a b i) := by
    rw [beta,mul_add,mul_div_cancel₀ _ h.ne']
  have hd : HasDerivAt (fun y => (a i:ℝ)*y + b i) (a i:ℝ) x := by
    simpa using (((hasDerivAt_id' x).const_mul (a i:ℝ)).add_const (b i:ℝ))
  have hn : a i*x+(b i:ℝ) ≠ 0 := he.symm ▸ (mul_pos h (hp i)).ne'
  have hh : t i / (x + beta a b i) = t i * (a i / (a i*x+(b i:ℝ))) := by
    rw [he]
    field_simp
  rw [hh]
  exact (hd.log hn).const_mul _

theorem logSlope_deriv (d : ℕ) (t : Fin k → ℝ) (hp : ∀ i, 0 < x+v i) :
    HasDerivAt (logSlope v t d) (logSlope v t (d+1) x) x := by
  rw [logSlope,logMultiplier_next,mul_assoc,mul_sum]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have h := hp i
  have he := (hasDerivAt_const x (t i)).fun_div
    (((hasDerivAt_id' x).add_const (v i)).fun_pow (d+1)) (pow_ne_zero _ h.ne')
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_mul,zero_sub,mul_one] at he
  convert he using 1
  rw [pow_succ _ (d+1),pow_succ _ d]
  field_simp

theorem scaled_identity (d : ℕ) (v t : Fin k → ℝ) (hx : 0 < x) :
    x^(d+1) * logSlope v t d x = logMultiplier d * scaledKernel v t d x := by
  rw [logSlope,mul_left_comm,scaledKernel,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [invKernel,show 1+v i/x = (x+v i)/x by field_simp,inv_div,div_pow]
  ring

theorem jet_of_derivatives {φ : ℝ → ℝ} (f : ℕ → ℝ → ℝ) (d : ℕ)
    (hf : Differentiates I φ (f 0)) (hg : ∀ i, Differentiates I (f i) (f (i+1)))
    (he : ∀ x, Cells I x → L ≤ |f d x| ∧ |f d x| ≤ U ∧ |f (d+1) x| ≤ V) :
    Jet I φ d L U V := by
  induction d generalizing φ f with
  | zero =>
    rw [Jet]
    exact ⟨_,_,hf,hg 0,fun x h => ⟨(hg 1 x h).continuousAt,he x h⟩⟩
  | succ d ih =>
    rw [Jet]
    exact ⟨_,hf,ih (fun i => f (i+1)) (hg 0) (fun i => hg _) he⟩

theorem logPhase_jet (ha : Forms a b) (hi : InScale X I)
    (hX : 2*shiftRadius (beta a b) ≤ X) (t : Fin k → ℝ) (d : ℕ)
    (he : ∀ x, Cells I x → L ≤ |logSlope (beta a b) t d x| ∧
      |logSlope (beta a b) t d x| ≤ U ∧ |logSlope (beta a b) t (d+1) x| ≤ V) :
    Jet I (logPhase a b t) d L U V := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hp (x) (hx : Cells I x) := translate_pos hX (hx.bounds hi h₀).1
  exact jet_of_derivatives (logSlope (beta a b) t) d (fun x h => logPhase_deriv ha t (hp x h))
    (fun i x h => logSlope_deriv _ _ (hp x h)) he

end
end AffineElliott
end

-- AffineElliott.SlopeBounds
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {v t : Fin k → ℝ} {x X R : ℝ}

def slopeCost (v : Fin k → ℝ) (d : ℕ) :=
  |logMultiplier d| * (kernelCost k d + taylorCost v d)

theorem slopeCost_nonneg (v : Fin k → ℝ) (d : ℕ) : 0 ≤ slopeCost v d :=
  mul_nonneg (abs_nonneg _) (add_nonneg (sum_nonneg fun _ _ => kernelCoeff_nonneg _ _)
    (taylorCost_nonneg _ _))

theorem scaledKernel_upper (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (t : Fin k → ℝ) (d : ℕ) :
    |scaledKernel v t d x| ≤ (kernelCost k d + taylorCost v d) * momentSize v t X := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hp := zero_lt_one.trans_le h₀
  have h := scaled_taylor hv hX hx t d
  have he := h.trans (div_le_self (mul_nonneg (taylorCost_nonneg _ _) (momentSize_nonneg _ _ hp.le)) h₀)
  rw [add_comm,add_mul]
  have hg := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith only [hg,polynomial_bound v t hp hx d]

theorem slope_upper (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (t : Fin k → ℝ) (d : ℕ) :
    |logSlope v t d x| ≤ slopeCost v d * momentSize v t X / X^(d+1) := by
  have hp : 0 < X := by linarith [shiftRadius_ge v]
  have hp' := hp.trans_le hx
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hx _) (abs_nonneg _)).trans
  rw [← abs_of_pos (pow_pos hp' (d+1)),← abs_mul,scaled_identity _ _ _ hp',abs_mul,
    slopeCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaledKernel_upper hv hX hx _ _) (abs_nonneg _)

theorem slope_small (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (hu : x ≤ 3*X) (hr : 0 < R) (hr' : R ≤ X) (d : ℕ)
    (h : |logSlope v t d x| ≤ momentSize v t X / (X^(d+1)*R)) :
    |∑ l, (X/x)^l.val * logCoeff v t X d l| ≤
      (3^(d+1)+taylorCost v d) * (momentSize v t X / R) := by
  have hp := hr.trans_le hr'
  have hp' := hp.trans_le hx
  have hb := momentSize_nonneg v t hp.le
  have hl : |scaledKernel v t d x| ≤ 3^(d+1)*(momentSize v t X/R) := by
    apply (le_mul_of_one_le_left (abs_nonneg _) (logMultiplier_ge d)).trans
    rw [← abs_mul,← scaled_identity _ _ _ hp',abs_mul,abs_of_pos (pow_pos hp' _)]
    refine (mul_le_mul (pow_le_pow_left₀ hp'.le hu _) h (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
  have he := scaled_taylor hv hX hx t d
  have he' := he.trans (div_le_div_of_nonneg_left (mul_nonneg (taylorCost_nonneg _ _) hb) hr hr')
  rw [abs_sub_comm] at he'
  have hg := abs_sub_abs_le_abs_sub _ _ |>.trans he'
  rw [add_mul,← mul_div_assoc,← mul_div_assoc]
  rw [← mul_div_assoc] at hl
  linarith only [hg,hl]

end
end AffineElliott
end

-- AffineElliott.SlopePacking
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {x X T : ℝ}
  {I J : Finset ℕ}

def lossPower (k : ℕ) := k*k+1

def packingCost (v : Fin k → ℝ) (d : ℕ) :=
  (k:ℝ)*(k*k.factorial)*(3^(d+1)+taylorCost v d)*9^(k*k)

def slopeFloor (X T B : ℝ) (k d : ℕ) := B/(X^(d+1)*T^(lossPower k))

def smallSlope (v t : Fin k → ℝ) (X T : ℝ) (d : ℕ) (x : ℝ) :=
  |logSlope v t d x| < slopeFloor X T (momentSize v t X) k d

theorem slope_packing (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hi : InScale X I) (hb : 0 < momentSize v t X) (ht : 1 ≤ T) (hR : T^(lossPower k) ≤ X)
    (d : ℕ) (hp : packingCost v d < T) :
    SparseCells I (smallSlope v t X T d) (X/T) k := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hx := zero_lt_one.trans_le h₀
  have ht' := zero_lt_one.trans_le ht
  intro x he hs
  have hu (i) := (he i).1.bounds hi h₀
  obtain ⟨h₁,h₂⟩ := inverse_points ht hx hu hs
  let B := momentSize v t X
  let E := (3^(d+1)+taylorCost v d) * (B / T^(lossPower k))
  have hE : 0 ≤ E := mul_nonneg (add_nonneg (by positivity) (taylorCost_nonneg _ _))
    (div_nonneg hb.le (by positivity))
  have hl := interpolate_bound (by linarith : 1 ≤ 9*T) h₁ h₂ hE
    (u:=logCoeff v t X d) (fun i => slope_small hv hX (hu i).1 (hu i).2
      (by positivity) hR d (le_of_lt (he i).2))
  have hm : B ≤ (packingCost v d/T)*B := by
    refine (sum_le_card_nsmul _ _ _ (fun l _ => (logCoeff_ge _ _ hx _ l).trans (hl l))).trans_eq ?_
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold E B packingCost lossPower
    rw [pow_succ T (k*k),mul_pow]
    field_simp
  exact (lt_irrefl B) (hm.trans_lt (mul_lt_of_lt_one_left hb ((div_lt_one ht').mpr hp)))

def slopeMajorant (v : Fin k → ℝ) (d : ℕ) := 1 + slopeCost v d + slopeCost v (d+1)

theorem slopeMajorant_ge (v : Fin k → ℝ) (d : ℕ) : 1 ≤ slopeMajorant v d := by
  unfold slopeMajorant
  linarith [slopeCost_nonneg v d,slopeCost_nonneg v (d+1)]

theorem regular_log (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (t : Fin k → ℝ) (T : ℝ) (d : ℕ)
    (he : ∀ x, Cells I x → ¬ smallSlope (beta a b) t X T d x) :
    let B := momentSize (beta a b) t X
    let C := slopeMajorant (beta a b) d
    Jet I (logPhase a b t) d (slopeFloor X T B k d) (C * B / X^(d+1)) (C * B / X^(d+2)) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx := zero_lt_one.trans_le h₀
  have hb := momentSize_nonneg (beta a b) t hx.le
  apply logPhase_jet ha hi hX
  intro x h
  have hh := slope_upper ha.2.2 hX (h.bounds hi h₀).1 t
  refine ⟨le_of_not_gt (he x h),(hh d).trans ?_,(hh (d+1)).trans ?_⟩
  · gcongr
    unfold slopeMajorant
    linarith [slopeCost_nonneg (beta a b) (d+1)]
  · gcongr
    unfold slopeMajorant
    linarith [slopeCost_nonneg (beta a b) d]

end
end AffineElliott
end

-- AffineElliott.LocalGowers
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open OAI.Erdos3
open scoped BigOperators

variable {B G : Type*} [Fintype B] [Nonempty B] [AddCommMonoid G]

def pairShift (v : B → G) (f : G → ℂ) (i j : B) (x : G) :=
  f (x + v i) * star (f (x + v j))

def pairedBox (v : ℕ → B → G) : ℕ → (G → ℂ) → G → ℂ
  | 0, f, x => f x
  | d + 1, f, x => 𝔼 i, 𝔼 j, pairedBox v d (pairShift (v d) f i j) x

omit [Nonempty B] in
theorem pairShift_avg (v : B → G) (f : G → ℂ) (x : G) :
    (𝔼 i, 𝔼 j, (pairShift v f i j x).re) = ‖𝔼 i, f (x + v i)‖ ^ 2 := by
  simp only [← expect_re, pairShift, ← Finset.mul_expect, expect_star, ← Finset.expect_mul]
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [Nonempty B] in
theorem pairedBox_nonneg (v : ℕ → B → G) (d : ℕ) (f : G → ℂ) (x : G) :
    0 ≤ (pairedBox v (d+1) f x).re := by
  induction d generalizing f with
  | zero =>
    simp only [pairedBox, expect_re, pairShift_avg]
    exact sq_nonneg _
  | succ d ih =>
    rw [pairedBox, expect_re]
    refine Finset.expect_nonneg fun i _ => ?_
    rw [expect_re]
    exact Finset.expect_nonneg fun j _ => ih _

omit [Fintype B] [Nonempty B] in
theorem pairShift_bound {L : ℝ} (v : B → G) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ L)
    (i j : B) (x : G) : ‖pairShift v f i j x‖ ≤ L*L := by
  rw [pairShift, norm_mul, norm_star]
  exact mul_le_mul (hf _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

theorem pairedBox_bound {L : ℝ} (v : ℕ → B → G) (d : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ L)
    (x : G) : ‖pairedBox v d f x‖ ≤ L^(2^d) := by
  induction d generalizing f L with
  | zero => simpa [pairedBox] using hf x
  | succ d ih =>
    rw [pairedBox, pow_succ', pow_mul, sq]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le univ_nonempty fun i _ => ?_)
    exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le univ_nonempty fun j _ =>
      ih (pairShift_bound _ hf i j))

omit [Nonempty B] in
theorem expect_pair_swap {H : Type*} [Fintype H] (F : B → B → H → ℝ) :
    (𝔼 h, 𝔼 i, 𝔼 j, F i j h) = 𝔼 i, 𝔼 j, 𝔼 h, F i j h := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun i _ => Finset.expect_comm _ _ _

variable {H : Type*} [AddCommGroup H] [Fintype H]

omit [Fintype B] [Nonempty B] [Fintype H] in
theorem pairShift_derivative (v : B → H) (f : H → ℂ) (i j : B) (h : H) :
    multiplicativeDerivative (pairShift v f i j) h =
    pairShift v (multiplicativeDerivative f h) i j := by
  funext x
  simp only [multiplicativeDerivative, pairShift, star_mul, star_star]
  rw [add_right_comm x h, add_right_comm x h]
  ring

theorem gowersMoment_pairShift (v : B → H) (d : ℕ) (f : H → ℂ) :
    (gowersMoment (d+1) f).re ≤ 𝔼 i, 𝔼 j, (gowersMoment d (pairShift v f i j)).re := by
  induction d generalizing f with
  | zero =>
    rw [gowersMoment_one]
    simp only [gowersMoment, expect_re]
    rw [← expect_pair_swap (fun i j x => (pairShift v f i j x).re)]
    simp_rw [pairShift_avg]
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h := norm_expect_sq_le_expect_norm_sq (fun x => 𝔼 i, f (x + v i))
    rw [Finset.expect_comm] at h
    have htr (i : B) : (𝔼 x, f (x + v i)) = 𝔼 x, f x :=
      Fintype.expect_equiv (Equiv.addRight (v i)) _ f (fun _ => rfl)
    simpa only [htr, Fintype.expect_const] using h
  | succ d ih =>
    rw [gowersMoment, expect_re]
    refine (Finset.expect_le_expect fun h _ => ih (multiplicativeDerivative f h)).trans_eq ?_
    rw [expect_pair_swap (fun i j h =>
      (gowersMoment d (pairShift v (multiplicativeDerivative f h) i j)).re)]
    simp only [← pairShift_derivative, expect_re, gowersMoment]

theorem gowersMoment_pairedBox (v : ℕ → B → H) (d : ℕ) (f : H → ℂ) :
    (gowersMoment d f).re ≤ 𝔼 x, (pairedBox v d f x).re := by
  induction d generalizing f with
  | zero => simp [gowersMoment, pairedBox]
  | succ d ih =>
    refine (gowersMoment_pairShift (v d) d f).trans ?_
    simp only [pairedBox, expect_re]
    rw [expect_pair_swap (fun i j x => (pairedBox v d (pairShift (v d) f i j) x).re)]
    exact Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ => ih _

omit [Nonempty B] in
theorem pairedBox_zero (v : ℕ → B → G) (s : ℕ) (x : G) :
    pairedBox v s (fun _ => 0) x = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h (i j : B) : pairShift (v s) (fun _ => 0) i j = fun _ => 0 := by
      funext y
      simp [pairShift]
    simp [pairedBox, h, ih]

def boxWidth (v : ℕ → B → ℕ) (s : ℕ) := ∑ d ∈ range s, univ.sup (v d)

omit [Nonempty B] in
theorem pairedBox_lift {N : ℕ} (v : ℕ → B → ℕ) (d : ℕ) (f : ℕ → ℂ)
    (g : ZMod N → ℂ) (y x : ℕ)
    (h : ∀ l ≤ boxWidth v d, g ((↑(x+l) : ZMod N)) = f (y+l)) :
    pairedBox (fun d i => (v d i : ZMod N)) d g x = pairedBox v d f y := by
  induction d generalizing f g with
  | zero => simpa [pairedBox] using h 0 (Nat.zero_le _)
  | succ d ih =>
    rw [pairedBox, pairedBox]
    refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ => ih _ _ ?_
    intro l hl
    have ht (k : B) : g (↑(x+l) + (v d k : ZMod N)) = f (y+l+v d k) := by
      rw [← Nat.cast_add, add_assoc, add_assoc, h]
      unfold boxWidth
      rw [sum_range_succ]
      exact add_le_add hl (Finset.le_sup (f := v d) (mem_univ k))
    simp only [pairShift, ht]

def blockGowers (s : ℕ) (f : ℕ → ℂ) (a m : ℕ) :=
  finiteSupportGowersNorm s (Ico (0:ℤ) m) (fun z => f (a+z.toNat))

theorem blockGowers_nonneg (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) :
    0 ≤ blockGowers (d+1) f a m := by
  have h := integerInterval_reflectsPairSums (3*m+1) 0 m (by omega)
  rw [blockGowers, finiteSupportGowersNorm_eq_restricted h]
  exact restrictedGowersNorm_nonneg _ _ _

theorem blockGowers_add (d : ℕ) (f g : ℕ → ℂ) (a m : ℕ) :
    blockGowers (d+1) (fun x => f x + g x) a m ≤
    blockGowers (d+1) f a m + blockGowers (d+1) g a m :=
  finiteSupportGowersNorm_add_of_embedding
    (integerInterval_reflectsPairSums (3*m+1) 0 m (by omega))
    d (fun z => f (a+z.toNat)) (fun z => g (a+z.toNat))

theorem blockGowers_le_one (d : ℕ) {f : ℕ → ℂ} (a m : ℕ)
    (hf : ∀ x ∈ Ico a (a+m), ‖f x‖ ≤ 1) : blockGowers (d+1) f a m ≤ 1 := by
  apply finiteSupportGowersNorm_le_one_of_embedding
    (integerInterval_reflectsPairSums (3*m+1) 0 m (by omega))
  intro z hz
  rw [mem_Ico] at hz
  exact hf _ (mem_Ico.mpr (by omega))

theorem blockGowers_le_two (d : ℕ) {f : ℕ → ℂ} (a m : ℕ)
    (hf : ∀ x ∈ Ico a (a+m), ‖f x‖ ≤ 2) : blockGowers (d+1) f a m ≤ 2 := by
  let g := fun x => f x / 2
  have hg : blockGowers (d+1) g a m ≤ 1 := by
    apply blockGowers_le_one
    intro x hx
    simp only [g, norm_div, Complex.norm_ofNat]
    linarith [hf x hx]
  have h := blockGowers_add d g g a m
  rw [show (fun x => g x + g x) = f by funext x; dsimp [g]; ring] at h
  linarith

def blockDensity (d : ℕ) : ℝ := 1 / ((d:ℝ)+2)^(d+2) * (1/3)^(d+2)

theorem blockDensity_pos (d : ℕ) : 0 < blockDensity d := by
  unfold blockDensity
  positivity

def cyclicBlock (f : ℕ → ℂ) (a m : ℕ) (x : ZMod (3*m)) :=
  if x.val < m then f (a+x.val) else 0

theorem cyclicBlock_cast {m : ℕ} (f : ℕ → ℂ) (a x : ℕ) (hx : x < 3*m) :
    cyclicBlock f a m x = if x < m then f (a+x) else 0 := by
  simp only [cyclicBlock, ZMod.val_natCast_of_lt hx]

theorem blockGowers_cyclic (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) [NeZero m] :
    blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) ≤
      (gowersMoment (d+1) (cyclicBlock f a m)).re := by
  have hm := NeZero.pos m
  let g := fun x : ZMod (3*m) => f (a+x.val)
  have h1 : (1:ℝ)/3 ≤ (m:ℝ)/↑(3*m) := by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : blockGowers (d+1) f a m ≤
      finiteSupportGowersNorm (d+1) (Ico (0:ℤ) (0+m)) (fun x => g x) := by
    rw [zero_add]
    apply le_of_eq
    apply finiteSupportGowersNorm_congr_on
    intro z hz
    rw [mem_Ico] at hz
    have hn : (z : ZMod (3*m)) = (z.toNat : ZMod (3*m)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz.1]
    simp only [g, hn, ZMod.val_natCast_of_lt (show z.toNat < 3*m by omega)]
  have h3 := cyclicInterval_gowersNorm_lower_pow (N := 3*m) 0 m d (by omega) g
    (by norm_num : (0:ℝ) ≤ 1/3) (blockGowers_nonneg d f a m) h1 h2
  have h4 : (fun x => g x * finiteIndicator (cyclicInterval ((0:ℤ) : ZMod (3*m)) m) x) =
      cyclicBlock f a m := by
    funext x
    have hi : x ∈ cyclicInterval (0 : ZMod (3*m)) m ↔ x.val < m := by
      simp only [cyclicInterval, mem_image, mem_range, zero_add]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rwa [ZMod.val_natCast_of_lt (show i < 3*m by omega)]
      · intro hx
        exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    simp [finiteIndicator, hi, cyclicBlock, g, mul_ite]
  rw [h4, gowersNorm_pow] at h3
  exact h3

theorem sum_except_right (N R : ℕ) (h p : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hh : ∀ x, h x ≤ L) (hp : ∀ x, 0 ≤ p x) (hok : ∀ x, x+R < N → h x ≤ p x) :
    (∑ x ∈ range N, h x) ≤ (∑ x ∈ range N, p x) + R*L := by
  let b := N-R
  have hb : b ≤ N := Nat.sub_le _ _
  have h1 : (∑ x ∈ range b, h x) ≤ ∑ x ∈ range N, p x := by
    refine (sum_le_sum fun x hx => hok x ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hb) fun x _ _ => hp x)
    have := mem_range.mp hx
    dsimp [b] at this
    omega
  have h2 : (∑ x ∈ Ico b N, h x) ≤ R*L := by
    refine (sum_le_card_nsmul _ _ L fun x _ => hh x).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by dsimp [b]; omega)) hL
  rw [← sum_range_add_sum_Ico h hb]
  exact add_le_add h1 h2

theorem sum_ZMod_cast {N : ℕ} [NeZero N] (F : ZMod N → ℝ) :
    (∑ x, F x) = ∑ x ∈ range N, F x := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h => ZMod.val_injective N h) ?_ (fun x _ => by rw [ZMod.natCast_zmod_val])
  exact fun n hn => ⟨n, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩

theorem blockGowers_pairedBox (v : ℕ → B → ℕ) (d : ℕ)
    {f : ℕ → ℂ} {L : ℝ} (hf : ∀ x, ‖f x‖ ≤ L) (a m : ℕ) (hm : 0 < m) :
    blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) * (m:ℝ) ≤
    (∑ t ∈ Ico a (a+m), (pairedBox v (d+1) f t).re) +
      2 * boxWidth v (d+1) * L^(2^(d+1)) := by
  have : NeZero m := ⟨hm.ne'⟩
  let R := boxWidth v (d+1)
  let g := cyclicBlock f a m
  let u : ℕ → B → ZMod (3*m) := fun d i => v d i
  let G := fun x => (pairedBox u (d+1) g x).re
  let P := fun x => (pairedBox v (d+1) f (a+x)).re
  have hL := (norm_nonneg _).trans (hf 0)
  have hg : ∀ x, ‖g x‖ ≤ L := by
    intro x
    dsimp [g, cyclicBlock]
    split
    · exact hf _
    · simpa using hL
  have hG (x) : G x ≤ L^(2^(d+1)) :=
    (Complex.re_le_norm _).trans (pairedBox_bound u _ hg x)
  have h1 : (∑ x ∈ range m, G x) ≤
      (∑ x ∈ range m, P x) + R*L^(2^(d+1)) := by
    refine sum_except_right m R (fun x => G x) P _ (by positivity)
      (fun _ => hG _) (fun _ => pairedBox_nonneg _ _ _ _) ?_
    intro x hx
    apply le_of_eq
    exact congrArg Complex.re (pairedBox_lift v _ f g (a+x) x fun l hl => by
      change l ≤ R at hl
      dsimp [g]
      rw [cyclicBlock_cast _ _ _ (by omega), ite_eq_left (by omega), add_assoc])
  have h2 : (∑ x ∈ range (2*m), G (↑(m+x))) ≤ R*L^(2^(d+1)) := by
    have h0 := sum_except_right (2*m) R (fun x => G ↑(m+x)) (fun _ => 0) _
      (pow_nonneg hL (2^(d+1))) (fun _ => hG _) (fun _ => le_rfl)
    simp only [sum_const_zero, zero_add] at h0
    refine h0 fun x hx => ?_
    have he := pairedBox_lift v (d+1) (fun _ => 0) g 0 (m+x) fun l hl => by
      change l ≤ R at hl
      dsimp [g]
      rw [cyclicBlock_cast _ _ _ (by omega), ite_eq_right (by omega)]
    rw [pairedBox_zero] at he
    exact le_of_eq (congrArg Complex.re he)
  have h3 : blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) ≤ 𝔼 x, G x :=
    (blockGowers_cyclic d f a m).trans (gowersMoment_pairedBox u _ _)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ (by positivity),
    sum_ZMod_cast, show range (3*m) = range (m+2*m) by congr 1; omega, sum_range_add] at h3
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h4 := add_le_add h1 h2
  refine (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ ↑(3*m) by exact_mod_cast (show m ≤ 3*m by omega))
      (mul_nonneg (blockDensity_pos d).le
        (pow_nonneg (blockGowers_nonneg d f a m) _))).trans ?_
  exact h3.trans (h4.trans_eq (by dsimp [P, R]; ring))

end
end AffineElliott
end

-- AffineElliott.WordFamily
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def WordNet (S : Finset (ℕ → ℂ)) (W : Set (ℕ → ℂ)) (h : ℕ) (η : ℝ) :=
  (∀ w ∈ S, ∀ j, ‖w j‖ ≤ 1) ∧
  ∀ w ∈ W, ∃ u ∈ S, ∀ j < h, ‖w j - u j‖ ≤ η

structure WordFamily where
  words : ℕ → Set (ℕ → ℂ)
  disk : ∀ h, ∀ w ∈ words h, ∀ j, ‖w j‖ ≤ 1
  clip : ∀ m, ∀ w ∈ words m, ∀ t h, t+h ≤ m →
    ∃ u ∈ words h, ∀ j < h, w (t+j) = u j
  entropy : ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c →
    ∀ᶠ h : ℕ in atTop, ∃ S : Finset (ℕ → ℂ),
      WordNet S (words h) h η ∧ (S.card:ℝ) ≤ exp (c*h)

def wordSum (f : ℕ → ℂ) (a m : ℕ) (w : ℕ → ℂ) :=
  ∑ j ∈ range m, w j * f (a+j)

def wordValues (W : WordFamily) (f : ℕ → ℂ) (a m : ℕ) : Set ℝ :=
  insert 0 {r | ∃ w ∈ W.words m, ‖wordSum f a m w‖ / m = r}

def blockWord (W : WordFamily) (f : ℕ → ℂ) (a m : ℕ) :=
  sSup (wordValues W f a m)

variable {f w : ℕ → ℂ} {W : WordFamily} {a m : ℕ}

theorem wordSum_bound (hf : ∀ x, ‖f x‖ ≤ 2) (hw : ∀ j, ‖w j‖ ≤ 1) (a m : ℕ) :
    ‖wordSum f a m w‖ ≤ 2*m := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 2 fun j _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hf _)
  · rw [card_range, nsmul_eq_mul, mul_comm]

theorem zero_mem_wordValues : 0 ∈ wordValues W f a m := Set.mem_insert _ _

theorem wordValues_le (hf : ∀ x, ‖f x‖ ≤ 2) : ∀ r ∈ wordValues W f a m, r ≤ 2 := by
  rintro r (rfl | ⟨u, hu, rfl⟩)
  · norm_num
  · by_cases hm : 0 < m
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (wordSum_bound hf (W.disk _ _ hu) _ _)
    · simp [Nat.eq_zero_of_not_pos hm]

theorem blockWord_bound (hf : ∀ x, ‖f x‖ ≤ 2) (W : WordFamily) (a m : ℕ) :
    blockWord W f a m ≤ 2 :=
  csSup_le ⟨0, zero_mem_wordValues⟩ (wordValues_le hf)

theorem blockWord_nonneg (hf : ∀ x, ‖f x‖ ≤ 2) (W : WordFamily) (a m : ℕ) :
    0 ≤ blockWord W f a m :=
  le_csSup ⟨2, fun _ hr => wordValues_le hf _ hr⟩ zero_mem_wordValues

theorem blockWord_ge (hf : ∀ x, ‖f x‖ ≤ 2) (hw : w ∈ W.words m) (a : ℕ) :
    ‖wordSum f a m w‖ / m ≤ blockWord W f a m :=
  le_csSup ⟨2, fun _ hr => wordValues_le hf _ hr⟩ (Set.mem_insert_of_mem _ ⟨w,hw,rfl⟩)

theorem blockWord_le {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u ∈ W.words m, ‖wordSum f a m u‖ / m ≤ L) : blockWord W f a m ≤ L := by
  refine csSup_le ⟨0, zero_mem_wordValues⟩ ?_
  rintro _ (rfl | ⟨u,hu,rfl⟩)
  · exact hL
  · exact h _ hu

theorem shift_range_bound {L : ℝ} (g : ℕ → ℂ) (hg : ∀ t, ‖g t‖ ≤ L) (m r : ℕ) :
    ‖(∑ t ∈ range m, g t) - ∑ t ∈ range m, g (t+r)‖ ≤ 2*r*L := by
  have h : (∑ t ∈ range m, g t) - (∑ t ∈ range m, g (t+r)) =
      (∑ t ∈ range r, g t) - ∑ t ∈ range r, g (m+t) := by
    rw [sub_eq_sub_iff_add_eq_add, ← sum_range_add]
    simp_rw [add_comm _ r]
    rw [← sum_range_add]
  have hsum (u : ℕ → ℂ) (hu : ∀ x, ‖u x‖ ≤ L) : ‖∑ t ∈ range r, u t‖ ≤ r*L :=
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ L fun x _ => hu x).trans_eq
      (by rw [card_range, nsmul_eq_mul]))
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add (hsum g hg)
    (hsum (fun x => g (m+x)) fun x => hg _)).trans_eq (by ring))

theorem sliding_windows {g : ℕ → ℂ} (hg : ∀ x, ‖g x‖ ≤ 2) (m h : ℕ) :
    (h:ℝ) * ‖∑ t ∈ range m, g t‖ ≤
      4*h*h + ∑ t ∈ range m, ‖∑ r ∈ range h, g (t+r)‖ := by
  have hdiff : ‖∑ r ∈ range h, ((∑ t ∈ range m, g t) - ∑ t ∈ range m, g (t+r))‖ ≤
      4*h*h := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((4:ℝ)*h) fun r hr => ?_).trans_eq ?_)
    · have hr' : (r:ℝ) < h := by exact_mod_cast mem_range.mp hr
      exact (shift_range_bound g hg m r).trans (by linarith)
    · rw [card_range, nsmul_eq_mul]; ring
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm] at hdiff
  have htot := (norm_le_norm_sub_add _ _).trans (add_le_add hdiff
    (norm_sum_le (range m) (fun t => ∑ r ∈ range h, g (t+r))))
  rwa [norm_mul, Complex.norm_natCast] at htot

theorem blockWord_windows (hf : ∀ x, ‖f x‖ ≤ 2) (W : WordFamily)
    (a m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    blockWord W f a m * m ≤ (∑ t ∈ Ico a (a+m), blockWord W f t h) + 6*h := by
  let p := fun t => blockWord W f (a+t) h
  have hp (t) := blockWord_nonneg hf W (a+t) h
  have hm' : (0:ℝ) < m := by positivity
  have hh' : (0:ℝ) < h := by positivity
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← le_div_iff₀ hm']
  apply blockWord_le (div_nonneg (add_nonneg (sum_nonneg fun t _ => hp t) (by positivity)) hm'.le)
  intro u hu
  let g := fun t => u t * f (a+t)
  have hg (t) : ‖g t‖ ≤ 2 := by
    dsimp [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.disk _ _ hu _)).trans (hf _)
  have he := sum_except_right m h (fun t => ‖∑ r ∈ range h, g (t+r)‖) (fun t => h*p t)
    (2*h) (by positivity) (fun t => (norm_sum_le _ _).trans
      ((sum_le_card_nsmul _ _ 2 fun _ _ => hg _).trans_eq
        (by rw [card_range, nsmul_eq_mul, mul_comm])))
    (fun t => mul_nonneg hh'.le (hp t))
  have hb : ∀ t, t+h < m → ‖∑ r ∈ range h, g (t+r)‖ ≤ h*p t := by
    intro t ht
    obtain ⟨b,hb,hu'⟩ := W.clip _ u hu t h ht.le
    have hw : (∑ r ∈ range h, g (t+r)) = wordSum f (a+t) h b := by
      refine sum_congr rfl fun r hr => ?_
      dsimp [g]
      rw [hu' r (mem_range.mp hr), add_assoc]
    rw [hw, mul_comm]
    exact (div_le_iff₀ hh').mp (blockWord_ge hf hb _)
  specialize he hb
  rw [← mul_sum] at he
  apply div_le_div_of_nonneg_right _ hm'.le
  apply le_of_mul_le_mul_left _ hh'
  change (h:ℝ) * ‖∑ t ∈ range m, g t‖ ≤ h * ((∑ t ∈ range m, p t) + 6*h)
  linarith [sliding_windows hg m h]

end
end AffineElliott
end

-- AffineElliott.Elliott
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem varying_real {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη k
  refine ⟨K+1,by linarith,fun A hA => ?_⟩
  have hp := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_nat_floor_atTop (α:=ℝ))
  filter_upwards [tendsto_nat_floor_atTop.eventually h,
    hp.eventually (eventually_ge_atTop (A*2^(k-1))),eventually_ge_atTop 1] with X hn hx hu f w hf hw hj
  let N := ⌊X⌋₊
  have hn1 : 1 ≤ N := Nat.le_floor (by simpa)
  have hw1 : (1:ℝ) ≤ N := by exact_mod_cast hn1
  have hx1 : X ≤ 2*N := by linarith [show X < N+1 by exact Nat.lt_floor_add_one X]
  have hy : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hA' : 0 ≤ A := by linarith
  by_contra! hlarge
  have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy hη.le) hlarge
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,ht,hc⟩ := hn f w hf hw hl j
  have hz : A*X^(k-1) ≤ (N:ℝ)^k := calc
    _ ≤ A*(2*N:ℝ)^(k-1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx1 _) hA'
    _ = A*2^(k-1)*(N:ℝ)^(k-1) := by rw [mul_pow,mul_assoc]
    _ ≤ (N:ℝ)*(N:ℝ)^(k-1) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel ha.1]
  obtain ⟨q,hq,hq',χ,_,hu⟩ := hc _ hz
  have h' := hj q hq (by linarith) χ t (ht.trans (mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) hy _) (by positivity) hA'))
  linarith

theorem corrected_ordinary {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_nat_floor_atTop.eventually (strong_bound ha hi (half_pos hε) j hs),
    eventually_gt_atTop 0] with X hn hx
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_lt_iff₀ hx]
  exact (hn _ _ (hf X) (hw X) (he X)).trans_lt
    ((mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (half_pos hε).le).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hx))

theorem corrected_log_uniform {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1)
    (j : Fin k) {g : ℕ → ℂ} (hs : Strong g) {ε : ℝ} (he : 0<ε) :
    ∃ B : ℝ, ∀ U V : ℝ, U ≤ V → B < mass ⌊U⌋₊ ⌊V⌋₊ →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ i, MultiplicativeDisk (f i)) →
        Weight M w → f j = g → ‖logMean (entry a b f w) U V‖ < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (strong_bound ha hi (half_pos he) j hs)
  refine ⟨(2+N)/(ε/2), fun U V huv hm f w hf hw hj => ?_⟩
  exact (large_mass (bounded_entry a b hf hw) huv (half_pos he)
    (fun n hn => hN n hn f w hf hw hj) hm).trans_eq (by ring)

theorem corrected_log {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop)
    (f : ι → Fin k → ℕ → ℂ) (w : ι → ℕ → ℂ)
    (hf : ∀ i j, MultiplicativeDisk (f i j)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) :
    Tendsto (fun i => logMean (entry a b (f i) (w i)) (U i) (V i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := corrected_log_uniform ha hi j hs hε
  filter_upwards [hm.eventually (eventually_gt_atTop B),huv] with i h1 h2
  rw [dist_zero_right]
  exact hB _ _ h2 h1 _ _ (hf i) (hw i) (hj i)

end
end AffineElliott
end
