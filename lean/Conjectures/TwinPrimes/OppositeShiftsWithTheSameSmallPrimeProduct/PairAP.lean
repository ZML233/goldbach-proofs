import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Residues
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Interface

open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def qBand (W : ℕ) (s : Bool) (lo hi : ℕ) :=
  ((Ioc lo hi).filter Nat.Prime).filter fun p => p % W = res W s

variable {lo hi M c d W : ℕ} {B Y : ℝ}

lemma ap_sub (hlo : lo ≤ hi) (hy : (hi:ℝ) ≤ Y) (hc : c < M)
    (hc' : c.Coprime M) (hd : d < M) (hd' : d.Coprime M)
    (w : ℕ → ℝ) (hB : 0 ≤ B)
    (hw : ∀ q, lo < q → q ≤ hi → 0 ≤ w q ∧ w q ≤ B)
    (hm : ∀ q, lo < q → q < hi → w q ≤ w (q+1)) :
    |(∑ q ∈ Ioc lo hi, if q.Prime ∧ Nat.mod q M = c then w q else 0) -
      ∑ q ∈ Ioc lo hi, if q.Prime ∧ Nat.mod q M = d then w q else 0| ≤
        8 * B * ChenCore.maxPrimeAPError Y M := by
  let g : ℕ → ℕ → ℝ := fun a q => if q.Prime ∧ Nat.mod q M = a then 1 else 0
  let f : ℕ → ℝ := fun q => g c q - g d q
  let E := ChenCore.maxPrimeAPError Y M
  have H (a : ℕ) (ha : a < M) (ha' : a.Coprime M) (t : ℕ) (ht : t ≤ hi) :
      |(∑ q ∈ Ioc 0 t, g a q) - ChenCore.li2 t / (M.totient:ℝ)| ≤ E := by
    unfold g
    rw [← primeAPCount_eq_sum]
    exact PrimeBV.abs_primeAPCount_sub_li2_le_max (Nat.cast_nonneg t)
      (le_trans (by exact_mod_cast ht) hy) ha ha'
  have G (t : ℕ) (ht : t ≤ hi) : |∑ q ∈ Ioc 0 t, f q| ≤ 2 * E := by
    unfold f
    rw [sum_sub_distrib]
    have h₁ := abs_le.mp (H c hc hc' t ht)
    have h₂ := abs_le.mp (H d hd hd' t ht)
    rw [abs_le]
    constructor <;> linarith
  have hD (t : ℕ) (hl : lo ≤ t) (ht : t ≤ hi) : |∑ q ∈ Ioc lo t, f q| ≤ 4 * E := by
    rw [sum_Ioc_sub f hl]
    exact (abs_sub _ _).trans (by linarith [G t ht,G lo hlo])
  have hsum : (∑ q ∈ Ioc lo hi, if q.Prime ∧ Nat.mod q M = c then w q else 0) -
      (∑ q ∈ Ioc lo hi, if q.Prime ∧ Nat.mod q M = d then w q else 0) =
      ∑ q ∈ Ioc lo hi, f q * w q := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    simp only [f,g]
    split_ifs <;> ring
  rw [hsum]
  have h := abel_bound f w lo hi hlo B (4*E) hB (fun q l u => (hw q l u).1)
    (fun q l u => (hw q l u).2) hm hD
  exact h.trans (le_of_eq (by unfold E; ring))

lemma ap_residue (hW : 2 ≤ W) (hM : 1 ≤ M) (hcop : W.Coprime M)
    (r : Bool) (a : ℕ) (ha : a.Coprime M) (N : ℤ) (hn : Int.gcd N M = 1)
    (hnq : ∀ q : ℕ, lo < q → q ≤ hi → (nq N a q:ℤ) = (a:ℤ)*q+N) :
    ∃ c : ℕ, c < W*M ∧ c.Coprime (W*M) ∧
    ∀ w : ℕ → ℝ, (∑ q ∈ qBand W r lo hi, if M ∣ nq N a q then w q else 0) =
      ∑ q ∈ Ioc lo hi, if q.Prime ∧ Nat.mod q (W*M) = c then w q else 0 := by
  obtain ⟨t,ht,ht',H⟩ := residue_of_dvd a M N hM ha hn
  obtain ⟨c,hc,hc',T⟩ := combine_res hW hM hcop r ht ht'
  refine ⟨c,hc,hc',?_⟩
  intro w
  rw [qBand,sum_filter,sum_filter]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hq
  have hh : M ∣ nq N a q ↔ Nat.mod q M = t := by
    rw [← Int.natCast_dvd_natCast, hnq q h₁ h₂]
    exact H q
  simp only [hh]
  change _ = if q.Prime ∧ q % (W*M) = c then w q else 0
  simp only [← T q]
  change (if q.Prime then if q % W = res W r then if q % M = t then w q else 0 else 0 else 0) = _
  split_ifs <;> aesop

lemma ap_zero (hW : 2 ≤ W) (hcop : ¬ W.Coprime M)
    (r s : Bool) (a : ℕ) (ha : a % W = res W r) (N : ℤ)
    (hs : N = if r = s then (-2:ℤ) else 2)
    (hnq : ∀ q : ℕ, lo < q → q ≤ hi → (nq N a q:ℤ) = (a:ℤ)*q+N)
    (w : ℕ → ℝ) :
    (∑ q ∈ qBand W s lo hi, if M ∣ nq N a q then w q else 0) = 0 := by
  apply sum_eq_zero
  intro q hq
  obtain ⟨h,hs'⟩ := mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp h).1
  have hq' := good_mod hW ha hs' ((hnq q h₁ h₂).trans (by rw [hs]))
  exact ite_eq_right fun h => hcop (hq'.of_dvd_right h)

end OppositeT75
