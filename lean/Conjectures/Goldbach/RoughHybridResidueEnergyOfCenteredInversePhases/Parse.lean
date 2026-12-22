import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Defs

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

private theorem ortho (t i j : ℕ) [NeZero t] :
    (∑ a ∈ range t, e t a i * starRingEnd ℂ (e t a j)) =
    if i % t = j % t then (t:ℂ) else 0 := by
  let f := fun a : ZMod t => ZMod.stdAddChar (a*((i:ZMod t) - (j:ZMod t)))
  have sumz : ∑ a : ZMod t, f a = ∑ k ∈ range t, f (k : ZMod t) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => congrArg f (ZMod.natCast_zmod_val a).symm
  have h := AddChar.sum_mulShift ((i:ZMod t) - (j:ZMod t)) (ZMod.isPrimitive_stdAddChar t)
  change (∑ a : ZMod t, f a) = _ at h
  simp only [sumz, sub_eq_zero, ZMod.card, ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.cast_ite,Nat.cast_zero] at h
  simp only [f,mul_add,mul_neg,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj] at h
  exact h

def energy (t L : ℕ) (f : ℕ → ℂ) :=
  ∑ r ∈ range t, ‖∑ j ∈ (range L).filter (fun j => j % t = r), f j‖^2

def twist (t L : ℕ) [NeZero t] (f : ℕ → ℂ) (a : ℕ) :=
  ∑ j ∈ range L, f j * e t a j

private theorem lift_sq (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.sq_norm, Complex.mul_conj]

theorem parse (t L : ℕ) [NeZero t] (f : ℕ → ℂ) :
    (∑ a ∈ range t, ‖twist t L f a‖^2) = t * energy t L f := by
  have ht := NeZero.pos t
  let y := fun r => ∑ j ∈ (range L).filter (fun j => j % t = r), f j
  have dec (a : ℕ) : twist t L f a = ∑ r ∈ range t, y r * e t a r := by
    unfold y twist
    simp_rw [sum_mul, sum_filter]
    rw [sum_comm (s:=range t)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ ht))]
    simp [e,ZMod.natCast_mod]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [lift_sq, dec, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  change _ = (t:ℂ) * ((∑ r ∈ range t, ‖y r‖^2 : ℝ):ℂ)
  rw [Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  simp_rw [show ∀ j a, y i * e t a i * (starRingEnd ℂ (y j) * starRingEnd ℂ (e t a j)) =
      y i * starRingEnd ℂ (y j) * (e t a i * starRingEnd ℂ (e t a j)) from fun j a => by ring,
    ← mul_sum,ortho, Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [lift_sq]
  rw [sum_eq_single_of_mem i hi]
  · simp [Nat.mod_eq_of_lt (mem_range.mp hi), mul_comm]
  · intro j hj hn
    simp [Nat.mod_eq_of_lt (mem_range.mp hj),Ne.symm hn]

theorem short (t L : ℕ) (ht : L ≤ t) (f : ℕ → ℂ) :
    energy t L f = ∑ j ∈ range L, ‖f j‖^2 := by
  unfold energy
  have eq (r : ℕ) : (∑ j ∈ (range L).filter (fun j => j % t = r), f j) =
      if r ∈ range L then f r else 0 := by
    rw [sum_filter]
    refine Eq.trans (b:=∑ j ∈ range L, if j = r then f j else 0)
      (sum_congr rfl fun j hj => by rw [Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le ht)]) ?_
    rw [sum_ite_eq']
  simp_rw [eq]
  rw [← sum_subset (range_mono ht) (f:=fun r => ‖if r ∈ range L then f r else 0‖^2)
    (fun i _ h => by simp [h])]
  exact sum_congr rfl fun j hj => by simp [hj]

end Hybrid
