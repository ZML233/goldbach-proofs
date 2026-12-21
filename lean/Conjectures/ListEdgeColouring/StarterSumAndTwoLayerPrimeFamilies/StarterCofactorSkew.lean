import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactorRotate
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactorPath

open Matrix Finset
open Fin.NatCast
open scoped BigOperators

namespace StarterCofactor

open GlynnAntiDiagonal GlynnPfaffDet GlynnPfaffMatching

variable {m : ℕ} {R : Type*} [CommRing R]

private theorem cast_width_lt (d : Fin m) : widthClass d < m*2+1 := by
  have := d.isLt
  unfold widthClass
  omega

private theorem cast_width_pos (d : Fin m) : 0 < widthClass d := by
  simp [widthClass]

private theorem cast_rev_width_lt (d : Fin m) : m*2+1 - widthClass d < m*2+1 := by
  have := cast_width_pos d
  omega

private theorem cast_rev_width_pos (d : Fin m) : 0 < m*2+1 - widthClass d := by
  have := cast_width_lt d
  omega

private theorem reverse_shift {n k : ℕ} (h : k ≤ n+1) (i j : Fin (n+1)) :
    j = i + (k : Fin (n+1)) ↔ i = j + ((n+1-k : ℕ) : Fin (n+1)) := by
  have hh : (k : Fin (n+1)) + ((n+1-k : ℕ) : Fin (n+1)) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_of_le h, Fin.natCast_self]
  constructor
  · intro he
    rw [he,add_assoc,hh,add_zero]
  · intro he
    rw [he,add_assoc,add_comm ((n+1-k : ℕ) : Fin (n+1)),hh,add_zero]

theorem cyclic_skew (w : Fin m → R) (i j : Fin (m*2+1)) :
    cyclic w j i = -cyclic w i j := by
  rw [cyclic_apply, cyclic_apply, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  have hk := cast_width_lt d
  have h₀ := reverse_shift hk.le i j
  have h₁ := reverse_shift (show m*2+1-widthClass d ≤ m*2+1 from Nat.sub_le ..) i j
  have hh : m*2+1 - (m*2+1 - widthClass d) = widthClass d := by omega
  rw [hh] at h₁
  simp only [← h₀, ← h₁]
  ring

theorem cyclic_diag (w : Fin m → R) (i : Fin (m*2+1)) :
    cyclic w i i = 0 := by
  rw [cyclic_apply]
  apply sum_eq_zero
  intro d _
  have hpay {k : ℕ} (h₀ : 0 < k) (h₁ : k < m*2+1) : i ≠ i + (k : Fin (m*2+1)) := by
    intro he
    have hz : (k : Fin (m*2+1)) = 0 := by
      exact add_left_cancel (he.symm.trans (add_zero i).symm)
    exact (Nat.not_dvd_of_pos_of_lt h₀ h₁) (Fin.natCast_eq_zero.mp hz)
  rw [ite_eq_right (hpay (cast_width_pos d) (cast_width_lt d)),
    ite_eq_right (hpay (cast_rev_width_pos d) (cast_rev_width_lt d))]
  ring

theorem pfMinor_skew (w : Fin m → R) (i j : Fin (m*2)) :
    pfMinor w j i = -pfMinor w i j := cyclic_skew w i.succ j.succ

theorem pfMinor_diag (w : Fin m → R) (i : Fin (m*2)) :
    pfMinor w i i = 0 := cyclic_diag w i.succ

private theorem upper_shift_iff {n k : ℕ} {a b : Fin n} (hab : a < b) (hk : k < n+1) :
    b.succ = a.succ + (k : Fin (n+1)) ↔ b.val - a.val = k := by
  have hac : a.val < b.val := hab
  have hb := b.isLt
  rw [Fin.ext_iff, Fin.val_add,Fin.val_cast_of_lt hk]
  simp only [Fin.val_succ]
  constructor
  · intro he
    by_cases HH : a.val+1+k < n+1
    · rw [Nat.mod_eq_of_lt HH] at he
      omega
    · have h₂ : a.val+1+k - (n+1) < n+1 := by omega
      rw [Nat.mod_eq_sub_mod (show n+1 ≤ a.val+1+k by omega),Nat.mod_eq_of_lt h₂] at he
      omega
  · intro hh
    have h' : a.val+1+k = b.val+1 := by omega
    rw [h', Nat.mod_eq_of_lt (by omega : b.val+1<n+1)]

def rawGap (e : Edge (m*2)) : ℕ := e.val.2.val-e.val.1.val

theorem gap_range (e : Edge (m*2)) : 0 < rawGap e ∧ rawGap e < m*2+1 := by
  have hi := e.val.2.isLt
  have hj : e.val.1.val < e.val.2.val := e.prop
  unfold rawGap
  omega

def edgeClass (e : Edge (m*2)) : Fin m :=
  ⟨min (rawGap e) (m*2+1-rawGap e) - 1, by
    have h := gap_range e
    by_cases hp : rawGap e ≤ m
    · rw [min_eq_left (by omega)]
      omega
    · rw [min_eq_right (by omega)]
      omega⟩

def edgeWeight (w : Fin m → R) (e : Edge (m*2)) : R :=
  if rawGap e ≤ m then w (edgeClass e) else -w (edgeClass e)

theorem pfMinor_upper (w : Fin m → R) (e : Edge (m*2)) :
    pfMinor w e.val.1 e.val.2 = edgeWeight w e := by
  classical
  change cyclic w e.val.1.succ e.val.2.succ = _
  rw [cyclic_apply]
  have hw (d : Fin m) : e.val.2.succ = e.val.1.succ + (widthClass d : Fin (m*2+1)) ↔
      rawGap e = widthClass d := upper_shift_iff e.prop (cast_width_lt d)
  have hv (d : Fin m) : e.val.2.succ = e.val.1.succ +
      ((m*2+1-widthClass d : ℕ) : Fin (m*2+1)) ↔ rawGap e = m*2+1-widthClass d :=
    upper_shift_iff e.prop (cast_rev_width_lt d)
  simp_rw [hw,hv]
  let i := edgeClass e
  rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
  · unfold edgeWeight
    have hr := gap_range e
    by_cases h : rawGap e ≤ m
    · have h₁ : widthClass i = rawGap e := by
        simp only [i, edgeClass,widthClass,min_eq_left (by omega : rawGap e ≤ m*2+1-rawGap e)]
        omega
      have h₂ : rawGap e ≠ m*2+1-widthClass i := by omega
      rw [ite_eq_left h,ite_eq_left h₁.symm,ite_eq_right h₂,sub_zero,mul_one]
    · have h₁ : widthClass i = m*2+1-rawGap e := by
        simp only [i,edgeClass,widthClass,min_eq_right (by omega : m*2+1-rawGap e ≤ rawGap e)]
        omega
      have h₂ : rawGap e = m*2+1-widthClass i := by omega
      have h₃ : rawGap e ≠ widthClass i := by omega
      rw [ite_eq_right h,ite_eq_right h₃,ite_eq_left h₂,zero_sub,mul_neg,mul_one]
  · intro d _ hn
    have h := gap_range e
    have hd := d.isLt
    have hdp : 0 < widthClass d := cast_width_pos d
    have hdm : widthClass d ≤ m := by unfold widthClass; omega
    have ee : rawGap e ≠ widthClass d := by
      intro hh
      apply hn
      apply Fin.ext
      unfold i edgeClass
      change d.val = min (rawGap e) (m*2+1-rawGap e)-1
      rw [min_eq_left (by omega)]
      unfold widthClass at hh
      omega
    have ef : rawGap e ≠ m*2+1-widthClass d := by
      intro hh
      apply hn
      apply Fin.ext
      unfold i edgeClass
      change d.val = min (rawGap e) (m*2+1-rawGap e)-1
      rw [min_eq_right (by omega)]
      unfold widthClass at hh
      omega
    simp [ee,ef]

noncomputable def pathVars (m : ℕ) (R : Type*) [CommRing R] : Fin m → R :=
  fun d => if d.val = 0 then 1 else 0

theorem pathVars_upper (e : Edge (m*2)) :
    edgeWeight (pathVars m R) e = pathWeight e := by
  classical
  have h := gap_range e
  have htop : rawGap e < m*2 := by
    have ha := e.val.2.isLt
    unfold rawGap
    omega
  have hc : consecutive e ↔ rawGap e = 1 := by
    unfold consecutive rawGap
    have ha : e.val.1.val < e.val.2.val := e.prop
    omega
  unfold edgeWeight pathVars pathWeight
  rw [hc]
  by_cases hh : rawGap e ≤ m
  · have hb : (edgeClass e).val = rawGap e - 1 := by
      change min (rawGap e) (m*2+1-rawGap e)-1 = _
      rw [min_eq_left (by omega)]
    have hh' : rawGap e - 1 = 0 ↔ rawGap e = 1 := by omega
    simp [hh,hb,hh']
  · have hb : (edgeClass e).val = m*2+1-rawGap e-1 := by
      change min (rawGap e) (m*2+1-rawGap e)-1 = _
      rw [min_eq_right (by omega)]
    have hm : 1 ≤ m := by have := e.val.2.isLt; omega
    have h1 : rawGap e ≠ 1 := by omega
    have h2 : m*2+1-rawGap e-1 ≠ 0 := by omega
    simp [hh,hb,h1,h2]

theorem pathVars_pfaff : pfaff (pfMinor (pathVars m R)) = 1 := by
  rw [pfaff_eq_expansion _ (pfMinor_skew _)]
  have he : (fun e : Edge (m*2) => pfMinor (pathVars m R) e.val.1 e.val.2) = pathWeight := by
    funext e
    rw [pfMinor_upper,pathVars_upper]
  rw [he,path_expansion]


end StarterCofactor
