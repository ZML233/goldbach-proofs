import Conjectures.Goldbach.FcxSquareLarge.EndForm
import Conjectures.Goldbach.FcxValues.ShortCap
import Conjectures.Goldbach.FcxSquareSmall.Solution

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ImbalancedBound.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.GridApply to allow a fixed sign.
-/

namespace HighGrid.One
open SquareSmall (Form Reduced)
open OAI.NumberTheory.Beal

variable {neg : Bool} {x y z k p M : ℕ}

private theorem cut {a b : ℕ} (hz : 1 < z) (ht : z^p < 2^152)
    (ha : 2^152 ≤ (a+1)^b) (hb : b ≤ p) : z ≤ a := by
  by_contra! h
  exact (not_le.mpr ht) (ha.trans ((Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by omega : 0 < z) hb)))

private theorem eligible (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hpk : p = 2*k+1) (hz : 1 < z) (ht : z^p < 2^152) : k ∈ indices z := by
  have h : p < 152 := by
    by_contra! h
    exact (not_le.mpr ht) ((Nat.pow_le_pow_left hz 152).trans
      (Nat.pow_le_pow_right (by omega : 0 < z) h))
  unfold indices
  split
  · have h₁₃ : 13 ≤ p → z ≤ 3310 := cut hz ht (by decide +kernel)
    have h₁ : p ≠ 12 := by rintro rfl; revert hp'; decide
    simp only [List.mem_singleton]
    omega
  split
  · have h₁₇ : 17 ≤ p → z ≤ 492 := cut hz ht (by decide +kernel)
    have h₁ : p ≠ 15 := by rintro rfl; revert hp'; decide
    simp only [List.mem_cons]
    omega
  split
  · have h₂₉ : 29 ≤ p → z ≤ 38 := cut hz ht (by decide +kernel)
    have h₁ : ∀ i : Fin 29, 11 ≤ i.val → (i.val.Prime ∨ i.val = 25) →
        i.val / 2 ∈ [5,6,8,9,11,12] := by decide +kernel
    simpa only [show p/2=k by omega] using h₁ ⟨p,by omega⟩ hp hp'
  have h₁ : ∀ i : Fin 152, 11 ≤ i.val → (i.val.Prime ∨ i.val = 25) →
      i.val / 2 ∈ [5,6,8,9,11,12,14,15,18,20,21,23,26,29,30,33,35,36,39,41,44,48,
        50,51,53,54,56,63,65,68,69,74,75] := by decide +kernel
  simpa only [show p/2=k by omega] using h₁ ⟨p,h⟩ hp hp'

def Equation (neg : Bool) (x y z p : ℕ) : Prop :=
  if neg then x^2+z^p=y^3 else y^3+z^p=x^2

private theorem lift (he : Equation neg x y z p) (hk : 0 < k) (hpk : p=2*k+1)
    (hz : 1 < z) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hl : 76000 ≤ y) (hu : y^3 < 2^202) (ht : 2*z^p ≤ y^3) (hs : 2*(z^p)^4 ≤ y^9) :
    ∃ f : Form, Input neg z (↑(z^k:ℕ)) f := by
  let d : ℤ := if neg then -(z:ℤ) else z
  let D : ℤ := ↑(z^k:ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hy' : 0 < (y:ℤ) := by omega
  have hd : d.natAbs = z := by unfold d; split <;> simp
  have hp : (z:ℤ)^p = z*D^2 := by
    unfold D
    rw [hpk,Nat.cast_pow,pow_succ',mul_comm (2:ℕ),pow_mul]
  have hYd : IsCoprime (y:ℤ) d := by
    rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hd]
  have hc : IsCoprime D y := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hyz.symm.pow_left _
  have hcx : IsCoprime D x := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hxz.symm.pow_left _
  have he' : (x:ℤ)^2 = (y:ℤ)^3+d*D^2 := by
    unfold d
    unfold Equation at he
    split_ifs at he ⊢
    · have ht' : (x:ℤ)^2+(z:ℤ)^p=(y:ℤ)^3 := by exact_mod_cast he
      linear_combination ht' - hp
    have ht' : (y:ℤ)^3+(z:ℤ)^p=(x:ℤ)^2 := by exact_mod_cast he
    rwa [← hp,eq_comm]
  obtain ⟨f,hf,h₁,h₂,h₃,h₄⟩ := Form.lift hD.ne' hc.symm he'
  refine ⟨f,hf,h₄,h₁,by omega,hD,by rw [h₂]; omega,by rwa [h₂,h₄],by rwa [h₂],
    by rwa [h₃],⟨k,Nat.cast_pow _ _,hk⟩,by rwa [h₂],?_,?_,?_,?_⟩
  · rw [h₂]; omega
  · rw [h₂]; exact_mod_cast hu.le
  · rw [h₂,← hp]; exact_mod_cast ht
  rw [h₂,← hp]; exact_mod_cast hs

private theorem implied {N : ℕ} (hl : 4 ≤ N) (ht : 902576261010649 < M)
    (hm : M ≤ y^3+N) (hn : N ≤ y^3) (hs : 16*N^4 < M^3) :
    76000 ≤ y ∧ 2*N ≤ y^3 ∧ 2*N^4 ≤ y^9 := by
  have hh : M ≤ 2*y^3 := by omega
  have h : 2*N^4 ≤ y^9 := by
    have h' := hs.trans_le (Nat.pow_le_pow_left hh 3)
    rw [mul_pow,← pow_mul] at h'
    norm_num at h'
    omega
  refine ⟨?_,?_,h⟩
  · by_contra! he
    have h' := Nat.pow_le_pow_left he.le 3
    omega
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,← pow_mul]
  have hh' := Nat.mul_le_mul_right (N^3) hl
  rw [← pow_succ'] at hh'
  change 4*N^3 ≤ N^4 at hh'
  change 8*N^3 ≤ y^9
  omega

theorem high (hAll : ∀ g, Clear neg g) (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : Equation neg x y z p) (hm : M ≤ y^3+z^p) (hm' : y^3 ≤ M)
    (hn : z^p ≤ y^3) (hs : 16*(z^p)^4 < M^3) : M ≤ 902576261010649 := by
  obtain ⟨k,hpk⟩ : Odd p := by
    rcases hp' with h|rfl
    · exact h.odd_of_ne_two (by omega)
    decide
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hz' : 0 < z := by omega
  have hg : PrimitiveSum (z^p) (y^3) (x^2) :=
    ⟨pow_pos hz' _,pow_pos hy' _,pow_pos hx' _,
      (hyz.symm.pow_left _).pow_right _,(hxy.symm.pow_left _).pow_right _,
      (hxz.symm.pow_left _).pow_right _,by unfold Equation at he; split at he <;> omega⟩
  obtain ⟨hu,_,ht⟩ := LargeProfile.balanced_cap hg (Full.pow hx' 2) (Full.pow hz' p)
    hp hm' hm hs
  have hb : Base neg z := by
    refine ⟨hz,cut hz ht (by unfold cap; decide +kernel) hp,?_⟩
    rintro rfl ⟨w,hw⟩
    have h := OrderTriple.SplitCase.nonsquare hp ⟨k,hpk⟩ hx' hz' hxz
      (show x^2+z^p=y^3 from he)
    apply h
    refine ⟨x*z^k*w,?_⟩
    rw [hpk,pow_succ' z,Nat.mul_comm 2 k,pow_mul]
    calc
      _ = x^2*(z^k)^2*(3*z) := by ring
      _ = _ := by rw [hw]; ring
  have hi := eligible hp hp' hpk hz ht
  have hl : FitsRange z k := by
    rwa [hpk,pow_succ',Nat.mul_comm 2 k,pow_mul] at ht
  by_contra! h
  have h₄ : 4 ≤ z^p :=
    (Nat.pow_le_pow_left hz 2).trans (Nat.pow_le_pow_right hz' (by omega))
  obtain ⟨hh,h₁,h₂⟩ := implied h₄ h hm hn hs
  obtain ⟨f,hf⟩ := lift he (by omega : 0 < k) hpk hz hxz hyz hh hu h₁ h₂
  obtain ⟨g,hr,hsol⟩ := hf.reduce
  exact hAll g z hb hr k hi hl hsol

end HighGrid.One
