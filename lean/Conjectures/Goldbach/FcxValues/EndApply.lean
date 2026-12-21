import Conjectures.Goldbach.FcxSquareLarge.EndLedger
import Conjectures.Goldbach.FcxValues.ImbalancedBound
import Conjectures.Goldbach.FcxValues.GWLimit

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.EndApply.
-/

/-
SPDX-License-Identifier: Apache-2.0
Apply the sign-specific estimates to the reduction of a binary cubic.
Adapted from FctBalanced.GridApply.
-/
namespace EndGrid
open SquareSmall (Form Reduced)
open OAI.NumberTheory.Beal
open LargeProfile.Bounds (Eqn)

variable {neg : Bool} {x y z k p M : ℕ}

private theorem cut {a b : ℕ} (hz : 1 < z) (ht : z^p < 2^177)
    (ha : 2^177 ≤ (a+1)^b) (hb : b ≤ p) : z ≤ a := by
  by_contra! h
  exact (not_le.mpr ht) (ha.trans ((Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by omega : 0 < z) hb)))

private theorem eligible (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hpk : p = 2*k+1) (hz : 1 < z) (hu : p ≠ 11 → z^p < 2^177) : k ∈ indices z := by
  by_cases h₀ : p=11
  · rw [show k=5 by omega]
    simp [indices]
  have ht := hu h₀
  have h : p < 177 := by
    by_contra! h
    exact (not_le.mpr ht) ((Nat.pow_le_pow_left hz 177).trans
      (Nat.pow_le_pow_right (by omega : 0 < z) h))
  unfold indices
  split
  · have h₁₃ : 13 ≤ p → z ≤ 12549 := cut hz ht (by decide +kernel)
    have h₁ : p ≠ 12 := by rintro rfl; revert hp'; decide
    simp only [List.mem_singleton]
    omega
  split
  · have h₁₇ : 17 ≤ p → z ≤ 1362 := cut hz ht (by decide +kernel)
    have h₁ : p ≠ 15 := by rintro rfl; revert hp'; decide
    simp only [List.mem_cons]
    omega
  split
  · have h₂₉ : 29 ≤ p → z ≤ 68 := cut hz ht (by decide +kernel)
    have h₁ : ∀ i : Fin 29, 11 ≤ i.val → (i.val.Prime ∨ i.val = 25) →
        i.val / 2 ∈ [5,6,8,9,11,12] := by decide +kernel
    simpa only [show p/2=k by omega] using h₁ ⟨p,by omega⟩ hp hp'
  have h₁ : ∀ i : Fin 177, 11 ≤ i.val → (i.val.Prime ∨ i.val = 25) →
      i.val / 2 ∈ [5,6,8,9,11,12,14,15,18,20,21,23,26,29,30,33,35,36,39,41,44,48,
        50,51,53,54,56,63,65,68,69,74,75,78,81,83,86] := by decide +kernel
  simpa only [show p/2=k by omega] using h₁ ⟨p,h⟩ hp hp'

private theorem lift (he : Eqn neg x y z p) (hk : 5 ≤ k) (hpk : p=2*k+1)
    (hz : 1 < z) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hl : 76000 ≤ y) (hu : y^3 ≤ 2^210) (ht : z^p ≤ y^3) (hs : y^9 ≤ 16*(z^p)^4) :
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
    unfold Eqn at he
    split_ifs at he ⊢
    · have ht' : (x:ℤ)^2+(z:ℤ)^p=(y:ℤ)^3 := by exact_mod_cast he
      linear_combination ht' - hp
    have ht' : (y:ℤ)^3+(z:ℤ)^p=(x:ℤ)^2 := by exact_mod_cast he
    rwa [← hp,eq_comm]
  obtain ⟨f,hf,h₁,h₂,h₃,h₄⟩ := Form.lift hD.ne' hc.symm he'
  refine ⟨f,hf,h₄,h₁,by omega,hD,by rw [h₂]; omega,by rwa [h₂,h₄],by rwa [h₂],
    by rwa [h₃],⟨k,Nat.cast_pow _ _,by omega⟩,by rwa [h₂],?_,?_,?_,?_,?_⟩
  · rw [h₂]; omega
  · rw [h₂]; exact_mod_cast hu
  · rw [h₂,← hp]; exact_mod_cast ht
  · rw [h₂,← hp]; exact_mod_cast hs
  intro h₃
  have ht' : 3 ∣ z := by exact_mod_cast h₃
  have hn : 3^2 ∣ z^k := (pow_dvd_pow_of_dvd ht' 2).trans (pow_dvd_pow z (by omega))
  exact_mod_cast (show 9 ∣ z^k from hn)

theorem close (T : LargeProfile.Extended.Table neg)
    (hHigh : ∀ g, HighGrid.Clear neg g) (hAll : ∀ g, Clear neg g)
    (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : Eqn neg x y z p) (hm : M ≤ y^3+z^p) (hm' : y^3 ≤ M)
    (hn : z^p ≤ y^3) : M ≤ 902576261010649 := by
  by_cases h₀ : 16*(z^p)^4 < M^3
  · exact HighGrid.One.high hHigh hp hp' hx hy hz hxy hxz hyz he hm hm' hn h₀
  obtain ⟨hb',ht,hu⟩ := LargeProfile.Bounds.caps T hp hp' hx hy hz hxy hxz hyz he hn
  obtain ⟨k,hpk⟩ : Odd p := by
    rcases hp' with h|rfl
    · exact h.odd_of_ne_two (by omega)
    decide
  have hx' : 0 < x := by omega
  have hz' : 0 < z := by omega
  have hb : Base neg z := by
    refine ⟨hz,hb',?_⟩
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
  by_contra! h
  have hh : 76000 ≤ y := by
    by_contra! h'
    have h₁ := Nat.pow_le_pow_left h'.le 3
    omega
  have hs : y^9 ≤ 16*(z^p)^4 := by
    rw [show y^9=(y^3)^3 by ring]
    exact (Nat.pow_le_pow_left hm' 3).trans (not_lt.mp h₀)
  have h₂ : 2^35 < z^p := by
    by_contra! hl
    have hn' : 76000^9 ≤ 16*(2^35)^4 := (Nat.pow_le_pow_left hh _).trans
      (hs.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hl _)))
    exact (by decide +kernel : ¬(76000^9 ≤ 16*(2^35)^4)) hn'
  have hl : FitsRange z k := by
    have hh' : 2^35 < z^p ∧ (k=5 ∨ z^p < 2^177) :=
      ⟨h₂,or_iff_not_imp_left.mpr (fun _ => ht (by omega))⟩
    rwa [hpk,pow_succ' z,Nat.mul_comm 2 k,pow_mul] at hh'
  obtain ⟨f,hf⟩ := lift he (by omega : 5 ≤ k) hpk hz hxz hyz hh hu hn hs
  obtain ⟨g,hr,hsol⟩ := hf.reduce
  exact hAll g z hb hr k hi hl hsol

end EndGrid
