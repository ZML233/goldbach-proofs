import Conjectures.Goldbach.FcxSquareSum.PositiveRead

/-
Adapted from Conjectures.Goldbach.FcxSquareSum.PositiveLift.
-/

/-
SPDX-License-Identifier: Apache-2.0
Lifting with either sign of the cube, and an exponent bound.
The exponent list adapts FcxSquareLarge.EndApply.
-/
namespace PositiveGrid
open SquareSmall (Form)
open EndGrid (indices FitsRange Base)
open OAI.NumberTheory.Beal
open OrderTriple Real

variable {x y z k p M : ℕ}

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


private theorem lift {Y : ℤ} (hY : Y.natAbs = y) (he : (x:ℤ)^2 = Y^3+(z:ℤ)^p)
    (hk : 5 ≤ k) (hpk : p=2*k+1) (hy : 1 < y) (hz : 1 < z)
    (hxz : x.Coprime z) (hyz : y.Coprime z) (hm : x^2 ≤ M+z^p)
    (ht : z^p ≤ M) (hu : M ≤ 2^210) (hs : M^3 ≤ 16*(z^p)^4) :
    ∃ f : Form, Input z (↑(z^k:ℕ)) f := by
  let D : ℤ := ↑(z^k:ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hp : (z:ℤ)^p = z*D^2 := by
    unfold D
    rw [hpk,Nat.cast_pow,pow_succ',mul_comm (2:ℕ),pow_mul]
  have hYd : IsCoprime Y z := by
    rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hY]
  have hc : IsCoprime D Y := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hY]
    exact hyz.symm.pow_left _
  have hcx : IsCoprime D x := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hxz.symm.pow_left _
  rw [hp] at he
  obtain ⟨f,hf,h₁,h₂,h₃,h₄⟩ := Form.lift hD.ne' hc.symm he
  refine ⟨f,hf,h₄,h₁,by omega,hD,by rw [h₂]; omega,by rwa [h₂,h₄],by rwa [h₂],
    by rwa [h₃],⟨k,Nat.cast_pow _ _,by omega⟩,⟨M,?_,?_,?_,?_⟩,?_⟩
  · have h : (x:ℤ)^2 ≤ (M:ℤ)+(z:ℤ)^p := by exact_mod_cast hm
    rw [hp,he] at h
    rw [h₂]
    omega
  · rw [← hp]; exact_mod_cast ht
  · exact_mod_cast hu
  · rw [← hp]; exact_mod_cast hs
  intro h₃
  have ht' : 3 ∣ z := by exact_mod_cast h₃
  have hn : 3^2 ∣ z^k := (pow_dvd_pow_of_dvd ht' 2).trans (pow_dvd_pow z (by omega))
  exact_mod_cast (show 9 ∣ z^k from hn)


theorem exclude (hAll : ∀ g, Verify.Clear g)
    (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25) (hy : 1 < y) (hz : 1 < z)
    (hxz : x.Coprime z) (hyz : y.Coprime z)
    {Y : ℤ} (hY : Y.natAbs = y) (he : (x:ℤ)^2 = Y^3+(z:ℤ)^p)
    (hb' : z ≤ 225000) (ht : p ≠ 11 → z^p < 2^177)
    (hm : x^2 ≤ M+z^p) (hn : z^p ≤ M) (hu : M ≤ 2^210)
    (hs : M^3 ≤ 16*(z^p)^4) (h₂ : 2^35 < z^p) : False := by
  obtain ⟨k,hpk⟩ : Odd p := by
    rcases hp' with h|rfl
    · exact h.odd_of_ne_two (by omega)
    decide
  have hb : Base false z := ⟨hz,hb',by simp⟩
  have hi := eligible hp hp' hpk hz ht
  have hl : FitsRange z k := by
    have hh' : 2^35 < z^p ∧ (k=5 ∨ z^p < 2^177) :=
      ⟨h₂,or_iff_not_imp_left.mpr (fun _ => ht (by omega))⟩
    rwa [hpk,pow_succ' z,Nat.mul_comm 2 k,pow_mul] at hh'
  obtain ⟨f,hf⟩ := lift hY he (by omega : 5 ≤ k) hpk hy hz hxz hyz hm hn hu hs
  obtain ⟨g,hr,hsol⟩ := hf.reduce
  exact hAll g z hb hr k hi hl hsol

theorem exp_bound {neg : Bool} (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hz : 1 < z) (hr : inRange neg p z) (hne : p ≠ 11) : z^p < 2^177 := by
  have hn : p ≠ 12 := by rintro rfl; revert hp'; decide
  have hp₁ : (13:ℝ) ≤ p := by exact_mod_cast (show 13 ≤ p by omega)
  have hl : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have ht := hr.trans (limit_general _ _)
  have hu : log ((z:ℝ)^p) < log ((2:ℝ)^177) := by
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [ht,mul_le_mul_of_nonneg_right hp₁ hl,log_two_gt_d9]
  by_contra! h
  have h' : (2:ℝ)^177 ≤ (z:ℝ)^p := by exact_mod_cast h
  exact hu.not_ge (Real.log_le_log (by positivity) h')

theorem dominant (hAll : ∀ g, Verify.Clear g)
    (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25) (hy : 1 < y) (hz : 1 < z)
    (hxz : x.Coprime z) (hyz : y.Coprime z)
    {Y : ℤ} (hY : Y.natAbs = y) (he : (x:ℤ)^2 = Y^3+(z:ℤ)^p)
    {neg : Bool} (hr : inRange neg p z) (hb : z ≤ 225000)
    (hm : x^2 ≤ z^p+z^p) (h₂ : 2^35 < z^p) : False := by
  have ht := exp_bound hp hp' hz hr
  have hu : z^p ≤ 2^210 := by
    by_cases h : p = 11
    · rw [h]
      exact (Nat.pow_le_pow_left hb _).trans (by decide +kernel)
    exact (ht h).le.trans (by decide +kernel)
  have hs : (z^p)^3 ≤ 16*(z^p)^4 :=
    (Nat.pow_le_pow_right (by positivity : 0 < z^p) (by decide : 3 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  exact exclude hAll hp hp' hy hz hxz hyz hY he hb ht hm le_rfl hu hs h₂

end PositiveGrid
