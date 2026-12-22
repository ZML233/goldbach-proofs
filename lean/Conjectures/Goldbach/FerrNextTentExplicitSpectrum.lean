import Mathlib
import Main
import Conjectures.Goldbach.FerrNextTentHighZeroBlock
import Conjectures.Goldbach.FerrNextTentRieszDifference
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.GmUnsmoothPsiAp

/-!
SPDX-License-Identifier: Apache-2.0

Two-scale Riesz formula for the multiplicative tent on units.
Use the project Main zero-location theorem with GM smoothing only in
the nonprincipal primitive case. We integrate from two, retaining the
lower endpoint, and bound the omitted Euler factors after induction.
The conductor-one case uses ZetaTruncatedExplicitPsi independently.
-/

noncomputable section
open Finset DirichletCharacter
namespace TSP
variable {q : ℕ} [NeZero q]

def zs (χ : DirichletCharacter ℂ q) (T : ℝ) (B : Finset ℂ) :=
  ∀ z : ℂ, z ∈ B ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0
def m (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := (analyticOrderNatAt χ.LFunction z : ℂ)
def psi (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
def K (X : ℝ) (z : ℂ) :=
  (Complex.exp (z * (Real.log X : ℂ)) - Complex.exp (z * (Real.log (X/2) : ℂ))) / (z * (z+1))
def E (X : ℝ) (z : ℂ) := (2:ℂ)^(z+1) / ((X:ℂ) * (z*(z+1)))
def H (X : ℝ) := X * Real.sqrt X
def M (X : ℝ) (z : ℂ) :=
  ((Complex.exp ((((1/X) / 2 : ℝ) : ℂ) * z) - Complex.exp (((-(1/X) / 2 : ℝ) : ℂ) * z)) /
    (((1/X : ℝ) : ℂ) * z)) ^ 2
def mainSum (χ : DirichletCharacter ℂ q) (X : ℝ) (B : Finset ℂ) :=
  ∑ z ∈ B, m χ z * K X z
def corSum (χ : DirichletCharacter ℂ q) (X : ℝ) (B : Finset ℂ) :=
  ∑ z ∈ B, m χ z * M X z * (K X z + E X z)
def smooth (χ : DirichletCharacter ℂ q) (X : ℝ) (B : Finset ℂ) (x : ℝ) :=
  ∑ z ∈ B, m χ z * (x:ℂ)^z * M X z / z
def A (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (((x - n) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)
def tent (χ : DirichletCharacter ℂ q) (X : ℝ) :=
  (A χ X - 2 * A χ (X / 2)) / (X:ℂ)

end TSP
end

noncomputable section
namespace TSP
open Finset DirichletCharacter Conjectures.Goldbach

lemma logN {N : ℕ} (hn : 4 ≤ N) : 1 ≤ Real.log (N:ℝ) := by
  have h : (4:ℝ) ≤ N := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma riesz_id {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ℝ) (hx : 0 < x) (hu : x ≤ N) :
    A χ x / (x:ℂ) = ∑ k ∈ range N,
      ((max 0 (1 - (k:ℝ)/x) * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod N) := by
  let f := fun k : ℕ => ((max 0 (1 - (k:ℝ)/x) * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
    χ (k : ZMod N)
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzero (k : ℕ) (hk : x ≤ k) : f k = 0 := by
    have h : 1 ≤ (k:ℝ) / x := (one_le_div hx).mpr hk
    simp [f,max_eq_left (sub_nonpos.mpr h)]
  have hsub : Icc 1 ⌊x⌋₊ ⊆ range (N+1) := by
    intro k hk
    have h := ((Nat.le_floor_iff hx.le).mp (mem_Icc.mp hk).2).trans hu
    exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h))
  calc
    _ = ∑ k ∈ range (N+1), f k := by
      unfold A
      rw [Finset.sum_div]
      refine sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro k hk
        have h := (mem_sdiff.mp hk).2
        by_cases hz : k = 0
        · simp [f,hz]
        exact hzero k (le_of_not_ge fun h' => h (mem_Icc.mpr
          ⟨Nat.one_le_iff_ne_zero.mpr hz,Nat.le_floor h'⟩))
      intro k hk
      have h := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hk).2
      unfold f
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one hx).mpr h))]
      push_cast
      field_simp
    _ = _ := by rw [sum_range_succ,hzero N hu,add_zero]

lemma tent_id {N : ℕ} [NeZero N] (hn : 4 ≤ N) (he : Even N)
    (χ : DirichletCharacter ℂ N) :
    (∑ a : (ZMod N)ˣ, (((((min (a : ZMod N).val (N-(a : ZMod N).val) : ℕ) : ℝ) /
      (N:ℝ)) * ArithmeticFunction.vonMangoldt (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
       = tent χ N := by
  have h : (4:ℝ) ≤ N := by exact_mod_cast hn
  refine (FerrNextTentRieszDifference N hn he χ).trans ?_
  dsimp only
  rw [← riesz_id χ N (by linarith) le_rfl,← riesz_id χ ((N:ℝ)/2) (by linarith) (by linarith)]
  unfold tent
  push_cast
  ring

lemma initial {N : ℕ} [NeZero N] (hn : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor] (x : ℝ) (hx : 2 ≤ x) (hu : x ≤ N) :
    ‖psi χ x - psi χ.primitiveCharacter x‖ ≤ 2 * Real.log N ^ 2 := by
  refine (GmPrimitiveEulerLoss N χ.conductor χ χ.primitiveCharacter χ.conductor_dvd_level
    (fun n hc => ?_) x (by linarith)).trans ?_
  · simpa using (χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime).symm
  have hlog := logN hn
  have ha := GmUnsmoothPsiApAux.card_primeFactors_le_log_div_log2 N (by omega)
  have hc : (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
    refine ha.trans ((div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr ?_)
    nlinarith [Real.log_two_gt_d9]
  refine (mul_le_mul hc (Real.log_le_log (by linarith) hu)
    (Real.log_nonneg (by linarith)) (by linarith)).trans_eq ?_
  ring

end TSP
end

noncomputable section
namespace TSP
namespace Desmooth

/- The comparison with a triangular window adapts GoldbachCharacterDesmoothing
   in DigitSetIntrinsicSquareRoot by canmeng-fu (68234f70dc3ae2456c77a02079e3f53f7e5823d5).
   Here the scale X stays fixed and the endpoint runs down to 2. -/
open Finset GoldbachR581.Triangular

theorem width (X u : ℝ) (hX : 2 ≤ X) (hu : 2 ≤ u) (hu' : u ≤ 3*X) :
    u-3 ≤ u*Real.exp (-(X⁻¹)) ∧ u*Real.exp X⁻¹ ≤ u+6 := by
  have h0 : 0 < X := by linarith
  have hd : 0 < X⁻¹ := inv_pos.mpr h0
  have hh : X⁻¹ ≤ (1:ℝ)/2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ h0 (by norm_num)]
    linarith
  have hmul : u*X⁻¹ ≤ 3 := by
    rw [← div_eq_mul_inv,div_le_iff₀ h0]
    exact hu'
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(X⁻¹))) (by linarith : 0 ≤ u)
  have hb := Real.exp_bound_div_one_sub_of_interval hd.le (by linarith : X⁻¹ < 1)
  have hfrac : 1/(1-X⁻¹) ≤ 1+2*X⁻¹ := by
    apply (div_le_iff₀ (by linarith : 0 < 1-X⁻¹)).mpr
    nlinarith [mul_nonneg hd.le (show 0 ≤ 1-2*X⁻¹ by linarith)]
  have hq := mul_le_mul_of_nonneg_left (hb.trans hfrac) (by linarith : 0 ≤ u)
  exact ⟨by linarith,by nlinarith⟩

theorem window_error (X u : ℝ) (hX : 2 ≤ X) (hu : 2 ≤ u) (hu' : u ≤ 3*X)
    (n : ℕ) (hn : 0 < n) :
    |(if (n:ℝ) ≤ u then (1:ℝ) else 0) - window X⁻¹ (Real.log n - Real.log u)| ≤
      if n ∈ Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 7) then 1 else 0 := by
  have h0 : 0 < u := by linarith
  have hd : 0 < X⁻¹ := inv_pos.mpr (by linarith)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hl,hh⟩ := width X u hX hu hu'
  by_cases hwin : n ∈ Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 7)
  · rw [ite_eq_left hwin,abs_le]
    have hW := window_mem_Icc hd (Real.log n - Real.log u)
    rcases hW with ⟨hW0,hW1⟩
    split_ifs <;> constructor <;> linarith
  rw [ite_eq_right hwin]
  by_cases hnlo : n < ⌊u⌋₊ - 3
  · have hc : (n:ℝ)+3 ≤ ⌊u⌋₊ := by exact_mod_cast (show n+3 ≤ ⌊u⌋₊ by omega)
    have hlow := hc.trans (Nat.floor_le h0.le)
    have he : Real.log n - Real.log u ≤ -(X⁻¹) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_sub,Real.exp_log hn',Real.exp_log h0,div_le_iff₀ h0]
      linarith
    rw [ite_eq_left (by linarith : (n:ℝ) ≤ u),window_eq_one he]
    simp
  · have high : ⌊u⌋₊ + 7 < n := by
      by_contra! h
      exact hwin (mem_Icc.mpr ⟨by omega,h⟩)
    have high' : (⌊u⌋₊:ℝ)+7 < n := by exact_mod_cast high
    have hf := Nat.lt_floor_add_one u
    have he : X⁻¹ ≤ Real.log n - Real.log u := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_sub,Real.exp_log hn',Real.exp_log h0,le_div_iff₀ h0]
      linarith
    rw [ite_eq_right (by linarith : ¬ (n:ℝ) ≤ u),window_eq_zero hd he]
    simp


theorem sharp_minus_triangular {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X u : ℝ) (hX : 2 ≤ X) (hu : 2 ≤ u) (hu' : u ≤ 3*X)
    (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (phase : ℕ → ℂ) (hphase : ∀ n, ‖phase n‖ ≤ 1) :
    let a (n : ℕ) := χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * phase n
    ‖(∑ n ∈ I, a n * ((if (n:ℝ) ≤ u then (1:ℝ) else 0):ℂ)) -
      ∑ n ∈ I, a n * (window X⁻¹ (Real.log n - Real.log u):ℂ)‖ ≤
      11*Real.log (3*X+7) := by
  classical
  let a (n : ℕ) := χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * phase n
  let S := Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 7)
  let L := Real.log (3*X+7)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  let w (n : ℕ) := (if (n:ℝ) ≤ u then (1:ℝ) else 0) - window X⁻¹ (Real.log n-Real.log u)
  have hpoint (n : ℕ) (hn : n ∈ I) : ‖a n*(w n:ℂ)‖ ≤ if n ∈ S then L else 0 := by
    have hw := window_error X u hX hu hu' n (hI _ hn)
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    change |w n| ≤ if n ∈ S then 1 else 0 at hw
    by_cases hm : n ∈ S
    · rw [ite_eq_left hm] at hw ⊢
      have hnr : (n:ℝ) ≤ 3*X+7 := by
        have hz : (n:ℝ) ≤ (⌊u⌋₊:ℝ)+7 := by exact_mod_cast (mem_Icc.mp hm).2
        linarith [Nat.floor_le (show 0 ≤ u by linarith)]
      have hΛ : ‖(ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤ L := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr (hI _ hn)) hnr)
      have hχ := χ.norm_le_one (n:ZMod q)
      have ha : ‖a n‖ ≤ L := calc
        _ = ‖χ (n:ZMod q)‖ * ‖(ArithmeticFunction.vonMangoldt n:ℂ)‖ * ‖phase n‖ := by simp only [a,norm_mul]
        _ ≤ 1*L*1 := mul_le_mul (mul_le_mul hχ hΛ (norm_nonneg _) zero_le_one)
          (hphase n) (norm_nonneg _) (by positivity)
        _ = L := by ring
      simpa only [mul_one] using mul_le_mul ha hw (abs_nonneg _) hL
    · rw [ite_eq_right hm] at hw ⊢
      rw [le_antisymm hw (abs_nonneg _),mul_zero]
  have he : ∑ n ∈ I, a n * ((if (n:ℝ) ≤ u then (1:ℝ) else 0):ℂ) -
        ∑ n ∈ I, a n * (window X⁻¹ (Real.log n-Real.log u):ℂ) = ∑ n ∈ I, a n*(w n:ℂ) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : (n:ℝ) ≤ u <;> simp [w,h,mul_sub]
  change ‖_‖ ≤ 11*L
  rw [he]
  have hcard : (I.filter (fun n => n ∈ S)).card ≤ 11 := by
    have hsub : I.filter (fun n => n ∈ S) ⊆ S := fun _ h => (mem_filter.mp h).2
    apply (card_le_card hsub).trans
    simp only [S,Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ I, ‖a n*(w n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ I, if n ∈ S then L else 0 := sum_le_sum hpoint
    _ = ((I.filter (fun n => n ∈ S)).card:ℝ)*L := by rw [← sum_filter]; simp
    _ ≤ 11*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL


theorem sharp_vs_formula_weight {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X u : ℝ) (hX : 2 ≤ X) (hu : 2 ≤ u) (hu' : u ≤ 3*X) :
    ‖(∑ n ∈ Icc 1 ⌊u⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)) -
      ∑ n ∈ Icc 1 ⌊Real.exp X⁻¹*u⌋₊,
        ((ArithmeticFunction.vonMangoldt n * window X⁻¹ (Real.log ((n:ℝ)/u)) : ℝ):ℂ) * χ (n:ZMod q)‖ ≤
      11*Real.log (3*X+7) := by
  classical
  let I := Icc 1 ⌊Real.exp X⁻¹*u⌋₊
  let a (n : ℕ) := χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
  have hpos : 0 < u := by linarith
  have hcut : ⌊u⌋₊ ≤ ⌊Real.exp X⁻¹*u⌋₊ := Nat.floor_mono
    (le_mul_of_one_le_left hpos.le (Real.one_le_exp (inv_nonneg.mpr (by linarith))))
  have hf : I.filter (fun n : ℕ => (n:ℝ) ≤ u) = Icc 1 ⌊u⌋₊ := by
    ext n
    simp only [I,mem_filter,mem_Icc,← Nat.le_floor_iff hpos.le]
    omega
  have ha : (∑ n ∈ I, a n * ((if (n:ℝ) ≤ u then (1:ℝ) else 0):ℂ)) =
      ∑ n ∈ Icc 1 ⌊u⌋₊, a n := by
    calc
      _ = ∑ n ∈ I, if (n:ℝ) ≤ u then a n else 0 :=
        sum_congr rfl (fun n _ => by split_ifs <;> simp)
      _ = _ := by rw [← sum_filter,hf]
  have hw : (∑ n ∈ I, a n*(window X⁻¹ (Real.log n - Real.log u):ℂ)) =
      ∑ n ∈ I, ((ArithmeticFunction.vonMangoldt n*window X⁻¹ (Real.log ((n:ℝ)/u)):ℝ):ℂ)*χ (n:ZMod q) := by
    apply sum_congr rfl
    intro n hn
    have hn' : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [Real.log_div (Nat.cast_ne_zero.mpr hn') hpos.ne',Complex.ofReal_mul]
    unfold a
    ring
  have H := sharp_minus_triangular χ X u hX hu hu' I (fun _ hm => (mem_Icc.mp hm).1)
      (fun _ => 1) (fun _ => by simp)
  dsimp only at H
  simp only [mul_one] at H
  change ‖(∑ n ∈ I, a n * ((if (n:ℝ) ≤ u then (1:ℝ) else 0):ℂ)) -
    ∑ n ∈ I, a n*(window X⁻¹ (Real.log n - Real.log u):ℂ)‖ ≤ _ at H
  rw [ha,hw] at H
  exact H


theorem sharp_finite_zero_formula
    (hgrh : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1/2 < z.re → (χ ≠ 1 ∨ z ≠ 1) → χ.LFunction z ≠ 0)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    (X u T : ℝ) (hX : 2 ≤ X) (hu : 2 ≤ u) (hu' : u ≤ 3*X) (hT : 2 ≤ T) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0) ∧
      ‖(∑ n ∈ Icc 1 ⌊u⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)) +
        ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ):ℂ)*(u:ℂ)^z*mellin X⁻¹ z/z‖ ≤
        11*Real.log (3*X+7) +
        (32*Real.sqrt u*Real.exp (X⁻¹/2)*(Real.log ((q:ℝ)*T)+6)/((X⁻¹)^2*T^2)
          + 16*(Real.log ((q:ℝ)*u/X⁻¹)+4)^2) := by
  have hd : X⁻¹ ≤ (1:ℝ)/2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ (by linarith : 0 < X) (by norm_num)]
    linarith
  obtain ⟨Z,hZ,H⟩ := Conjectures.Goldbach.GmSmoothedExplicitFormula hgrh q χ hq hχ u X⁻¹ T
    (by linarith) (inv_pos.mpr (by linarith)) hd hT
  refine ⟨Z,hZ,?_⟩
  have H₁ := sharp_vs_formula_weight χ X u hX hu hu'
  have tri (A B C : ℂ) : ‖A+C‖ ≤ ‖A-B‖ + ‖B+C‖ := by
    rw [show A+C = (A-B)+(B+C) by ring]
    exact norm_add_le _ _
  exact (tri _ _ _).trans (add_le_add H₁ H)

theorem halfPlane (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ)
    (hr : 1/2 < z.re) (hrg : χ ≠ 1 ∨ z ≠ 1) : χ.LFunction z ≠ 0 := by
  rcases lt_or_ge z.re 1 with hl | hl
  · intro hz
    exact hr.ne' (LFunction_eq_zero_re q χ z (by linarith) hl hz)
  · exact χ.LFunction_ne_zero_of_one_le_re hrg hl

lemma scalar {X q x : ℝ} (hn : 4 ≤ X) (hq : 2 ≤ q) (hd : q ≤ X) (hx : 2 ≤ x) (hu : x ≤ X) :
    11*Real.log (3*X+7) +
      (32*Real.sqrt x*Real.exp (X⁻¹/2)*(Real.log (q*H X)+6)/((X⁻¹)^2*H X^2)
        + 16*(Real.log (q*x/X⁻¹)+4)^2) ≤ 20000 * Real.log X ^ 2 := by
  have hp : 0 < X := by linarith
  have hqp : 0 < q := by linarith
  have hxp : 0 < x := by linarith
  have hl : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hp]
    linarith [Real.exp_one_lt_d9]
  have hl0 : 0 < Real.log X := by linarith
  have hsq : Real.sqrt X ≤ X := by
    nlinarith only [Real.sq_sqrt hp.le,hn]
  have hs : Real.sqrt x ≤ X := (Real.sqrt_le_sqrt hu).trans hsq
  have he : Real.exp (X⁻¹/2) ≤ 3 := by
    refine (Real.exp_le_exp.mpr ?_).trans (by linarith [Real.exp_one_lt_d9])
    have h : X⁻¹ ≤ 1 := by rw [inv_le_one₀ hp]; linarith
    linarith
  have hc : (X⁻¹)^2*H X^2 = X := by
    rw [H, mul_pow, Real.sq_sqrt hp.le, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp.ne',
      one_pow, one_mul]
  have log3 {y : ℝ} (h : 0 < y) (h' : y ≤ X^3) : Real.log y ≤ 3*Real.log X := by
    have := Real.log_le_log h h'
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  have h1 : Real.log (3*X+7) ≤ 3*Real.log X := by
    apply log3 (by positivity)
    have hxx : 4*X ≤ X^2 := by nlinarith
    nlinarith only [hn,hxx,mul_le_mul_of_nonneg_left hxx hp.le]
  have h2 : Real.log (q*H X) ≤ 3*Real.log X := by
    unfold H
    apply log3 (by positivity)
    rw [show X^3 = X*(X*X) by ring]
    gcongr
  have h3 : Real.log (q*x/X⁻¹) ≤ 3*Real.log X := by
    rw [div_inv_eq_mul]
    apply log3 (by positivity)
    rw [show X^3 = X*X*X by ring]
    gcongr
  have h3' : 0 ≤ Real.log (q*x/X⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
  have ht : 32*Real.sqrt x*Real.exp (X⁻¹/2)*(Real.log (q*H X)+6)/((X⁻¹)^2*H X^2)
      ≤ 864*Real.log X := by
    rw [hc,div_le_iff₀ hp]
    calc
      _ ≤ 32*X*3*(9*Real.log X) := by
        apply le_trans (mul_le_mul_of_nonneg_left (show Real.log (q*H X)+6 ≤ 9*Real.log X by linarith) (by positivity : 0 ≤ 32*Real.sqrt x*Real.exp (X⁻¹/2)))
        gcongr
      _ = 864 * Real.log X * X := by ring
  have ht' : (Real.log (q*x/X⁻¹)+4)^2 ≤ (7*Real.log X)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith only [hl,h1,ht,ht',mul_le_mul_of_nonneg_right hl hl0.le]

end Desmooth

theorem sharp {N q : ℕ} [NeZero q] (hn : 4 ≤ N) (hq : 2 ≤ q) (hd : q ≤ N)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (B : Finset ℂ) (hb : zs χ (H N) B)
    (x : ℝ) (hx : 2 ≤ x) (hu : x ≤ N) :
    ‖psi χ x + smooth χ N B x‖ ≤ 20000 * Real.log N ^ 2 := by
  have hn' : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have ht : 2 ≤ H N :=
    (show (2:ℝ) ≤ N by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by linarith)))
  obtain ⟨Z,hZ,h⟩ := Desmooth.sharp_finite_zero_formula Desmooth.halfPlane χ hq hp N x (H N)
    (by linarith) hx (by linarith) ht
  have hz : Z = B := Finset.ext fun z => (hZ z).trans (hb z).symm
  subst Z
  have hsum : psi χ x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum]
  have hM (z : ℂ) : M N z = GoldbachR581.Triangular.mellin (N:ℝ)⁻¹ z := by
    simp only [M, GoldbachR581.Triangular.mellin, one_div, neg_div]
  simp only [smooth,m,hM]
  exact h.trans (Desmooth.scalar hn' (by exact_mod_cast hq) (by exact_mod_cast hd) hx hu)

end TSP
end

noncomputable section
open Finset MeasureTheory
namespace TSP

theorem psi_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (psi χ) volume 2 x ∧ (∫ t in (2:ℝ)..x, psi χ t) = A χ x := by
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
  let g := fun n : ℕ => (Set.Ici (n : ℝ)).indicator (fun _ => a n)
  have hfun : Set.EqOn (psi χ) (fun t => ∑ n ∈ Icc 1 ⌊x⌋₊, g n t) (Set.Icc 2 x) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by norm_num) ht.1
    change (∑ n ∈ Icc 1 ⌊t⌋₊, a n) = _
    calc
      _ = ∑ n ∈ Icc 1 ⌊t⌋₊, g n t := by
        refine sum_congr rfl fun n hn => ?_
        exact (Set.indicator_of_mem (Set.mem_Ici.mpr ((Nat.le_floor_iff ht0).mp
          (mem_Icc.mp hn).2)) (fun _ => a n)).symm
      _ = _ := by
        apply sum_subset
        · intro n hn
          exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.floor_mono ht.2)⟩
        · intro n hn hnt
          exact Set.indicator_of_notMem (fun h => hnt (mem_Icc.mpr
            ⟨(mem_Icc.mp hn).1, (Nat.le_floor_iff ht0).mpr (Set.mem_Ici.mp h)⟩)) _
  have hg : ∀ n ∈ Icc 1 ⌊x⌋₊, Integrable (g n) (volume.restrict (Set.Icc 2 x)) :=
    fun n _ => IntegrableOn.indicator (integrableOn_const (C := a n) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ici
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx,
      integrableOn_congr_fun hfun measurableSet_Icc]
    exact integrable_finsetSum _ hg
  rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc hfun, integral_finsetSum _ hg]
  refine sum_congr rfl fun n hn => ?_
  dsimp only [g]
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_const]
  by_cases h1 : n = 1
  · simp [h1, a]
  have h2 : (2 : ℝ) ≤ n := by
    have h := (mem_Icc.mp hn).1
    exact_mod_cast (show 2 ≤ n by omega)
  have hi : Set.Icc 2 x ∩ Set.Ici (n : ℝ) = Set.Icc (n : ℝ) x := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h2.trans h.1, h.2⟩, h.1⟩⟩
  have hnx := (Nat.le_floor_iff (show 0 ≤ x by linarith)).mp (mem_Icc.mp hn).2
  rw [hi, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hnx), Complex.real_smul,
    Complex.ofReal_mul, mul_assoc]

theorem intPsi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 2 ≤ x) :
    (∫ t in (2:ℝ)..x, psi χ t) = A χ x := (psi_pair χ x hx).2

theorem psiInt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (psi χ) MeasureTheory.volume 2 x := (psi_pair χ x hx).1

theorem stepPower (z : ℂ) {x : ℝ} (hx : 0 < x) :
    (x:ℂ)^(z+1) = Complex.exp (z * (Real.log x : ℂ)) * (x:ℂ) := by
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_add z 1 hx', Complex.cpow_one, Complex.cpow_def_of_ne_zero hx',
    Complex.ofReal_log hx.le, mul_comm z]

theorem twin (a z : ℂ) (hz : 0 < z.re) {X : ℝ} (hx : 0 < X) :
    ((∫ t in (2:ℝ)..X, a * (t:ℂ)^z * M X z / z) -
      2 * (∫ t in (2:ℝ)..X/2, a * (t:ℂ)^z * M X z / z)) / (X:ℂ) =
      a * M X z * (K X z + E X z) := by
  have hw : -1 < z.re := by linarith
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_cpow (Or.inl hw), Complex.ofReal_ofNat]
  rw [stepPower z hx, stepPower z (half_pos hx), Complex.ofReal_div, Complex.ofReal_ofNat]
  have hX : (X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hz1 : z+1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  unfold K E
  field_simp
  ring

theorem intCor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X : ℝ}
    (B : Finset ℂ) (hb : zs χ (H X) B) (hx : 0 < X) :
    ((∫ t in (2:ℝ)..X, smooth χ X B t) -
      2 * (∫ t in (2:ℝ)..X/2, smooth χ X B t)) / (X:ℂ) = corSum χ X B := by
  have hf (x : ℝ) : ∀ z ∈ B, IntervalIntegrable
      (fun t : ℝ => m χ z * (t:ℂ)^z * M X z / z) volume 2 x := by
    intro z hz
    exact ((((Complex.continuous_ofReal_cpow_const ((hb z).mp hz).1).intervalIntegrable _ _
      ).const_mul _).mul_const _).div_const _
  unfold smooth corSum
  rw [intervalIntegral.integral_finsetSum (hf X), intervalIntegral.integral_finsetSum (hf (X/2)),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact sum_congr rfl fun z hz => twin _ z ((hb z).mp hz).1 hx

theorem integrated {N q : ℕ} [NeZero q] (hn : 4 ≤ N) (χ : DirichletCharacter ℂ q)
    (B : Finset ℂ) (hb : zs χ (H N) B)
    (h : ∀ x : ℝ, 2 ≤ x → x ≤ N → ‖psi χ x + smooth χ N B x‖ ≤ 20000 * Real.log N ^ 2) :
    ‖tent χ N + corSum χ N B‖ ≤ 40000 * Real.log N ^ 2 := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hpos : (0:ℝ) < N := by linarith
  have h2 : (2:ℝ) ≤ N := by linarith
  have hhalf : (2:ℝ) ≤ (N:ℝ) / 2 := by linarith
  let F := fun x : ℝ => ∫ t in (2:ℝ)..x, psi χ t + smooth χ N B t
  have hf (x : ℝ) (hx : 2 ≤ x) : F x = A χ x + ∫ t in (2:ℝ)..x, smooth χ N B t := by
    have hi : IntervalIntegrable (smooth χ N B) volume 2 x := by
      have hs : Continuous (smooth χ N B) := by
        unfold smooth
        apply continuous_finsetSum _ fun z hz => ?_
        exact (((Complex.continuous_ofReal_cpow_const ((hb z).mp hz).1).const_mul _).mul_const _
          ).div_const _
      exact hs.intervalIntegrable _ _
    unfold F
    rw [intervalIntegral.integral_add (psiInt χ x hx) hi, intPsi χ x hx]
  have hbnd (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ N) :
      ‖F x‖ ≤ 20000 * Real.log N ^ 2 * x := by
    calc
      _ ≤ 20000 * Real.log N ^ 2 * |x - 2| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [Set.uIoc_of_le hx] at ht
        exact h t ht.1.le (ht.2.trans hx')
      _ ≤ _ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : tent χ N + corSum χ N B = (F N - 2 * F ((N:ℝ)/2)) / (N:ℂ) := by
    rw [hf N h2, hf _ hhalf, ← intCor χ B hb hpos]
    unfold tent
    simp only [Complex.ofReal_natCast]
    ring
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  exact (add_le_add (hbnd N h2 le_rfl) (mul_le_mul_of_nonneg_left
    (hbnd _ hhalf (half_le_self hpos.le)) (by norm_num : (0:ℝ) ≤ 2))).trans (by ring_nf; exact le_rfl)

end TSP
end

noncomputable section
open Finset DirichletCharacter
namespace TSP
open scoped Classical

lemma t_taylor (u : ℂ) (hp : 0 < ‖u‖) (hu : ‖u‖ ≤ 1) :
    let V := (Complex.exp u - Complex.exp (-u))/(2*u)
    ‖V^2 - 1‖ ≤ 15*‖u‖^2 ∧ ‖V^2‖ ≤ 16 := by
  intro V
  have h1 : ‖V - 1‖ ≤ 3*‖u‖^2 := by
    have h : 2*u ≠ 0 := mul_ne_zero two_ne_zero (norm_pos_iff.mp hp)
    unfold V
    rw [div_sub_one h,norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by positivity)]
    have he (w : ℂ) (hw : ‖w‖ = ‖u‖) :
        ‖Complex.exp w - (1+w+w^2/2)‖ ≤ ‖u‖^3 * 3 := by
      have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
      norm_num [sum_range_succ,Nat.factorial,hw] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr hu).trans (by linarith [Real.exp_one_lt_d9])) (by positivity))
    rw [show Complex.exp u - Complex.exp (-u) - 2*u =
      (Complex.exp u - (1+u+u^2/2)) - (Complex.exp (-u) - (1+(-u)+(-u)^2/2)) by ring]
    exact (norm_sub_le ..).trans ((add_le_add (he u rfl) (he (-u) (norm_neg _))).trans_eq (by ring))
  have h2 : ‖V‖ ≤ 4 := by
    have b := norm_le_norm_sub_add V 1
    rw [norm_one] at b
    nlinarith [pow_le_one₀ hp.le hu (n:=2)]
  constructor
  · rw [show V^2-1=(V-1)*(V+1) by ring,norm_mul]
    have h3 : ‖V+1‖ ≤ 5 := (norm_add_le ..).trans (by rw [norm_one]; linarith)
    exact (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)

lemma t_repr {X : ℝ} (hx : 4 ≤ X) {z : ℂ} (hr : z.re = 1/2) :
    let u := z / ((2*X:ℝ) : ℂ)
    M X z = ((Complex.exp u - Complex.exp (-u))/(2*u))^2 ∧
    ‖u‖ = ‖z‖ / (2*X) ∧ 0 < ‖u‖ ∧ |u.re| ≤ 1 := by
  intro u
  have hx0 : 0 < X := by linarith
  have hz : 0 < ‖z‖ := by linarith [Complex.re_le_norm z]
  have hn : ‖u‖ = ‖z‖ / (2*X) := by
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine ⟨?_, hn, by rw [hn]; positivity, ?_⟩
  · have h1 : ((((1/X) / 2 : ℝ) : ℂ) * z) = u := by unfold u; push_cast; ring
    have h2 : (((-(1/X) / 2 : ℝ) : ℂ) * z) = -u := by unfold u; push_cast; ring
    have h3 : (((1/X : ℝ) : ℂ) * z) = 2*u := by unfold u; push_cast; ring
    rw [M,h1,h2,h3]
  · unfold u
    rw [Complex.div_ofReal_re,hr,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith

lemma t_ker {X : ℝ} (hx : 4 ≤ X) {z : ℂ} (hr : z.re = 1/2) :
    ‖K X z‖ ≤ 2*Real.sqrt X / ‖z‖^2 ∧ ‖E X z‖ ≤ 4/(X*‖z‖^2) := by
  have hx0 : 0 < X := by linarith
  have hz : 0 < ‖z‖ := by linarith [Complex.re_le_norm z]
  have hz' : ‖z‖ ≤ ‖z+1‖ := by
    have hh : ‖z‖^2 ≤ ‖z+1‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,
        Complex.add_im,Complex.one_im,add_zero,hr]
      norm_num
    nlinarith [norm_nonneg (z+1)]
  have hd : ‖z‖^2 ≤ ‖z*(z+1)‖ := by rw [norm_mul,sq]; gcongr
  constructor
  · have he (x : ℝ) (h1 : 0 < x) (h2 : x ≤ X) :
        ‖Complex.exp (z * (Real.log x : ℂ))‖ ≤ Real.sqrt X := by
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,hr,one_div,inv_mul_eq_div,Real.exp_half,Real.exp_log h1]
      exact Real.sqrt_le_sqrt h2
    rw [K,norm_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) hd
    exact (norm_sub_le ..).trans ((add_le_add (he X hx0 le_rfl)
      (he (X/2) (by positivity) (by linarith))).trans_eq (by ring))
  · have he : ‖(2:ℂ)^(z+1)‖ ≤ 4 := by
      have h := Complex.norm_natCast_cpow_of_pos (by norm_num : (0:ℕ)<2) (z+1)
      push_cast at h
      rw [h,Complex.add_re,Complex.one_re,hr]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1:ℝ)/2+1 ≤ 2)).trans_eq (by norm_num)
    rw [E,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
    exact div_le_div₀ (by norm_num) he (by positivity) (mul_le_mul_of_nonneg_left hd hx0.le)

lemma t_low {X : ℝ} (hx : 4 ≤ X) {z : ℂ} (hr : z.re = 1/2) (hi : |z.im| ≤ X) :
    ‖M X z * (K X z + E X z) - K X z‖ ≤ 300 / X := by
  let u := z / ((2*X:ℝ) : ℂ)
  have hx0 : 0 < X := by linarith
  have hz0 : 1/2 ≤ ‖z‖ := hr ▸ Complex.re_le_norm z
  have hz : 0 < ‖z‖ := by linarith
  have hxs : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hx0.le]
  obtain ⟨hM,hn,hp,_⟩ := t_repr hx hr
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [hn,div_le_iff₀ (by positivity)]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hr,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  obtain ⟨hm,hm'⟩ := t_taylor u hp hu
  change M X z = ((Complex.exp u - Complex.exp (-u))/(2*u))^2 at hM
  rw [←hM] at hm hm'
  have hnu : ‖u‖ = ‖z‖/(2*X) := hn
  rw [hnu] at hm
  obtain ⟨hk,he⟩ := t_ker hx hr
  rw [show M X z * (K X z + E X z) - K X z =
    (M X z - 1)*K X z + M X z * E X z by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  have hb : 15 * (‖z‖/(2*X))^2 * (2*Real.sqrt X / ‖z‖^2) ≤ 8/X := by
    field_simp
    linarith
  have hc : 16*(4/(X*‖z‖^2)) ≤ 256/X := by
    field_simp
    nlinarith
  refine (add_le_add ((mul_le_mul hm hk (norm_nonneg _) (by positivity)).trans hb)
    ((mul_le_mul hm' he (norm_nonneg _) (by norm_num)).trans hc)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hx0.le

lemma t_high {X : ℝ} (hx : 4 ≤ X) {z : ℂ} (hr : z.re = 1/2) (hi : X ≤ |z.im|) :
    ‖M X z * (K X z + E X z)‖ ≤ 216 / H X := by
  let u := z / ((2*X:ℝ) : ℂ)
  have hx0 : 0 < X := by linarith
  have hz0 := hi.trans (Complex.abs_im_le_norm z)
  have hz : 0 < ‖z‖ := by linarith
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  obtain ⟨hM,hn,hp,hu⟩ := t_repr hx hr
  have hm : ‖M X z‖ ≤ 36 := by
    rw [hM,norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (show _ ≤ (6:ℝ) from ?_) 2).trans_eq (by norm_num)
    rw [norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by positivity)]
    have he (v : ℂ) (hv : v.re ≤ 1) : ‖Complex.exp v‖ ≤ 3 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hv).trans (by linarith [Real.exp_one_lt_d9])
    have h1 := he u ((le_abs_self _).trans hu)
    have h2 := he (-u) (by rw [Complex.neg_re]; exact (neg_le_abs _).trans hu)
    have h3 : 1 ≤ 2 * ‖u‖ := by
      unfold u
      rw [hn]
      field_simp
      linarith
    refine (norm_sub_le ..).trans ?_
    change ‖Complex.exp u‖ + ‖Complex.exp (-u)‖ ≤ 6*(2*‖u‖)
    linarith
  obtain ⟨hk,he⟩ := t_ker hx hr
  have hk' : ‖K X z‖ ≤ 2*Real.sqrt X / X^2 :=
    hk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hx0.le hz0 2))
  have he' : ‖E X z‖ ≤ 4*Real.sqrt X / X^2 := by
    refine he.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) ?_)
    exact (pow_le_pow_left₀ hx0.le hz0 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  rw [norm_mul]
  refine (mul_le_mul hm ((norm_add_le ..).trans (add_le_add hk' he')) (norm_nonneg _)
    (by norm_num)).trans_eq ?_
  unfold H
  field_simp
  nlinarith [Real.sq_sqrt hx0.le]

lemma t_mass {N q : ℕ} [NeZero q] (hn : 4 ≤ N) (hd : q ≤ N)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {T : ℝ} (ht : 1 ≤ T) (B : Finset ℂ)
    (hb : ∀ z ∈ B, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0) :
    (∑ z ∈ B, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      12 * T * Real.log ((N:ℝ)*T) := by
  obtain ⟨Z,hZ,hnum⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hp (2*T) (by linarith)
  have hsub : B ⊆ Z := by
    intro z hz
    obtain ⟨hr,hu,hi,hzero⟩ := hb z hz
    exact (hZ z).mpr ⟨hr,hu,by linarith,hzero⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  push_cast at hnum
  exact THZ.scalar (by exact_mod_cast NeZero.pos q) (by exact_mod_cast hd)
    (by exact_mod_cast hn) ht hnum

lemma t_norm {N q : ℕ} [NeZero q] (hn : 4 ≤ N) (hd : q ≤ N)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {T : ℝ} (ht : 1 ≤ T) (B : Finset ℂ)
    (hb : ∀ z ∈ B, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0)
    (A : ℝ) (ha : 0 ≤ A) (f : ℂ → ℂ)
    (hf : ∀ z ∈ B, ‖f z‖ ≤ A/T) :
    ‖∑ z ∈ B, m χ z * f z‖ ≤ 12 * A * Real.log ((N:ℝ)*T) := by
  have ht0 : 0 < T := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (∑ z ∈ B, (analyticOrderNatAt χ.LFunction z : ℝ)) * (A/T) := by
      rw [sum_mul]
      refine sum_le_sum fun z hz => ?_
      rw [norm_mul,m,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hf z hz) (Nat.cast_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (t_mass hn hd χ hp ht B hb) (by positivity :
      0 ≤ A/T)).trans_eq (by field_simp)

theorem tail {N q : ℕ} [NeZero q] (hn : 4 ≤ N) (hq : 2 ≤ q) (hd : q ≤ N)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (B D : Finset ℂ)
    (hb : zs χ (H N) B) (hdz : zs χ N D) :
    ‖corSum χ N B - mainSum χ N D‖ ≤ 20000 * Real.log N ^ 2 := by
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast ((by omega : 1 ≤ q).trans hd)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hN : (N:ℝ) ≤ H N := le_mul_of_one_le_right hn0.le (Real.one_le_sqrt.mpr h1)
  have hh0 := h1.trans hN
  have hsub : D ⊆ B := by
    intro z hz
    obtain ⟨hr,hu,hi,he⟩ := (hdz z).mp hz
    exact (hb z).mpr ⟨hr,hu,hi.trans hN,he⟩
  let F := fun z : ℂ => M N z * (K N z + E N z)
  have hlo : ‖∑ z ∈ D, m χ z * (F z - K N z)‖ ≤
      12 * 300 * Real.log ((N:ℝ)*N) := by
    refine t_norm hn hd χ hp h1 D (fun z hz => (hdz z).mp hz) 300 (by norm_num)
      (fun z => F z - K N z) ?_
    intro z hz
    obtain ⟨hr,hu,hi,he⟩ := (hdz z).mp hz
    exact t_low h4 (LFunction_eq_zero_re q χ z hr hu he) hi
  have hhi : ‖∑ z ∈ B \ D, m χ z * F z‖ ≤
      12 * 216 * Real.log ((N:ℝ)*H N) := by
    refine t_norm hn hd χ hp hh0 (B \ D)
      (fun z hz => (hb z).mp (mem_sdiff.mp hz).1) 216 (by norm_num) F ?_
    intro z hz
    obtain ⟨hzb,hzd⟩ := mem_sdiff.mp hz
    obtain ⟨hr,hu,_,he⟩ := (hb z).mp hzb
    exact t_high h4 (LFunction_eq_zero_re q χ z hr hu he)
      (le_of_not_ge fun hi => hzd ((hdz z).mpr ⟨hr,hu,hi,he⟩))
  have heq : corSum χ N B - mainSum χ N D =
      (∑ z ∈ B \ D, m χ z * F z) + ∑ z ∈ D, m χ z * (F z - K N z) := by
    simp only [mul_sub,sum_sub_distrib,←add_sub_assoc,sum_sdiff hsub,
      corSum,mainSum,F,mul_assoc]
  rw [heq]
  refine (norm_add_le ..).trans ((add_le_add hhi hlo).trans ?_)
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hs0 := Real.sqrt_pos_of_pos hn0
  rw [H,Real.log_mul hn0.ne' (mul_pos hn0 hs0).ne',
    Real.log_mul hn0.ne' hs0.ne',Real.log_sqrt hn0.le,Real.log_mul hn0.ne' hn0.ne']
  nlinarith

end TSP
end

noncomputable section
namespace TSP
namespace ZetaAux
open Finset DirichletCharacter

def model (χ : DirichletCharacter ℂ 1) (B : Finset ℂ) (x : ℝ) :=
  ((x^2/2 : ℝ) : ℂ) - ∑ z ∈ B, m χ z * (x : ℂ)^(z+1) / (z*(z+1))

lemma scale (χ : DirichletCharacter ℂ 1) (B : Finset ℂ) {X x : ℝ}
    (hb : zs χ X B) (hX : 3 ≤ X) (hx : 2 ≤ x) :
    ‖A χ x - model χ B x‖ ≤ 2*x^2*(Real.log X+5)/X + 4*x := by
  obtain ⟨Z,hZ,h⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x X hx hX
  have hB : Z = B := by
    ext z
    rw [hZ,hb z,LFunction_modOne_eq]
  subst Z
  simpa only [A,model,m,modOne_eq_one',mul_one,LFunction_modOne_eq,Complex.ofReal_sum] using h

lemma pow_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ)^(z+1) = Complex.exp (z * (Real.log x : ℂ)) * (x : ℂ) := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_add z 1 hn, Complex.cpow_one, Complex.cpow_def_of_ne_zero hn,
    Complex.ofReal_log hx.le, mul_comm (Complex.log (x:ℂ)) z]

lemma two_scales (χ : DirichletCharacter ℂ 1) (B : Finset ℂ) {X : ℝ} (hX : 0 < X) :
    model χ B X - 2 * model χ B (X/2) = (X:ℂ)*((X:ℂ)/4 - mainSum χ X B) := by
  unfold model mainSum
  rw [mul_sub (2:ℂ),sub_sub_sub_comm,mul_sub (X:ℂ),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  · push_cast
    ring
  · apply Finset.sum_congr rfl
    intro z _
    rw [pow_exp hX,pow_exp (show 0 < X/2 by positivity),K,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring

lemma estimate {X : ℝ} (hX : 4 ≤ X) (u v : ℂ)
    (hu : ‖u‖ ≤ 2*X^2*(Real.log X+5)/X + 4*X)
    (hv : ‖v‖ ≤ 2*(X/2)^2*(Real.log X+5)/X + 4*(X/2)) :
    ‖(u - 2*v)/(X:ℂ)‖ ≤ 100*Real.log X^2 := by
  have hp : 0 < X := by linarith
  have hl : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hp]
    linarith [Real.exp_one_lt_d9]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  calc
    _ ≤ (‖u‖ + ‖2*v‖)/X := div_le_div_of_nonneg_right (norm_sub_le _ _) hp.le
    _ ≤ ((2*X^2*(Real.log X+5)/X + 4*X) +
          2*(2*(X/2)^2*(Real.log X+5)/X + 4*(X/2)))/X := by
      rw [norm_mul,Complex.norm_ofNat]
      gcongr
    _ = 3*Real.log X + 23 := by field_simp; ring
    _ ≤ _ := by nlinarith only [hl]

end ZetaAux

theorem principal {N : ℕ} (hn : 4 ≤ N) (χ : DirichletCharacter ℂ 1) (B : Finset ℂ)
    (hb : zs χ N B) :
    ‖tent χ N - ((N:ℂ)/4 - mainSum χ N B)‖ ≤ 100 * Real.log N ^ 2 := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hu := ZetaAux.scale χ B hb (by linarith) (show 2 ≤ (N:ℝ) by linarith)
  have hv := ZetaAux.scale χ B hb (by linarith) (show 2 ≤ (N:ℝ)/2 by linarith)
  have he := ZetaAux.estimate hn' _ _ hu hv
  have heq : (A χ N - ZetaAux.model χ B N) - 2*(A χ ((N:ℝ)/2) - ZetaAux.model χ B ((N:ℝ)/2)) =
      (A χ N - 2*A χ ((N:ℝ)/2)) - (N:ℂ)*((N:ℂ)/4 - mainSum χ N B) := by
    have h := ZetaAux.two_scales χ B hp
    rw [Complex.ofReal_natCast] at h
    rw [← h]
    ring
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [heq,Complex.ofReal_natCast,sub_div,mul_div_cancel_left₀ _ hn0] at he
  simpa only [tent,Complex.ofReal_natCast] using he

end TSP
end

noncomputable section
namespace TSP
open Finset DirichletCharacter

lemma eulerA {N : ℕ} [NeZero N] (hn : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor] (x : ℝ) (hx : 2 ≤ x) (hu : x ≤ N) :
    ‖A χ x - A χ.primitiveCharacter x‖ ≤ 2 * Real.log N ^ 2 * x := by
  rw [← intPsi χ x hx,← intPsi χ.primitiveCharacter x hx,← intervalIntegral.integral_sub
    (psiInt χ x hx) (psiInt χ.primitiveCharacter x hx)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * Real.log N ^ 2) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le hx] at ht
    exact initial hn χ t ht.1.le (ht.2.trans hu)
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith : 0 ≤ x-2)]; linarith)
    (by positivity)

lemma eulerTent {N : ℕ} [NeZero N] (hn : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor] :
    ‖tent χ N - tent χ.primitiveCharacter N‖ ≤ 4 * Real.log N ^ 2 := by
  have h : (4:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ := eulerA hn χ N (by linarith) le_rfl
  have h₂ := eulerA hn χ ((N:ℝ)/2) (by linarith) (by linarith)
  unfold tent
  rw [← sub_div,sub_sub_sub_comm,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ (by linarith : 0 < (N:ℝ)), ← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith

lemma transfer {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) [NeZero χ.conductor]
    (D : Finset ℂ) (hd : zs χ N D) :
    zs χ.primitiveCharacter N D ∧ mainSum χ N D = mainSum χ.primitiveCharacter N D := by
  have haux (z : ℂ) (hr : 0 < z.re) (hu : z.re < 1) := by
    have h := FixedTransfer.changeLevel_zero_order χ.conductor_dvd_level χ.primitiveCharacter
      hr (by intro e; simp [e] at hu)
    rw [χ.changeLevel_primitiveCharacter] at h
    exact h
  constructor
  · intro z
    rw [hd z]
    constructor
    · rintro ⟨ha,hb,hc,he⟩
      exact ⟨ha,hb,hc,(haux z ha hb).1.mp he⟩
    · rintro ⟨ha,hb,hc,he⟩
      exact ⟨ha,hb,hc,(haux z ha hb).1.mpr he⟩
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨ha,hb,_,_⟩ := (hd z).mp hz
  unfold m
  rw [(haux z ha hb).2]

end TSP
end

noncomputable section
namespace TSP
open Finset DirichletCharacter

lemma primitive_bound
    {N q : ℕ} [NeZero q] (hn : 4 ≤ N) (hd : q ≤ N) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (D : Finset ℂ) (hD : zs χ N D) :
    ‖tent χ N - ((if q = 1 then (N:ℂ)/4 else 0) - mainSum χ N D)‖ ≤
      60000 * Real.log N ^ 2 := by
  by_cases hq : q = 1
  · subst q
    rw [ite_eq_left rfl]
    exact (principal hn χ D hD).trans (by gcongr; norm_num)
  rw [ite_eq_right hq,zero_sub,sub_neg_eq_add]
  have hq' : 2 ≤ q := by have := NeZero.pos q; omega
  obtain ⟨B,hB⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset χ (H N)
  have h := integrated hn χ B hB (sharp hn hq' hd χ hp B hB)
  have hh := tail hn hq' hd χ hp B D hB hD
  rw [show tent χ N + mainSum χ N D =
    (tent χ N + corSum χ N B) - (corSum χ N B - mainSum χ N D) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

lemma conclude
    {N : ℕ} [NeZero N] (hn : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    (D : Finset ℂ) (hD : zs χ N D) :
    ‖tent χ N - ((if χ = 1 then (N:ℂ)/4 else 0) - mainSum χ N D)‖ ≤
      60004 * Real.log N ^ 2 := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := Nat.le_of_dvd (NeZero.pos N) χ.conductor_dvd_level
  obtain ⟨hs,heq⟩ := transfer χ D hD
  have h := primitive_bound hn hd χ.primitiveCharacter χ.primitiveCharacter_isPrimitive D hs
  have hmem : (if χ = 1 then (N:ℂ)/4 else 0) =
      (if χ.conductor = 1 then (N:ℂ)/4 else 0) := by
    simp only [χ.eq_one_iff_conductor_eq_one]
  rw [heq,hmem,← sub_add_sub_cancel _ (tent χ.primitiveCharacter N)]
  exact (norm_add_le _ _).trans (by linarith [eulerTent hn χ])

end TSP
end

theorem Conjectures.Goldbach.FerrNextTentExplicitSpectrum : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    let K := fun z : ℂ => (Complex.exp (z * (Real.log (N:ℝ) : ℂ)) - Complex.exp (z * (Real.log ((N:ℝ)/2) : ℂ))) / (z * (z+1))
    let M := fun χ : DirichletCharacter ℂ N => if χ = 1 then (N:ℂ)/4 else 0
    let Z := fun (χ : DirichletCharacter ℂ N) (z : ℂ) => 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ (N:ℝ) ∧ DirichletCharacter.LFunction χ z = 0
    let G := fun (B : DirichletCharacter ℂ N → Finset ℂ) (χ : DirichletCharacter ℂ N) => M χ - ∑ z ∈ B χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℂ) * K z
    ∀ χ : DirichletCharacter ℂ N, ∃ B : DirichletCharacter ℂ N → Finset ℂ,
    (∀ ξ : DirichletCharacter ℂ N, ∀ z : ℂ, z ∈ B ξ ↔ Z ξ z) ∧ ‖F L χ - G B χ‖ ≤ C * Real.log (N:ℝ)^2) := by
  classical
  refine ⟨60004, by norm_num, ?_⟩
  intro N inst hn he W L F K M Z G χ
  choose B hB using fun ξ : DirichletCharacter ℂ N =>
    GoldbachZeroCount.exists_nontrivial_character_zero_finset ξ (N:ℝ)
  refine ⟨B,hB,?_⟩
  have heq : F L χ = TSP.tent χ N := TSP.tent_id hn he χ
  rw [heq]
  exact TSP.conclude hn χ (B χ) (hB χ)
