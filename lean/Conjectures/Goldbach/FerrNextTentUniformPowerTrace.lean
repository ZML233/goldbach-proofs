import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Uniform twisted trace for the tent weight.

tracePair extends FerrNextLogTracePair by @zcxiaobao (a846f9695cab4f24a0b0b9642a50d44c3132a604) to arbitrary real weights.
powerMass restates FerrNextTentHigherPowerMass by @jinyouzhi (8dade9f93501ea1697ef624885d9fa917fa71e8f) in a local namespace.
Both sources are in CGandGameEngineLearner/goldbach-proofs.
-/

namespace UPT
lemma tracePair {N : ℕ} [NeZero N] (w : (ZMod N)ˣ → ℝ) :
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    ∀ η : DirichletCharacter ℂ N, T η = (d : ℂ) * ∑ a : (ZMod N)ˣ, ((w a * w (-a) : ℝ) : ℂ) * η (a : ZMod N) := by
  classical
  intro F T d
  let f := fun a : (ZMod N)ˣ => (w a : ℂ)
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  have trace (η : DirichletCharacter ℂ N) : T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f a * f (-a) * η (a : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (F χ)*(∑ b : (ZMod N)ˣ, f b * (χ*η) (b:ZMod N))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (∑ a : (ZMod N)ˣ, f a * χ (a:ZMod N)) * (f b * (χ*η) (b:ZMod N))) = _
    simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : (ZMod N)ˣ, (f b*f a*η (b:ZMod N)) * (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ ((↑(-b)):ZMod N))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have hf : star (f a) = f a := by simp [f]
      have neg : χ ((↑(-b)):ZMod N)=χ (-1)*χ (b:ZMod N) := by rw [←map_mul]; simp
      rw [hf, MulChar.mul_apply, neg]
      ring
    · simp only [ort]; simp; ring
  intro η
  simpa [f,d] using trace η

lemma powerMass : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    (∑ k ∈ Finset.range N, W k * |L k - P k|) ≤ C * Real.sqrt (N:ℝ)) := by

  classical
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|+1, by positivity, ?_⟩
  intro N hN h4 _ W P L
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw (k : ℕ) : W k ≤ 1 := by
    unfold W
    rw [div_le_iff₀ hn,one_mul]
    exact_mod_cast (min_le_right k (N-k)).trans (Nat.sub_le N k)
  refine le_trans ?_ ((hC (N:ℝ)).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (by linarith : |C| ≤ |C|+1)) (by positivity)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
  have hs : Finset.range N ⊆ Finset.Iic N := fun k hk =>
    Finset.mem_Iic.mpr (Finset.mem_range.mp hk).le
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs ?_) ?_
  · intro k _ _
    exact mul_nonneg (by unfold W;positivity) (abs_nonneg _)
  rw [show Finset.Iic N = insert 0 (Finset.Ioc 0 N) by ext k;simp,
    Finset.sum_insert (by simp)]
  simp only [show W 0 = 0 by simp [W],zero_mul,zero_add]
  rw [Nat.floor_natCast]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
  by_cases hp : k.Prime
  · simp [P,L,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp [P,L,hp,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw k)

lemma massOnUnits {N : ℕ} [NeZero N] (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ a : (ZMod N)ˣ, f (a : ZMod N).val) ≤ ∑ k ∈ Finset.range N, f k := by
  let g := fun a : (ZMod N)ˣ => (a : ZMod N).val
  have hi : Function.Injective g := (ZMod.val_injective N).comp Units.val_injective
  have hs : Finset.univ.image g ⊆ Finset.range N := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  rw [← Finset.sum_image (f := f) (s := Finset.univ) hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => hf k)

end UPT

noncomputable section
namespace UPT
open Finset

lemma perturb {N : ℕ} [NeZero N] (w v : (ZMod N)ˣ → ℝ) (η : DirichletCharacter ℂ N)
    (A : ℝ) (hw : ∀ a, |w a| ≤ A) (hv : ∀ a, |v a| ≤ A) :
    ‖(∑ a : (ZMod N)ˣ, ((w a * w (-a) : ℝ) : ℂ) * η (a : ZMod N)) -
      (∑ a : (ZMod N)ˣ, ((v a * v (-a) : ℝ) : ℂ) * η (a : ZMod N))‖ ≤
      2 * A * (∑ a : (ZMod N)ˣ, |w a - v a|) := by
  have hs : (∑ a : (ZMod N)ˣ, |w (-a) - v (-a)|) =
      ∑ a : (ZMod N)ˣ, |w a - v a| :=
    Equiv.sum_comp (Equiv.neg (ZMod N)ˣ) (fun a => |w a - v a|)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : (ZMod N)ˣ, (A * |w a - v a| + A * |w (-a) - v (-a)|) := by
      refine sum_le_sum fun a _ => ?_
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (η.norm_le_one _)).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs,show w a * w (-a) - v a * v (-a) =
        w (-a) * (w a - v a) + v a * (w (-a) - v (-a)) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hv _) (abs_nonneg _))
    _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,hs]; ring

end UPT
end

theorem Conjectures.Goldbach.FerrNextTentUniformPowerTrace : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    let T := fun (g : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (g χ) * g (χ * η)
    ∀ η : DirichletCharacter ℂ N, ‖T (F L) η - T (F P) η‖ ≤ C * (N.totient:ℝ) * Real.sqrt (N:ℝ) * Real.log (N:ℝ)) := by
  classical
  obtain ⟨C,hC,hpow⟩ := UPT.powerMass
  refine ⟨2 * C, by positivity, ?_⟩
  intro N inst hn he W P L F T η
  let V := fun (w : ℕ → ℝ) (a : (ZMod N)ˣ) => W (a : ZMod N).val * w (a : ZMod N).val
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg N
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw (k : ℕ) : 0 ≤ W k ∧ W k ≤ 1 := by
    constructor
    · unfold W; positivity
    unfold W
    rw [div_le_iff₀ hN,one_mul]
    exact_mod_cast (min_le_right k (N-k)).trans (Nat.sub_le N k)
  have hsmall (k : ℕ) (hk : k < N) : Real.log (k:ℝ) ≤ Real.log (N:ℝ) := by
    by_cases h : k = 0
    · simpa [h] using hlog
    exact Real.log_le_log (by positivity) (by exact_mod_cast hk.le)
  have hvl (a : (ZMod N)ˣ) : |V L a| ≤ Real.log (N:ℝ) := by
    unfold V L
    rw [abs_mul,abs_of_nonneg (hw _).1,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw _).2).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (hsmall _ (ZMod.val_lt _)))
  have hvp (a : (ZMod N)ˣ) : |V P a| ≤ Real.log (N:ℝ) := by
    unfold V P
    split
    · rw [abs_mul,abs_of_nonneg (hw _).1,abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (hw _).2).trans
        (hsmall _ (ZMod.val_lt _))
    simpa using hlog
  have hm : (∑ a : (ZMod N)ˣ, |V L a - V P a|) ≤ C * Real.sqrt (N:ℝ) := by
    refine le_trans ?_ (hpow N hn he)
    have h := UPT.massOnUnits (N := N) (fun k => W k * |L k - P k|)
      (fun k => mul_nonneg (hw k).1 (abs_nonneg _))
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro a _
    unfold V
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw _).1]
  have htrace (w : ℕ → ℝ) : T (F w) η =
      (N.totient:ℂ) * ∑ a : (ZMod N)ˣ, ((V w a * V w (-a) : ℝ) : ℂ) * η (a : ZMod N) := by
    simpa only [Complex.ofReal_natCast] using UPT.tracePair (V w) η
  rw [htrace L,htrace P,← mul_sub,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (UPT.perturb (V L) (V P) η _ hvl hvp)
    (Nat.cast_nonneg N.totient)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hlog)) (Nat.cast_nonneg N.totient)).trans_eq ?_
  ring
