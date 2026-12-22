import Mathlib
import Conjectures.Bsd.ClosureLaplaceTsum
noncomputable section
namespace Arch
open Filter MeasureTheory Finset

def w (c d : ℝ) (j : ℕ) := c + d*j

lemma atoms {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) (j : ℕ) : 0 < w c d j := by
  unfold w; positivity

lemma finite {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) :
    Summable fun j : ℕ => 1/(w c d j)^2 := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun j => by positivity) _
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  intro j
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold w
  push_cast
  nlinarith

lemma tel {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) (k : ℕ) :
    HasSum (fun j : ℕ => (w c d j)⁻¹ - (w c d j + d*k)⁻¹)
      (∑ j ∈ range k, (w c d j)⁻¹) := by
  let g (j) := (w c d j)⁻¹
  have hd' : 0 < d := by linarith
  have nn (j : ℕ) : 0 ≤ (w c d j)⁻¹ - (w c d j + d*k)⁻¹ :=
    sub_nonneg.mpr (by
      rw [← one_div,← one_div (w c d j)]
      exact one_div_le_one_div_of_le (atoms hc hd j) (le_add_of_nonneg_right (by positivity)))
  rw [hasSum_iff_tendsto_nat_of_nonneg nn]
  have eq (n : ℕ) :
      (∑ j ∈ range n, ((w c d j)⁻¹ - (w c d j + d*k)⁻¹)) =
      (∑ j ∈ range k, g j) - ∑ j ∈ range k, g (n+j) := by
    have e (j : ℕ) : w c d j+d*k = w c d (k+j) := by unfold w; push_cast;ring
    simp_rw [e,sum_sub_distrib]
    change (∑ j ∈ range n, g j) - ∑ j ∈ range n, g (k+j) = _
    have h := sum_range_add g k n
    rw [add_comm k n,sum_range_add] at h
    linarith
  simp_rw [eq]
  have ht : Tendsto (fun n => ∑ j ∈ range k, g (n+j)) atTop (nhds 0) := by
    have h (j : ℕ) : Tendsto (fun n : ℕ => g (n+j)) atTop (nhds 0) := by
      apply tendsto_inv_atTop_zero.comp
      exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat j) |>.const_mul_atTop hd')
    simpa using tendsto_finsetSum (range k) (fun j _ => h j)
  simpa using (tendsto_const_nhds (x:=∑ j ∈ range k, g j)).sub ht

lemma recur {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) (k : ℕ) :
    (Complex.digamma (((↑(d * (k:ℝ)) : ℂ)+c)/d)).re / d -
    (Complex.digamma (((↑(0:ℝ) : ℂ)+c)/d)).re / d = ∑ j ∈ range k, (w c d j)⁻¹ := by
  have hd' : 0 < d := by linarith
  have nd : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  have hs (m : ℕ) : (↑(c/d) : ℂ) ≠ -m := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [show 0 < c/d by positivity,show 0 ≤ (m:ℝ) by positivity]
  rw [Complex.ofReal_zero,zero_add,
    show (((↑(d * (k:ℝ)) : ℂ)+c)/d) = (↑(c/d):ℂ)+k by push_cast;field_simp; ring,
    Complex.digamma_apply_add_nat hs,Complex.add_re,Complex.re_sum,Complex.ofReal_div,
    div_eq_mul_inv _ d,add_mul,← div_eq_mul_inv,← div_eq_mul_inv,add_sub_cancel_left,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [show ((c:ℂ)/d+j)⁻¹ = ↑((c/d+(j:ℝ))⁻¹) by push_cast;rfl,Complex.ofReal_re]
  unfold w
  have hp : 0 < c / d + j := by positivity
  field_simp

def atom (r x : ℝ) := 1/r^2 * (1 - Real.exp (-(r*|x|)))

lemma norm {r : ℝ} (hr : 0 < r) (x : ℝ) : |atom r x| ≤ 1/r^2 := by
  have h : Real.exp (-(r*|x|)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold atom
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-(r*|x|))])

lemma integral {r s : ℝ} (hr : 0 < r) (hs : 1 < s) :
    Continuous (atom r) ∧ IntegrableOn (fun x => atom r x * Real.exp (-s*x)) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0:ℝ), atom r x * Real.exp (-s*x)) = (r⁻¹-(r+s)⁻¹)/s^2 := by
  have hs0 : 0 < s := by linarith
  have h1 := integrableOn_exp_mul_Ioi (show -s < 0 by linarith) 0
  have h2 := integrableOn_exp_mul_Ioi (show -(r+s) < 0 by linarith) 0
  have he : (fun x => atom r x * Real.exp (-s*x)) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun x => 1/r^2 * (Real.exp (-s*x) - Real.exp (-(r+s)*x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [atom,abs_of_pos (Set.mem_Ioi.mp hx),show -(r+s)*x = -(r*x)+ -s*x by ring,Real.exp_add]
    ring
  refine ⟨by unfold atom; fun_prop, ((h1.sub h2).integrable.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_sub h1 h2,
    integral_exp_mul_Ioi (by linarith),integral_exp_mul_Ioi (by linarith),mul_zero,mul_zero,Real.exp_zero]
  have hrs : 0 < r+s := by positivity
  field_simp
  ring

end Arch
end

open Arch in
theorem Conjectures.Bsd.ClosureArchRemainder : (by
  classical
  exact
    ∀ (c d : ℝ), 0 < c → (d = 1 ∨ d = 2) →
      let A : ℝ → ℝ := fun s => (Complex.digamma (((s : ℂ) + c) / d)).re / d
      ∃ (f : ℝ → ℝ) (B : ℝ), Continuous f ∧ (∀ x, |f x| ≤ B) ∧
        ∀ n : ℕ, let s := 2 * ((n : ℝ) + 1)
                 MeasureTheory.IntegrableOn (fun x => f x * Real.exp (-s * x)) (Set.Ioi 0) ∧
                 (∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-s * x)) =
                   (A s - A 0) / s ^ 2) := by
  intro c d hc hd A
  have hd' : 1 ≤ d := by rcases hd with rfl|rfl <;> norm_num
  let F := fun i => atom (w c d i)
  let b := fun i => 1/(w c d i)^2
  have hb : Summable b := Arch.finite hc hd'
  have H (n : ℕ) : let s := 2*((n:ℝ)+1)
                   Continuous (fun x => ∑' i, F i x) ∧
                   MeasureTheory.IntegrableOn (fun x => (∑' i, F i x) * Real.exp (-s*x)) (Set.Ioi 0) ∧
                   (∫ x in Set.Ioi (0:ℝ), (∑' i, F i x) * Real.exp (-s*x)) = (A s - A 0)/s^2 := by
    intro s
    have hs : 1 < s := by unfold s; linarith [Nat.cast_nonneg (α:=ℝ) n]
    apply Conjectures.Bsd.ClosureLaplaceTsum hs F b (fun i => (w c d i)⁻¹ - (w c d i+s)⁻¹)
      (fun i => Arch.integral (atoms hc hd' i) hs) hb
    · intro i x
      exact (Arch.norm (atoms hc hd' i) x).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg x)))
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, s=d*k := by
        unfold s
        rcases hd with rfl|rfl
        · exact ⟨2*(n+1),by push_cast;ring⟩
        · exact ⟨n+1,by push_cast;ring⟩
      rw [hk]
      unfold A
      rw [Arch.recur hc hd']
      exact tel hc hd' k
  refine ⟨_,∑' i,b i,(H 0).1,?_,fun n => (H n).2⟩
  intro x
  have h (i : ℕ) : ‖F i x‖ ≤ b i := by rw [Real.norm_eq_abs]; exact Arch.norm (atoms hc hd' i) x
  have h' := (Summable.of_norm_bounded hb h).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h').trans (h'.tsum_le_tsum h hb)
