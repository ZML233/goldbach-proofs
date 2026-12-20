import Conjectures.TriangleLogSaving.B05bV2.Disks

/-! On each disk, exponentiate a primitive and restore the prescribed simple zeros. -/

noncomputable section
namespace TLSJoin
open Finset Filter Topology

def poly (S : Finset ℝ) (s : ℂ) := ∏ y ∈ S, (s-rho y)

theorem poly_diff (S : Finset ℝ) : Differentiable ℂ (poly S) := by
  intro s
  exact DifferentiableAt.fun_finsetProd (f := fun y z => z-rho y)
    (fun y _ => differentiableAt_id.sub_const _)

theorem poly_ne (S : Finset ℝ) {s : ℂ} (hs : s ∈ halfPlane) : poly S s ≠ 0 :=
  prod_ne_zero_iff.mpr (fun y _ => sub_ne_zero.mpr (half_ne_rho hs y))

theorem poly_deriv (S : Finset ℝ) {s : ℂ} (hs : s ∈ halfPlane) :
    HasDerivAt (poly S) (poly S s * ∑ y ∈ S, 1/(s-rho y)) s := by
  have h := HasDerivAt.fun_finsetProd (u := S) (f := fun y z => z-rho y)
    (f' := fun _ => 1) (fun y _ => (hasDerivAt_id' s).sub_const _)
  rw [mul_sum]
  convert h using 1 <;> try rfl
  refine sum_congr rfl fun y hy => ?_
  rw [poly,← prod_erase_mul _ _ hy,smul_eq_mul,mul_one,mul_assoc,
    mul_one_div_cancel (sub_ne_zero.mpr (half_ne_rho hs y)),mul_one]

theorem antideriv_exists (n : ℕ) : ∃ h : ℂ → ℂ, ready n →
    h 2 = Complex.log (source 2 / poly (prefixSet n) 2) ∧
    ∀ s ∈ disk n, HasDerivAt h (regular n s) s := by
  by_cases hn : ready n
  · obtain ⟨h,he⟩ := (regular_diff hn).isExactOn_ball.with_val_at 2
      (Complex.log (source 2 / poly (prefixSet n) 2))
    exact ⟨h,fun _ => he⟩
  · exact ⟨0,fun e => (hn e).elim⟩

def antideriv (n : ℕ) := (antideriv_exists n).choose

theorem antideriv_deriv {n : ℕ} {s : ℂ} (hn : ready n) (hs : s ∈ disk n) :
    HasDerivAt (antideriv n) (regular n s) s :=
  ((antideriv_exists n).choose_spec hn).2 s hs

def localZ (n : ℕ) (s : ℂ) := poly (prefixSet n) s * Complex.exp (antideriv n s)

theorem antideriv_diff {n : ℕ} (hn : ready n) :
    DifferentiableOn ℂ (antideriv n) (disk n) :=
  fun _ hs => (antideriv_deriv hn hs).differentiableAt.differentiableWithinAt

theorem localZ_diff {n : ℕ} (hn : ready n) : DifferentiableOn ℂ (localZ n) (disk n) :=
  (poly_diff _).differentiableOn.mul (antideriv_diff hn).cexp

theorem localZ_two {n : ℕ} (hn : ready n) : localZ n 2 = source 2 := by
  have hp := poly_ne (prefixSet n) half_two
  rw [localZ,antideriv,((antideriv_exists n).choose_spec hn).1,
    Complex.exp_log (div_ne_zero (source_ne half_two) hp),mul_div_cancel₀ _ hp]

theorem localZ_deriv {n : ℕ} {s : ℂ} (hn : ready n) (hs : s ∈ disk n)
    (hh : s ∈ halfPlane) :
    HasDerivAt (localZ n) (localZ n s * (1/(s-1) - mellin s)) s := by
  rw [regular_eq n hh]
  convert (poly_deriv (prefixSet n) hh).fun_mul (antideriv_deriv hn hs).cexp using 1 <;> try rfl
  unfold localZ
  ring

theorem ratio_deriv {n : ℕ} {s : ℂ} (hn : ready n) (hs : s ∈ disk n ∩ halfPlane) :
    HasDerivAt (fun z => localZ n z / source z) 0 s := by
  convert (localZ_deriv hn hs.1 hs.2).fun_div (source_deriv hs.2) (source_ne hs.2) using 1
  rw [show localZ n s * (1/(s-1) - mellin s) * source s -
    localZ n s * (source s * (1/(s-1) - mellin s)) = 0 by ring,zero_div]

theorem disk_convex (n : ℕ) : Convex ℝ (disk n) := convex_ball _ _

theorem localZ_eq {n : ℕ} {s : ℂ} (hn : ready n) (hs : s ∈ disk n)
    (hh : s ∈ halfPlane) : localZ n s = source s := by
  have hc : Convex ℝ halfPlane := convex_halfSpace_gt Complex.reLm.isLinear 1
  have h := ((disk_open n).inter half_open).is_const_of_deriv_eq_zero
    ((disk_convex n).inter hc).isPreconnected (𝕜 := ℂ)
    (f := fun z => localZ n z / source z)
    (fun _ hx => (ratio_deriv hn hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (ratio_deriv hn hx).deriv) ⟨hs,hh⟩ ⟨disk_two n,half_two⟩
  rw [localZ_two hn,div_self (source_ne half_two)] at h
  exact (div_eq_one_iff_eq (source_ne hh)).mp h

theorem localZ_near {n : ℕ} (hn : ready n) : localZ n =ᶠ[𝓝 2] source := by
  filter_upwards [(disk_open n).mem_nhds (disk_two n),half_open.mem_nhds half_two] with s hs hh
  exact localZ_eq hn hs hh

theorem agree {m n : ℕ} (hm : ready m) (hn : ready n) :
    Set.EqOn (localZ m) (localZ n) (disk m ∩ disk n) := by
  have h₁ := (localZ_diff hm).analyticOnNhd (disk_open m)
  have h₂ := (localZ_diff hn).analyticOnNhd (disk_open n)
  exact (h₁.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (h₂.mono Set.inter_subset_right) ((disk_convex m).inter (disk_convex n)).isPreconnected
    ⟨disk_two m,disk_two n⟩ ((localZ_near hm).trans (localZ_near hn).symm)

end TLSJoin
