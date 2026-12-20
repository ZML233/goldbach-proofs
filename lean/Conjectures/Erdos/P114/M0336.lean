import Conjectures.Erdos.P114.M0327
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_neg (θ : ℝ) (z : ℂ) :
    normalProjection θ (-z) = -normalProjection θ z := by
  simp [normalProjection]
theorem normalProjection_eq_norm_mul_sin (θ : ℝ) (v : ℂ) :
    normalProjection θ v = ‖v‖ * Real.sin (v.arg - θ) := by
  have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
      (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (-(θ : ℂ) * Complex.I) *
          ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
        congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
      _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
          Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  unfold normalProjection
  rw [hc]
  simp [Complex.mul_im, Complex.exp_im]
theorem countable_zero_projection_directions (u : ℂ) (hu : u ≠ 0) :
    {θ : ℝ | normalProjection θ u = 0}.Countable := by
  apply (Set.countable_range (fun k : ℤ => u.arg - (k : ℝ) * Real.pi)).mono
  intro θ hθ
  change normalProjection θ u = 0 at hθ
  rw [normalProjection_eq_norm_mul_sin] at hθ
  have hs : Real.sin (u.arg - θ) = 0 := (mul_eq_zero.mp hθ).resolve_left (norm_ne_zero_iff.mpr hu)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k, by linarith⟩
theorem ae_root_directions_nondegenerate (n : ℕ) (hn : 0 < n) :
    ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0 := by
  apply (eventually_all_finset _).mpr
  intro u hu
  have hn2 : 0 < 2 * n := by omega
  have hunit : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hunz : u ≠ 0 := by intro hz; simp [hz] at hunit
  rw [ae_iff]
  simpa using (countable_zero_projection_directions u hunz).measure_zero volume
theorem neg_mem_even_roots {n : ℕ} (hn : 0 < n) {u : ℂ}
    (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
    -u ∈ nthRootsFinset (2 * n) (1 : ℂ) := by
  have hn2 : 0 < 2 * n := by omega
  rw [mem_nthRootsFinset hn2 1] at hu ⊢
  simpa [pow_mul] using hu
theorem positive_root_directions_card (n : ℕ) (hn : 0 < n) (θ : ℝ)
    (hθ : ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0) :
    ((nthRootsFinset (2 * n) (1 : ℂ)).filter (fun u => 0 < normalProjection θ u)).card = n := by
  classical
  let U := nthRootsFinset (2 * n) (1 : ℂ)
  have hcard : U.card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) (by omega)).card_nthRootsFinset
  have hbij : (U.filter (fun u => 0 < normalProjection θ u)).card =
      (U.filter (fun u => ¬0 < normalProjection θ u)).card := by
    apply Finset.card_bij (fun u _ => -u)
    · intro u hu
      obtain ⟨hu, hpos⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨neg_mem_even_roots hn hu, by
        rw [normalProjection_neg]
        linarith⟩
    · intro u hu v hv heq
      exact neg_injective heq
    · intro v hv
      obtain ⟨hv, hneg⟩ := Finset.mem_filter.mp hv
      refine ⟨-v, Finset.mem_filter.mpr ⟨neg_mem_even_roots hn hv, ?_⟩, neg_neg v⟩
      rw [normalProjection_neg]
      have hne := hθ v hv
      have hle := le_of_not_gt hneg
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith
      · exact (hne heq).elim
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun u => 0 < normalProjection θ u)
  rw [← hbij, hcard] at hsplit
  change (U.filter (fun u => 0 < normalProjection θ u)).card = n
  omega
theorem integral_modelProjectionSlope (n : ℕ) (hn : 0 < n) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, modelProjectionSlope n θ) = 4 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  have hi (u : ℂ) : IntegrableOn (fun θ : ℝ => |normalProjection θ u|)
      (Set.Icc (0 : ℝ) Real.pi) := by
    have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    exact hc.continuousOn.integrableOn_Icc
  unfold modelProjectionSlope
  rw [integral_finsetSum _ (fun u _ => hi u)]
  have heach (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, |normalProjection θ u|) = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h := integral_absolute_normal_projection u
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    simpa only [normalProjection, hunorm, mul_one] using h
  rw [Finset.sum_congr rfl heach]
  simp [hcard]
  ring
end EHP
