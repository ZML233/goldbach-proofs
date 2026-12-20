import Conjectures.TriangleLogSaving.B05bV2.Entire
import Conjectures.TriangleLogSaving.B05bV2.Limit

open TLSJoin

theorem Conjectures.TriangleLogSaving.B05bV2 : (∃ (x₀ : ℝ) (f : ℝ → ℝ) (Z : ℂ → ℂ) (N : ℕ → ℕ),
 2 ≤ x₀ ∧ MeasureTheory.LocallyIntegrable f MeasureTheory.volume ∧
 (∀ x : ℝ, 0 ≤ f x ∧ (x < 2 → f x = 0)) ∧
 Differentiable ℂ Z ∧ Z 1 ≠ 0 ∧
 (∀ s : ℂ, 1 < s.re →
   let h : ℝ → ℂ := fun x => ((f x / Real.log x:ℝ):ℂ)*(x:ℂ)^(-s)
   MeasureTheory.IntegrableOn h (Set.Ici 2) ∧
   Z s = (s-1)*Complex.exp (∫ x in Set.Ici (2:ℝ), h x)) ∧
 (∀ s : ℂ, Z s = 0 → s.re = 1/2) ∧
let ρ : ℝ → ℂ := fun y => 1/2+(y:ℂ)*Complex.I
let m : ℝ → ℕ := fun y => analyticOrderNatAt Z (ρ y)
(∀ y : ℝ, m (-y) = m y ∧ (Z (ρ y) = 0 ↔ 0 < m y)) ∧
(∀ t : ℝ, ∃ S : Finset ℝ, (∀ y : ℝ, y ∈ S ↔ |y-t| ≤ 1 ∧ 0 < m y) ∧
  ((∑ y ∈ S, m y):ℝ) ≤ 2*Real.log (|t|+2)) ∧
(∃ Γ : ℝ → Finset ℝ, (∀ T y : ℝ, y ∈ Γ T ↔ |y| ≤ T ∧ 0 < m y) ∧
 ∀ x : ℝ, x₀ ≤ x → Filter.Tendsto (fun T : ℝ =>
  ∑ y ∈ Γ T, (m y:ℂ)*((x:ℂ)^(ρ y)-(x₀:ℂ)^(ρ y))/ρ y)
   Filter.atTop (nhds ((x-2-(∫ t in (2:ℝ)..x, f t):ℝ):ℂ))) ∧
StrictMono N ∧ (∀ j : ℕ, 16 ≤ N j ∧
 let X := (N j:ℝ)
 let δ := 2*Real.pi/Real.log (X/2)
 let k₀ := ⌈X^(1/4:ℝ)/δ-1/8⌉
 let M := ⌊Real.sqrt (X/2)/(2*Real.sqrt (Real.exp 1))⌋₊
 ∀ k : ℕ, k < M → 0 < m (δ*((k₀:ℝ)+(k:ℝ)+1/8))) ∧
let g : ℝ → ℝ := fun x => f x-1
let S : ℝ → ℝ := fun X =>
 ∫ x in (1:ℝ)..(X-1), ∫ y in (1:ℝ)..(X-x), g x*g y
Filter.Tendsto (fun j : ℕ =>
 let X := (N j:ℝ)
 S X/(X*Real.log X^3)) Filter.atTop (nhds (1/(8*Real.pi)))) := by
  obtain ⟨v,hv,hc⟩ := subsequence
  refine ⟨x₀,f,Z,X ∘ v,x₀_ge,f_local,fun x => ⟨(f_bounds x).1,fun h => f_zero h⟩,
    Z_diff,Z_one,fun s hs => ⟨logKernel_int hs,Z_source hs⟩,fun s hs => Z_line hs,
    fun y => ⟨mult_neg y,Z_present.trans mult_pos.symm⟩,?_,?_,X_mono.comp hv,?_,
    triangle_limit v hv hc⟩
  · intro t
    refine ⟨window t,fun y => window_mem.trans (and_congr_right' mult_pos.symm),?_⟩
    have e : (∑ y ∈ window t, (mult y : ℝ)) = (window t).card := by
      calc
        _ = ∑ _y ∈ window t, (1 : ℝ) :=
          Finset.sum_congr rfl fun _ hy => by rw [simple (window_mem.mp hy).2,Nat.cast_one]
        _ = _ := by simp
    exact e.le.trans (window_card t)
  · refine ⟨trunc,fun t y => trunc_mem.trans (and_congr_right' mult_pos.symm),?_⟩
    intro x hx
    apply (sharp_formula hx).congr'
    filter_upwards with t
    refine Finset.sum_congr rfl fun y hy => ?_
    change column x y = (mult y:ℂ) * _ / _
    rw [simple (trunc_mem.mp hy).2,Nat.cast_one,one_mul]
    rfl
  · intro j
    refine ⟨X_ge _,?_⟩
    intro Y δ k₀ M k hk
    exact mult_pos.mpr (grid_present (hc j).1 k hk)
