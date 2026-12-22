import Mathlib

open scoped Pointwise
open Submodule Finset

theorem Conjectures.Bsd.ClosureFourthPower : (by classical exact ∀ {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (V : ℕ → Submodule R A), (∀ i j, V i * V j ≤ V (i + j)) → ∀ (T : ℕ → A →ₗ[R] A), (∀ i j x y, T (i + j) (x * y) = T i x * T j y) → (∀ᶠ m in Filter.atTop, V (m + 4) ≤ V m * Submodule.map (T 1) (V 1)) → ∀ (s : ℕ → ℝ → Set A), (∀ n, Monotone (s n)) → (∀ {i j : ℕ} {a b : ℝ} {x y : A}, x ∈ s i a → y ∈ s j b → x * y ∈ s (i + j) (a + b)) → (∀ {i : ℕ} {a : ℝ} {x : A}, x ∈ s i a → T i x ∈ s (4 * i) a) → (∀ i, ∃ a, V i ≤ Submodule.span R (s i a)) → ∃ C > (0 : ℝ), ∀ i : ℕ, V i ≤ Submodule.span R (s i (C * Real.log (i + 2)))) := by
  classical
  intro R A _ _ _ V hv T hT hrec s hs hmul hmap hb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hrec
  have mono {U U' W W' : Submodule R A} (hu : U ≤ U') (hw : W ≤ W') :
      U * W ≤ U' * W' :=
    Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hu hx) (hw hy)
  have group (m : ℕ) (hm : N ≤ m) (n : ℕ) (hn : 0 < n) :
      V (m + 4*n) ≤ V m * (V n).map (T n) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using hN m hm
    | succ n hn ih =>
      rw [Nat.mul_succ, ← add_assoc]
      refine (hN _ (by omega)).trans ((mono ih le_rfl).trans ?_)
      rw [mul_assoc]
      refine mono le_rfl (Submodule.mul_le.mpr ?_)
      intro a ha b hb'
      obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hb'
      exact Submodule.mem_map.mpr ⟨x*y,hv n 1 (Submodule.mul_mem_mul hx hy),hT n 1 x y⟩
  choose f hf using hb
  obtain ⟨B,hB⟩ := ((range (N+4)).image f).exists_le
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (|B| + 1) / Real.log 2
  have hc : 0 < C := by unfold C; positivity
  have small (i : ℕ) (hi : i < N + 4) : V i ≤ span R (s i (C * Real.log 2)) := by
    refine (hf i).trans (span_mono (hs i ?_))
    unfold C
    rw [div_mul_cancel₀ _ h2.ne']
    have he := hB (f i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    linarith [le_abs_self B]
  refine ⟨C,hc,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < N+4
    · exact (small i hi).trans (span_mono (hs i (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by simp)) hc.le)))
    let n := (i-N)/4
    let m := N + (i - N) % 4
    have he : i = m + 4*n := by unfold n m; omega
    have hn : 0 < n := by unfold n; omega
    have hvn := ih n (by omega)
    have hl : C * Real.log 2 + C * Real.log (n+2) ≤ C * Real.log (i+2) := by
      rw [← mul_add,← Real.log_mul (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.log_le_log (by positivity)
      have : (2:ℝ)*n + 2 ≤ i := by exact_mod_cast (show 2*n + 2 ≤ i by omega)
      linarith
    refine le_trans ?_ (span_mono (hs i hl))
    rw [he]
    refine (group m (by unfold m;omega) n hn).trans ?_
    refine (mono (small m (by unfold m; omega)) (Submodule.map_mono hvn)).trans ?_
    rw [Submodule.map_span,Submodule.span_mul_span]
    apply span_mono
    intro x hx
    obtain ⟨u,hu,v,⟨w,hw,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    exact hmul hu (hmap hw)
