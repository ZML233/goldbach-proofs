import Mathlib

open Filter Topology Function
theorem Conjectures.Bsd.ClosureHwPairInjectivePerturbation : (by classical exact (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Finite ι]
    (f : ι → V × ℝ) {ε : ℝ}, 0 < ε →
    ∃ g : ι → V × ℝ, Function.Injective (fun i => (g i).2) ∧
      ∀ i P, (inner ℝ (f i).1 P + (f i).2) - ε < inner ℝ (g i).1 P + (g i).2 ∧
        inner ℝ (g i).1 P + (g i).2 < inner ℝ (f i).1 P + (f i).2)) := by
  classical
  intro V _ _ ι _ f ε hε
  letI := Fintype.ofFinite ι
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val + 1
  have hk (i) : 0 < k i := by unfold k; positivity
  have hinj : Injective k := fun i j e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (add_right_cancel e)))
  let b (t : ℝ) (i : ι) := (f i).2 - t * k i
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * k i < ε := by
    rw [eventually_all]
    intro i
    exact (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa using hε))
  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, b t i = b t j → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : (f i).2 = (f j).2
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      simp only [b, e] at h
      exact hinj (mul_left_cancel₀ ht.ne' (sub_right_inj.mp h))
    · have hc : Continuous (fun t => b t i - b t j) := by unfold b; fun_prop
      have h0 : b 0 i - b 0 j ≠ 0 := by simpa [b, sub_eq_zero]
      filter_upwards [hc.continuousWithinAt.eventually (eventually_ne_nhds h0)] with t h h'
      exact (h (sub_eq_zero.mpr h')).elim
  obtain ⟨t, ⟨hsmall, hsep⟩, ht⟩ :=
    ((hsmall.and hsep).and (eventually_mem_nhdsWithin)).exists
  refine ⟨fun i => ((f i).1, b t i), fun _ _ => hsep _ _, fun i P => ?_⟩
  have htk : 0 < t * k i := mul_pos (show 0 < t from ht) (hk i)
  specialize hsmall i
  dsimp [b]
  constructor <;> linarith
