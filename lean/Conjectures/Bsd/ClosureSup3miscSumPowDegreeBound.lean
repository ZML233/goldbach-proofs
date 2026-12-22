import Mathlib

theorem Conjectures.Bsd.ClosureSup3miscSumPowDegreeBound : (by classical exact ∀ {ι : Type*} [Finite ι] {a : ℝ}, 0 ≤ a → a < 1 → ∀ (s : Finset (ι →₀ ℕ)), ∑ d ∈ s, a ^ d.degree ≤ (1 - a)⁻¹ ^ Nat.card ι) := by
  classical
  intro ι _ a ha h s
  let _ := Fintype.ofFinite ι
  let e : (ι →₀ ℕ) ↪ (ι → ℕ) := Finsupp.equivFunOnFinite.toEmbedding
  let t (i : ι) := s.image fun d => d i
  have sub : s.map e ⊆ Fintype.piFinset t := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hv
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨d,hd,rfl⟩
  have geo := hasSum_geometric_of_lt_one ha h
  calc
    _ = ∑ v ∈ s.map e, ∏ i, a ^ v i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.degree_eq_sum,Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ ∑ v ∈ Fintype.piFinset t, ∏ i, a ^ v i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = ∏ i, ∑ n ∈ t i, a ^ n := (Finset.prod_univ_sum t (fun _ n => a ^ n)).symm
    _ ≤ ∏ _i : ι, (1 - a)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      exact (geo.summable.sum_le_tsum (t i) (fun n _ => pow_nonneg ha _)).trans_eq geo.tsum_eq
    _ = _ := by simp [Nat.card_eq_fintype_card]
