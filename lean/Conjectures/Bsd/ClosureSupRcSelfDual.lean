import Mathlib

theorem Conjectures.Bsd.ClosureSupRcSelfDual : (
by classical exact ∀ {K R : Type*} [Field K] [Infinite K] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [FirstCountableTopology R] (d : K →+* R) (cocompact : ∃ S : Set R, IsCompact S ∧ ∀ x, ∃ a, x + d a ∈ S) (ψ : AddChar R ℂ) (cont : Continuous ψ) (triv : ∀ a, ψ (d a) = 1) (sep : ∀ x, (∀ z, ψ (x * z) = 1) → x = 0) (x : R) (hx : ∀ a, ψ (x * d a) = 1), ∃ a, x = d a
) := by
  classical
  intro K R _ _ _ _ _ _ d cocompact ψ cont triv sep x hx
  obtain ⟨S, hSc, hS⟩ := cocompact
  let N : Set (R × R) := {p | ‖ψ (p.1 * p.2) - 1‖ < 1}
  have hN : IsOpen N := isOpen_lt
    ((cont.comp (continuous_fst.mul continuous_snd)).sub continuous_const).norm continuous_const
  have hsub : ({0} : Set R) ×ˢ S ⊆ N := by
    rintro ⟨p, q⟩ ⟨hp, -⟩
    simp only [Set.mem_singleton_iff] at hp
    simp [N, hp]
  obtain ⟨U, V, hU, hV, hU0, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton hSc hN hsub
  have small : ∀ y ∈ U, (∀ c, ψ (y * d c) = 1) → y = 0 := by
    intro y hyU hyc
    let F : R → ℝ := fun t => ‖ψ (y * t) - 1‖
    have hFc : Continuous F :=
      ((cont.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
    have hper : ∀ t c, F (t + d c) = F t := by
      intro t c
      simp only [F, mul_add, AddChar.map_add_eq_mul, hyc, mul_one]
    have hSne : S.Nonempty := by
      obtain ⟨a, ha⟩ := hS 0
      exact ⟨_, ha⟩
    obtain ⟨z, hzS, hzmax⟩ := hSc.exists_isMaxOn hSne hFc.continuousOn
    have hall : ∀ t, F t ≤ F z := by
      intro t
      obtain ⟨c, hc⟩ := hS t
      rw [← hper t c]
      exact hzmax hc
    have hz1 : F z < 1 := @hUV (y, z) ⟨hyU, hSV hzS⟩
    have hz0 : F z = 0 := by
      by_contra hne
      have hpos : 0 < F z := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hFz : F z = ‖ψ (y * z) - 1‖ := rfl
      have h2 : F (z + z) = F z * ‖ψ (y * z) + 1‖ := by
        simp only [F, mul_add, AddChar.map_add_eq_mul]
        rw [show ψ (y * z) * ψ (y * z) - 1 = (ψ (y * z) - 1) * (ψ (y * z) + 1) by ring, norm_mul]
      have htri : (2:ℝ) ≤ ‖ψ (y * z) + 1‖ + ‖ψ (y * z) - 1‖ := by
        have h2c : (2:ℂ) = (ψ (y * z) + 1) - (ψ (y * z) - 1) := by ring
        calc (2:ℝ) = ‖(2:ℂ)‖ := by simp
          _ = ‖(ψ (y * z) + 1) - (ψ (y * z) - 1)‖ := by rw [← h2c]
          _ ≤ ‖ψ (y * z) + 1‖ + ‖ψ (y * z) - 1‖ := norm_sub_le _ _
      have hmax := hall (z + z)
      rw [h2] at hmax
      have hw1 : 1 < ‖ψ (y * z) + 1‖ := by linarith
      nlinarith
    apply sep y
    intro t
    have h0 := hall t
    rw [hz0] at h0
    have h00 : ‖ψ (y * t) - 1‖ = 0 := le_antisymm h0 (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h00)
  let e : ℕ ↪ K := Infinite.natEmbedding K
  choose b hb using fun n : ℕ => hS (x * d (e n))
  let g : ℕ → R := fun n => x * d (e n) + d (b n)
  obtain ⟨l, -, φ, hφ, hlim⟩ := hSc.tendsto_subseq (x := g) hb
  have h1 : Filter.Tendsto (fun n => g (φ (n + 1))) Filter.atTop (nhds l) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff : Filter.Tendsto (fun n => g (φ n) - g (φ (n + 1))) Filter.atTop (nhds 0) := by
    have h3 := hlim.sub h1
    rw [sub_self] at h3
    exact h3
  have hU0' : U ∈ nhds (0 : R) := hU.mem_nhds (hU0 (Set.mem_singleton 0))
  obtain ⟨n, hn⟩ := (hdiff.eventually hU0').exists
  have hdef : g (φ n) - g (φ (n + 1)) =
      x * d (e (φ n) - e (φ (n + 1))) + d (b (φ n) - b (φ (n + 1))) := by
    simp only [g, map_sub]
    ring
  have hzero : x * d (e (φ n) - e (φ (n + 1))) + d (b (φ n) - b (φ (n + 1))) = 0 := by
    rw [← hdef]
    apply small _ hn
    intro c
    rw [hdef]
    have h6 : (x * d (e (φ n) - e (φ (n + 1))) + d (b (φ n) - b (φ (n + 1)))) * d c =
        x * d ((e (φ n) - e (φ (n + 1))) * c) + d ((b (φ n) - b (φ (n + 1))) * c) := by
      rw [map_mul, map_mul]
      ring
    rw [h6, AddChar.map_add_eq_mul, hx, triv, mul_one]
  have ha' : e (φ n) - e (φ (n + 1)) ≠ 0 := by
    intro h0
    have h4 : φ n = φ (n + 1) := e.injective (sub_eq_zero.mp h0)
    exact (hφ (Nat.lt_succ_self n)).ne h4
  refine ⟨-((b (φ n) - b (φ (n + 1))) * (e (φ n) - e (φ (n + 1)))⁻¹), ?_⟩
  have h5 : x * d (e (φ n) - e (φ (n + 1))) = - d (b (φ n) - b (φ (n + 1))) :=
    eq_neg_of_add_eq_zero_left hzero
  calc x = x * d (e (φ n) - e (φ (n + 1))) * d (e (φ n) - e (φ (n + 1)))⁻¹ := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha', map_one, mul_one]
    _ = _ := by rw [h5, map_neg, map_mul]; ring
