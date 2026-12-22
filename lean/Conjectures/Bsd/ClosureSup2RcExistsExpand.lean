import Mathlib

theorem Conjectures.Bsd.ClosureSup2RcExistsExpand : (
by classical exact ∀ {n : Type*} [Fintype n] {p q : {m : Matrix n n ℝ // m.PosDef}} {x : n → ℝ}, x ≠ 0 → dotProduct x (Matrix.mulVec q.1 x) < dotProduct x (Matrix.mulVec p.1 x) → ∃ s ≥ 0, ∀ y : n → ℝ, dotProduct y (Matrix.mulVec q.1 y) ≤ dotProduct y (Matrix.mulVec (Real.exp s • (p.1 + ((Real.exp (-s) - 1) / dotProduct x (Matrix.mulVec p.1 x)) • Matrix.vecMulVec (Matrix.mulVec p.1 x) (Matrix.mulVec p.1 x))) y)
) := by
  intro n _ p q x hx hlt
  have symm : ∀ (M : {m : Matrix n n ℝ // m.PosDef}) (u v : n → ℝ),
      dotProduct u (Matrix.mulVec M.1 v) = dotProduct v (Matrix.mulVec M.1 u) := by
    intro M u v
    have hT : Matrix.transpose M.1 = M.1 := by
      ext i j
      simpa using M.2.1.apply i j
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have expand : ∀ (M : {m : Matrix n n ℝ // m.PosDef}) (a : ℝ) (u w : n → ℝ),
      dotProduct (a • u + w) (Matrix.mulVec M.1 (a • u + w)) =
        a ^ 2 * dotProduct u (Matrix.mulVec M.1 u) + 2 * a * dotProduct u (Matrix.mulVec M.1 w)
          + dotProduct w (Matrix.mulVec M.1 w) := by
    intro M a u w
    have h := symm M w u
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [h]; ring
  have nonneg : ∀ (M : {m : Matrix n n ℝ // m.PosDef}) (u : n → ℝ),
      0 ≤ dotProduct u (Matrix.mulVec M.1 u) := by
    intro M u
    simpa using M.2.posSemidef.dotProduct_mulVec_nonneg u
  have pos : ∀ (M : {m : Matrix n n ℝ // m.PosDef}) (u : n → ℝ), u ≠ 0 →
      0 < dotProduct u (Matrix.mulVec M.1 u) := by
    intro M u hu
    simpa using M.2.dotProduct_mulVec_pos hu
  have scale : ∀ (M : {m : Matrix n n ℝ // m.PosDef}) (a : ℝ) (u : n → ℝ),
      dotProduct (a • u) (Matrix.mulVec M.1 (a • u)) = a ^ 2 * dotProduct u (Matrix.mulVec M.1 u) := by
    intro M a u
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : n → ℝ,
      dotProduct z (Matrix.mulVec q.1 z) ≤ K * dotProduct z (Matrix.mulVec p.1 z) := by
    have hcomp : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : n → ℝ) 1).Nonempty := by
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp [norm_smul, this]
    have hcont : ∀ M : {m : Matrix n n ℝ // m.PosDef},
        Continuous fun u : n → ℝ => dotProduct u (Matrix.mulVec M.1 u) := by
      intro M
      exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨u0, hu0, hmin⟩ := hcomp.exists_isMinOn hne (hcont p).continuousOn
    obtain ⟨u1, hu1, hmax⟩ := hcomp.exists_isMaxOn hne (hcont q).continuousOn
    have hu0ne : u0 ≠ 0 := by
      intro h; rw [h] at hu0; simp at hu0
    have hG0 := pos p u0 hu0ne
    have hK0 : 0 ≤ dotProduct u1 (Matrix.mulVec q.1 u1) / dotProduct u0 (Matrix.mulVec p.1 u0) :=
      div_nonneg (nonneg q u1) hG0.le
    refine ⟨dotProduct u1 (Matrix.mulVec q.1 u1) / dotProduct u0 (Matrix.mulVec p.1 u0), hK0, ?_⟩
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    obtain ⟨u, hu⟩ : ∃ u : n → ℝ, u = ‖z‖⁻¹ • z := ⟨_, rfl⟩
    have husph : u ∈ Metric.sphere (0 : n → ℝ) 1 := by
      simp [hu, norm_smul, hzn]
    have hzu : z = ‖z‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hzn, one_smul]
    have h1 := isMinOn_iff.mp hmin u husph
    have h2 := isMaxOn_iff.mp hmax u husph
    have h3 : dotProduct u (Matrix.mulVec q.1 u) ≤ dotProduct u1 (Matrix.mulVec q.1 u1) /
        dotProduct u0 (Matrix.mulVec p.1 u0) * dotProduct u (Matrix.mulVec p.1 u) := by
      calc _ ≤ dotProduct u1 (Matrix.mulVec q.1 u1) := h2
        _ = dotProduct u1 (Matrix.mulVec q.1 u1) / dotProduct u0 (Matrix.mulVec p.1 u0) *
            dotProduct u0 (Matrix.mulVec p.1 u0) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK0
    rw [hzu, scale, scale]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖z‖)
    calc _ ≤ _ := h4
      _ = _ := by ring
  obtain ⟨K, hK0, hKle⟩ := hK
  obtain ⟨P, hPd⟩ : ∃ P, P = dotProduct x (Matrix.mulVec p.1 x) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = dotProduct x (Matrix.mulVec q.1 x) := ⟨_, rfl⟩
  rw [← hPd]
  rw [← hPd, ← hQd] at hlt
  have hQ : 0 < Q := hQd ▸ pos q x hx
  have hPQ : 0 < P - Q := by linarith
  have hP : 0 < P := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max 1 (K * P / (P - Q)) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ le_max_left _ _
  have hEK : K * P / (P - Q) ≤ E := hE ▸ le_max_right _ _
  have hE0 : 0 < E := by linarith
  refine ⟨Real.log E, Real.log_nonneg hE1, ?_⟩
  intro y
  rw [Real.exp_neg, Real.exp_log hE0]
  obtain ⟨B, hB⟩ : ∃ B, B = dotProduct x (Matrix.mulVec p.1 y) := ⟨_, rfl⟩
  have hR : dotProduct y (Matrix.mulVec (E • (p.1 + ((E⁻¹ - 1) / P) •
      Matrix.vecMulVec (Matrix.mulVec p.1 x) (Matrix.mulVec p.1 x))) y)
      = E * dotProduct y (Matrix.mulVec p.1 y) + E * ((E⁻¹ - 1) / P) * B ^ 2 := by
    have e1 : dotProduct (Matrix.mulVec p.1 x) y = B := by
      rw [hB, dotProduct_comm, symm]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul, op_smul_eq_smul]
    rw [dotProduct_comm y (Matrix.mulVec p.1 x), e1]
    ring
  rw [hR]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = B / P := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : n → ℝ, z = y - b • x := ⟨_, rfl⟩
  have hy : y = b • x + z := by rw [hz]; abel
  have hxz : dotProduct x (Matrix.mulVec p.1 z) = 0 := by
    rw [hz, Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      ← hB, ← hPd, hb]
    field_simp
    ring
  have hpy : dotProduct y (Matrix.mulVec p.1 y) = b ^ 2 * P + dotProduct z (Matrix.mulVec p.1 z) := by
    rw [hy, expand, hxz, hPd]; ring
  obtain ⟨m, hm⟩ : ∃ m, m = dotProduct x (Matrix.mulVec q.1 z) := ⟨_, rfl⟩
  have hqy : dotProduct y (Matrix.mulVec q.1 y) =
      b ^ 2 * Q + 2 * b * m + dotProduct z (Matrix.mulVec q.1 z) := by
    rw [hy, expand, ← hm, ← hQd]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = b * (P - Q) / Q := ⟨_, rfl⟩
  have hCS : 0 ≤ α ^ 2 * Q - 2 * α * m + dotProduct z (Matrix.mulVec q.1 z) := by
    have h := nonneg q (α • x + (-z))
    rw [expand] at h
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at h
    rw [← hm, ← hQd] at h
    linarith
  obtain ⟨Zq, hZq⟩ : ∃ Zq, Zq = dotProduct z (Matrix.mulVec q.1 z) := ⟨_, rfl⟩
  obtain ⟨Zp, hZp⟩ : ∃ Zp, Zp = dotProduct z (Matrix.mulVec p.1 z) := ⟨_, rfl⟩
  rw [← hZq] at hCS hqy
  rw [← hZp] at hpy
  have hZp0 : 0 ≤ Zp := hZp ▸ nonneg p z
  have hZqK : Zq ≤ K * Zp := by rw [hZq, hZp]; exact hKle z
  have key : (α ^ 2 * Q - 2 * α * m + Zq) * (Q / (P - Q)) =
      b ^ 2 * (P - Q) - 2 * b * m + Zq * (Q / (P - Q)) := by
    rw [hα]; field_simp
  have hkey : 0 ≤ b ^ 2 * (P - Q) - 2 * b * m + Zq * (Q / (P - Q)) := by
    rw [← key]; exact mul_nonneg hCS (div_nonneg hQ.le hPQ.le)
  have hsplit : Zq * (Q / (P - Q)) + Zq = Zq * (P / (P - Q)) := by
    field_simp; ring
  have hZ1 : Zq * (P / (P - Q)) ≤ K * Zp * (P / (P - Q)) :=
    mul_le_mul_of_nonneg_right hZqK (div_nonneg hP.le hPQ.le)
  have hZ2 : K * P / (P - Q) * Zp ≤ E * Zp := mul_le_mul_of_nonneg_right hEK hZp0
  have hZ3 : K * Zp * (P / (P - Q)) = K * P / (P - Q) * Zp := by ring
  have hc : E * ((E⁻¹ - 1) / P) * B ^ 2 = (1 - E) * b ^ 2 * P := by
    rw [hb]; field_simp
  rw [hqy, hpy, hc]
  nlinarith
