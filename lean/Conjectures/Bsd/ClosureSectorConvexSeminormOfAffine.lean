import Mathlib

private lemma le_of_pos_mul_le {c a b : ℝ} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hc1 : c⁻¹ * c = 1 := inv_mul_cancel₀ (ne_of_gt hc)
  calc a = (c⁻¹ * c) * a := by rw [hc1, one_mul]
    _ = c⁻¹ * (c * a) := by ring
    _ ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h (le_of_lt hci)
    _ = (c⁻¹ * c) * b := by ring
    _ = b := by rw [hc1, one_mul]

private lemma chord_le_of_interior_left
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X] {C : Set E}
    (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤ t * dist (H p) (H q))
    {p₁ q₁ p₂ q₂ : E} (hp₁ : p₁ ∈ interior C) (hq₁ : q₁ ∈ C) (hp₂ : p₂ ∈ C) (hq₂ : q₂ ∈ C)
    {r : ℝ} (hr : 0 < r) (hdiff : q₁ - p₁ = r • (q₂ - p₂)) :
    dist (H p₁) (H q₁) ≤ r * dist (H p₂) (H q₂) := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p₁ hp₁
  have hnorm1 : 0 < ‖p₁ - p₂‖ + 1 := by linarith [norm_nonneg (p₁ - p₂)]
  let D : ℝ := 4 * r * (‖p₁ - p₂‖ + 1)
  have hD_pos : 0 < D := mul_pos (mul_pos (by norm_num) hr) hnorm1
  let s : ℝ := min 1 (min (1 / (2 * r)) (δ / D))
  have hs_pos : 0 < s :=
    lt_min zero_lt_one
      (lt_min (div_pos zero_lt_one (mul_pos (by norm_num) hr)) (div_pos hδ_pos hD_pos))
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_le_inv : s ≤ 1 / (2 * r) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs_le_del : s ≤ δ / D := le_trans (min_le_right _ _) (min_le_right _ _)
  let t : ℝ := s * r
  have ht_pos : 0 < t := mul_pos hs_pos hr
  have ht_le_half : t ≤ 1 / 2 := by
    have h2r_pos : 0 < 2 * r := mul_pos (by norm_num) hr
    have h1 : (1 / (2 * r)) * (2 * r) = 1 := div_mul_cancel₀ 1 (ne_of_gt h2r_pos)
    have h2 : s * (2 * r) ≤ 1 := by
      calc s * (2 * r) ≤ (1 / (2 * r)) * (2 * r) :=
            mul_le_mul_of_nonneg_right hs_le_inv (le_of_lt h2r_pos)
        _ = 1 := h1
    have h3 : s * (2 * r) = 2 * t := by dsimp [t]; ring
    linarith
  have h1mt_ge : 1 / 2 ≤ 1 - t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  let u : ℝ := t / (1 - t)
  have hu_pos : 0 < u := div_pos ht_pos h1mt_pos
  have hu_mul : u * (1 - t) = t := div_mul_cancel₀ t (ne_of_gt h1mt_pos)
  have hu_mul' : (1 - t) * u = t := by rw [mul_comm, hu_mul]
  have hu_le : u ≤ 2 * t := by
    have h1 : u * (1 / 2) ≤ u * (1 - t) :=
      mul_le_mul_of_nonneg_left h1mt_ge (le_of_lt hu_pos)
    rw [hu_mul] at h1
    linarith
  have hD_bound : 4 * t * (‖p₁ - p₂‖ + 1) ≤ δ := by
    have h1 : s * D ≤ (δ / D) * D := mul_le_mul_of_nonneg_right hs_le_del (le_of_lt hD_pos)
    rw [div_mul_cancel₀ δ (ne_of_gt hD_pos)] at h1
    have h2 : 4 * t * (‖p₁ - p₂‖ + 1) = s * D := by dsimp [t, D]; ring
    linarith
  have hu_norm_lt : u * ‖p₁ - p₂‖ < δ := by
    have h1 : u * ‖p₁ - p₂‖ ≤ (2 * t) * ‖p₁ - p₂‖ :=
      mul_le_mul_of_nonneg_right hu_le (norm_nonneg (p₁ - p₂))
    have h2 : 0 ≤ t * ‖p₁ - p₂‖ := mul_nonneg (le_of_lt ht_pos) (norm_nonneg (p₁ - p₂))
    have h3 : 4 * t * (‖p₁ - p₂‖ + 1) = 4 * (t * ‖p₁ - p₂‖) + 4 * t := by ring
    have h4 : (2 * t) * ‖p₁ - p₂‖ = 2 * (t * ‖p₁ - p₂‖) := by ring
    linarith
  let z : E := p₁ + u • (p₁ - p₂)
  have hzC : z ∈ C := by
    apply interior_subset
    apply hδ_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - p₁ = u • (p₁ - p₂) := by dsimp [z]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos]
    exact hu_norm_lt
  have hz_p : (1 - t) • z + t • p₂ = p₁ := by
    dsimp [z]
    rw [smul_add, smul_smul, hu_mul', smul_sub, sub_smul, one_smul]
    abel
  have hq₁'_eq : (1 - s) • p₁ + s • q₁ = p₁ + t • (q₂ - p₂) := by
    have h1 : s • (q₁ - p₁) = t • (q₂ - p₂) := by
      rw [hdiff, smul_smul]
    rw [smul_sub] at h1
    rw [sub_smul, one_smul]
    have h2 : (p₁ - s • p₁) + s • q₁ = p₁ + (s • q₁ - s • p₁) := by abel
    rw [h2, h1]
  have hz_q : (1 - t) • z + t • q₂ = (1 - s) • p₁ + s • q₁ := by
    have h3 : (1 - t) • z + t • q₂ = ((1 - t) • z + t • p₂) + t • (q₂ - p₂) := by
      rw [smul_sub]
      abel
    rw [h3, hz_p, ← hq₁'_eq]
  have hp₁C : p₁ ∈ C := interior_subset hp₁
  have hseg_eq := hseg p₁ hp₁C q₁ hq₁ s ⟨le_of_lt hs_pos, hs_le_one⟩
  have hcon_le := hcon z hzC p₂ hp₂ q₂ hq₂ t ⟨le_of_lt ht_pos, by linarith⟩
  rw [hz_p, hz_q, hseg_eq] at hcon_le
  dsimp [t] at hcon_le
  rw [mul_assoc] at hcon_le
  exact le_of_pos_mul_le hs_pos hcon_le

private lemma chord_eq_of_interior_left
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X] {C : Set E}
    (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤ t * dist (H p) (H q))
    {p₁ q₁ p₂ q₂ : E} (hp₁ : p₁ ∈ interior C) (hq₁ : q₁ ∈ C)
    (hp₂ : p₂ ∈ interior C) (hq₂ : q₂ ∈ C)
    {r : ℝ} (hr : 0 < r) (hdiff : q₁ - p₁ = r • (q₂ - p₂)) :
    dist (H p₁) (H q₁) = r * dist (H p₂) (H q₂) := by
  have hle1 : dist (H p₁) (H q₁) ≤ r * dist (H p₂) (H q₂) :=
    chord_le_of_interior_left H hseg hcon hp₁ hq₁ (interior_subset hp₂) hq₂ hr hdiff
  have hdiff2 : q₂ - p₂ = r⁻¹ • (q₁ - p₁) := by
    rw [hdiff, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
  have hle2 : dist (H p₂) (H q₂) ≤ r⁻¹ * dist (H p₁) (H q₁) :=
    chord_le_of_interior_left H hseg hcon hp₂ hq₂ (interior_subset hp₁) hq₁ (inv_pos.mpr hr) hdiff2
  have hle2' : r * dist (H p₂) (H q₂) ≤ dist (H p₁) (H q₁) := by
    calc r * dist (H p₂) (H q₂) ≤ r * (r⁻¹ * dist (H p₁) (H q₁)) :=
          mul_le_mul_of_nonneg_left hle2 (le_of_lt hr)
      _ = (r * r⁻¹) * dist (H p₁) (H q₁) := by ring
      _ = dist (H p₁) (H q₁) := by rw [mul_inv_cancel₀ (ne_of_gt hr), one_mul]
  exact le_antisymm hle1 hle2'

private lemma line_segment_mem_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {o p : E} {ε : ℝ} (hε_pos : 0 < ε)
    (hε_sub : Metric.ball o ε ⊆ interior C) (hp : p ∈ C)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    (1 - t) • p + t • o ∈ interior C := by
  rw [mem_interior]
  refine ⟨Metric.ball ((1 - t) • p + t • o) (t * ε), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos ht_pos hε_pos)⟩
  intro x hx
  rw [Metric.mem_ball] at hx
  let y : E := o + t⁻¹ • (x - ((1 - t) • p + t • o))
  have hy_ball : y ∈ Metric.ball o ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - o = t⁻¹ • (x - ((1 - t) • p + t • o)) := by dsimp [y]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), ← dist_eq_norm]
    calc t⁻¹ * dist x ((1 - t) • p + t • o) < t⁻¹ * (t * ε) :=
          mul_lt_mul_of_pos_left hx (inv_pos.mpr ht_pos)
      _ = (t⁻¹ * t) * ε := by ring
      _ = ε := by rw [inv_mul_cancel₀ (ne_of_gt ht_pos), one_mul]
  have hyC : y ∈ C := interior_subset (hε_sub hy_ball)
  have hx_eq : (1 - t) • p + t • y = x := by
    dsimp [y]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
    abel
  have hmem : (1 - t) • p + t • y ∈ C :=
    hC hp hyC (by linarith) (le_of_lt ht_pos) (sub_add_cancel 1 t)
  rwa [hx_eq] at hmem

private theorem closureSectorConvexSeminormOfAffine_aux
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X] {C : Set E}
    (hC : Convex ℝ C) (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p - q) := by
  obtain ⟨o, ho⟩ := hI
  have hoC : o ∈ C := interior_subset ho
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
  let k : E → ℝ := fun v => ε / (2 * (‖v‖ + 1))
  have hk_pos : ∀ v : E, 0 < k v := by
    intro v
    apply div_pos hε_pos
    linarith [norm_nonneg v]
  have ho_add_mem : ∀ (v : E) {a : ℝ}, |a| ≤ k v → o + a • v ∈ interior C := by
    intro v a ha
    apply hε_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
    have h2 : 0 < 2 * (‖v‖ + 1) := by linarith
    have h3 : k v * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt h2)
    have h4 : |a| * ‖v‖ ≤ k v * ‖v‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg v)
    have h5 : 0 ≤ k v * ‖v‖ := mul_nonneg (le_of_lt (hk_pos v)) (norm_nonneg v)
    have h6 : 0 < k v := hk_pos v
    have h7 : k v * (2 * (‖v‖ + 1)) = 2 * (k v * ‖v‖) + 2 * k v := by ring
    linarith
  let f : E → ℝ := fun v => dist (H o) (H (o + k v • v)) / k v
  have hf_nonneg : ∀ v : E, 0 ≤ f v := fun v => div_nonneg dist_nonneg (le_of_lt (hk_pos v))
  have hchord_f : ∀ {p q : E} (hp : p ∈ interior C) (hq : q ∈ C) (v : E) {c : ℝ} (hc : 0 < c),
      q - p = c • v → dist (H p) (H q) = c * f v := by
    intro p q hp hq v c hc hqp
    have hkv : 0 < k v := hk_pos v
    have hok : o + k v • v ∈ interior C := by
      apply ho_add_mem v
      rw [abs_of_pos hkv]
    have hdiff : q - p = (c / k v) • ((o + k v • v) - o) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ c (ne_of_gt hkv)]
      exact hqp
    have heq := chord_eq_of_interior_left H hseg hcon hp hq ho (interior_subset hok)
      (div_pos hc hkv) hdiff
    dsimp [f]
    rw [heq]
    ring
  have hf_zero : f 0 = 0 := by
    dsimp [f]
    rw [smul_zero, add_zero, dist_self, zero_div]
  have hf_neg : ∀ v : E, f (-v) = f v := by
    intro v
    have hkv : 0 < k v := hk_pos v
    let u : E := o + (-k v) • v
    have hu_int : u ∈ interior C := by
      apply ho_add_mem v
      rw [abs_neg, abs_of_pos hkv]
    have h1 : dist (H u) (H o) = k v * f v := by
      apply hchord_f hu_int hoC v hkv
      dsimp [u]
      rw [neg_smul]
      abel
    have h2 : dist (H o) (H u) = k v * f (-v) := by
      apply hchord_f ho (interior_subset hu_int) (-v) hkv
      dsimp [u]
      rw [add_sub_cancel_left, neg_smul, smul_neg]
    rw [dist_comm] at h2
    rw [h1] at h2
    exact mul_left_cancel₀ (ne_of_gt hkv) h2.symm
  have hf_pos_smul : ∀ (v : E) {a : ℝ}, 0 < a → f (a • v) = a * f v := by
    intro v a ha
    have hkav : 0 < k (a • v) := hk_pos (a • v)
    let q : E := o + k (a • v) • (a • v)
    have hq_int : q ∈ interior C := by
      apply ho_add_mem (a • v)
      rw [abs_of_pos hkav]
    have h1 : dist (H o) (H q) = k (a • v) * f (a • v) := by
      dsimp [f, q]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hkav)]
    have h2 : dist (H o) (H q) = (k (a • v) * a) * f v := by
      apply hchord_f ho (interior_subset hq_int) v (mul_pos hkav ha)
      dsimp [q]
      rw [add_sub_cancel_left, smul_smul]
    rw [h1, mul_assoc] at h2
    exact mul_left_cancel₀ (ne_of_gt hkav) h2
  have hf_smul : ∀ (a : ℝ) (v : E), f (a • v) = ‖a‖ * f v := by
    intro a v
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hna : 0 < -a := neg_pos.mpr ha
      have hav : a • v = -((-a) • v) := by rw [neg_smul, neg_neg]
      rw [hav, hf_neg, hf_pos_smul v hna, abs_of_neg ha]
    · rw [zero_smul, hf_zero, abs_zero, zero_mul]
    · rw [hf_pos_smul v ha, abs_of_pos ha]
  have hf_add : ∀ v w : E, f (v + w) ≤ f v + f w := by
    intro v w
    let c : ℝ := min (k v) (k (v + w))
    have hc_pos : 0 < c := lt_min (hk_pos v) (hk_pos (v + w))
    let p₁ : E := o + c • v
    let p₂ : E := o + c • (v + w)
    have hp₁_int : p₁ ∈ interior C := by
      apply ho_add_mem v
      rw [abs_of_pos hc_pos]
      exact min_le_left _ _
    have hp₂_int : p₂ ∈ interior C := by
      apply ho_add_mem (v + w)
      rw [abs_of_pos hc_pos]
      exact min_le_right _ _
    have h1 : dist (H o) (H p₁) = c * f v :=
      hchord_f ho (interior_subset hp₁_int) v hc_pos (add_sub_cancel_left o (c • v))
    have h2 : dist (H p₁) (H p₂) = c * f w := by
      apply hchord_f hp₁_int (interior_subset hp₂_int) w hc_pos
      dsimp [p₁, p₂]
      rw [smul_add]
      abel
    have h3 : dist (H o) (H p₂) = c * f (v + w) :=
      hchord_f ho (interior_subset hp₂_int) (v + w) hc_pos (add_sub_cancel_left o (c • (v + w)))
    have htri : dist (H o) (H p₂) ≤ dist (H o) (H p₁) + dist (H p₁) (H p₂) :=
      dist_triangle (H o) (H p₁) (H p₂)
    rw [h1, h2, h3] at htri
    have htri' : c * f (v + w) ≤ c * (f v + f w) := by
      calc c * f (v + w) ≤ c * f v + c * f w := htri
        _ = c * (f v + f w) := by ring
    exact le_of_pos_mul_le hc_pos htri'
  have hinterior_dist : ∀ {p q : E}, p ∈ interior C → q ∈ interior C →
      dist (H p) (H q) = f (p - q) := by
    intro p q hp hq
    have h1 : dist (H q) (H p) = (1 : ℝ) * f (p - q) := by
      apply hchord_f hq (interior_subset hp) (p - q) zero_lt_one
      rw [one_smul]
    rw [dist_comm, one_mul] at h1
    exact h1
  let N : Seminorm ℝ E := Seminorm.of f hf_add hf_smul
  refine ⟨N, ?_⟩
  intro p hp q hq
  change dist (H p) (H q) = f (p - q)
  have hf_le : f (p - q) ≤ dist (H p) (H q) := by
    let p' : E := (1 - (1 / 2 : ℝ)) • o + (1 / 2 : ℝ) • p
    let q' : E := (1 - (1 / 2 : ℝ)) • o + (1 / 2 : ℝ) • q
    have hhalf_eq : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by ring
    have hp'_int : p' ∈ interior C := by
      have heq : p' = (1 - (1 / 2 : ℝ)) • p + (1 / 2 : ℝ) • o := by
        dsimp [p']
        rw [hhalf_eq, add_comm]
      rw [heq]
      exact line_segment_mem_interior hC hε_pos hε_sub hp (by norm_num) (by norm_num)
    have hq'_int : q' ∈ interior C := by
      have heq : q' = (1 - (1 / 2 : ℝ)) • q + (1 / 2 : ℝ) • o := by
        dsimp [q']
        rw [hhalf_eq, add_comm]
      rw [heq]
      exact line_segment_mem_interior hC hε_pos hε_sub hq (by norm_num) (by norm_num)
    have hpq'_diff : p' - q' = (1 / 2 : ℝ) • (p - q) := by
      dsimp [p', q']
      rw [smul_sub]
      abel
    have hdist_eq : dist (H p') (H q') = (1 / 2 : ℝ) * f (p - q) := by
      rw [hinterior_dist hp'_int hq'_int, hpq'_diff, hf_pos_smul (p - q) (by norm_num)]
    have hcon_half := hcon o hoC p hp q hq (1 / 2) ⟨by norm_num, by norm_num⟩
    change dist (H p') (H q') ≤ (1 / 2 : ℝ) * dist (H p) (H q) at hcon_half
    rw [hdist_eq] at hcon_half
    linarith
  have hdist_le : dist (H p) (H q) ≤ f (p - q) := by
    have h_for_t : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        dist (H p) (H q) ≤ f (p - q) + t * (dist (H p) (H o) + dist (H q) (H o)) := by
      intro t ht_pos ht_le
      let p_t : E := (1 - t) • p + t • o
      let q_t : E := (1 - t) • q + t • o
      have hpt_int : p_t ∈ interior C := line_segment_mem_interior hC hε_pos hε_sub hp ht_pos ht_le
      have hqt_int : q_t ∈ interior C := line_segment_mem_interior hC hε_pos hε_sub hq ht_pos ht_le
      have hseg_p : dist (H p) (H p_t) = t * dist (H p) (H o) :=
        hseg p hp o hoC t ⟨le_of_lt ht_pos, ht_le⟩
      have hseg_q : dist (H q_t) (H q) = t * dist (H q) (H o) := by
        rw [dist_comm]
        exact hseg q hq o hoC t ⟨le_of_lt ht_pos, ht_le⟩
      have hpqt_diff : p_t - q_t = (1 - t) • (p - q) := by
        dsimp [p_t, q_t]
        rw [smul_sub]
        abel
      have hmid_le : dist (H p_t) (H q_t) ≤ f (p - q) := by
        rw [hinterior_dist hpt_int hqt_int, hpqt_diff, hf_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have hfpq : 0 ≤ f (p - q) := hf_nonneg (p - q)
        have h1 : (1 - t) * f (p - q) ≤ 1 * f (p - q) :=
          mul_le_mul_of_nonneg_right (by linarith) hfpq
        linarith
      have htri1 : dist (H p) (H q) ≤ dist (H p) (H p_t) + dist (H p_t) (H q) :=
        dist_triangle (H p) (H p_t) (H q)
      have htri2 : dist (H p_t) (H q) ≤ dist (H p_t) (H q_t) + dist (H q_t) (H q) :=
        dist_triangle (H p_t) (H q_t) (H q)
      have hsum : t * dist (H p) (H o) + t * dist (H q) (H o) =
          t * (dist (H p) (H o) + dist (H q) (H o)) := by ring
      linarith
    by_contra hnot
    push_neg at hnot
    let M : ℝ := dist (H p) (H o) + dist (H q) (H o) + 1
    have hM_pos : 0 < M := by
      dsimp [M]
      linarith [dist_nonneg (x := H p) (y := H o), dist_nonneg (x := H q) (y := H o)]
    let t₁ : ℝ := min 1 ((dist (H p) (H q) - f (p - q)) / (2 * M))
    have ht₁_pos : 0 < t₁ :=
      lt_min zero_lt_one (div_pos (by linarith) (mul_pos (by norm_num) hM_pos))
    have ht₁_le_one : t₁ ≤ 1 := min_le_left _ _
    have ht₁_le_div : t₁ ≤ (dist (H p) (H q) - f (p - q)) / (2 * M) := min_le_right _ _
    have h2M_pos : 0 < 2 * M := mul_pos (by norm_num) hM_pos
    have ht₁_mul : t₁ * (2 * M) ≤ dist (H p) (H q) - f (p - q) := by
      calc t₁ * (2 * M) ≤ ((dist (H p) (H q) - f (p - q)) / (2 * M)) * (2 * M) :=
            mul_le_mul_of_nonneg_right ht₁_le_div (le_of_lt h2M_pos)
        _ = dist (H p) (H q) - f (p - q) := div_mul_cancel₀ _ (ne_of_gt h2M_pos)
    have hbound := h_for_t ht₁_pos ht₁_le_one
    have hlt : t₁ * (dist (H p) (H o) + dist (H q) (H o)) < t₁ * (2 * M) := by
      have hsub : 2 * M - (dist (H p) (H o) + dist (H q) (H o)) =
          dist (H p) (H o) + dist (H q) (H o) + 2 := by dsimp [M]; ring
      have hpos2 : 0 < 2 * M - (dist (H p) (H o) + dist (H q) (H o)) := by
        rw [hsub]
        linarith [dist_nonneg (x := H p) (y := H o), dist_nonneg (x := H q) (y := H o)]
      have hmul : 0 < t₁ * (2 * M - (dist (H p) (H o) + dist (H q) (H o))) :=
        mul_pos ht₁_pos hpos2
      have hexp : t₁ * (2 * M - (dist (H p) (H o) + dist (H q) (H o))) =
          t₁ * (2 * M) - t₁ * (dist (H p) (H o) + dist (H q) (H o)) := by ring
      linarith
    linarith
  exact le_antisymm hdist_le hf_le

theorem Conjectures.Bsd.ClosureSectorConvexSeminormOfAffine : (by classical exact ∀ {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X] {C : Set E} (hC : Convex ℝ C) (hI : (interior C).Nonempty) (H : E → X) (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 → dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q)) (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 → dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤ t * dist (H p) (H q)), ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p - q)) := by
  intro E X inst1 inst2 inst3 C hC hI H hseg hcon
  exact closureSectorConvexSeminormOfAffine_aux hC hI H hseg hcon
