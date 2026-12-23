import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC10C13.C13

theorem Conjectures.Bsd.ClosureC13MixedDomLower : (∀ {m u : Finset ℕ} {T A : Conjectures.Bsd.SeedC03.HMat ℕ}
    (ha : A ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T), ∃ q : ℚ, 0 < q ∧ A - q • Conjectures.Bsd.SeedC03.HMat.diagId (m ∪ u) ∈
      Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T) := by
  intro m u T A ha
  classical
  let D := HMat.diagId (m ∪ u)
  have width (q : ℚ) : (A - q • D).Width (m ∪ u) := by
    have he (i j : ℕ) : (A - q • D).mat i j =
        A.mat i j - if i ∈ m ∪ u ∧ i = j then (q : Quaternion ℝ) else 0 := by
      simp only [D, HMat.mat_sub, HMat.mat_rat_smul, HMat.mat_diagId, QMat.sub_apply,
        QMat.rat_smul_apply, QMat.diagId_apply]
      split <;> simp [Rat.smul_def]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j h
      by_cases hij : i = j
      · rw [hij]
      apply ha.1.allowed.mat.color
      rw [he, ite_eq_right (fun e => hij e.2), sub_zero] at h
      exact h
    · intro i j
      rw [he]
      apply sub_mem (ha.1.allowed.mat.mem i j)
      split
      · exact SubfieldClass.ratCast_mem _ _
      · exact zero_mem _
    · intro i j h
      by_contra hi
      rw [he, ha.1.on.1.eq_zero hi, ite_eq_right (fun e => hi e.1), sub_zero] at h
      exact h rfl
    · intro i j h
      by_contra hj
      rw [he, ha.1.on.2.eq_zero hj, ite_eq_right (fun e : i ∈ m ∪ u ∧ i = j => hj (e.2 ▸ e.1)), sub_zero] at h
      exact h rfl
  let E := ↥m → Quaternion ℝ
  let inc : E → QCol ℕ := fun v => QMat.of (fun i _ => if h : i ∈ m then v ⟨i,h⟩ else 0)
    ⟨m, Finset.univ, by
      intro i j h
      exact ⟨by by_contra hi; simp [hi] at h, Finset.mem_univ _⟩⟩
  have rows (v : E) : (inc v).Rows m := by
    intro i j hn
    by_contra hi
    simp [inc, hi] at hn
  have cont (B : HMat ℕ) : Continuous (fun v : E => B.quad (inc v)) := by
    have hc (i : ℕ) : Continuous (fun v : E => inc v i ()) := by
      by_cases hi : i ∈ m
      · simpa [inc, hi] using (continuous_apply (⟨i,hi⟩ : ↥m) :
          Continuous (fun v : E => v ⟨i,hi⟩))
      · simp [inc, hi, continuous_const]
    have form (v : E) : B.quad (inc v) =
        (∑ j ∈ m, (∑ i ∈ m, star (inc v i ()) * B.mat i j) * inc v j ()).re := by
      rw [HMat.quad, QMat.tr_fintype, Fintype.sum_unique]
      change (((inc v).adj * B.mat * inc v).toMatrix () ()).re = _
      rw [QMat.mul_apply_of_rows _ (rows v)]
      simp_rw [QMat.mul_apply_of_cols (rows v).adj, QMat.adj_apply]
    simp_rw [form]
    apply Quaternion.continuous_re.comp
    exact continuous_finsetSum _ fun j _ => Continuous.mul
      (continuous_finsetSum _ fun i _ => (hc i).star.mul continuous_const) (hc j)
  have scale (B : HMat ℕ) (r : ℝ) (x : QCol ℕ) :
      B.quad (r • x) = r * (r * B.quad x) := by
    simp [HMat.quad]
  let S := Metric.sphere (0 : E) 1
  have pos (v : E) (hv : v ∈ S) : 0 < (A - T).quad (inc v) := by
    apply ha.2 (rows v)
    intro h
    have hz : v = 0 := by
      funext i
      have e := congrArg (fun x : QCol ℕ => x i.val ()) h
      change v i = (0 : Quaternion ℝ)
      simpa [inc, i.property] using e
    simp [S, hz] at hv
  have hb := (isCompact_sphere (0 : E) 1).bddAbove_image
    ((cont D).continuousOn.div (cont (A - T)).continuousOn (fun v hv => (pos v hv).ne'))
  obtain ⟨K, hK⟩ := hb
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (0:ℝ) < (max K 0 + 1)⁻¹ by positivity)
  refine ⟨q, by exact_mod_cast hq, width q, ?_⟩
  intro x hx hn
  let v : E := fun i => x i.val ()
  have hinc : inc v = x := by
    apply QMat.ext
    intro i j
    cases j
    by_cases hi : i ∈ m
    · simp [inc, v, hi]
    · simp [inc, hi, hx.eq_zero hi]
  have hv : v ≠ 0 := by
    intro e
    apply hn
    rw [← hinc, e]
    exact QMat.ext fun i j => by simp [inc, E]
  have hr := norm_pos_iff.mpr hv
  let w : E := ‖v‖⁻¹ • v
  have hw : w ∈ S := by
    simp [S, w, norm_smul, hr.ne']
  have hp := pos w hw
  have hk : D.quad (inc w) / (A - T).quad (inc w) ≤ K :=
    hK (Set.mem_image_of_mem _ hw)
  have hmul : (q : ℝ) * D.quad (inc w) < (A - T).quad (inc w) := by
    have h1 : (q : ℝ) * (D.quad (inc w) / (A - T).quad (inc w)) < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hk.trans (le_max_left K 0)) hq.le) ?_
      exact lt_trans (mul_lt_mul_of_pos_left (lt_add_one (max K 0)) hq)
        ((lt_div_iff₀ (by positivity : 0 < max K 0 + 1)).mp (by simpa using hq'))
    rwa [← mul_div_assoc, div_lt_one hp] at h1
  have ew : inc w = ‖v‖⁻¹ • x := by
    conv_rhs => rw [← hinc]
    apply QMat.ext
    intro i j
    by_cases hi : i ∈ m <;> simp [inc, w, hi] <;> rfl
  rw [ew, scale, scale, ← mul_assoc, mul_comm (q : ℝ), mul_assoc, ← mul_assoc (q : ℝ),
    mul_comm (q : ℝ), mul_assoc] at hmul
  have hf := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hmul (by positivity)) (by positivity)
  rw [sub_right_comm, HMat.sub_quad, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad]
  exact sub_pos.mpr hf
