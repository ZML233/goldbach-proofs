import Mathlib

theorem Conjectures.Bsd.ClosureEcPlaceApprox : (by
  classical
  exact
    ∀ {K : Type} [Field K] {V Aσ : Type}
        (abs : V → K → ℝ) (normArch : Aσ → K → ℝ)
        (abs_nonneg : ∀ (v : V) (x : K), 0 ≤ abs v x)
        (deg : (V → ℝ) → ℝ) (arch : ℝ → V → ℝ) (bill : K → V → ℝ) (ht : K → ℝ)
        (O : K → Prop) (adelicCost : ℝ)
        (deg_sub : ∀ a b : V → ℝ, deg (a - b) = deg a - deg b)
        (deg_arch : ∀ r : ℝ, deg (arch r) = r)
        (ht_eq : ∀ x : K, deg (bill x) = ht x)
        (bill_nonneg : ∀ (x : K) (v : V), 0 ≤ bill x v)
        (abs_mul : ∀ (v : V) (a b : K), abs v (a * b) = abs v a * abs v b)
        (cost_bill : ∀ (x : K) (v : V), abs v x ≤ Real.exp (bill x v))
        (cost_arch : ∀ (r : ℝ) (x : K),
          (∀ v : V, abs v x ≤ Real.exp (arch r v)) ↔ O x ∧ ∀ σ : Aσ, normArch σ x ≤ Real.exp r)
        (approx : ∀ (a : V → ℝ), adelicCost ≤ deg a → ∀ (b : V → K),
          (Function.support b).Finite →
          (∀ v w : V, abs v = abs w → b v = b w) →
          ∃ x ≠ 0, ∀ v : V, abs v (x - b v) ≤ Real.exp (a v)),
      (∀ (a : V → ℝ), adelicCost ≤ deg a → ∃ x ≠ 0, ∀ v : V, abs v x ≤ Real.exp (a v)) ∧
        (∀ (D C : V → ℝ), (∀ v, 0 ≤ D v) → (Function.support D).Finite →
          (∀ v w : V, abs v = abs w → D v = D w) →
          (∀ v, 0 < D v → ∀ x y : K, abs v (x + y) ≤ max (abs v x) (abs v y)) →
          (∀ v, 0 < D v → C v = 0) →
          adelicCost ≤ deg C - deg D →
          ∀ (valid : V → K → Prop),
            (∀ v w : V, abs v = abs w → ∀ c : K, (valid v c ↔ valid w c)) →
            (∀ v, 0 < D v → ∃ c : K, abs v c ≤ 1 ∧ valid v c) →
            ∃ x ≠ 0, (∀ v : V, abs v x ≤ Real.exp (C v)) ∧
              ∀ v : V, 0 < D v → ∃ c : K, valid v c ∧ abs v (x - c) ≤ Real.exp (-D v)) ∧
        (∀ x : K, ∃ a b : K, O a ∧ O b ∧ b ≠ 0 ∧ a = b * x ∧
          (∀ σ : Aσ, normArch σ a ≤ Real.exp (ht x + adelicCost)) ∧
          (∀ σ : Aσ, normArch σ b ≤ Real.exp (ht x + adelicCost)))) := by
  classical
  intro K _ V Aσ ab normArch hn deg arch bill ht O cost hsub harch hht hbill hmul hcost hiff happ
  have small (a : V → ℝ) (ha : cost ≤ deg a) :
      ∃ x ≠ 0, ∀ v, ab v x ≤ Real.exp (a v) := by
    obtain ⟨x, hx, H⟩ := happ a ha (fun _ => 0) (by simp) (by intros; rfl)
    exact ⟨x, hx, fun v => by simpa using H v⟩
  refine ⟨small, ?_, ?_⟩
  · intro D C hD hfin hsame hultra hzero hdeg valid hvalid hex
    -- Choose by the set of admissible targets, so equal places agree.
    let pick (S : Set K) := if h : S.Nonempty then h.choose else 0
    let T (v : V) := {c : K | ab v c ≤ 1 ∧ valid v c}
    let b (v : V) := if 0 < D v then pick (T v) else 0
    have hb (v : V) (hv : 0 < D v) : ab v (b v) ≤ 1 ∧ valid v (b v) := by
      have htgt : (T v).Nonempty := hex v hv
      change b v ∈ T v
      simpa [b, hv, pick, htgt] using htgt.choose_spec
    have hf : (Function.support b).Finite := by
      apply hfin.subset
      intro v hv
      change b v ≠ 0 at hv
      change D v ≠ 0
      intro h
      exact hv (by simp [b, h])
    have he (v w : V) (e : ab v = ab w) : b v = b w := by
      have hT : T v = T w := by
        ext c
        simp [T, e, hvalid v w e c]
      dsimp only [b]
      rw [hsame v w e, hT]
    obtain ⟨x, hx, H⟩ := happ (C - D) (by rwa [hsub]) b hf he
    refine ⟨x, hx, ?_, ?_⟩
    · intro v
      have h := H v
      rw [Pi.sub_apply] at h
      by_cases hv : 0 < D v
      · rw [hzero v hv, zero_sub] at h
        have h1 : ab v (x - b v) ≤ 1 := h.trans (Real.exp_le_one_iff.mpr (by linarith))
        have h2 := (hultra v hv (x - b v) (b v)).trans (max_le h1 (hb v hv).1)
        simpa only [sub_add_cancel, hzero v hv, Real.exp_zero] using h2
      · have hd := le_antisymm (le_of_not_gt hv) (hD v)
        simpa [b, hd] using h
    · intro v hv
      exact ⟨b v, (hb v hv).2, by simpa only [Pi.sub_apply, hzero v hv, zero_sub] using H v⟩
  · intro x
    let r := ht x + cost
    obtain ⟨b, hb, H⟩ := small (arch r - bill x) (by
      rw [hsub, harch, hht]
      dsimp [r]
      linarith)
    have hB := (hiff r b).mp (fun v => (H v).trans (by
      rw [Pi.sub_apply]
      exact Real.exp_le_exp.mpr (sub_le_self _ (hbill x v))))
    have hA := (hiff r (b * x)).mp (by
      intro v
      rw [hmul]
      have h := mul_le_mul (H v) (hcost x v) (hn v x) (Real.exp_pos _).le
      rwa [Pi.sub_apply, ← Real.exp_add, sub_add_cancel] at h)
    exact ⟨b * x, b, hA.1, hB.1, hb, rfl, hA.2, hB.2⟩
