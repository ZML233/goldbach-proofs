import Mathlib

theorem Conjectures.Goldbach.Hpz46aDefect : (by
  classical
  exact
    ∀ (T P V A B : Finset ℕ) (f : ℕ → Finset ℕ) (w : ℕ → ℤ) (n : ℕ),
      0 < n → P ⊆ T → A ⊆ T → B ⊆ T → A.card = B.card →
      (∀ i ∈ T, f i ⊆ V) →
      (∀ v ∈ V, (A.filter (fun i => v ∈ f i)).card = (B.filter (fun i => v ∈ f i)).card) →
      (n : ℤ) * |((A ∩ P).card : ℤ) - ((B ∩ P).card : ℤ)| ≤
        ∑ i ∈ T, |(if i ∈ P then (0 : ℤ) else n) - ∑ v ∈ f i, w v|) := by
  classical
  intro T P V A B f w n hn _ ha hb he hf hc
  let y := fun i => ∑ v ∈ f i, w v
  let e := fun i => (if i ∈ P then (0 : ℤ) else n) - y i
  have cover (X : Finset ℕ) (hx : X ⊆ T) :
      (∑ i ∈ X, y i) = ∑ v ∈ V, ((X.filter (fun i => v ∈ f i)).card : ℤ) * w v := by
    calc
      _ = ∑ i ∈ X, ∑ v ∈ V, if v ∈ f i then w v else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        have h : V.filter (fun v => v ∈ f i) = f i := by
          ext v
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hv => hf i (hx hi) hv
        rw [h]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have yy : (∑ i ∈ A, y i) = ∑ i ∈ B, y i := by
    rw [cover A ha,cover B hb]
    exact Finset.sum_congr rfl fun v hv => by rw [hc v hv]
  have val (X : Finset ℕ) (hx : X ⊆ T) :
      (∑ i ∈ T, if i ∈ X then e i else 0) =
        X.card * (n : ℤ) - ((X ∩ P).card : ℤ)*n - ∑ i ∈ X, y i := by
    rw [← Finset.sum_filter]
    have xt : T.filter (fun i => i ∈ X) = X := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hx h,h⟩⟩
    rw [xt]
    have hi (i : ℕ) : e i = ((n : ℤ) - if i ∈ P then (n : ℤ) else 0) - y i := by
      by_cases h : i ∈ P <;> simp [e,h]
    have xp : X.filter (fun i => i ∈ P) = X ∩ P := by ext; simp
    simp_rw [hi]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
        xp, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  let g := fun i => (if i ∈ B then e i else 0) - (if i ∈ A then e i else 0)
  have vg : (∑ i ∈ T, g i) =
      (n : ℤ) * (((A ∩ P).card : ℤ) - (B ∩ P).card) := by
    unfold g
    rw [Finset.sum_sub_distrib,val A ha,val B hb,he,yy]
    ring
  have h := Finset.abs_sum_le_sum_abs g T
  rw [vg,abs_mul,abs_of_nonneg (Int.natCast_nonneg n)] at h
  refine h.trans (Finset.sum_le_sum fun i hi => ?_)
  change |g i| ≤ |e i|
  by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [g,h1,h2]
