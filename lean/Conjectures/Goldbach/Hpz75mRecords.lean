import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz75mRecords : by
  classical
  exact
    ∀ (Ω : Type) [Fintype Ω] (h : ℕ) (X M : ℕ → Ω → ℝ),
      (∀ w, X 0 w = 0 ∧ M 0 w = 0) →
      (∀ j < h, ∀ w, M (j+1) w = max (M j w) (X (j+1) w)) →
      (∀ j < h, ∀ v : ℕ → ℝ,
        (∑ w ∈ Finset.univ.filter (fun w => ∀ k ≤ j, X k w = v k), (X (j+1) w - X j w)) = 0) →
      (∑ w, (X h w)^2) = (∑ w, (M h w-X h w)^2) +
        ∑ j ∈ Finset.range h, ∑ w, (M (j+1) w-M j w)^2 := by
  classical
  intro Ω _ h X M h0 hmax hmart
  have hcross (j : ℕ) (hj : j < h) :
      (∑ w : Ω, M j w * (X (j+1) w-X j w)) = 0 := by
    let hist := fun (w : Ω) (k : ℕ) => if k ≤ j then X k w else 0
    let peak := fun (n : ℕ) (v : ℕ → ℝ) =>
      Nat.rec (motive := fun _ => ℝ) (0 : ℝ) (fun k m => max m (v (k+1))) n
    have hpeak (n : ℕ) (hn : n ≤ j) (w : Ω) : M n w = peak n (hist w) := by
      induction n with
      | zero => exact (h0 w).2
      | succ n ih =>
        have hnj : n ≤ j := by omega
        have hnlt : n < h := by omega
        rw [hmax n hnlt w, ih hnj]
        change max (peak n (hist w)) (X (n+1) w) =
          max (peak n (hist w)) (hist w (n+1))
        simp [hist,hn]
    let V := Finset.univ.image hist
    have hmem (w : Ω) : hist w ∈ V := Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
    have hhist (v : ℕ → ℝ) (hv : v ∈ V) (w : Ω) :
        hist w = v ↔ ∀ k ≤ j, X k w = v k := by
      constructor
      · intro heq k hk
        have e := congrFun heq k
        simpa [hist,hk] using e
      · intro heq
        obtain ⟨w',_,rfl⟩ := Finset.mem_image.mp hv
        funext k
        by_cases hk : k ≤ j
        · simpa [hist,hk] using heq k hk
        · simp [hist,hk]
    calc
      (∑ w : Ω, M j w * (X (j+1) w-X j w)) =
          ∑ w : Ω, ∑ v ∈ V, if hist w = v then
            peak j v * (X (j+1) w-X j w) else 0 := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.sum_eq_single (hist w)]
          · simp [hpeak j le_rfl w]
          · intro b _ hb
            simp [Ne.symm hb]
          · exact fun he => False.elim (he (hmem w))
      _ = ∑ v ∈ V, ∑ w : Ω, if hist w = v then
              peak j v * (X (j+1) w-X j w) else 0 := Finset.sum_comm
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have he : Finset.univ.filter (fun w : Ω => hist w = v) =
            Finset.univ.filter (fun w : Ω => ∀ k ≤ j, X k w = v k) := by
          ext w
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          exact hhist v hv w
        rw [he,hmart j hj v,mul_zero]
  let pot := fun (n : ℕ) (w : Ω) => (X n w)^2-(M n w-X n w)^2
  have hdiff (j : ℕ) (hj : j < h) (w : Ω) :
      pot (j+1) w = pot j w + (M (j+1) w-M j w)^2 +
        2*(M j w*(X (j+1) w-X j w)) := by
    dsimp [pot]
    rw [hmax j hj w]
    rcases le_total (M j w) (X (j+1) w) with hh | hh
    · rw [max_eq_right hh]
      ring
    · rw [max_eq_left hh]
      ring
  have htel (n : ℕ) (hn : n ≤ h) :
      (∑ w : Ω,pot n w) = ∑ j ∈ Finset.range n, ∑ w : Ω,(M (j+1) w-M j w)^2 := by
    induction n with
    | zero =>
      simp [pot,(fun w : Ω => (h0 w).1),(fun w : Ω => (h0 w).2)]
    | succ n ih =>
      have hnl : n < h := by omega
      have hnle : n ≤ h := by omega
      calc
        (∑ w : Ω,pot (n+1) w) =
            ∑ w : Ω,(pot n w+(M (n+1) w-M n w)^2+
              2*(M n w*(X (n+1) w-X n w))) := by
          exact Finset.sum_congr rfl (fun w _ => hdiff n hnl w)
        _ = (∑ w : Ω,pot n w) + (∑ w : Ω,(M (n+1) w-M n w)^2) := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hcross n hnl]
          ring
        _ = _ := by rw [ih hnle,Finset.sum_range_succ]
  have ht := htel h le_rfl
  dsimp [pot] at ht
  rw [Finset.sum_sub_distrib] at ht
  linarith
