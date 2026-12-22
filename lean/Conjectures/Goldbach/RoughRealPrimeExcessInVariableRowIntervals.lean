import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Prime
import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Thin
import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Upper

-- Reuses the verified variable and fixed sieve theorems, RR, and Lay.uniform_pi.
-- PEx.thin by GPT-6.3 Astra and PEx.prime by GPT-6.2 Sol in Codex.
open PEx Finset Filter in
theorem Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    ∀ a ε : ℝ, 0 < a → a < 1/4 → 0 < ε →
    ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M, Even N →
    ∀ z : ℝ, (N:ℝ)^a ≤ z →
    let L := Real.log (N:ℝ)
    let D := (Finset.Ico 2 N).filter (fun d : ℕ =>
      Squarefree d ∧ ∀ p ∈ d.primeFactors, z ≤ (p:ℝ))
    let Q := fun d : ℕ => (Finset.range N).filter (fun q : ℕ =>
      q.Prime ∧ d*q < N ∧ ∀ p ∈ d.primeFactors, p < q)
    (∀ l h : ℕ → ℕ,
      let I := fun d : ℕ => (Q d).filter (fun q => l d ≤ q ∧ q ≤ h d)
      (∑ d ∈ D, max 0 ((((I d).filter (fun q => (N-d*q).Prime)).card:ℝ) -
        4*S N*((I d).card:ℝ)/L)) ≤ ε * (S N * (N:ℝ)/L^2)) ∧
    (∀ d ∈ D, L*((Q d).card:ℝ)/(N:ℝ) ≤
      (1+ε)/((d:ℝ)*(1-Real.log d/L))) ∧
    (∀ T : ℝ, 1/2 ≤ T → T ≤ 2/3 →
      L/(N:ℝ) * (∑ d ∈ D.filter (fun d : ℕ => (d:ℝ) ≤ (N:ℝ)^T),
        (((Q d).filter (fun q : ℕ => (q:ℝ) ≤ (N:ℝ)^(1-T))).card:ℝ)) ≤ ε)) := by
  intro C₀ S a ε ha ha' he
  obtain ⟨C,hC,hthin⟩ := PEx.thin ha ha'
  let A := (1+ε)/a
  have hA : 0 < A := by unfold A; positivity
  have hC' : 0 < C := by linarith
  have hUpper := PEx.upper ha ha' he (show 0 < A*C by positivity)
  have hLarge := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (A*C/ε)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hthin.and ((PEx.prime ha ha' he).and (hUpper.and hLarge)))
  refine ⟨max 4 M, le_max_left .., ?_⟩
  intro N hN heven z hz L E R
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hM N (le_trans (le_max_right ..) hN)
  have hn : 4 ≤ N := le_trans (le_max_left ..) hN
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : 0 < (N:ℝ) := by positivity
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hrec,hcard⟩ := h₁ hn z hz
  obtain ⟨hpi,hrow,hcut⟩ := h₂ hn z hz
  refine ⟨h₃ hn heven z hz ?_, hpi, ?_⟩
  · rw [mul_sum,Finset.sum_div]
    refine (sum_le_sum hrow).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hrec hA.le
  · intro T ht ht'
    let U := (N:ℝ)^T
    let V := (N:ℝ)^(1-T)
    have hu : 1 ≤ U := Real.one_le_rpow hn' (by linarith)
    have hv : (N:ℝ)^a ≤ V := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    have huv : U*V = N := by
      unfold U V
      rw [←Real.rpow_add hx,add_sub_cancel,Real.rpow_one]
    let F := (PEx.D N z).filter (fun d:ℕ => (d:ℝ) ≤ U)
    calc
      _ ≤ Real.log N/(N:ℝ) * (∑ _d ∈ F, A*V/Real.log N) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => hcut V hv d) (by positivity)
      _ = Real.log N/(N:ℝ) * ((F.card:ℝ)*(A*V/Real.log N)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ Real.log N/(N:ℝ) * ((C*U/Real.log N)*(A*V/Real.log N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcard U hu)
          (by unfold V; positivity)) (by positivity)
      _ = A*C/Real.log N := by field_simp; rw [huv]
      _ ≤ ε := by
        change A*C/ε ≤ Real.log N at h₄
        rw [div_le_iff₀ hl,mul_comm ε]
        exact (div_le_iff₀ he).mp h₄
