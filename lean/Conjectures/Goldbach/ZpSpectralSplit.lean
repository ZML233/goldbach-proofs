import Mathlib
import Conjectures.Goldbach.ZwsMatrix

set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.ZpSpectralSplit : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
    let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
    let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
    let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
    let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
    let A := I.filter (fun m => ok m ∧ (N-m).Prime)
    let B := A.filter (fun m => m.Prime)
    let Q := A.filter (fun m => ¬ m.Prime)
    let Y := fun χ : DirichletCharacter ℂ N => (χ (-1) * (2 * W (J 5) χ - W (J 4) χ) * star (W D χ)).re
    ∀ U : Finset (DirichletCharacter ℂ N),
      (∑ χ ∈ (Finset.univ \ U), |Y χ|) < ∑ χ ∈ U, Y χ →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) := by
  classical
  intro N inst hn hev I ok x D J W C A B Q Y U h
  have pos : 0 < ∑ χ, Y χ := by
    rw [← Finset.sum_sdiff (Finset.subset_univ U)]
    have ht : -(∑ χ ∈ Finset.univ \ U, Y χ) ≤ ∑ χ ∈ Finset.univ \ U, |Y χ| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => neg_le_abs _
    linarith only [ht,h]
  let g := fun m => 2 * J 5 m - J 4 m
  have hw (χ : DirichletCharacter ℂ N) : 2 * W (J 5) χ - W (J 4) χ = W g χ := by
    dsimp only [W,g]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  by_contra bad
  apply (not_le.mpr pos)
  simp only [Y, hw, ← Complex.re_sum]
  dsimp only [W]
  simp only [star_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_nonpos fun p hp => ?_
  obtain ⟨hpr,h1,h2,hc⟩ := Finset.mem_filter.mp hp
  have hlt := Finset.mem_range.mp hpr
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_nonpos fun m hm => ?_
  obtain ⟨hmr,hm1,hm2,hmc⟩ := Finset.mem_filter.mp hm
  have hml := Finset.mem_range.mp hmr
  have hu := (ZMod.isUnit_iff_coprime m N).mpr hmc
  rw [Conjectures.Goldbach.ZwsMatrixAux.kernel hu (p : ZMod N) (g m) (D p)]
  split_ifs with he
  · have ht : ((N-p : ℕ) : ZMod N) = -(p : ZMod N) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub]
    rw [← ht] at he
    have heq : m = N-p := by
      simpa only [ZMod.val_natCast_of_lt hml, ZMod.val_natCast_of_lt (show N-p < N by omega)] using congrArg ZMod.val he
    by_cases hp' : p.Prime
    · have hnp : ¬ m.Prime := fun hm' => bad ⟨m,p,hm',hp',by omega⟩
      have hg : g m ≤ 0 := by
        by_cases ho : ok m
        · have hs : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
          have hmf : 0 < m.minFac := Nat.minFac_pos m
          have hl := Real.log_le_log (by positivity : (0:ℝ) < (m.minFac : ℝ)^2) (show (m.minFac : ℝ)^2 ≤ m by exact_mod_cast hs)
          rw [Real.log_pow] at hl
          norm_num at hl
          have hx : x m ≤ 1/2 := (div_le_iff₀ (Real.log_pos (show (1:ℝ) < m by exact_mod_cast (show 1 < m by omega)))).mpr (by linarith only [hl])
          simp only [g,J,if_pos ho]
          nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 2*x m - 1 ≤ 0 by linarith only [hx]) (show 0 ≤ x m ^ 4 by positivity)]
        · simp [g,J,ho]
      simpa [D,hp',Complex.mul_re] using (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N.totient) hg)
    · simp [D,hp']
  · simp
