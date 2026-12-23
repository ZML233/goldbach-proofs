import Mathlib
import Conjectures.Goldbach.ZwsMatrix
import Conjectures.Goldbach.ZwsReflect

theorem Conjectures.Goldbach.ZpSignedMoment : (by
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
    ∀ k : ℕ, 2 * C (k+1) - C k ≤ (B.card:ℝ)) := by
  classical
  intro N inst hN _ I ok x D J W C A B Q k
  have moment (j : ℕ) : C j = ∑ m ∈ A, x m ^ j := by
    have main : (∑ χ : DirichletCharacter ℂ N, χ (-1)*W (J j) χ*star (W D χ)) =
        (N.totient : ℂ) * ((∑ m ∈ A, x m ^ j : ℝ) : ℂ) := by
      dsimp only [A, W]
      rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
      simp only [star_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hmr, _, _, hc⟩ := Finset.mem_filter.mp hm
      have hlt := Finset.mem_range.mp hmr
      have hr : N-m ∈ I := (Conjectures.Goldbach.ZwsReflect N m hm).1
      have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hu := (ZMod.isUnit_iff_coprime m N).mpr hc
      trans ∑ p ∈ I, if p = N-m then (N.totient : ℂ) * J j m * D p else 0
      · refine Finset.sum_congr rfl fun p hp => ?_
        have he : ((m : ZMod N) = -(p : ZMod N)) ↔ p = N-m := by
          have ht : ((N-m : ℕ) : ZMod N) = -(m : ZMod N) := by
            rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub]
          rw [← neg_eq_iff_eq_neg, ← ht, eq_comm (a := ((N-m : ℕ) : ZMod N))]
          constructor
          · intro h
            simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1),
              ZMod.val_natCast_of_lt hrlt] using congrArg ZMod.val h
          · exact fun h => congrArg Nat.cast h
        rw [Conjectures.Goldbach.ZwsMatrixAux.kernel hu (p : ZMod N) (J j m) (D p), if_congr he rfl rfl]
      · rw [Finset.sum_ite_eq', if_pos hr]
        by_cases h : ok m <;> by_cases t : (N-m).Prime <;> simp [J, D, h, t]
    have hn : (N.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
    dsimp only [C]
    rw [main]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_cancel_left₀ _ hn]
  rw [moment, moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  dsimp only [B]
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨hi, hok, _⟩ := Finset.mem_filter.mp hm
  have hl := (Finset.mem_filter.mp hi).2.1
  have hm1 : 1 < m := by omega
  have hp := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm1)
  by_cases h : m.Prime
  · simp [h, x, h.minFac_eq, hp.ne']; norm_num
  rw [if_neg h, pow_succ]
  obtain ⟨a,b,ha,hb,hab⟩ := Or.resolve_left hok h
  have hs : m.minFac ^ 2 ≤ m := by
    have ha' := Nat.minFac_le_of_dvd ha.two_le (show a ∣ m by rw [hab]; exact dvd_mul_right _ _)
    have hb' := Nat.minFac_le_of_dvd hb.two_le (show b ∣ m by rw [hab]; exact dvd_mul_left _ _)
    rw [sq]; exact (Nat.mul_le_mul ha' hb').trans_eq hab.symm
  have hf : (1:ℝ) ≤ m.minFac := by exact_mod_cast Nat.minFac_pos m
  have hx : 0 ≤ x m := div_nonneg (Real.log_nonneg hf) hp.le
  have ht : x m ≤ 1/2 := by
    have hh := Real.log_le_log (show (0:ℝ) < (m.minFac : ℝ)^2 by positivity)
      (show (m.minFac : ℝ)^2 ≤ m by exact_mod_cast hs)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact (div_le_iff₀ hp).mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hx k)]
