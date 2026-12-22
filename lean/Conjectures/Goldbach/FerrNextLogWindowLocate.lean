import Mathlib
import Conjectures.Goldbach.FerrNextLogLocalContrast

/- Source: FerrNextLogLocalContrast, goldbach-proofs 8a008a9d0. -/

theorem Conjectures.Goldbach.FerrNextLogWindowLocate : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    ∀ A : Finset (ZMod N)ˣ,
    ((0 < ∑ η ∈ E, ((∑ a ∈ A, (star (η (a : ZMod N)) - 1)) * T η).re) ↔
    (∃ a ∈ A, (a : ZMod N).val.Prime ∧ (N - (a : ZMod N).val).Prime))) := by
  classical
  intro N inst hn he w F T d E h A
  haveI : Fact (1 < N) := ⟨by omega⟩
  have hd : 0 < d := by
    unfold d
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  have hw (a : (ZMod N)ˣ) : 0 ≤ w a := by
    unfold w
    split
    · rename_i hp
      exact (Real.log_pos (by exact_mod_cast hp.one_lt)).le
    · exact le_rfl
  have row (a : (ZMod N)ˣ) :
      (∑ η ∈ E, ((star (η (a : ZMod N)) - 1) * T η).re) = d^2 * h a :=
    Conjectures.Goldbach.FerrNextLogLocalContrast N hn he a
  have pos (a : (ZMod N)ˣ) :
      0 < d^2 * h a ↔ (a : ZMod N).val.Prime ∧ (N - (a : ZMod N).val).Prime := by
    haveI : NeZero (a : ZMod N) := ⟨a.ne_zero⟩
    have hv : ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val :=
      ZMod.val_neg_of_ne_zero (a : ZMod N)
    unfold h w
    rw [hv]
    split
    · rename_i hp
      split
      · rename_i hq
        exact iff_of_true (mul_pos (pow_pos hd 2)
          (mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
            (Real.log_pos (by exact_mod_cast hq.one_lt)))) ⟨hp, hq⟩
      · rename_i hq
        simp [hq]
    · rename_i hp
      simp [hp]
  simp_rw [Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  simp_rw [row]
  rw [Finset.sum_pos_iff_of_nonneg (fun a _ =>
    mul_nonneg (sq_nonneg d) (mul_nonneg (hw a) (hw (-a))))]
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, (pos a).mp hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, (pos a).mpr hp⟩
