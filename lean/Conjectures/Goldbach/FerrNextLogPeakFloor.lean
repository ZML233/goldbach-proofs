import Mathlib
import Conjectures.Goldbach.FerrNextLogLocalContrast
import Conjectures.Goldbach.CharactersOddCard

/- Source: FerrNextLogLocalContrast, goldbach-proofs 8a008a9d0. -/

theorem Conjectures.Goldbach.FerrNextLogPeakFloor : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    ∀ a : (ZMod N)ˣ, 0 < h a →
    ∃ η ∈ E, d * h a ≤ ‖T η‖) := by
  classical
  intro N inst hn he w F T d E h a ha
  have hd : 0 < d := by
    unfold d
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
  have hO : 2 * O.card = N.totient :=
    Conjectures.Goldbach.CharactersOddCard N (by omega)
  have dis : Disjoint E O := by
    refine Finset.disjoint_left.mpr ?_
    intro χ hx hy
    have hbad : (1 : ℂ) = -1 :=
      (Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hy).2
    norm_num at hbad
  have sub : E ∪ O ⊂ (Finset.univ : Finset (DirichletCharacter ℂ N)) := by
    refine ⟨Finset.subset_univ _, fun hsub => ?_⟩
    rcases Finset.mem_union.mp (hsub (Finset.mem_univ 1)) with h₁ | h₁
    · exact (Finset.mem_filter.mp h₁).2.1 rfl
    · have hu : (1 : DirichletCharacter ℂ N) (-1) = 1 :=
        MulChar.one_apply (isUnit_one.neg)
      have hb := (Finset.mem_filter.mp h₁).2
      rw [hu] at hb
      norm_num at hb
  have hc : 2 * (E.card : ℝ) < d := by
    have hc := Finset.card_lt_card sub
    rw [Finset.card_union_of_disjoint dis, Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hc
    have hlt : 2 * E.card < N.totient := by omega
    unfold d
    exact_mod_cast hlt
  have hi : (∑ η ∈ E, ((star (η (a : ZMod N)) - 1) * T η).re) = d^2 * h a :=
    Conjectures.Goldbach.FerrNextLogLocalContrast N hn he a
  by_contra! hall
  have upper : d^2 * h a ≤ ∑ _η ∈ E, 2 * (d * h a) := by
    rw [← hi]
    refine Finset.sum_le_sum fun η hη => ?_
    have hw : ‖star (η (a : ZMod N)) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_star, DirichletCharacter.unit_norm_eq_one, norm_one]
      norm_num
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hw (hall η hη).le (norm_nonneg _) (by norm_num)
  rw [Finset.sum_const, nsmul_eq_mul] at upper
  have strict := mul_lt_mul_of_pos_right hc (mul_pos hd ha)
  linarith only [upper, strict]
