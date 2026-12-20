import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.CurveDedekind
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerHeight
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.TwoDescentSelmer
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Linarith

/-!
# Full Two-Descent and Rank <= 1 Bridge for the Jacobian of `FCurve`

Combines the 2-Selmer coset bound (`TwoDescentSelmer.classGroup_mod_sq_four`),
the Kummer surface height descent and abstract rank-<=1 theorem (`KummerHeight`),
and the localization transfer from `FCurve` to `fCurve` (`CurveDedekind.rankLeOneOnFZ_of_rank_Fu`)
to prove `rankLeOneOnFZ_of_A_inf`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

private abbrev CG := ClassGroup (CoordRing FCurve)
private abbrev CGA := Additive CG

private noncomputable def repMumford (x : CG) : Mumford FCurve :=
  (exists_mumford_classGroup x).choose

private lemma repMumford_spec (x : CG) :
    ClassGroup.mk0 ⟨(repMumford x).toIdeal,
      mem_nonZeroDivisors_of_ne_zero (repMumford x).toIdeal_ne_bot⟩ = x :=
  (exists_mumford_classGroup x).choose_spec.symm

private lemma repMumford_injective : Function.Injective repMumford := by
  intro x y hxy
  rw [← repMumford_spec x, ← repMumford_spec y]
  exact congrArg (fun m : Mumford FCurve =>
    ClassGroup.mk0 ⟨m.toIdeal, mem_nonZeroDivisors_of_ne_zero m.toIdeal_ne_bot⟩) hxy

private lemma T_u_toIdeal_eq : T_u_mumford.toIdeal = T_ideal := by
  simp [T_u_mumford, Mumford.toIdeal, T_ideal, pointIdeal]

private lemma P2_u_toIdeal_eq : P2_u_mumford.toIdeal = P2_ideal := by
  simp [P2_u_mumford, Mumford.toIdeal, P2_ideal, pointIdeal]

private lemma mP2_u_toIdeal_eq : mP2_u_mumford.toIdeal = negP2_ideal := by
  simp [mP2_u_mumford, Mumford.toIdeal, negP2_ideal, pointIdeal]

private lemma mk0_top_eq_one :
    ClassGroup.mk0 ⟨(⊤ : Ideal (CoordRing FCurve)),
      mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ = 1 := by
  have h1 : (⟨(⊤ : Ideal (CoordRing FCurve)),
      mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ :
      nonZeroDivisors (Ideal (CoordRing FCurve))) = 1 :=
    Subtype.ext Ideal.one_eq_top.symm
  rw [h1, map_one]

private lemma clsP2_inv_eq :
    clsP2⁻¹ = ClassGroup.mk0 ⟨negP2_ideal,
      mem_nonZeroDivisors_of_ne_zero (by rw [← mP2_u_toIdeal_eq]; exact mP2_u_mumford.toIdeal_ne_bot)⟩ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  have h1 : P2_u_mumford.toIdeal * mP2_u_mumford.toIdeal ≠ ⊥ :=
    mul_ne_zero P2_u_mumford.toIdeal_ne_bot mP2_u_mumford.toIdeal_ne_bot
  have hmk : ClassGroup.mk0 ⟨P2_u_mumford.toIdeal * mP2_u_mumford.toIdeal,
      mem_nonZeroDivisors_of_ne_zero h1⟩ =
      clsP2 * ClassGroup.mk0 ⟨negP2_ideal,
        mem_nonZeroDivisors_of_ne_zero (by rw [← mP2_u_toIdeal_eq]; exact mP2_u_mumford.toIdeal_ne_bot)⟩ := by
    rw [clsP2, ← map_mul]
    exact congrArg ClassGroup.mk0 (Subtype.ext (by
      show P2_u_mumford.toIdeal * mP2_u_mumford.toIdeal = P2_u_mumford.toIdeal * negP2_ideal
      rw [mP2_u_toIdeal_eq]))
  rw [mul_comm, ← hmk, ← mk0_top_eq_one]
  exact (idealEquiv_iff_classGroup_eq h1 top_ne_bot).mp P2_u_mul_mP2_u_equiv_top

private lemma idealEquiv_of_classGroup_mul {I J : Ideal (CoordRing FCurve)}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (y : CG)
    (heq : ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ *
      ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩ = y) :
    IdealEquiv (I * J) (repMumford y).toIdeal := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  apply (idealEquiv_iff_classGroup_eq hIJ (repMumford y).toIdeal_ne_bot).mpr
  rw [repMumford_spec y, ← heq, ← map_mul]
  rfl

private lemma idealEquiv_of_classGroup_sq (x : CG) :
    IdealEquiv ((repMumford x).toIdeal ^ 2) (repMumford (x ^ 2)).toIdeal := by
  have hsq : (repMumford x).toIdeal ^ 2 ≠ ⊥ := pow_ne_zero 2 (repMumford x).toIdeal_ne_bot
  apply (idealEquiv_iff_classGroup_eq hsq (repMumford (x ^ 2)).toIdeal_ne_bot).mpr
  rw [repMumford_spec (x ^ 2)]
  calc ClassGroup.mk0 ⟨(repMumford x).toIdeal ^ 2, mem_nonZeroDivisors_of_ne_zero hsq⟩
      = (ClassGroup.mk0 ⟨(repMumford x).toIdeal,
          mem_nonZeroDivisors_of_ne_zero (repMumford x).toIdeal_ne_bot⟩) ^ 2 := by
        rw [← map_pow]; rfl
    _ = x ^ 2 := by rw [repMumford_spec x]

private noncomputable def cgHeight (x : CGA) : ℝ :=
  mumfordHeight (repMumford (Additive.toMul x))

private lemma cgHeight_nonneg (x : CGA) : 0 ≤ cgHeight x :=
  mumfordHeight_nonneg _

private lemma cgHeight_fin (B : ℝ) : Set.Finite {x : CGA | cgHeight x ≤ B} := by
  have hinj : Function.Injective (fun x : CGA => repMumford (Additive.toMul x)) :=
    repMumford_injective.comp Additive.toMul.injective
  exact (finite_mumford_of_height_le B).preimage hinj.injOn

private lemma cgHeight_double :
    ∃ C₂ : ℝ, ∀ x : CGA, 4 * cgHeight x - C₂ ≤ cgHeight (2 • x) := by
  obtain ⟨C₂, hC₂⟩ := mumfordHeight_double_ge
  refine ⟨C₂, fun x => ?_⟩
  have h2 : Additive.toMul (2 • x) = (Additive.toMul x) ^ 2 := by
    rw [two_nsmul, toMul_add, sq]
  change 4 * mumfordHeight (repMumford (Additive.toMul x)) - C₂ ≤
    mumfordHeight (repMumford (Additive.toMul (2 • x)))
  rw [h2]
  exact hC₂ (repMumford (Additive.toMul x)) (repMumford ((Additive.toMul x) ^ 2))
    (idealEquiv_of_classGroup_sq (Additive.toMul x))

private lemma clsT_inv_eq : clsT⁻¹ = clsT :=
  (eq_inv_of_mul_eq_one_left (by rw [← sq clsT]; exact clsT_sq)).symm

private lemma cgHeight_sub_T :
    ∃ C_T : ℝ, ∀ x : CGA,
      cgHeight (x - Additive.ofMul clsT) ≤ 2 * cgHeight x + C_T := by
  obtain ⟨C_T, hC_T⟩ := mumfordHeight_add_T_le
  refine ⟨C_T, fun x => ?_⟩
  have hmul : Additive.toMul (x - Additive.ofMul clsT) = Additive.toMul x * clsT := by
    rw [sub_eq_add_neg, toMul_add, toMul_neg, toMul_ofMul, clsT_inv_eq]
  have hT_ne : T_ideal ≠ ⊥ := by rw [← T_u_toIdeal_eq]; exact T_u_mumford.toIdeal_ne_bot
  have hclsT : ClassGroup.mk0 ⟨T_ideal, mem_nonZeroDivisors_of_ne_zero hT_ne⟩ = clsT := by
    rw [clsT]; exact congrArg ClassGroup.mk0 (Subtype.ext T_u_toIdeal_eq.symm)
  have heq : IdealEquiv ((repMumford (Additive.toMul x)).toIdeal * T_ideal)
      (repMumford (Additive.toMul x * clsT)).toIdeal :=
    idealEquiv_of_classGroup_mul (repMumford (Additive.toMul x)).toIdeal_ne_bot hT_ne
      (Additive.toMul x * clsT) (by rw [repMumford_spec, hclsT])
  have hle := hC_T _ _ heq
  have hnn : 0 ≤ mumfordHeight (repMumford (Additive.toMul x)) := mumfordHeight_nonneg _
  change mumfordHeight (repMumford (Additive.toMul (x - Additive.ofMul clsT))) ≤
    2 * mumfordHeight (repMumford (Additive.toMul x)) + C_T
  rw [hmul]
  linarith

private lemma cgHeight_sub_P2 :
    ∃ C_P2 : ℝ, ∀ x : CGA,
      cgHeight (x - Additive.ofMul clsP2) ≤ 2 * cgHeight x + C_P2 := by
  obtain ⟨C_P2, hC_P2⟩ := mumfordHeight_sub_P2_single_le
  refine ⟨C_P2, fun x => ?_⟩
  have hP2_ne : P2_ideal ≠ ⊥ := by rw [← P2_u_toIdeal_eq]; exact P2_u_mumford.toIdeal_ne_bot
  have hMP2_ne : negP2_ideal ≠ ⊥ := by rw [← mP2_u_toIdeal_eq]; exact mP2_u_mumford.toIdeal_ne_bot
  have hclsP2 : ClassGroup.mk0 ⟨P2_ideal, mem_nonZeroDivisors_of_ne_zero hP2_ne⟩ = clsP2 := by
    rw [clsP2]; exact congrArg ClassGroup.mk0 (Subtype.ext P2_u_toIdeal_eq.symm)
  have hp : IdealEquiv ((repMumford (Additive.toMul x)).toIdeal * P2_ideal)
      (repMumford (Additive.toMul x * clsP2)).toIdeal :=
    idealEquiv_of_classGroup_mul (repMumford (Additive.toMul x)).toIdeal_ne_bot hP2_ne
      (Additive.toMul x * clsP2) (by rw [repMumford_spec, hclsP2])
  have hm : IdealEquiv ((repMumford (Additive.toMul x)).toIdeal * negP2_ideal)
      (repMumford (Additive.toMul x * clsP2⁻¹)).toIdeal :=
    idealEquiv_of_classGroup_mul (repMumford (Additive.toMul x)).toIdeal_ne_bot hMP2_ne
      (Additive.toMul x * clsP2⁻¹) (by rw [repMumford_spec, ← clsP2_inv_eq])
  have hmul : Additive.toMul (x - Additive.ofMul clsP2) = Additive.toMul x * clsP2⁻¹ := by
    rw [sub_eq_add_neg, toMul_add, toMul_neg, toMul_ofMul]
  change mumfordHeight (repMumford (Additive.toMul (x - Additive.ofMul clsP2))) ≤ _
  rw [hmul]
  exact hC_P2 _ _ _ hp hm

private lemma cgHeight_sub_TP2 :
    ∃ C_TP2 : ℝ, ∀ x : CGA,
      cgHeight (x - Additive.ofMul (clsT * clsP2)) ≤ 2 * cgHeight x + C_TP2 := by
  obtain ⟨C_P2T, hC_P2T⟩ := mumfordHeight_sub_P2T_le
  refine ⟨C_P2T, fun x => ?_⟩
  have hT_ne : T_ideal ≠ ⊥ := by rw [← T_u_toIdeal_eq]; exact T_u_mumford.toIdeal_ne_bot
  have hP2_ne : P2_ideal ≠ ⊥ := by rw [← P2_u_toIdeal_eq]; exact P2_u_mumford.toIdeal_ne_bot
  have hMP2_ne : negP2_ideal ≠ ⊥ := by rw [← mP2_u_toIdeal_eq]; exact mP2_u_mumford.toIdeal_ne_bot
  have hclsT : ClassGroup.mk0 ⟨T_ideal, mem_nonZeroDivisors_of_ne_zero hT_ne⟩ = clsT := by
    rw [clsT]; exact congrArg ClassGroup.mk0 (Subtype.ext T_u_toIdeal_eq.symm)
  have hclsP2 : ClassGroup.mk0 ⟨P2_ideal, mem_nonZeroDivisors_of_ne_zero hP2_ne⟩ = clsP2 := by
    rw [clsP2]; exact congrArg ClassGroup.mk0 (Subtype.ext P2_u_toIdeal_eq.symm)
  have hp : IdealEquiv ((repMumford (Additive.toMul x)).toIdeal * P2_ideal)
      (repMumford (Additive.toMul x * clsP2)).toIdeal :=
    idealEquiv_of_classGroup_mul (repMumford (Additive.toMul x)).toIdeal_ne_bot hP2_ne
      (Additive.toMul x * clsP2) (by rw [repMumford_spec, hclsP2])
  have hm : IdealEquiv ((repMumford (Additive.toMul x)).toIdeal * negP2_ideal)
      (repMumford (Additive.toMul x * clsP2⁻¹)).toIdeal :=
    idealEquiv_of_classGroup_mul (repMumford (Additive.toMul x)).toIdeal_ne_bot hMP2_ne
      (Additive.toMul x * clsP2⁻¹) (by rw [repMumford_spec, ← clsP2_inv_eq])
  have hmul : Additive.toMul (x - Additive.ofMul (clsT * clsP2)) =
      Additive.toMul x * (clsP2⁻¹ * clsT) := by
    rw [sub_eq_add_neg, toMul_add, toMul_neg, toMul_ofMul, mul_inv_rev, clsT_inv_eq]
  have hMP2T_ne : negP2_ideal * T_ideal ≠ ⊥ := mul_ne_zero hMP2_ne hT_ne
  have hclsMP2T : ClassGroup.mk0 ⟨negP2_ideal * T_ideal,
      mem_nonZeroDivisors_of_ne_zero hMP2T_ne⟩ = clsP2⁻¹ * clsT := by
    rw [clsP2_inv_eq, ← hclsT, ← map_mul]
    rfl
  have hres : IdealEquiv ((repMumford (Additive.toMul x)).toIdeal * (negP2_ideal * T_ideal))
      (repMumford (Additive.toMul x * (clsP2⁻¹ * clsT))).toIdeal :=
    idealEquiv_of_classGroup_mul (repMumford (Additive.toMul x)).toIdeal_ne_bot hMP2T_ne
      (Additive.toMul x * (clsP2⁻¹ * clsT)) (by rw [repMumford_spec, hclsMP2T])
  change mumfordHeight (repMumford (Additive.toMul (x - Additive.ofMul (clsT * clsP2)))) ≤ _
  rw [hmul]
  exact hC_P2T _ _ _ _ hp hm hres

/-- Every pair of elements in `ClassGroup (CoordRing FCurve)` satisfies a nontrivial
    `ℤ`-linear relation (i.e., `rank J(ℚ) ≤ 1`). -/
theorem classGroup_FCurve_rank_le_one :
    ∀ a b : ClassGroup (CoordRing FCurve),
      ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a ^ m * b ^ n = 1 := by
  classical
  let q0 : CGA := 0
  let qT : CGA := Additive.ofMul clsT
  let qP : CGA := Additive.ofMul clsP2
  let qTP : CGA := Additive.ofMul (clsT * clsP2)
  let reps : Finset CGA := {q0, qT, qP, qTP}
  have hcard : reps.card ≤ 4 := by
    calc reps.card ≤ ({qT, qP, qTP} : Finset CGA).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({qP, qTP} : Finset CGA).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ((({qTP} : Finset CGA).card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hreps : ∀ x : CGA, ∃ q ∈ reps, ∃ y : CGA, x = q + 2 • y := by
    intro x
    obtain ⟨y, hy⟩ := classGroup_mod_sq_four (Additive.toMul x)
    rcases hy with h | h | h | h
    · refine ⟨q0, by simp [reps], Additive.ofMul y, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_add, two_nsmul, toMul_add, toMul_ofMul]
      simpa [q0, sq] using h
    · refine ⟨qT, by simp [reps], Additive.ofMul y, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_add, two_nsmul, toMul_add, toMul_ofMul]
      simpa [qT, sq] using h
    · refine ⟨qP, by simp [reps], Additive.ofMul y, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_add, two_nsmul, toMul_add, toMul_ofMul]
      simpa [qP, sq] using h
    · refine ⟨qTP, by simp [reps], Additive.ofMul y, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_add, two_nsmul, toMul_add, toMul_ofMul]
      simpa [qTP, sq] using h
  have hsub : ∀ q ∈ reps, ∃ Cq : ℝ, ∀ x : CGA, cgHeight (x - q) ≤ 2 * cgHeight x + Cq := by
    intro q hq
    simp only [reps, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨0, fun x => ?_⟩
      have hnn := cgHeight_nonneg x
      simp only [q0, sub_zero]
      linarith
    · exact cgHeight_sub_T
    · exact cgHeight_sub_P2
    · exact cgHeight_sub_TP2
  have hfg : AddGroup.FG CGA :=
    addGroup_fg_of_height_descent cgHeight reps hreps cgHeight_nonneg cgHeight_fin
      cgHeight_double hsub
  have htors : ∃ t : CGA, t ≠ 0 ∧ 2 • t = 0 := by
    refine ⟨qT, ?_, ?_⟩
    · intro h0
      exact clsT_ne_one (Additive.ofMul.injective h0)
    · apply Additive.toMul.injective
      rw [two_nsmul, toMul_add, toMul_ofMul, toMul_zero, ← sq]
      exact clsT_sq
  have hdep := rank_le_one_of_fg_and_two_quot hfg reps hcard hreps htors
  intro a b
  obtain ⟨m, n, hmn, hrel⟩ := hdep (Additive.ofMul a) (Additive.ofMul b)
  refine ⟨m, n, hmn, ?_⟩
  have hmul := congrArg Additive.toMul hrel
  simpa only [toMul_add, toMul_zsmul, toMul_ofMul, toMul_zero] using hmul

/-- Main Wave-2 bridge theorem: infinite order of `A_z_ideal` implies `RankLeOneOnFZ`. -/
theorem rankLeOneOnFZ_of_A_inf
    (hA_inf : ∀ k : ℕ, 0 < k → ¬ IdealEquiv (A_z_ideal ^ k) ⊤) :
    RankLeOneOnFZ :=
  rankLeOneOnFZ_of_rank_Fu classGroup_FCurve_rank_le_one hA_inf

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
