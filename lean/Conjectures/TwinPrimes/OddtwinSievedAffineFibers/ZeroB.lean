import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion

section
/- Use the pointwise Ramanujan divisor majorant from OddTwin.Char3ReflectionEngine.
   The multiple count follows the argument in FruitG1Affine.Horizontal.multiple_mass,
   applied to the injective family U*W. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure

noncomputable section
namespace FruitG1Affine.ZeroB

variable {F : Type} [Field F] [Fintype F]
variable {ψ : AddChar F ℂ} {Q W h Δ : F[X]} {Y H z j : ℕ}

open Conjectures.Goldbach.DswProp26Analytic

omit [Fintype F] in
private lemma drop_units {D A : F[X]} (hh : IsCoprime h (Q*A))
    (hd : IsCoprime Δ Q) (hm : D ∣ Q*A) (ha : D ∣ h*Δ) : D ∣ Δ ∧ D ∣ A := by
  have hD := (hh.of_isCoprime_of_dvd_right hm).symm.dvd_of_dvd_mul_left ha
  exact ⟨hD, (hd.of_isCoprime_of_dvd_left hD).dvd_of_dvd_mul_left hm⟩

omit [Fintype F] in
private lemma div_product {D A : F[X]} (hn : D ≠ 0) (hd : D ∣ A) (B : F[X]) :
    B*A/D = B*(A/D) := by
  apply mul_left_cancel₀ hn
  rw [EuclideanDomain.mul_div_cancel' hn (dvd_mul_of_dvd_right hd B),
    mul_left_comm D B, EuclideanDomain.mul_div_cancel' hn hd]

/-- Specialization of the Selberg identity to the completed cross term. -/
theorem selberg_special (hψ : ψ ≠ 1) (hQ : Q.Monic)
    {A b : F[X]} (hA : A.Monic) (hh : IsCoprime h (Q*A))
    (hd : IsCoprime Δ Q) (hb : b ≠ 0) :
    polyKloostermanSum ψ (Q*A) (h*Δ) b =
      ∑ D ∈ (monicDivisors b).filter (fun D => D ∣ Δ ∧ D ∣ A),
        (Fintype.card F : ℂ)^D.natDegree *
          polyKloostermanSum ψ (Q*(A/D)) (h*(Δ/D)*(b/D)) 1 := by
  rw [FruitG1Affine.Selberg.identity (hQ.mul hA) hψ]
  refine sum_congr ?_ fun D hD => ?_
  · ext D
    rw [mem_filter, mem_monicDivisors_iff (hQ.mul hA).ne_zero,
      mem_filter, mem_monicDivisors_iff hb]
    constructor
    · rintro ⟨⟨hm, hM⟩, ha, hDb⟩
      exact ⟨⟨hm, hDb⟩, drop_units hh hd hM ha⟩
    · rintro ⟨⟨hm, hDb⟩, hΔ, hDA⟩
      exact ⟨⟨hm, dvd_mul_of_dvd_right hDA _⟩, dvd_mul_of_dvd_right hΔ _, hDb⟩
  · obtain ⟨hM, hΔ, hDA⟩ := mem_filter.mp hD
    have hm := ((mem_monicDivisors_iff hb).mp hM).1
    rw [div_product hm.ne_zero hDA Q, div_product hm.ne_zero hΔ h]

lemma zero_term (hψ : ψ ≠ 1) (hQ : Q.Monic) {A : F[X]} (hA : A.Monic)
    (hh : IsCoprime h (Q*A)) (hd : IsCoprime Δ Q) (hne : Δ ≠ 0) :
    ‖polyKloostermanSum ψ (Q*A) (h*Δ) 0‖ ≤
      ∑ D ∈ monicDivisors Δ, if D ∣ A then (Fintype.card F : ℝ)^D.natDegree else 0 := by
  let N : M F (Q*A).natDegree := ⟨Q*A, hQ.mul hA, rfl⟩
  have he : polyKloostermanSum ψ (Q*A) (h*Δ) 0 = ramanujanSum ψ N (h*Δ) := by
    unfold polyKloostermanSum ramanujanSum
    refine sum_congr rfl fun x _ => ?_
    rw [zero_mul, add_zero, mul_comm (h*Δ)]
  rw [he, ← sum_filter]
  refine (norm_ramanujanSum_le_sum_divisors ψ hψ N (h*Δ)).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro D hD
  obtain ⟨hm, ha⟩ := mem_filter.mp hD
  obtain ⟨hDm, hM⟩ := (mem_monicDivisors_iff (hQ.mul hA).ne_zero).mp hm
  obtain ⟨hΔ, hDA⟩ := drop_units hh hd hM ha
  exact mem_filter.mpr ⟨(mem_monicDivisors_iff hne).mpr ⟨hDm, hΔ⟩, hDA⟩

lemma weighted_multiples (S : Finset (M F Y)) (hw : W.Monic) {D : F[X]} (hd : D.Monic) :
    (∑ U ∈ S, if D ∣ U.val*W then (Fintype.card F : ℝ)^D.natDegree else 0) ≤
      (Fintype.card F : ℝ)^(Y + W.natDegree) := by
  let lift : M F Y → M F (Y+W.natDegree) := fun U =>
    ⟨U.val*W, U.2.1.mul hw, by rw [U.2.1.natDegree_mul hw, U.2.2]⟩
  by_cases hle : D.natDegree ≤ Y+W.natDegree
  · have hc : (S.filter fun U => D ∣ U.val*W).card ≤
        ((univ : Finset (M F (Y+W.natDegree))).filter fun N => D ∣ N.val).card := by
      refine card_le_card_of_injOn lift (fun U hU => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hU).2⟩) ?_
      intro U _ V _ he
      exact Subtype.ext (mul_right_cancel₀ hw.ne_zero (congrArg Subtype.val he))
    rw [card_M_dvd_eq hd hle] at hc
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq ?_
    rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hle]
  · have hno (U : M F Y) : ¬ D ∣ U.val*W :=
      fun h => hle ((natDegree_le_of_dvd h (U.2.1.mul hw).ne_zero).trans_eq (lift U).2.2)
    simp only [hno, ite_false, sum_const_zero]
    positivity

/-- Averaging over U pays one copy of the divisor count of the nonzero determinant. -/
theorem zero_average (hψ : ψ ≠ 1) (hQ : Q.Monic) (hw : W.Monic)
    (hd : IsCoprime Δ Q) (hne : Δ ≠ 0) (S : Finset (M F Y))
    (hh : ∀ U ∈ S, IsCoprime h (Q*(U.val*W))) :
    (∑ U ∈ S, ‖polyKloostermanSum ψ (Q*(U.val*W)) (h*Δ) 0‖) ≤
      (Fintype.card F : ℝ)^(Y + W.natDegree) * ((monicDivisors Δ).card : ℝ) := by
  refine (sum_le_sum fun U hU =>
    zero_term hψ hQ (U.2.1.mul hw) (hh U hU) hd hne).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _D ∈ monicDivisors Δ, (Fintype.card F : ℝ)^(Y + W.natDegree) :=
      sum_le_sum fun D hD => weighted_multiples S hw ((mem_monicDivisors_iff hne).mp hD).1
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end FruitG1Affine.ZeroB
end
end

section
/- Use the normalized common divisor of Selberg.Fibers.  The cancellation
   follows Horizontal.Collision and the bijection follows Dispersion.Split. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.ZeroB

variable {F : Type} [Field F] [Fintype F] {D W : F[X]}

omit [Fintype F] in
theorem content_factors (hw : W.Monic) (hd : D.Monic) :
    let D₀ := Selberg.content W D
    let D₁ := D/D₀
    D₀ ∈ monicDivisors W ∧ D₁.Monic ∧ D₀*D₁ = D ∧
      IsCoprime D₁ (W/D₀) ∧ ∀ U : F[X], D ∣ U*W ↔ D₁ ∣ U := by
  intro D₀ D₁
  obtain ⟨hc, hcd, a, b, hbez⟩ := Selberg.content_spec hw D
  have hm : D₀.Monic := ((mem_monicDivisors_iff hw.ne_zero).mp hc).1
  have hmem : D₀ ∈ monicDivisors D := (mem_monicDivisors_iff hd.ne_zero).mpr ⟨hm, hcd⟩
  have hD : D₁.Monic ∧ D₀*D₁ = D := by
    obtain ⟨h₁, he, _⟩ := div_monic_of_mem_monicDivisors hd hmem
    exact ⟨h₁, he⟩
  have hW : D₀*(W/D₀) = W := (div_monic_of_mem_monicDivisors hw hc).2.1
  have hcop : IsCoprime D₁ (W/D₀) := by
    refine ⟨a, b, mul_left_cancel₀ hm.ne_zero ?_⟩
    rw [mul_add, mul_left_comm D₀ a, hD.2, mul_left_comm D₀ b, hW, mul_one]
    exact hbez.symm
  refine ⟨hc, hD.1, hD.2, hcop, fun U => ?_⟩
  calc
    D ∣ U*W ↔ D₀*D₁ ∣ D₀*(W/D₀*U) := by rw [hD.2, ← mul_assoc, hW, mul_comm W U]
    _ ↔ D₁ ∣ U := by
      rw [mul_dvd_mul_iff_left hm.ne_zero]
      exact ⟨hcop.dvd_of_dvd_mul_left, fun hu => dvd_mul_of_dvd_right hu _⟩

private lemma sum_monic_multiples (Y : ℕ) (h W : F[X]) {A : F[X]} (ha : A.Monic)
    (f : F[X] → ℂ) :
    (∑ U ∈ (allU Y h W).filter (fun U => A ∣ U.val), f U.val) =
      if IsCoprime A (h*W) ∧ A.natDegree ≤ Y then
        ∑ V ∈ allU (Y-A.natDegree) h W, f (A*V.val)
      else 0 := by
  by_cases hok : IsCoprime A (h*W) ∧ A.natDegree ≤ Y
  · rw [ite_eq_left hok]
    let lift : M F (Y-A.natDegree) → M F Y := fun V =>
      ⟨A*V.val, ha.mul V.2.1, by rw [ha.natDegree_mul V.2.1, V.2.2, Nat.add_sub_of_le hok.2]⟩
    symm
    refine sum_bij (fun V _ => lift V) ?_ ?_ ?_ ?_
    · intro V hV
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hok.1.mul_left (mem_filter.mp hV).2⟩,
        dvd_mul_right _ _⟩
    · intro V _ T _ he
      exact Subtype.ext (mul_left_cancel₀ ha.ne_zero (congrArg Subtype.val he))
    · intro U hU
      obtain ⟨hu, V, he⟩ := mem_filter.mp hU
      have hv : V.Monic := ha.of_mul_monic_left (by rw [← he]; exact U.2.1)
      have hdeg := U.2.2
      rw [he, ha.natDegree_mul hv] at hdeg
      have hcop := (mem_filter.mp hu).2
      rw [he, IsCoprime.mul_left_iff] at hcop
      exact ⟨⟨V, hv, by omega⟩, mem_filter.mpr ⟨mem_univ _, hcop.2⟩, Subtype.ext he.symm⟩
    · exact fun _ _ => rfl
  · rw [ite_eq_right hok]
    refine sum_eq_zero fun U hU => ?_
    obtain ⟨hu, hd⟩ := mem_filter.mp hU
    exact (hok ⟨(mem_filter.mp hu).2.of_isCoprime_of_dvd_left hd,
      (natDegree_le_of_dvd hd U.2.1.ne_zero).trans_eq U.2.2⟩).elim

theorem sum_allU_quotient (Y : ℕ) (h : F[X]) (hw : W.Monic) (hd : D.Monic)
    (f : F[X] → ℂ) :
    let D₀ := Selberg.content W D
    let D₁ := D/D₀
    (∑ U ∈ (allU Y h W).filter (fun U => D ∣ U.val*W), f (U.val*W/D)) =
      if IsCoprime D₁ (h*W) ∧ D₁.natDegree ≤ Y then
        ∑ V ∈ allU (Y-D₁.natDegree) h W, f (W/D₀*V.val)
      else 0 := by
  intro D₀ D₁
  obtain ⟨hc, h₁, he, _, hiff⟩ := content_factors hw hd
  have hW : D₀*(W/D₀) = W := (div_monic_of_mem_monicDivisors hw hc).2.1
  have hD : D₀*D₁ = D := he
  have hf : (allU Y h W).filter (fun U => D ∣ U.val*W) =
      (allU Y h W).filter (fun U => D₁ ∣ U.val) := by
    ext U
    rw [mem_filter, mem_filter, hiff]
  rw [hf, sum_monic_multiples Y h W (show D₁.Monic from h₁) (fun u => f (u*W/D))]
  split
  · refine sum_congr rfl fun V _ => congrArg f ?_
    have heq : D₁*V.val*W = D*(W/D₀*V.val) := by
      calc
        _ = D₁*V.val*(D₀*(W/D₀)) := by rw [hW]
        _ = D₀*D₁*(W/D₀*V.val) := by ring
        _ = _ := by rw [hD]
    apply mul_left_cancel₀ hd.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hd.ne_zero ⟨_, heq⟩]
    exact heq
  · rfl

theorem sum_allU_kl (ψ : AddChar F ℂ) (Y : ℕ) (h Q Δ b : F[X])
    (hw : W.Monic) (hd : D.Monic) :
    let D₀ := Selberg.content W D
    let D₁ := D/D₀
    (∑ U ∈ (allU Y h W).filter (fun U => D ∣ U.val*W),
      polyKloostermanSum ψ (Q*(U.val*W/D)) (h*(Δ/D)*(b/D)) 1) =
      if IsCoprime D₁ (h*W) ∧ D₁.natDegree ≤ Y then
        ∑ V ∈ allU (Y-D₁.natDegree) h W,
          polyKloostermanSum ψ (Q*(W/D₀)*V.val) (h*(Δ/D)*(b/D)) 1
      else 0 := by
  simpa only [mul_assoc] using
    sum_allU_quotient Y h hw hd (fun A => polyKloostermanSum ψ (Q*A) (h*(Δ/D)*(b/D)) 1)

end FruitG1Affine.ZeroB
end
end
