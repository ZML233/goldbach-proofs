import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicAdd
import Mathlib.RingTheory.EuclideanDomain

/-!
# Coordinate Ring Ideals, Rational Chart `U`, and the Chabauty Differential

This module connects the 3-adic abelian logarithms on Chart `U` to ideal-class equivalence
in `CoordRing fCurve`:
- proves `IsDomain (CoordRing fCurve)` and develops `IdealEquiv` and Mumford ideal arithmetic;
- proves `IdealEquiv_mumford_eq`: uniqueness of reduced degree-2 Mumford representatives;
- defines the rational Chart `U` (`ChartUQ`), its Cantor addition `addUQ`, and proves
  `(addUQ p q).toChartU = addU p.toChartU q.toChartU` and
  `IdealEquiv (p.toIdeal * q.toIdeal) (E0_z_ideal * (addUQ p q).toIdeal)`;
- certifies `IdealEquiv (A_z_ideal ^ 11 * E0_z_ideal) p11A.toIdeal` via 6 binary Cantor steps;
- computes `log0 p11A.toChartU` and `log1 p11A.toChartU` modulo 27, constructs `aChab : ℤ_[3]`
  with `toZModPow 2 aChab = 3` and `logOmega p11A.toChartU = 0`;
- proves `A_z_infinite_order` (unconditionally) and `logOmega_eq_of_idealEquiv_mul` (from
  `RankLeOneOnFZ`).
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

/-! ### Section 1: `IsDomain (CoordRing fCurve)` and `IdealEquiv` API -/

lemma fCurve_eq_fCurvePoly : fCurve = fCurvePoly ℚ := rfl

lemma coeff_fCurve_five : fCurve.coeff 5 = -16 := by
  simp [fCurve, Polynomial.coeff_X_pow, Polynomial.coeff_X]

lemma coeff_fCurve_gt_five {n : ℕ} (hn : 5 < n) : fCurve.coeff n = 0 := by
  have h5 : n ≠ 5 := by omega
  have h4 : n ≠ 4 := by omega
  have h3 : n ≠ 3 := by omega
  have h2 : n ≠ 2 := by omega
  have h1 : 1 ≠ n := by omega
  simp [fCurve, Polynomial.coeff_X_pow, Polynomial.coeff_X, h5, h4, h3, h2, h1]

lemma natDegree_fCurve : fCurve.natDegree = 5 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact coeff_fCurve_gt_five hn
  · rw [coeff_fCurve_five]; norm_num

lemma fCurve_ne_zero : fCurve ≠ 0 := fun h => by
  have := congrArg (fun p => p.coeff 5) h
  rw [coeff_fCurve_five, Polynomial.coeff_zero] at this
  norm_num at this

lemma ta_normPoly_eq_zero_iff (x : CoordRing fCurve) :
    CoordRing.normPoly x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre_eq : x.re ^ 2 = x.im ^ 2 * fCurve := sub_eq_zero.mp h
    have him : x.im = 0 := by
      by_contra hne
      have him2 : x.im ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hre : x.re ≠ 0 := by
        intro hr0
        rw [hr0, zero_pow (by decide : 2 ≠ 0)] at hre_eq
        exact mul_ne_zero him2 fCurve_ne_zero hre_eq.symm
      have hdL : (x.re ^ 2).natDegree = 2 * x.re.natDegree := by
        rw [sq, Polynomial.natDegree_mul hre hre]; omega
      have hdR : (x.im ^ 2 * fCurve).natDegree = 2 * x.im.natDegree + 5 := by
        rw [Polynomial.natDegree_mul him2 fCurve_ne_zero, sq,
          Polynomial.natDegree_mul hne hne, natDegree_fCurve]
        omega
      have hd := congrArg Polynomial.natDegree hre_eq
      rw [hdL, hdR] at hd
      omega
    rw [him, zero_pow (by decide : 2 ≠ 0), zero_mul] at hre_eq
    have hre : x.re = 0 := mul_self_eq_zero.mp (by simpa [sq] using hre_eq)
    exact CoordRing.ext hre him
  · intro h
    rw [h]
    simp [CoordRing.normPoly]

noncomputable instance ta_instIsDomainCoordRingfCurve : IsDomain (CoordRing fCurve) := by
  have : NoZeroDivisors (CoordRing fCurve) := ⟨fun {x y} hxy => by
    have h : CoordRing.normPoly x * CoordRing.normPoly y = 0 := by
      rw [← CoordRing.normPoly_mul, hxy, (ta_normPoly_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp h with hx | hy
    · exact Or.inl ((ta_normPoly_eq_zero_iff x).mp hx)
    · exact Or.inr ((ta_normPoly_eq_zero_iff y).mp hy)⟩
  exact NoZeroDivisors.to_isDomain _

lemma ofPoly_injective : Function.Injective (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) := by
  intro P Q h
  exact congrArg CoordRing.re h

lemma ofPoly_ne_zero {P : Polynomial ℚ} (hP : P ≠ 0) :
    (CoordRing.ofPoly P : CoordRing fCurve) ≠ 0 := fun h =>
  hP (ofPoly_injective (by simpa using h))

lemma genW_sub_ofPoly_ne_zero (A : Polynomial ℚ) :
    (CoordRing.genW - CoordRing.ofPoly A : CoordRing fCurve) ≠ 0 := fun h => by
  have hi := congrArg CoordRing.im h
  simp [CoordRing.genW, CoordRing.ofPoly] at hi

lemma ta_conj_ne_zero {a : CoordRing fCurve} (ha : a ≠ 0) : CoordRing.conj a ≠ 0 := fun h => by
  apply ha
  apply CoordRing.ext
  · simpa [CoordRing.conj] using congrArg CoordRing.re h
  · have hi := congrArg CoordRing.im h
    simp [CoordRing.conj] at hi
    exact hi

lemma ta_idealEquiv_refl (I : Ideal (CoordRing fCurve)) : IdealEquiv I I :=
  ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩

lemma ta_idealEquiv_symm {I J : Ideal (CoordRing fCurve)} (h : IdealEquiv I J) : IdealEquiv J I := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨b, a, hb, ha, hab.symm⟩

lemma ta_idealEquiv_trans {I J K : Ideal (CoordRing fCurve)}
    (h1 : IdealEquiv I J) (h2 : IdealEquiv J K) : IdealEquiv I K := by
  obtain ⟨a, b, ha, hb, hab⟩ := h1
  obtain ⟨c, d, hc, hd, hcd⟩ := h2
  refine ⟨c * a, b * d, mul_ne_zero hc ha, mul_ne_zero hb hd, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc, hab, ← mul_assoc, mul_comm (Ideal.span {c}), mul_assoc, hcd, ← mul_assoc]

lemma ta_idealEquiv_mul {I₁ J₁ I₂ J₂ : Ideal (CoordRing fCurve)}
    (h1 : IdealEquiv I₁ J₁) (h2 : IdealEquiv I₂ J₂) : IdealEquiv (I₁ * I₂) (J₁ * J₂) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h1
  obtain ⟨c, d, hc, hd, hcd⟩ := h2
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
  calc Ideal.span {a} * Ideal.span {c} * (I₁ * I₂)
      = (Ideal.span {a} * I₁) * (Ideal.span {c} * I₂) := by ring
    _ = (Ideal.span {b} * J₁) * (Ideal.span {d} * J₂) := by rw [hab, hcd]
    _ = Ideal.span {b} * Ideal.span {d} * (J₁ * J₂) := by ring

lemma idealEquiv_pow {I J : Ideal (CoordRing fCurve)} (h : IdealEquiv I J) (n : ℕ) :
    IdealEquiv (I ^ n) (J ^ n) := by
  induction n with
  | zero => simp [ta_idealEquiv_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ta_idealEquiv_mul ih h

lemma idealEquiv_principal_mul_left {a : CoordRing fCurve} (ha : a ≠ 0)
    (I : Ideal (CoordRing fCurve)) :
    IdealEquiv (Ideal.span {a} * I) I :=
  ⟨1, a, one_ne_zero, ha, by simp⟩

lemma idealEquiv_cancel_mul_of_inv {K K' I J : Ideal (CoordRing fCurve)}
    {c : CoordRing fCurve} (hc : c ≠ 0) (hK : K * K' = Ideal.span {c})
    (h : IdealEquiv (K * I) (K * J)) : IdealEquiv I J := by
  have h1 := ta_idealEquiv_mul (ta_idealEquiv_refl K') h
  have hL : K' * (K * I) = Ideal.span {c} * I := by rw [← mul_assoc, mul_comm K' K, hK]
  have hR : K' * (K * J) = Ideal.span {c} * J := by rw [← mul_assoc, mul_comm K' K, hK]
  rw [hL, hR] at h1
  exact ta_idealEquiv_trans (ta_idealEquiv_symm (idealEquiv_principal_mul_left hc I))
    (ta_idealEquiv_trans h1 (idealEquiv_principal_mul_left hc J))

lemma span_singleton_mul_cancel {c : CoordRing fCurve} (hc : c ≠ 0)
    {I J : Ideal (CoordRing fCurve)}
    (h : Ideal.span {c} * I = Ideal.span {c} * J) : I = J := by
  have hmem : ∀ (K : Ideal (CoordRing fCurve)) (x : CoordRing fCurve),
      x ∈ Ideal.span {c} * K → ∃ y ∈ K, x = c * y := by
    intro K x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨q, rfl⟩ := hr
      exact ⟨q * s, K.mul_mem_left q hs, by ring⟩
    · intro x₁ x₂ ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩
      exact ⟨y₁ + y₂, K.add_mem hy₁ hy₂, by rw [hx₁, hx₂]; ring⟩
  apply le_antisymm
  · intro x hx
    have hcx : c * x ∈ Ideal.span {c} * J := by
      rw [← h]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hx
    obtain ⟨y, hy, hxy⟩ := hmem J (c * x) hcx
    have : x = y := mul_left_cancel₀ hc hxy
    rwa [this]
  · intro x hx
    have hcx : c * x ∈ Ideal.span {c} * I := by
      rw [h]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hx
    obtain ⟨y, hy, hxy⟩ := hmem I (c * x) hcx
    have : x = y := mul_left_cancel₀ hc hxy
    rwa [this]

/-! ### Section 2: Mumford Ideal Arithmetic and Uniqueness `IdealEquiv_mumford_eq` -/

/-- Concrete Mumford ideal `⟨ofPoly U, genW - ofPoly V⟩` in `CoordRing fCurve`. -/
noncomputable def mumfordIdeal (U V : Polynomial ℚ) : Ideal (CoordRing fCurve) :=
  Ideal.span {CoordRing.ofPoly U, CoordRing.genW - CoordRing.ofPoly V}

lemma pointIdeal_eq_mumfordIdeal (x₀ y₀ : ℚ) :
    (pointIdeal x₀ y₀ : Ideal (CoordRing fCurve)) =
      mumfordIdeal (Polynomial.X - Polynomial.C x₀) (Polynomial.C y₀) := rfl

lemma mumfordIdeal_ne_bot {U V : Polynomial ℚ} (hU : U ≠ 0) :
    mumfordIdeal U V ≠ ⊥ := by
  intro h
  have hmem : CoordRing.ofPoly U ∈ (⊥ : Ideal (CoordRing fCurve)) := by
    rw [← h]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_bot] at hmem
  exact ofPoly_ne_zero hU hmem

lemma mumfordIdeal_congr_V {U V₁ V₂ : Polynomial ℚ} (h : U ∣ V₁ - V₂) :
    mumfordIdeal U V₁ = mumfordIdeal U V₂ := by
  obtain ⟨K, hK⟩ := h
  have hsub : (CoordRing.genW - CoordRing.ofPoly V₂ : CoordRing fCurve) -
      (CoordRing.genW - CoordRing.ofPoly V₁) =
      CoordRing.ofPoly U * CoordRing.ofPoly K := by
    rw [← map_mul, ← hK, map_sub]; ring
  apply le_antisymm
  · rw [mumfordIdeal, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx]
      have heq : (CoordRing.genW - CoordRing.ofPoly V₁ : CoordRing fCurve) =
          (CoordRing.genW - CoordRing.ofPoly V₂) - CoordRing.ofPoly U * CoordRing.ofPoly K := by
        linear_combination -hsub
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [mumfordIdeal, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx]
      have heq : (CoordRing.genW - CoordRing.ofPoly V₂ : CoordRing fCurve) =
          (CoordRing.genW - CoordRing.ofPoly V₁) + CoordRing.ofPoly U * CoordRing.ofPoly K := by
        linear_combination hsub
      rw [heq]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

lemma mumfordIdeal_map_conj (U V : Polynomial ℚ) :
    (mumfordIdeal U V).map CoordRing.conj = mumfordIdeal U (-V) := by
  rw [mumfordIdeal, Ideal.map_span]
  have h1 : CoordRing.conj (CoordRing.ofPoly U : CoordRing fCurve) = CoordRing.ofPoly U := by
    apply CoordRing.ext <;> simp [CoordRing.conj, CoordRing.ofPoly]
  have h2 : CoordRing.conj (CoordRing.genW - CoordRing.ofPoly V : CoordRing fCurve) =
      -(CoordRing.genW - CoordRing.ofPoly (-V)) := by
    apply CoordRing.ext <;> simp [CoordRing.conj, CoordRing.genW, CoordRing.ofPoly]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨y, hy, rfl⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · rw [h1]; exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hy, h2]
      exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · rw [mumfordIdeal, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span ⟨CoordRing.ofPoly U, by simp, h1⟩
    · rw [Set.mem_singleton_iff.mp hx]
      have hneg : CoordRing.genW - CoordRing.ofPoly (-V) =
          -CoordRing.conj (CoordRing.genW - CoordRing.ofPoly V : CoordRing fCurve) := by
        rw [h2, neg_neg]
      rw [hneg]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨CoordRing.genW - CoordRing.ofPoly V, by simp, rfl⟩)

/-- Membership invariant: every `x ∈ mumfordIdeal U V` satisfies `U ∣ x.re + x.im * V`. -/
lemma mumfordIdeal_dvd_re_add_im_mul {U V : Polynomial ℚ} (hdvd : U ∣ fCurve - V ^ 2)
    {x : CoordRing fCurve} (hx : x ∈ mumfordIdeal U V) :
    U ∣ x.re + x.im * V := by
  let S : Ideal (CoordRing fCurve) :=
    { carrier := {y | U ∣ y.re + y.im * V}, add_mem' := fun {a b} ha hb => by
        change U ∣ (a.re + b.re) + (a.im + b.im) * V
        rw [show (a.re + b.re) + (a.im + b.im) * V = (a.re + a.im * V) + (b.re + b.im * V) by ring]
        exact dvd_add ha hb
      zero_mem' := by change U ∣ 0 + 0 * V; simp
      smul_mem' := fun z {y} hy => by
        change U ∣ (z.re * y.re + z.im * y.im * fCurve) + (z.re * y.im + z.im * y.re) * V
        have hdecomp : (z.re * y.re + z.im * y.im * fCurve) + (z.re * y.im + z.im * y.re) * V =
            (z.re + z.im * V) * (y.re + y.im * V) + z.im * y.im * (fCurve - V ^ 2) := by ring
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hdvd _) }
  have hle : mumfordIdeal U V ≤ S := by
    rw [mumfordIdeal, Ideal.span_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · change U ∣ U + 0 * V; simp
    · rw [Set.mem_singleton_iff.mp hy]
      change U ∣ (0 - V) + (1 - 0) * V
      simp
  exact hle hx

lemma mumfordIdeal_mul_conj {U V S T : Polynomial ℚ}
    (hcop : S * U + T * (2 * V) = 1) (hdvd : U ∣ fCurve - V ^ 2) :
    mumfordIdeal U V * mumfordIdeal U (-V) = Ideal.span {CoordRing.ofPoly U} := by
  obtain ⟨K, hK⟩ := hdvd
  apply le_antisymm
  · rw [mumfordIdeal, mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp ha]
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [Set.mem_singleton_iff.mp hb]
        have hmul : (CoordRing.genW - CoordRing.ofPoly V : CoordRing fCurve) *
            (CoordRing.genW - CoordRing.ofPoly (-V)) =
            CoordRing.ofPoly U * CoordRing.ofPoly K := by
          rw [map_neg, sub_neg_eq_add, show (CoordRing.genW - CoordRing.ofPoly V) *
              (CoordRing.genW + CoordRing.ofPoly V) =
              (CoordRing.genW : CoordRing fCurve) ^ 2 - CoordRing.ofPoly V ^ 2 by ring,
            CoordRing.genW_sq, ← map_pow, ← map_sub, hK, map_mul]
        rw [hmul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : CoordRing.ofPoly U ∈ mumfordIdeal U V := Ideal.subset_span (by simp)
    have h2 : CoordRing.ofPoly U ∈ mumfordIdeal U (-V) := Ideal.subset_span (by simp)
    have h3 : (CoordRing.genW - CoordRing.ofPoly V) ∈ mumfordIdeal U V := Ideal.subset_span (by simp)
    have h4 : (CoordRing.genW - CoordRing.ofPoly (-V)) ∈ mumfordIdeal U (-V) :=
      Ideal.subset_span (by simp)
    have hcomb : (CoordRing.ofPoly U : CoordRing fCurve) =
        CoordRing.ofPoly S * (CoordRing.ofPoly U * CoordRing.ofPoly U) +
        CoordRing.ofPoly T * (CoordRing.ofPoly U * (CoordRing.genW - CoordRing.ofPoly (-V)) -
          (CoordRing.genW - CoordRing.ofPoly V) * CoordRing.ofPoly U) := by
      have hcop' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hcop
      simp only [map_add, map_mul, map_neg, map_ofNat, map_one] at hcop' ⊢
      linear_combination -CoordRing.ofPoly U * hcop'
    rw [hcomb]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h1 h2))
      (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_mul h1 h4)
        (Ideal.mul_mem_mul h3 h2)))

lemma mumfordIdeal_mul_of_coprime {U₁ V₁ U₂ V₂ A S₁ S₂ S₃ : Polynomial ℚ}
    (h1 : U₁ ∣ A - V₁) (h2 : U₂ ∣ A - V₂) (hf : U₁ * U₂ ∣ fCurve - A ^ 2)
    (hcop : S₁ * U₁ + S₂ * U₂ + S₃ * (V₁ + V₂) = 1) :
    mumfordIdeal U₁ V₁ * mumfordIdeal U₂ V₂ = mumfordIdeal (U₁ * U₂) A := by
  obtain ⟨K₁, hK₁⟩ := h1
  obtain ⟨K₂, hK₂⟩ := h2
  obtain ⟨Kf, hKf⟩ := hf
  have hU12_R : CoordRing.ofPoly (U₁ * U₂) ∈ mumfordIdeal (U₁ * U₂) A :=
    Ideal.subset_span (by simp)
  have hWA_R : (CoordRing.genW - CoordRing.ofPoly A : CoordRing fCurve) ∈ mumfordIdeal (U₁ * U₂) A :=
    Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [mumfordIdeal, mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · rcases Set.mem_insert_iff.mp hb with rfl | hb
      · rw [← map_mul]; exact hU12_R
      · rw [Set.mem_singleton_iff.mp hb]
        have heq : (CoordRing.ofPoly U₁ * (CoordRing.genW - CoordRing.ofPoly V₂) : CoordRing fCurve) =
            CoordRing.ofPoly U₁ * (CoordRing.genW - CoordRing.ofPoly A) +
            CoordRing.ofPoly (U₁ * U₂) * CoordRing.ofPoly K₂ := by
          have h2' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₂
          simp only [map_sub, map_mul] at h2' ⊢
          linear_combination CoordRing.ofPoly U₁ * h2'
        rw [heq]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hWA_R) (Ideal.mul_mem_right _ _ hU12_R)
    · rw [Set.mem_singleton_iff.mp ha]
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · have heq : ((CoordRing.genW - CoordRing.ofPoly V₁) * CoordRing.ofPoly U₂ : CoordRing fCurve) =
            (CoordRing.genW - CoordRing.ofPoly A) * CoordRing.ofPoly U₂ +
            CoordRing.ofPoly (U₁ * U₂) * CoordRing.ofPoly K₁ := by
          have h1' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₁
          simp only [map_sub, map_mul] at h1' ⊢
          linear_combination CoordRing.ofPoly U₂ * h1'
        rw [heq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hWA_R) (Ideal.mul_mem_right _ _ hU12_R)
      · rw [Set.mem_singleton_iff.mp hb]
        have heq : ((CoordRing.genW - CoordRing.ofPoly V₁) *
            (CoordRing.genW - CoordRing.ofPoly V₂) : CoordRing fCurve) =
            (CoordRing.genW - CoordRing.ofPoly A) *
              ((CoordRing.genW - CoordRing.ofPoly A) + CoordRing.ofPoly (A - V₁) +
                CoordRing.ofPoly (A - V₂)) +
            CoordRing.ofPoly (U₁ * U₂) * CoordRing.ofPoly (K₁ * K₂) := by
          have h1' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₁
          have h2' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₂
          simp only [map_sub, map_mul] at h1' h2' ⊢
          linear_combination (CoordRing.ofPoly A - CoordRing.ofPoly V₂) * h1' +
            CoordRing.ofPoly U₁ * CoordRing.ofPoly K₁ * h2'
        rw [heq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hWA_R) (Ideal.mul_mem_right _ _ hU12_R)
  · rw [mumfordIdeal, Ideal.span_le]
    have hU1_L : CoordRing.ofPoly U₁ ∈ mumfordIdeal U₁ V₁ := Ideal.subset_span (by simp)
    have hV1_L : (CoordRing.genW - CoordRing.ofPoly V₁ : CoordRing fCurve) ∈ mumfordIdeal U₁ V₁ :=
      Ideal.subset_span (by simp)
    have hU2_L : CoordRing.ofPoly U₂ ∈ mumfordIdeal U₂ V₂ := Ideal.subset_span (by simp)
    have hV2_L : (CoordRing.genW - CoordRing.ofPoly V₂ : CoordRing fCurve) ∈ mumfordIdeal U₂ V₂ :=
      Ideal.subset_span (by simp)
    have hU12_L : CoordRing.ofPoly (U₁ * U₂) ∈ mumfordIdeal U₁ V₁ * mumfordIdeal U₂ V₂ := by
      rw [map_mul]; exact Ideal.mul_mem_mul hU1_L hU2_L
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hU12_L
    · rw [Set.mem_singleton_iff.mp hx]
      have hterm1 : CoordRing.ofPoly U₁ * (CoordRing.genW - CoordRing.ofPoly A) ∈
          mumfordIdeal U₁ V₁ * mumfordIdeal U₂ V₂ := by
        have heq : (CoordRing.ofPoly U₁ * (CoordRing.genW - CoordRing.ofPoly A) : CoordRing fCurve) =
            CoordRing.ofPoly U₁ * (CoordRing.genW - CoordRing.ofPoly V₂) -
            CoordRing.ofPoly (U₁ * U₂) * CoordRing.ofPoly K₂ := by
          have h2' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₂
          simp only [map_sub, map_mul] at h2' ⊢
          linear_combination -CoordRing.ofPoly U₁ * h2'
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.mul_mem_mul hU1_L hV2_L) (Ideal.mul_mem_right _ _ hU12_L)
      have hterm2 : CoordRing.ofPoly U₂ * (CoordRing.genW - CoordRing.ofPoly A) ∈
          mumfordIdeal U₁ V₁ * mumfordIdeal U₂ V₂ := by
        have heq : (CoordRing.ofPoly U₂ * (CoordRing.genW - CoordRing.ofPoly A) : CoordRing fCurve) =
            (CoordRing.genW - CoordRing.ofPoly V₁) * CoordRing.ofPoly U₂ -
            CoordRing.ofPoly (U₁ * U₂) * CoordRing.ofPoly K₁ := by
          have h1' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₁
          simp only [map_sub, map_mul] at h1' ⊢
          linear_combination -CoordRing.ofPoly U₂ * h1'
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.mul_mem_mul hV1_L hU2_L) (Ideal.mul_mem_right _ _ hU12_L)
      have hterm3 : CoordRing.ofPoly (V₁ + V₂) * (CoordRing.genW - CoordRing.ofPoly A) ∈
          mumfordIdeal U₁ V₁ * mumfordIdeal U₂ V₂ := by
        have heq : (CoordRing.ofPoly (V₁ + V₂) * (CoordRing.genW - CoordRing.ofPoly A) : CoordRing fCurve) =
            -(CoordRing.genW - CoordRing.ofPoly V₁) * (CoordRing.genW - CoordRing.ofPoly V₂) +
            CoordRing.ofPoly (U₁ * U₂) * CoordRing.ofPoly (Kf + K₁ * K₂) := by
          have h1' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₁
          have h2' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hK₂
          have hf' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hKf
          have hw2 : (CoordRing.genW : CoordRing fCurve) ^ 2 = CoordRing.ofPoly fCurve :=
            CoordRing.genW_sq
          simp only [map_add, map_sub, map_mul, map_pow] at h1' h2' hf' ⊢
          linear_combination hw2 + hf' + (CoordRing.ofPoly A - CoordRing.ofPoly V₂) * h1' +
            CoordRing.ofPoly U₁ * CoordRing.ofPoly K₁ * h2'
        rw [heq]
        exact Ideal.add_mem _
          (by rw [neg_mul]; exact Submodule.neg_mem _ (Ideal.mul_mem_mul hV1_L hV2_L))
          (Ideal.mul_mem_right _ _ hU12_L)
      have hcomb : (CoordRing.genW - CoordRing.ofPoly A : CoordRing fCurve) =
          CoordRing.ofPoly S₁ * (CoordRing.ofPoly U₁ * (CoordRing.genW - CoordRing.ofPoly A)) +
          CoordRing.ofPoly S₂ * (CoordRing.ofPoly U₂ * (CoordRing.genW - CoordRing.ofPoly A)) +
          CoordRing.ofPoly S₃ * (CoordRing.ofPoly (V₁ + V₂) * (CoordRing.genW - CoordRing.ofPoly A)) := by
        have hcop' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hcop
        simp only [map_add, map_mul, map_one] at hcop' ⊢
        linear_combination -(CoordRing.genW - CoordRing.ofPoly A) * hcop'
      rw [hcomb]
      exact Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hterm1) (Ideal.mul_mem_left _ _ hterm2))
        (Ideal.mul_mem_left _ _ hterm3)

lemma mumfordIdeal_reduce {U W A V : Polynomial ℚ} {c : ℚ}
    (hc : c ≠ 0) (hW : W ≠ 0)
    (hfac : A ^ 2 - fCurve = Polynomial.C c * U * W)
    (hV : W ∣ -A - V) :
    IdealEquiv (mumfordIdeal U A) (mumfordIdeal W V) := by
  have hVW : mumfordIdeal W (-A) = mumfordIdeal W V := mumfordIdeal_congr_V hV
  rw [← hVW]
  refine ⟨CoordRing.ofPoly W, CoordRing.genW - CoordRing.ofPoly A,
    ofPoly_ne_zero hW, genW_sub_ofPoly_ne_zero A, ?_⟩
  apply le_antisymm
  · rw [mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp ha]
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · have heq : (CoordRing.ofPoly W * CoordRing.ofPoly U : CoordRing fCurve) =
          -CoordRing.ofPoly (Polynomial.C c⁻¹) *
            ((CoordRing.genW - CoordRing.ofPoly A) * (CoordRing.genW - CoordRing.ofPoly (-A))) := by
        have hfac' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hfac
        have hw2 : (CoordRing.genW : CoordRing fCurve) ^ 2 = CoordRing.ofPoly fCurve :=
          CoordRing.genW_sq
        have hcinv : (CoordRing.ofPoly (Polynomial.C c⁻¹) : CoordRing fCurve) *
            CoordRing.ofPoly (Polynomial.C c) = 1 := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
        simp only [map_sub, map_pow, map_mul, map_neg] at hfac' ⊢
        linear_combination CoordRing.ofPoly (Polynomial.C c⁻¹) * (hw2 - hfac') -
          CoordRing.ofPoly U * CoordRing.ofPoly W * hcinv
      rw [heq]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (by simp)))
    · rw [Set.mem_singleton_iff.mp hb, mul_comm (CoordRing.ofPoly W)]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.subset_span (by simp))
  · rw [mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp ha]
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · rw [mul_comm (CoordRing.genW - CoordRing.ofPoly A)]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.subset_span (by simp))
    · rw [Set.mem_singleton_iff.mp hb]
      have heq : ((CoordRing.genW - CoordRing.ofPoly A) *
          (CoordRing.genW - CoordRing.ofPoly (-A)) : CoordRing fCurve) =
          CoordRing.ofPoly (Polynomial.C (-c)) * (CoordRing.ofPoly W * CoordRing.ofPoly U) := by
        have hfac' := congrArg (CoordRing.ofPoly : Polynomial ℚ →+* CoordRing fCurve) hfac
        have hw2 : (CoordRing.genW : CoordRing fCurve) ^ 2 = CoordRing.ofPoly fCurve :=
          CoordRing.genW_sq
        simp only [map_sub, map_pow, map_mul, map_neg] at hfac' ⊢
        linear_combination hw2 - hfac'
      rw [heq]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (by simp)))

/-- Uniqueness of reduced degree-2 Mumford representatives up to `IdealEquiv`. -/
theorem IdealEquiv_mumford_eq {U₁ V₁ U₂ V₂ S₁ T₁ S₂ T₂ : Polynomial ℚ}
    (hU₁_m : U₁.Monic) (hU₂_m : U₂.Monic)
    (hU₁_d : U₁.natDegree = 2) (hU₂_d : U₂.natDegree = 2)
    (hV₁_d : V₁.degree < 2) (hV₂_d : V₂.degree < 2)
    (hU₁_dvd : U₁ ∣ fCurve - V₁ ^ 2) (hU₂_dvd : U₂ ∣ fCurve - V₂ ^ 2)
    (hcop₁ : S₁ * U₁ + T₁ * (2 * V₁) = 1) (hcop₂ : S₂ * U₂ + T₂ * (2 * V₂) = 1)
    (heq : IdealEquiv (mumfordIdeal U₁ V₁) (mumfordIdeal U₂ V₂)) :
    U₁ = U₂ ∧ V₁ = V₂ := by
  obtain ⟨a, b, ha, hb, hab⟩ := heq
  set I : Ideal (CoordRing fCurve) := mumfordIdeal U₁ V₁ * mumfordIdeal U₂ (-V₂)
  have hU₁_ne : U₁ ≠ 0 := hU₁_m.ne_zero
  have hU₂_ne : U₂ ≠ 0 := hU₂_m.ne_zero
  have hM2_conj : mumfordIdeal U₂ V₂ * mumfordIdeal U₂ (-V₂) = Ideal.span {CoordRing.ofPoly U₂} :=
    mumfordIdeal_mul_conj hcop₂ hU₂_dvd
  have hM1_conj : mumfordIdeal U₁ V₁ * mumfordIdeal U₁ (-V₁) = Ideal.span {CoordRing.ofPoly U₁} :=
    mumfordIdeal_mul_conj hcop₁ hU₁_dvd
  set c : CoordRing fCurve := CoordRing.conj b * a
  have hc : c ≠ 0 := mul_ne_zero (ta_conj_ne_zero hb) ha
  set P : Polynomial ℚ := CoordRing.normPoly b * U₂
  have hP : P ≠ 0 := mul_ne_zero ((ta_normPoly_eq_zero_iff b).not.mpr hb) hU₂_ne
  have hcI : Ideal.span {c} * I = Ideal.span {CoordRing.ofPoly P} := by
    calc Ideal.span {c} * I
        = Ideal.span {CoordRing.conj b} * (Ideal.span {a} * mumfordIdeal U₁ V₁) *
            mumfordIdeal U₂ (-V₂) := by
          simp only [c, I, ← Ideal.span_singleton_mul_span_singleton]; ring
      _ = Ideal.span {CoordRing.conj b} * (Ideal.span {b} * mumfordIdeal U₂ V₂) *
            mumfordIdeal U₂ (-V₂) := by rw [hab]
      _ = (Ideal.span {CoordRing.conj b} * Ideal.span {b}) *
            (mumfordIdeal U₂ V₂ * mumfordIdeal U₂ (-V₂)) := by ring
      _ = Ideal.span {CoordRing.ofPoly (CoordRing.normPoly b)} *
            Ideal.span {CoordRing.ofPoly U₂} := by
          rw [Ideal.span_singleton_mul_span_singleton, mul_comm (CoordRing.conj b) b,
            CoordRing.mul_conj, hM2_conj]
      _ = Ideal.span {CoordRing.ofPoly P} := by
          rw [Ideal.span_singleton_mul_span_singleton, ← map_mul]
  have hP_mem : CoordRing.ofPoly P ∈ Ideal.span {c} := by
    have hmem : CoordRing.ofPoly P ∈ Ideal.span {c} * I := by
      rw [hcI]; exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mul_le_right (by rw [mul_comm]; exact hmem)
  obtain ⟨d, hd_eq⟩ := Ideal.mem_span_singleton.mp hP_mem
  have hd_ne : d ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hd_eq
    exact ofPoly_ne_zero hP hd_eq
  have hI_eq : I = Ideal.span {d} := by
    apply span_singleton_mul_cancel hc
    rw [hcI, hd_eq, Ideal.span_singleton_mul_span_singleton]
  have hI_conj : I.map CoordRing.conj = mumfordIdeal U₁ (-V₁) * mumfordIdeal U₂ V₂ := by
    simp only [I, Ideal.map_mul, mumfordIdeal_map_conj, neg_neg]
  have hII_conj : I * I.map CoordRing.conj = Ideal.span {CoordRing.ofPoly (U₁ * U₂)} := by
    rw [hI_conj]
    calc (mumfordIdeal U₁ V₁ * mumfordIdeal U₂ (-V₂)) *
            (mumfordIdeal U₁ (-V₁) * mumfordIdeal U₂ V₂)
        = (mumfordIdeal U₁ V₁ * mumfordIdeal U₁ (-V₁)) *
            (mumfordIdeal U₂ V₂ * mumfordIdeal U₂ (-V₂)) := by ring
      _ = Ideal.span {CoordRing.ofPoly U₁} * Ideal.span {CoordRing.ofPoly U₂} := by
            rw [hM1_conj, hM2_conj]
      _ = Ideal.span {CoordRing.ofPoly (U₁ * U₂)} := by
            rw [Ideal.span_singleton_mul_span_singleton, ← map_mul]
  have hII_d : I * I.map CoordRing.conj = Ideal.span {CoordRing.ofPoly (CoordRing.normPoly d)} := by
    rw [hI_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      CoordRing.mul_conj]
  have hspan_norm : Ideal.span {CoordRing.ofPoly (CoordRing.normPoly d)} =
      Ideal.span {CoordRing.ofPoly (U₁ * U₂)} := hII_d.symm.trans hII_conj
  have hnd_deg : (CoordRing.normPoly d).natDegree = 4 := by
    have h1 : (CoordRing.ofPoly (CoordRing.normPoly d) : CoordRing fCurve) ∈
        Ideal.span {CoordRing.ofPoly (U₁ * U₂)} := by
      rw [← hspan_norm]; exact Ideal.subset_span (Set.mem_singleton _)
    have h2 : (CoordRing.ofPoly (U₁ * U₂) : CoordRing fCurve) ∈
        Ideal.span {CoordRing.ofPoly (CoordRing.normPoly d)} := by
      rw [hspan_norm]; exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h2
    have hx_re : CoordRing.normPoly d = (U₁ * U₂) * x.re := by
      have := congrArg CoordRing.re hx
      simpa [CoordRing.ofPoly] using this
    have hy_re : U₁ * U₂ = CoordRing.normPoly d * y.re := by
      have := congrArg CoordRing.re hy
      simpa [CoordRing.ofPoly] using this
    have hnd_ne : CoordRing.normPoly d ≠ 0 := (ta_normPoly_eq_zero_iff d).not.mpr hd_ne
    have hU12_ne : U₁ * U₂ ≠ 0 := mul_ne_zero hU₁_ne hU₂_ne
    have hxr_ne : x.re ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx_re; exact hnd_ne hx_re
    have hyr_ne : y.re ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy_re; exact hU12_ne hy_re
    have hle1 : (U₁ * U₂).natDegree ≤ (CoordRing.normPoly d).natDegree := by
      rw [hx_re, Polynomial.natDegree_mul hU12_ne hxr_ne]; omega
    have hle2 : (CoordRing.normPoly d).natDegree ≤ (U₁ * U₂).natDegree := by
      rw [hy_re, Polynomial.natDegree_mul hnd_ne hyr_ne]; omega
    have hdeg12 : (U₁ * U₂).natDegree = 4 := by
      rw [Polynomial.natDegree_mul hU₁_ne hU₂_ne, hU₁_d, hU₂_d]
    omega
  -- Show `d.im = 0` by parity of degrees in `normPoly d = d.re^2 - d.im^2 * fCurve`
  have hdim : d.im = 0 := by
    by_contra hne
    have him2 : d.im ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hdR : (d.im ^ 2 * fCurve).natDegree = 2 * d.im.natDegree + 5 := by
      rw [Polynomial.natDegree_mul him2 fCurve_ne_zero, sq,
        Polynomial.natDegree_mul hne hne, natDegree_fCurve]
      omega
    have hge5 : 5 ≤ (CoordRing.normPoly d).natDegree := by
      by_cases hre : d.re = 0
      · simp only [CoordRing.normPoly, hre, zero_pow (by decide : 2 ≠ 0), zero_sub,
          Polynomial.natDegree_neg, hdR]
        omega
      · have hdL : (d.re ^ 2).natDegree = 2 * d.re.natDegree := by
          rw [sq, Polynomial.natDegree_mul hre hre]; omega
        have hne_deg : (d.re ^ 2).natDegree ≠ (d.im ^ 2 * fCurve).natDegree := by
          rw [hdL, hdR]; omega
        change 5 ≤ (d.re ^ 2 - d.im ^ 2 * fCurve).natDegree
        rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · rw [sub_eq_add_neg,
            Polynomial.natDegree_add_eq_right_of_natDegree_lt
              (by rw [Polynomial.natDegree_neg]; exact hlt),
            Polynomial.natDegree_neg, hdR]
          omega
        · rw [sub_eq_add_neg,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt
              (by rw [Polynomial.natDegree_neg]; exact hgt)]
          omega
    omega
  set R : Polynomial ℚ := d.re
  have hd_ofPoly : d = CoordRing.ofPoly R := CoordRing.ext rfl hdim
  have hR_ne : R ≠ 0 := fun h0 => hd_ne (by rw [hd_ofPoly, h0, map_zero])
  have hR_deg : R.natDegree = 2 := by
    have hnd : CoordRing.normPoly d = R ^ 2 := by
      simp [CoordRing.normPoly, R, hdim]
    rw [hnd, sq, Polynomial.natDegree_mul hR_ne hR_ne] at hnd_deg
    omega
  have hd_mem_I : CoordRing.ofPoly R ∈ I := by
    rw [← hd_ofPoly, hI_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  have hU1_dvd_R : U₁ ∣ R := by
    have h := mumfordIdeal_dvd_re_add_im_mul hU₁_dvd (Ideal.mul_le_left hd_mem_I)
    simpa [CoordRing.ofPoly] using h
  have hU2_dvd_R : U₂ ∣ R := by
    have hU₂_dvd_neg : U₂ ∣ fCurve - (-V₂) ^ 2 := by simpa [neg_sq] using hU₂_dvd
    have h := mumfordIdeal_dvd_re_add_im_mul hU₂_dvd_neg (Ideal.mul_le_right hd_mem_I)
    simpa [CoordRing.ofPoly] using h
  obtain ⟨c₁, hc₁⟩ := hU1_dvd_R
  obtain ⟨c₂, hc₂⟩ := hU2_dvd_R
  have hc₁_ne : c₁ ≠ 0 := fun h0 => hR_ne (by rw [hc₁, h0, mul_zero])
  have hc₂_ne : c₂ ≠ 0 := fun h0 => hR_ne (by rw [hc₂, h0, mul_zero])
  have hc₁_deg : c₁.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hc₁
    rw [hR_deg, Polynomial.natDegree_mul hU₁_ne hc₁_ne, hU₁_d] at h; omega
  have hc₂_deg : c₂.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hc₂
    rw [hR_deg, Polynomial.natDegree_mul hU₂_ne hc₂_ne, hU₂_d] at h; omega
  have hc₁_eq : c₁ = Polynomial.C (c₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc₁_deg
  have hc₂_eq : c₂ = Polynomial.C (c₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc₂_deg
  have hlc_eq : c₁.coeff 0 = c₂.coeff 0 := by
    have h1 := congrArg Polynomial.leadingCoeff hc₁
    have h2 := congrArg Polynomial.leadingCoeff hc₂
    rw [hc₁_eq, Polynomial.leadingCoeff_mul, hU₁_m.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at h1
    rw [hc₂_eq, Polynomial.leadingCoeff_mul, hU₂_m.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at h2
    exact h1.symm.trans h2
  have hc₁_nz : c₁.coeff 0 ≠ 0 := fun h0 => hc₁_ne (by rw [hc₁_eq, h0, map_zero])
  have hU_eq : U₁ = U₂ := by
    have hmul : U₁ * Polynomial.C (c₁.coeff 0) = U₂ * Polynomial.C (c₁.coeff 0) := by
      calc U₁ * Polynomial.C (c₁.coeff 0) = U₁ * c₁ := by rw [← hc₁_eq]
        _ = R := hc₁.symm
        _ = U₂ * c₂ := hc₂
        _ = U₂ * Polynomial.C (c₂.coeff 0) := by rw [← hc₂_eq]
        _ = U₂ * Polynomial.C (c₁.coeff 0) := by rw [hlc_eq]
    exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hc₁_nz) hmul
  refine ⟨hU_eq, ?_⟩
  -- Finally prove `V₁ = V₂` from `(w - V₁) * (w + V₂) ∈ I = ⟨ofPoly U₁⟩`
  have hI_U1 : I = Ideal.span {CoordRing.ofPoly U₁} := by
    rw [hI_eq, hd_ofPoly, hc₁, hc₁_eq, map_mul]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_singleton_le_iff_mem]
      have hinv : (CoordRing.ofPoly U₁ : CoordRing fCurve) =
          (CoordRing.ofPoly U₁ * CoordRing.ofPoly (Polynomial.C (c₁.coeff 0))) *
          CoordRing.ofPoly (Polynomial.C (c₁.coeff 0)⁻¹) := by
        rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc₁_nz, map_one, mul_one]
      have hmem : (CoordRing.ofPoly U₁ * CoordRing.ofPoly (Polynomial.C (c₁.coeff 0))) *
          CoordRing.ofPoly (Polynomial.C (c₁.coeff 0)⁻¹) ∈
          Ideal.span {(CoordRing.ofPoly U₁ * CoordRing.ofPoly (Polynomial.C (c₁.coeff 0)) :
            CoordRing fCurve)} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      rwa [← hinv] at hmem
  have hprod_mem : ((CoordRing.genW - CoordRing.ofPoly V₁) *
      (CoordRing.genW - CoordRing.ofPoly (-V₂)) : CoordRing fCurve) ∈
      Ideal.span {CoordRing.ofPoly U₁} := by
    rw [← hI_U1]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hprod_mem
  have him_eq := congrArg CoordRing.im hz
  simp [CoordRing.genW, CoordRing.ofPoly] at him_eq
  have hU1_dvd_diff : U₁ ∣ V₂ - V₁ := ⟨z.im, by linear_combination him_eq⟩
  have hdiff_deg : (V₂ - V₁).degree < U₁.degree := by
    rw [Polynomial.degree_eq_natDegree hU₁_ne, hU₁_d]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hV₂_d hV₁_d)
  have hdiff_zero : V₂ - V₁ = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hU1_dvd_diff hdiff_deg
  exact (sub_eq_zero.mp hdiff_zero).symm

/-! ### Section 3: Rational-to-`ℤ_[3]` Bridge, `ChartUQ`, and Compatible `addUQ` -/

/-- Coerce a 3-adically integral rational `r : ℚ` into `ℤ_[3]`. -/
noncomputable def ratToZ3 (r : ℚ) (hr : ‖(r : Q3)‖ ≤ 1) : Z3 := ⟨(r : Q3), hr⟩

@[simp] lemma ratToZ3_coe (r : ℚ) (hr : ‖(r : Q3)‖ ≤ 1) :
    ((ratToZ3 r hr : Z3) : Q3) = (r : Q3) := rfl

lemma coe_eq_ringHom_Z3 (x : Z3) : (x : Q3) = PadicInt.Coe.ringHom x := rfl

lemma ratCastHom_apply (r : ℚ) : Rat.castHom Q3 r = (r : Q3) := rfl

lemma norm_natCast_Q3_eq_one_of_not_dvd {b : ℕ} (hb : ¬ 3 ∣ b) : ‖(b : Q3)‖ = 1 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero 3)
  have hbQ : (b : Q3) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hm0 : multiplicity 3 b = 0 :=
    Nat.eq_zero_of_not_pos fun hp =>
      hb (dvd_trans (dvd_pow_self 3 (by omega)) (pow_multiplicity_dvd 3 b))
  rw [Padic.norm_eq_zpow_neg_valuation hbQ, Padic.valuation_natCast b, hm0]
  norm_num

lemma norm_int_div_nat_le_one {a : ℤ} {b : ℕ} (hb : ¬ 3 ∣ b) :
    ‖((((a : ℚ) / (b : ℚ) : ℚ)) : Q3)‖ ≤ 1 := by
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div,
    norm_natCast_Q3_eq_one_of_not_dvd hb, div_one]
  exact Padic.norm_int_le_one a

lemma toZModPow_ratToZ3 {k : ℕ} {a : ℤ} {b : ℕ} (hb : ¬ 3 ∣ b)
    (hr : ‖((((a : ℚ) / (b : ℚ) : ℚ)) : Q3)‖ ≤ 1)
    (c : ZMod (3 ^ k))
    (hc : (b : ZMod (3 ^ k)) * c = (a : ZMod (3 ^ k))) :
    PadicInt.toZModPow k (ratToZ3 ((a : ℚ) / (b : ℚ)) hr) = c := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero 3)
  have hbQ : (b : Q3) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hmulZ : (b : Z3) * ratToZ3 ((a : ℚ) / (b : ℚ)) hr = (a : Z3) := by
    apply PadicInt.coe_inj.mp
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast, ratToZ3_coe,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    field_simp [hbQ]
  have hmod := congrArg (PadicInt.toZModPow k) hmulZ
  simp only [map_mul, map_natCast, map_intCast] at hmod
  have hbu : IsUnit (b : Z3) := PadicInt.isUnit_iff.mpr (by
    rw [← PadicInt.norm_coe, PadicInt.coe_natCast]; exact norm_natCast_Q3_eq_one_of_not_dvd hb)
  have hbu_mod : IsUnit (b : ZMod (3 ^ k)) := by
    simpa [map_natCast] using hbu.map (PadicInt.toZModPow k)
  exact hbu_mod.mul_left_cancel (hmod.trans hc.symm)

lemma toZMod_ratToZ3 {a : ℤ} {b : ℕ} (hb : ¬ 3 ∣ b)
    (hr : ‖((((a : ℚ) / (b : ℚ) : ℚ)) : Q3)‖ ≤ 1)
    (c : ZMod 3) (hc : (b : ZMod 3) * c = (a : ZMod 3)) :
    PadicInt.toZMod (ratToZ3 ((a : ℚ) / (b : ℚ)) hr) = c := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero 3)
  have hbQ : (b : Q3) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hmulZ : (b : Z3) * ratToZ3 ((a : ℚ) / (b : ℚ)) hr = (a : Z3) := by
    apply PadicInt.coe_inj.mp
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast, ratToZ3_coe,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    field_simp [hbQ]
  have hmod := congrArg PadicInt.toZMod hmulZ
  simp only [map_mul, map_natCast, map_intCast] at hmod
  have hbu : IsUnit (b : Z3) := PadicInt.isUnit_iff.mpr (by
    rw [← PadicInt.norm_coe, PadicInt.coe_natCast]; exact norm_natCast_Q3_eq_one_of_not_dvd hb)
  have hbu_mod : IsUnit (b : ZMod 3) := by
    simpa [map_natCast] using hbu.map PadicInt.toZMod
  exact hbu_mod.mul_left_cancel (hmod.trans hc.symm)

lemma ratToZ3_of_eq_Z3 {r : ℚ} {x : Z3} (h : (r : Q3) = (x : Q3)) :
    ∃ hr : ‖(r : Q3)‖ ≤ 1, ratToZ3 r hr = x := by
  refine ⟨by rw [h]; exact PadicInt.norm_le_one x, ?_⟩
  apply PadicInt.coe_inj.mp
  exact h

/-- Rational Chart `U` point: monic quadratic `U = z^2 + u₁ z + u₀` and linear `V = v₁ z + v₀`
    over `ℚ` with 3-adically integral coefficients reducing to `(0, 2, 0, 1) (mod 3)`. -/
structure ChartUQ where
  u₁ : ℚ
  u₀ : ℚ
  v₁ : ℚ
  v₀ : ℚ
  hu₁_int : ‖(u₁ : Q3)‖ ≤ 1
  hu₀_int : ‖(u₀ : Q3)‖ ≤ 1
  hv₁_int : ‖(v₁ : Q3)‖ ≤ 1
  hv₀_int : ‖(v₀ : Q3)‖ ≤ 1
  hu₁_mod : PadicInt.toZMod (ratToZ3 u₁ hu₁_int) = 0
  hu₀_mod : PadicInt.toZMod (ratToZ3 u₀ hu₀_int) = 2
  hv₁_mod : PadicInt.toZMod (ratToZ3 v₁ hv₁_int) = 0
  hv₀_mod : PadicInt.toZMod (ratToZ3 v₀ hv₀_int) = 1
  hdvd : (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) ∣
         fCurve - (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) ^ 2

noncomputable def ChartUQ.U (p : ChartUQ) : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C p.u₁ * Polynomial.X + Polynomial.C p.u₀

noncomputable def ChartUQ.V (p : ChartUQ) : Polynomial ℚ :=
  Polynomial.C p.v₁ * Polynomial.X + Polynomial.C p.v₀

noncomputable def ChartUQ.toIdeal (p : ChartUQ) : Ideal (CoordRing fCurve) :=
  mumfordIdeal p.U p.V

noncomputable def ChartUQ.toChartU (p : ChartUQ) : ChartU :=
  rootsToChartU (ratToZ3 p.u₁ p.hu₁_int) (ratToZ3 p.u₀ p.hu₀_int) p.hu₁_mod p.hu₀_mod

lemma ChartUQ.U_monic (p : ChartUQ) : p.U.Monic := by
  have hlt : (Polynomial.C p.u₁ * Polynomial.X + Polynomial.C p.u₀).degree <
      (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
        (Polynomial.degree_C_le.trans_lt (by decide)))
  unfold ChartUQ.U
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 2).add_of_left hlt

lemma ChartUQ.U_natDegree (p : ChartUQ) : p.U.natDegree = 2 := by
  have hlt : (Polynomial.C p.u₁ * Polynomial.X + Polynomial.C p.u₀).degree <
      (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
        (Polynomial.degree_C_le.trans_lt (by decide)))
  unfold ChartUQ.U
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

lemma ChartUQ.V_degree_lt (p : ChartUQ) : p.V.degree < 2 := by
  unfold ChartUQ.V
  exact (Polynomial.degree_add_le _ _).trans_lt
    (max_lt ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
      (Polynomial.degree_C_le.trans_lt (by decide)))

lemma quad_linear_coprime {u₁ u₀ v₁ v₀ : ℚ} (hr : quadRes u₁ u₀ v₁ v₀ ≠ 0) :
    ∃ S T : Polynomial ℚ,
      S * (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
      T * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) = 1 := by
  set r := quadRes u₁ u₀ v₁ v₀
  refine ⟨Polynomial.C (r⁻¹ * v₁ ^ 2),
    Polynomial.C r⁻¹ * (Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * u₁)), ?_⟩
  have h1 : Polynomial.C (v₁ ^ 2) *
      (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
      (Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * u₁)) *
      (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) = Polynomial.C r := by
    simp only [r, quadRes, map_sub, map_add, map_mul, map_neg, map_pow]
    ring
  calc Polynomial.C (r⁻¹ * v₁ ^ 2) *
          (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
        Polynomial.C r⁻¹ * (Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * u₁)) *
          (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀)
      = Polynomial.C r⁻¹ * (Polynomial.C (v₁ ^ 2) *
          (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
          (Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * u₁)) *
          (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀)) := by
        simp only [map_mul]; ring
    _ = Polynomial.C r⁻¹ * Polynomial.C r := by rw [h1]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hr, map_one]

lemma ChartUQ.coprime_two_V (p : ChartUQ) :
    ∃ S T : Polynomial ℚ, S * p.U + T * (2 * p.V) = 1 := by
  have hr_ne : quadRes p.u₁ p.u₀ (2 * p.v₁) (2 * p.v₀) ≠ 0 := by
    intro h0
    set u1z := ratToZ3 p.u₁ p.hu₁_int
    set u0z := ratToZ3 p.u₀ p.hu₀_int
    set v1z := ratToZ3 p.v₁ p.hv₁_int
    set v0z := ratToZ3 p.v₀ p.hv₀_int
    have hZ : quadRes u1z u0z (2 * v1z) (2 * v0z) = 0 := by
      apply PadicInt.coe_inj.mp
      rw [coe_eq_ringHom_Z3, PadicInt.coe_zero]
      simp only [quadRes, map_sub, map_add, map_mul, map_pow, map_ofNat]
      have h0Q := congrArg (fun x : ℚ => (x : Q3)) h0
      simpa [quadRes, u1z, u0z, v1z, v0z] using h0Q
    have hmod := congrArg PadicInt.toZMod hZ
    simp only [quadRes, u1z, u0z, v1z, v0z, map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero,
      p.hu₁_mod, p.hu₀_mod, p.hv₁_mod, p.hv₀_mod] at hmod
    exact (by decide : (2 * 0 : ZMod 3) ^ 2 * 2 - 2 * 0 * (2 * 1) * 0 + (2 * 1) ^ 2 ≠ 0) hmod
  obtain ⟨S, T, hST⟩ := quad_linear_coprime hr_ne
  refine ⟨S, T, ?_⟩
  have h2V : (2 : Polynomial ℚ) * p.V =
      Polynomial.C (2 * p.v₁) * Polynomial.X + Polynomial.C (2 * p.v₀) := by
    simp only [ChartUQ.V, map_mul, map_ofNat]; ring
  rw [h2V]
  exact hST

lemma ChartUQ.toChartU_eq_of_idealEquiv {p q : ChartUQ}
    (h : IdealEquiv p.toIdeal q.toIdeal) : p.toChartU = q.toChartU := by
  obtain ⟨S₁, T₁, hcop₁⟩ := p.coprime_two_V
  obtain ⟨S₂, T₂, hcop₂⟩ := q.coprime_two_V
  have hUV := IdealEquiv_mumford_eq p.U_monic q.U_monic p.U_natDegree q.U_natDegree
    p.V_degree_lt q.V_degree_lt p.hdvd q.hdvd hcop₁ hcop₂ h
  have hu1 : p.u₁ = q.u₁ := by
    have hc := congrArg (fun P => P.coeff 1) hUV.1
    simpa [ChartUQ.U] using hc
  have hu0 : p.u₀ = q.u₀ := by
    have hc := congrArg (fun P => P.coeff 0) hUV.1
    simpa [ChartUQ.U] using hc
  apply ChartU.ext
  · unfold ChartUQ.toChartU rootsToChartU
    dsimp only
    have h1 : ratToZ3 p.u₁ p.hu₁_int = ratToZ3 q.u₁ q.hu₁_int :=
      PadicInt.coe_inj.mp (by simp [hu1])
    have h0 : ratToZ3 p.u₀ p.hu₀_int = ratToZ3 q.u₀ q.hu₀_int :=
      PadicInt.coe_inj.mp (by simp [hu0])
    rw [h1, h0]
  · unfold ChartUQ.toChartU rootsToChartU
    dsimp only
    have h1 : ratToZ3 p.u₁ p.hu₁_int = ratToZ3 q.u₁ q.hu₁_int :=
      PadicInt.coe_inj.mp (by simp [hu1])
    have h0 : ratToZ3 p.u₀ p.hu₀_int = ratToZ3 q.u₀ q.hu₀_int :=
      PadicInt.coe_inj.mp (by simp [hu0])
    rw [h1, h0]

lemma ChartUQ.U_dvd (p : ChartUQ) : p.U ∣ fCurve - p.V ^ 2 := p.hdvd

lemma ChartUQ.toChartU_sum_prod (p : ChartUQ) :
    p.toChartU.z₁ + p.toChartU.z₂ = -ratToZ3 p.u₁ p.hu₁_int ∧
    p.toChartU.z₁ * p.toChartU.z₂ = ratToZ3 p.u₀ p.hu₀_int :=
  rootsToChartU_sum_prod (ratToZ3 p.u₁ p.hu₁_int) (ratToZ3 p.u₀ p.hu₀_int) p.hu₁_mod p.hu₀_mod

/-- Base point `E₀ = (z^2 - 3/2 z + 1/2, 1)` in `ChartUQ`. -/
noncomputable def E0UQ : ChartUQ where
  u₁ := ((-3 : ℤ) / (2 : ℕ) : ℚ)
  u₀ := ((1 : ℤ) / (2 : ℕ) : ℚ)
  v₁ := ((0 : ℤ) / (1 : ℕ) : ℚ)
  v₀ := ((1 : ℤ) / (1 : ℕ) : ℚ)
  hu₁_int := norm_int_div_nat_le_one (by decide)
  hu₀_int := norm_int_div_nat_le_one (by decide)
  hv₁_int := norm_int_div_nat_le_one (by decide)
  hv₀_int := norm_int_div_nat_le_one (by decide)
  hu₁_mod := toZMod_ratToZ3 (by decide) _ 0 (by decide)
  hu₀_mod := toZMod_ratToZ3 (by decide) _ 2 (by decide)
  hv₁_mod := toZMod_ratToZ3 (by decide) _ 0 (by decide)
  hv₀_mod := toZMod_ratToZ3 (by decide) _ 1 (by decide)
  hdvd := by
    refine ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (24 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C (-2 : ℚ), ?_⟩
    have h1 : (((-3 : ℤ) / (2 : ℕ) : ℚ)) = (-3 / 2 : ℚ) := by norm_num
    have h2 : (((1 : ℤ) / (2 : ℕ) : ℚ)) = (1 / 2 : ℚ) := by norm_num
    have h3 : (((0 : ℤ) / (1 : ℕ) : ℚ)) = (0 : ℚ) := by norm_num
    have h4 : (((1 : ℤ) / (1 : ℕ) : ℚ)) = (1 : ℚ) := by norm_num
    rw [h1, h2, h3, h4]
    have hC2 : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]; norm_num
    have hC32 : Polynomial.C (-3 / 2 : ℚ) = -(3 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) := by
      rw [show (3 : Polynomial ℚ) = Polynomial.C 3 from rfl, ← map_neg, ← map_mul]; norm_num
    rw [hC32]
    simp only [fCurve, map_zero, zero_mul, zero_add, map_one, one_pow, map_neg, map_ofNat]
    linear_combination -(24 * Polynomial.X ^ 4 - 44 * Polynomial.X ^ 3 +
      18 * Polynomial.X ^ 2 + Polynomial.X - 1) * hC2

lemma E0UQ_U_eq : E0UQ.U = Polynomial.X ^ 2 + Polynomial.C (-3 / 2 : ℚ) * Polynomial.X +
    Polynomial.C (1 / 2 : ℚ) := by
  have h1 : E0UQ.u₁ = (-3 / 2 : ℚ) := by unfold E0UQ; norm_num
  have h2 : E0UQ.u₀ = (1 / 2 : ℚ) := by unfold E0UQ; norm_num
  rw [ChartUQ.U, h1, h2]

lemma E0UQ_V_eq : E0UQ.V = Polynomial.C (1 : ℚ) := by
  have h1 : E0UQ.v₁ = (0 : ℚ) := by unfold E0UQ; norm_num
  have h2 : E0UQ.v₀ = (1 : ℚ) := by unfold E0UQ; norm_num
  rw [ChartUQ.V, h1, h2, map_zero, zero_mul, zero_add]

lemma two_mul_inv2Z3_Q3 : (2 : Q3) * (inv2Z3 : Q3) = 1 := by
  have h := congrArg PadicInt.Coe.ringHom two_mul_inv2Z3
  rw [coe_eq_ringHom_Z3]
  simpa only [map_mul, map_ofNat, map_one] using h

lemma E0UQ_toChartU : E0UQ.toChartU = E0U := by
  apply rootsToChartU_eq_of_sum_prod
  · apply PadicInt.coe_inj.mp
    have h2Q := two_mul_inv2Z3_Q3
    simp only [E0U, E0UQ, ratToZ3_coe, PadicInt.coe_add, PadicInt.coe_neg, PadicInt.coe_one,
      Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
    linear_combination (1 / 2 : Q3) * h2Q
  · apply PadicInt.coe_inj.mp
    have h2Q := two_mul_inv2Z3_Q3
    simp only [E0U, E0UQ, ratToZ3_coe, one_mul,
      Int.cast_one, Nat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linear_combination (1 / 2 : Q3) * h2Q

lemma E0_z_ideal_eq_E0UQ : E0_z_ideal = E0UQ.toIdeal := by
  unfold E0_z_ideal ChartUQ.toIdeal
  rw [pointIdeal_eq_mumfordIdeal, pointIdeal_eq_mumfordIdeal]
  have hE0_prod : (Polynomial.X - Polynomial.C (1 : ℚ)) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) =
      E0UQ.U := by
    rw [E0UQ_U_eq]
    have h32 : Polynomial.C (-3 / 2 : ℚ) = -(Polynomial.C (1 : ℚ) + Polynomial.C (1 / 2 : ℚ)) := by
      rw [← map_add, ← map_neg]; norm_num
    rw [h32, map_one]; ring
  have h1 := mumfordIdeal_mul_of_coprime
    (U₁ := Polynomial.X - Polynomial.C 1) (V₁ := Polynomial.C 1)
    (U₂ := Polynomial.X - Polynomial.C (1 / 2 : ℚ)) (V₂ := Polynomial.C 1)
    (A := Polynomial.C 1) (S₁ := 0) (S₂ := 0) (S₃ := Polynomial.C (1 / 2 : ℚ))
    ⟨0, by ring⟩ ⟨0, by ring⟩
    (by rw [hE0_prod, ← E0UQ_V_eq]; exact E0UQ.U_dvd)
    (by simp only [zero_mul, zero_add, ← map_add, ← map_mul]; norm_num)
  rw [h1, hE0_prod, E0UQ_V_eq]

lemma E0_z_ideal_mul_conj :
    E0_z_ideal * mumfordIdeal E0UQ.U (-E0UQ.V) = Ideal.span {CoordRing.ofPoly E0UQ.U} := by
  rw [E0_z_ideal_eq_E0UQ]
  obtain ⟨S, T, hcop⟩ := E0UQ.coprime_two_V
  exact mumfordIdeal_mul_conj hcop E0UQ.hdvd

lemma E0_z_ideal_pow_inv (n : ℕ) :
    E0_z_ideal ^ n * (mumfordIdeal E0UQ.U (-E0UQ.V)) ^ n =
      Ideal.span {CoordRing.ofPoly (E0UQ.U ^ n)} := by
  rw [← mul_pow, E0_z_ideal_mul_conj, Ideal.span_singleton_pow, ← map_pow]

lemma dvd_linear_cancel {K : Type*} [Field K] {D B : Polynomial K} {r : K}
    (hdvd : (Polynomial.X - Polynomial.C r) ∣ D * B) (hB : B.eval r ≠ 0) :
    (Polynomial.X - Polynomial.C r) ∣ D := by
  rw [Polynomial.dvd_iff_isRoot] at hdvd ⊢
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul] at hdvd
  exact (mul_eq_zero.mp hdvd).resolve_right hB

lemma ChartUQ.V_eval_roots (p : ChartUQ) :
    let v1z := ratToZ3 p.v₁ p.hv₁_int
    let v0z := ratToZ3 p.v₀ p.hv₀_int
    v1z * p.toChartU.z₁ + v0z = y1Branch p.toChartU.z₁ ∧
    v1z * p.toChartU.z₂ + v0z = y2Branch p.toChartU.z₂ := by
  intro v1z v0z
  set u1z := ratToZ3 p.u₁ p.hu₁_int
  set u0z := ratToZ3 p.u₀ p.hu₀_int
  have hsp := p.toChartU_sum_prod
  have hsum : p.toChartU.z₁ + p.toChartU.z₂ = -u1z := hsp.1
  have hprod : p.toChartU.z₁ * p.toChartU.z₂ = u0z := hsp.2
  have hdvdQ := Polynomial.map_dvd (Rat.castHom Q3) p.hdvd
  rw [Polynomial.map_sub, fCurve_eq_fCurvePoly, fCurvePoly_map] at hdvdQ
  obtain ⟨K, hK⟩ := hdvdQ
  constructor
  · rw [y1Branch_eq_sqrtUnit3 p.toChartU.hz₁]
    apply eq_sqrtUnit3_of_sq
    · apply PadicInt.coe_inj.mp
      have he := congrArg (Polynomial.eval (p.toChartU.z₁ : Q3)) hK
      have hroot : (p.toChartU.z₁ : Q3) ^ 2 + (p.u₁ : Q3) * (p.toChartU.z₁ : Q3) + (p.u₀ : Q3) = 0 := by
        have h1 : (p.u₁ : Q3) = -((p.toChartU.z₁ : Q3) + (p.toChartU.z₂ : Q3)) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hsum
          simp only [PadicInt.coe_add, PadicInt.coe_neg, ratToZ3_coe, u1z] at this
          linear_combination this
        have h0 : (p.u₀ : Q3) = (p.toChartU.z₁ : Q3) * (p.toChartU.z₂ : Q3) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hprod
          simpa [ratToZ3_coe, u0z] using this.symm
        rw [h1, h0]; ring
      simp only [Polynomial.eval_sub, eval_fCurvePoly, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_C, Polynomial.eval_X,
        ratCastHom_apply, hroot, zero_mul] at he
      rw [coe_eq_ringHom_Z3, coe_eq_ringHom_Z3]
      simp only [fEvalR, coe_eq_ringHom_Z3, map_add, map_sub, map_mul, map_pow, map_neg,
        map_ofNat] at he ⊢
      change ((p.v₁ : Q3) * PadicInt.Coe.ringHom p.toChartU.z₁ + (p.v₀ : Q3)) ^ 2 = _
      linear_combination -he
    · simp only [map_add, map_mul, v1z, v0z, p.hv₁_mod, p.hv₀_mod, p.toChartU.hz₁]; decide
  · rw [y2Branch_eq_sqrtUnit3 p.toChartU.hz₂]
    apply eq_sqrtUnit3_of_sq
    · apply PadicInt.coe_inj.mp
      have he := congrArg (Polynomial.eval (p.toChartU.z₂ : Q3)) hK
      have hroot : (p.toChartU.z₂ : Q3) ^ 2 + (p.u₁ : Q3) * (p.toChartU.z₂ : Q3) + (p.u₀ : Q3) = 0 := by
        have h1 : (p.u₁ : Q3) = -((p.toChartU.z₁ : Q3) + (p.toChartU.z₂ : Q3)) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hsum
          simp only [PadicInt.coe_add, PadicInt.coe_neg, ratToZ3_coe, u1z] at this
          linear_combination this
        have h0 : (p.u₀ : Q3) = (p.toChartU.z₁ : Q3) * (p.toChartU.z₂ : Q3) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hprod
          simpa [ratToZ3_coe, u0z] using this.symm
        rw [h1, h0]; ring
      simp only [Polynomial.eval_sub, eval_fCurvePoly, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_C, Polynomial.eval_X,
        ratCastHom_apply, hroot, zero_mul] at he
      rw [coe_eq_ringHom_Z3, coe_eq_ringHom_Z3]
      simp only [fEvalR, coe_eq_ringHom_Z3, map_add, map_sub, map_mul, map_pow, map_neg,
        map_ofNat] at he ⊢
      change ((p.v₁ : Q3) * PadicInt.Coe.ringHom p.toChartU.z₂ + (p.v₀ : Q3)) ^ 2 = _
      linear_combination -he
    · simp only [map_add, map_mul, v1z, v0z, p.hv₁_mod, p.hv₀_mod, p.toChartU.hz₂]; decide

/-- Cantor addition on `ChartUQ`, proved simultaneously compatible with `addU` and `IdealEquiv`. -/
theorem exists_addUQ (p q : ChartUQ) :
    ∃ r : ChartUQ,
      r.toChartU = addU p.toChartU q.toChartU ∧
      IdealEquiv (p.toIdeal * q.toIdeal) (E0_z_ideal * r.toIdeal) := by
  -- Step 1 over `ℚ`: construct the unique cubic `A` mod `p.U * q.U`
  have hr_ne : quadRes p.u₁ p.u₀ (p.v₁ + q.v₁) (p.v₀ + q.v₀) ≠ 0 := by
    intro h0
    set u1z := ratToZ3 p.u₁ p.hu₁_int
    set u0z := ratToZ3 p.u₀ p.hu₀_int
    set v1z := ratToZ3 p.v₁ p.hv₁_int + ratToZ3 q.v₁ q.hv₁_int
    set v0z := ratToZ3 p.v₀ p.hv₀_int + ratToZ3 q.v₀ q.hv₀_int
    have hZ : quadRes u1z u0z v1z v0z = 0 := by
      apply PadicInt.coe_inj.mp
      have h0Q := congrArg (fun x : ℚ => (x : Q3)) h0
      simpa [quadRes, u1z, u0z, v1z, v0z] using h0Q
    have hmod := congrArg PadicInt.toZMod hZ
    simp only [quadRes, u1z, u0z, v1z, v0z, map_sub, map_add, map_mul, map_pow, map_zero,
      p.hu₁_mod, p.hu₀_mod, p.hv₁_mod, p.hv₀_mod, q.hv₁_mod, q.hv₀_mod] at hmod
    exact (by decide : (0 + 0 : ZMod 3) ^ 2 * 2 - (0 + 0) * (1 + 1) * 0 + (1 + 1) ^ 2 ≠ 0) hmod
  obtain ⟨S, T, hST⟩ := quad_linear_coprime hr_ne
  have hVpVq : Polynomial.C (p.v₁ + q.v₁) * Polynomial.X + Polynomial.C (p.v₀ + q.v₀) =
      p.V + q.V := by
    simp only [ChartUQ.V, map_add]; ring
  rw [hVpVq] at hST
  set d1g := EuclideanDomain.gcd p.U q.U
  set e1g := EuclideanDomain.gcdA p.U q.U
  set e2g := EuclideanDomain.gcdB p.U q.U
  have hg_bez : d1g = p.U * e1g + q.U * e2g := EuclideanDomain.gcd_eq_gcd_ab p.U q.U
  obtain ⟨g₁, hg₁⟩ := EuclideanDomain.gcd_dvd_left p.U q.U
  set s₁ := S * g₁ * e1g
  set s₂ := S * g₁ * e2g
  set s₃ := T
  have hcop3 : s₁ * p.U + s₂ * q.U + s₃ * (p.V + q.V) = 1 := by
    calc s₁ * p.U + s₂ * q.U + s₃ * (p.V + q.V)
        = S * (g₁ * (p.U * e1g + q.U * e2g)) + T * (p.V + q.V) := by ring
      _ = S * (g₁ * d1g) + T * (p.V + q.V) := by rw [← hg_bez]
      _ = S * p.U + T * (p.V + q.V) := by rw [mul_comm g₁ d1g, ← hg₁]
      _ = 1 := hST
  set A₀ : Polynomial ℚ := s₁ * p.U * q.V + s₂ * q.U * p.V + s₃ * (p.V * q.V + fCurve)
  have hUpUq_monic : (p.U * q.U).Monic := p.U_monic.mul q.U_monic
  set A : Polynomial ℚ := A₀ %ₘ (p.U * q.U)
  have hA_mod : p.U * q.U ∣ A₀ - A := by
    refine ⟨A₀ /ₘ (p.U * q.U), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div A₀ (p.U * q.U)
    linear_combination -hdiv
  have hA_deg : A.degree < 4 := by
    have hlt := Polynomial.degree_modByMonic_lt A₀ hUpUq_monic
    have hd : (p.U * q.U).degree = 4 := by
      rw [Polynomial.degree_eq_natDegree hUpUq_monic.ne_zero,
        Polynomial.natDegree_mul p.U_monic.ne_zero q.U_monic.ne_zero,
        p.U_natDegree, q.U_natDegree]
      rfl
    rwa [hd] at hlt
  have hA_p : p.U ∣ A - p.V := by
    have h0 : p.U ∣ A₀ - p.V := by
      have heq : A₀ - p.V = s₁ * p.U * (q.V - p.V) + s₃ * (fCurve - p.V ^ 2) := by
        simp only [A₀]; linear_combination p.V * hcop3
      rw [heq]
      exact dvd_add ⟨s₁ * (q.V - p.V), by ring⟩ (dvd_mul_of_dvd_right p.U_dvd _)
    have h1 : p.U ∣ A₀ - A := dvd_trans (dvd_mul_right p.U q.U) hA_mod
    simpa [sub_sub_sub_cancel_left] using dvd_sub h0 h1
  have hA_q : q.U ∣ A - q.V := by
    have h0 : q.U ∣ A₀ - q.V := by
      have heq : A₀ - q.V = s₂ * q.U * (p.V - q.V) + s₃ * (fCurve - q.V ^ 2) := by
        simp only [A₀]; linear_combination q.V * hcop3
      rw [heq]
      exact dvd_add ⟨s₂ * (p.V - q.V), by ring⟩ (dvd_mul_of_dvd_right q.U_dvd _)
    have h1 : q.U ∣ A₀ - A := dvd_trans (dvd_mul_left q.U p.U) hA_mod
    simpa [sub_sub_sub_cancel_left] using dvd_sub h0 h1
  have hA_sq : p.U * q.U ∣ fCurve - A ^ 2 := by
    have h1 : p.U * q.U ∣ (A - p.V) * (A - q.V) := mul_dvd_mul hA_p hA_q
    have h2 : p.U * q.U ∣ A₀ * (p.V + q.V) - (p.V * q.V + fCurve) := by
      have heq : A₀ * (p.V + q.V) - (p.V * q.V + fCurve) =
          -s₁ * p.U * (fCurve - q.V ^ 2) - s₂ * q.U * (fCurve - p.V ^ 2) := by
        linear_combination (p.V * q.V + fCurve) * hcop3
      rw [heq]
      obtain ⟨Kp, hKp⟩ := p.U_dvd
      obtain ⟨Kq, hKq⟩ := q.U_dvd
      rw [hKp, hKq]
      exact ⟨-s₁ * Kq - s₂ * Kp, by ring⟩
    have h3 : p.U * q.U ∣ A * (p.V + q.V) - (p.V * q.V + fCurve) := by
      have hsub := dvd_sub h2 (dvd_mul_of_dvd_left hA_mod (p.V + q.V))
      simpa [sub_mul] using hsub
    have hcomb : fCurve - A ^ 2 =
        -((A - p.V) * (A - q.V)) - (A * (p.V + q.V) - (p.V * q.V + fCurve)) := by ring
    rw [hcomb]
    exact dvd_sub (dvd_neg.mpr h1) h3
  -- Compare `A` in `Polynomial Q3` with the Step-1 cubic `A_Z3` from `p.toChartU, q.toChartU`
  set pz := p.toChartU
  set qz := q.toChartU
  set m₁ := divDiffZ3 y1Series (pz.z₁ - 1) (qz.z₁ - 1)
  set m₂ := divDiffZ3 y2Series (pz.z₂ - inv2Z3) (qz.z₂ - inv2Z3)
  set det := quadRes (-(pz.z₂ + qz.z₂)) (pz.z₂ * qz.z₂)
    (-(pz.z₁ + qz.z₁) - -(pz.z₂ + qz.z₂)) (pz.z₁ * qz.z₁ - pz.z₂ * qz.z₂)
  have hdet_ne : PadicInt.toZMod det ≠ 0 := by rw [(step1_mod3_units pz qz).1]; decide
  set invDet := invUnitZ3 hdet_ne
  set d10 := mkStep1 pz.z₁ qz.z₁ pz.z₂ qz.z₂ (y1Branch pz.z₁) (y2Branch pz.z₂) m₁ m₂ invDet 0
  have ha3_mod : PadicInt.toZMod d10.a3 = 2 := by
    have hinvD : PadicInt.toZMod invDet = 1 :=
      toZMod_invUnitZ3_of_eq_one (step1_mod3_units pz qz).1 hdet_ne
    simp only [d10, mkStep1, map_mul, map_sub, map_add, map_neg, pz.hz₁, qz.hz₁, pz.hz₂, qz.hz₂,
      toZMod_y1Branch pz.hz₁, toZMod_y2Branch pz.hz₂, hinvD]
    rw [(step1_mod3_units pz qz).2.1, (step1_mod3_units pz qz).2.2]; decide
  have ha3_ne : PadicInt.toZMod d10.a3 ≠ 0 := by rw [ha3_mod]; decide
  set invA3 := invUnitZ3 ha3_ne
  set d1 := mkStep1 pz.z₁ qz.z₁ pz.z₂ qz.z₂ (y1Branch pz.z₁) (y2Branch pz.z₂) m₁ m₂ invDet invA3
  have hspec1 := mkStep1_spec pz.z₁ qz.z₁ pz.z₂ qz.z₂ (y1Branch pz.z₁) (y2Branch pz.z₂) m₁ m₂
    invDet invA3 (mul_invUnitZ3 hdet_ne) (mul_invUnitZ3 ha3_ne)
    (branch_quad_dvd_f_sub_L_sq pz.z₁ qz.z₁ (y1Branch pz.z₁) (y1Branch qz.z₁) m₁
      (y1Branch_sq pz.hz₁)
      (by
        have hp1 : ‖pz.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, pz.hz₁, map_one, sub_self]
        have hq1 : ‖qz.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, qz.hz₁, map_one, sub_self]
        simpa [y1Branch, m₁] using divDiffZ3_spec y1Series hp1 hq1)
      (divDiffZ3_f1_eq pz.z₁ qz.z₁ pz.hz₁ qz.hz₁))
    (branch_quad_dvd_f_sub_L_sq pz.z₂ qz.z₂ (y2Branch pz.z₂) (y2Branch qz.z₂) m₂
      (y2Branch_sq pz.hz₂)
      (by
        have hp2 : ‖pz.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, pz.hz₂, toZMod_inv2Z3, sub_self]
        have hq2 : ‖qz.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, qz.hz₂, toZMod_inv2Z3, sub_self]
        simpa [y2Branch, m₂] using divDiffZ3_spec y2Series hp2 hq2)
      (divDiffZ3_f2_eq pz.z₂ qz.z₂ pz.hz₂ qz.hz₂))
  set A_Z3 : Polynomial Z3 := Polynomial.C d1.a3 * Polynomial.X ^ 3 +
    Polynomial.C d1.A2 * Polynomial.X ^ 2 + Polynomial.C d1.A1 * Polynomial.X + Polynomial.C d1.A0
  set AQ : Polynomial Q3 := A.map (Rat.castHom Q3)
  set AZQ : Polynomial Q3 := A_Z3.map PadicInt.Coe.ringHom
  -- Show `AQ = AZQ` in `Polynomial Q3`
  have hAQ_eq_AZQ : AQ = AZQ := by
    set r1 : Q3 := (pz.z₁ : Q3)
    set r2 : Q3 := (qz.z₁ : Q3)
    set r3 : Q3 := (pz.z₂ : Q3)
    set r4 : Q3 := (qz.z₂ : Q3)
    have hUpQ : p.U.map (Rat.castHom Q3) = (Polynomial.X - Polynomial.C r1) *
        (Polynomial.X - Polynomial.C r3) := by
      have hsp := p.toChartU_sum_prod
      have h1 : (p.u₁ : Q3) = -(r1 + r3) := by
        have := congrArg (fun x : Z3 => (x : Q3)) hsp.1
        simp only [PadicInt.coe_add, PadicInt.coe_neg, ratToZ3_coe] at this
        linear_combination this
      have h0 : (p.u₀ : Q3) = r1 * r3 := by
        have := congrArg (fun x : Z3 => (x : Q3)) hsp.2
        simpa [ratToZ3_coe] using this.symm
      simp only [ChartUQ.U, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, ratCastHom_apply, h1, h0, map_neg, map_add, map_mul]
      ring
    have hUqQ : q.U.map (Rat.castHom Q3) = (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r4) := by
      have hsp := q.toChartU_sum_prod
      have h1 : (q.u₁ : Q3) = -(r2 + r4) := by
        have := congrArg (fun x : Z3 => (x : Q3)) hsp.1
        simp only [PadicInt.coe_add, PadicInt.coe_neg, ratToZ3_coe] at this
        linear_combination this
      have h0 : (q.u₀ : Q3) = r2 * r4 := by
        have := congrArg (fun x : Z3 => (x : Q3)) hsp.2
        simpa [ratToZ3_coe] using this.symm
      simp only [ChartUQ.U, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, ratCastHom_apply, h1, h0, map_neg, map_add, map_mul]
      ring
    have hQ4_dvd_AQ : ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)) ∣
        (fCurvePoly Q3 - AQ ^ 2) := by
      have hd := Polynomial.map_dvd (Rat.castHom Q3) hA_sq
      rw [Polynomial.map_mul, hUpQ, hUqQ, Polynomial.map_sub, fCurve_eq_fCurvePoly,
        fCurvePoly_map, Polynomial.map_pow] at hd
      obtain ⟨K, hK⟩ := hd
      exact ⟨K, by linear_combination hK⟩
    have hQ4_dvd_AZQ : ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)) ∣
        (fCurvePoly Q3 - AZQ ^ 2) := by
      have hfac := congrArg (Polynomial.map PadicInt.Coe.ringHom) hspec1.2.2.1
      simp only [Polynomial.map_sub, Polynomial.map_pow, fCurvePoly_map, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C] at hfac
      refine ⟨-(Polynomial.C ((d1.a3 ^ 2 : Z3) : Q3) *
        (Polynomial.X ^ 2 + Polynomial.C (d1.w1 : Q3) * Polynomial.X + Polynomial.C (d1.w0 : Q3))), ?_⟩
      have hfac' : AZQ ^ 2 - fCurvePoly Q3 =
          Polynomial.C ((d1.a3 ^ 2 : Z3) : Q3) *
            (((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2)) *
             ((Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4))) *
            (Polynomial.X ^ 2 + Polynomial.C (d1.w1 : Q3) * Polynomial.X +
              Polynomial.C (d1.w0 : Q3)) := by
        simpa [AZQ, A_Z3, r1, r2, r3, r4, Polynomial.map_add, Polynomial.map_sub,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hfac
      linear_combination -hfac'
    have hQ4_dvd_prod : ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)) ∣
        ((AQ - AZQ) * (AQ + AZQ)) := by
      have hsub := dvd_sub hQ4_dvd_AZQ hQ4_dvd_AQ
      simpa [show (fCurvePoly Q3 - AZQ ^ 2) - (fCurvePoly Q3 - AQ ^ 2) =
        (AQ - AZQ) * (AQ + AZQ) by ring] using hsub
    -- Check `(AQ + AZQ).eval r_i ≠ 0` for `i = 1, 2, 3, 4`
    have hev_AQ : AQ.eval r1 = (y1Branch pz.z₁ : Q3) ∧ AQ.eval r2 = (y1Branch qz.z₁ : Q3) ∧
        AQ.eval r3 = (y2Branch pz.z₂ : Q3) ∧ AQ.eval r4 = (y2Branch qz.z₂ : Q3) := by
      have hpQ := Polynomial.map_dvd (Rat.castHom Q3) hA_p
      have hqQ := Polynomial.map_dvd (Rat.castHom Q3) hA_q
      rw [hUpQ, Polynomial.map_sub] at hpQ
      rw [hUqQ, Polynomial.map_sub] at hqQ
      obtain ⟨Kp, hKp⟩ := hpQ
      obtain ⟨Kq, hKq⟩ := hqQ
      have hpV := p.V_eval_roots
      have hqV := q.V_eval_roots
      refine ⟨?_, ?_, ?_, ?_⟩
      · have he := congrArg (Polynomial.eval r1) hKp
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul] at he
        have hV : (p.V.map (Rat.castHom Q3)).eval r1 = (y1Branch pz.z₁ : Q3) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hpV.1
          simpa [ChartUQ.V, r1, pz, ratToZ3_coe] using this
        linear_combination he + hV
      · have he := congrArg (Polynomial.eval r2) hKq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul] at he
        have hV : (q.V.map (Rat.castHom Q3)).eval r2 = (y1Branch qz.z₁ : Q3) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hqV.1
          simpa [ChartUQ.V, r2, qz, ratToZ3_coe] using this
        linear_combination he + hV
      · have he := congrArg (Polynomial.eval r3) hKp
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, mul_zero, zero_mul] at he
        have hV : (p.V.map (Rat.castHom Q3)).eval r3 = (y2Branch pz.z₂ : Q3) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hpV.2
          simpa [ChartUQ.V, r3, pz, ratToZ3_coe] using this
        linear_combination he + hV
      · have he := congrArg (Polynomial.eval r4) hKq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, mul_zero, zero_mul] at he
        have hV : (q.V.map (Rat.castHom Q3)).eval r4 = (y2Branch qz.z₂ : Q3) := by
          have := congrArg (fun x : Z3 => (x : Q3)) hqV.2
          simpa [ChartUQ.V, r4, qz, ratToZ3_coe] using this
        linear_combination he + hV
    have hev_AZ : A_Z3.eval pz.z₁ = y1Branch pz.z₁ ∧ A_Z3.eval qz.z₁ = y1Branch qz.z₁ ∧
        A_Z3.eval pz.z₂ = y2Branch pz.z₂ ∧ A_Z3.eval qz.z₂ = y2Branch qz.z₂ := by
      have h1 : (Polynomial.X - Polynomial.C pz.z₁) * (Polynomial.X - Polynomial.C qz.z₁) ∣
          A_Z3 - (Polynomial.C m₁ * Polynomial.X + Polynomial.C (y1Branch pz.z₁ - m₁ * pz.z₁)) :=
        hspec1.1
      have h2 : (Polynomial.X - Polynomial.C pz.z₂) * (Polynomial.X - Polynomial.C qz.z₂) ∣
          A_Z3 - (Polynomial.C m₂ * Polynomial.X + Polynomial.C (y2Branch pz.z₂ - m₂ * pz.z₂)) :=
        hspec1.2.1
      obtain ⟨K1, hK1⟩ := h1
      obtain ⟨K2, hK2⟩ := h2
      have hm1_spec : (pz.z₁ - qz.z₁) * m₁ = y1Branch pz.z₁ - y1Branch qz.z₁ := by
        have hp1 : ‖pz.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, pz.hz₁, map_one, sub_self]
        have hq1 : ‖qz.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, qz.hz₁, map_one, sub_self]
        simpa [y1Branch, m₁] using divDiffZ3_spec y1Series hp1 hq1
      have hm2_spec : (pz.z₂ - qz.z₂) * m₂ = y2Branch pz.z₂ - y2Branch qz.z₂ := by
        have hp2 : ‖pz.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, pz.hz₂, toZMod_inv2Z3, sub_self]
        have hq2 : ‖qz.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, qz.hz₂, toZMod_inv2Z3, sub_self]
        simpa [y2Branch, m₂] using divDiffZ3_spec y2Series hp2 hq2
      refine ⟨?_, ?_, ?_, ?_⟩
      · have he := congrArg (Polynomial.eval pz.z₁) hK1
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, sub_self, zero_mul] at he; linear_combination he
      · have he := congrArg (Polynomial.eval qz.z₁) hK1
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, sub_self, mul_zero, zero_mul] at he; linear_combination he - hm1_spec
      · have he := congrArg (Polynomial.eval pz.z₂) hK2
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, sub_self, zero_mul] at he; linear_combination he
      · have he := congrArg (Polynomial.eval qz.z₂) hK2
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, sub_self, mul_zero, zero_mul] at he; linear_combination he - hm2_spec
    have hne_of_mod1 : ∀ y : Z3, PadicInt.toZMod y = 1 → (y : Q3) + (y : Q3) ≠ 0 := by
      intro y hy h0
      have hZ : (2 : Z3) * y = 0 := by
        apply PadicInt.coe_inj.mp
        simpa [two_mul] using h0
      have hm := congrArg PadicInt.toZMod hZ
      rw [map_mul, map_ofNat, hy, map_zero] at hm
      exact (by decide : (2 : ZMod 3) * 1 ≠ 0) hm
    have hne1 : (AQ + AZQ).eval r1 ≠ 0 := by
      rw [Polynomial.eval_add, hev_AQ.1]
      change (y1Branch pz.z₁ : Q3) + (A_Z3.map PadicInt.Coe.ringHom).eval (PadicInt.Coe.ringHom pz.z₁) ≠ 0
      rw [Polynomial.eval_map_apply, hev_AZ.1]
      exact hne_of_mod1 _ (toZMod_y1Branch pz.hz₁)
    have hne2 : (AQ + AZQ).eval r2 ≠ 0 := by
      rw [Polynomial.eval_add, hev_AQ.2.1]
      change (y1Branch qz.z₁ : Q3) + (A_Z3.map PadicInt.Coe.ringHom).eval (PadicInt.Coe.ringHom qz.z₁) ≠ 0
      rw [Polynomial.eval_map_apply, hev_AZ.2.1]
      exact hne_of_mod1 _ (toZMod_y1Branch qz.hz₁)
    have hne3 : (AQ + AZQ).eval r3 ≠ 0 := by
      rw [Polynomial.eval_add, hev_AQ.2.2.1]
      change (y2Branch pz.z₂ : Q3) + (A_Z3.map PadicInt.Coe.ringHom).eval (PadicInt.Coe.ringHom pz.z₂) ≠ 0
      rw [Polynomial.eval_map_apply, hev_AZ.2.2.1]
      exact hne_of_mod1 _ (toZMod_y2Branch pz.hz₂)
    have hne4 : (AQ + AZQ).eval r4 ≠ 0 := by
      rw [Polynomial.eval_add, hev_AQ.2.2.2]
      change (y2Branch qz.z₂ : Q3) + (A_Z3.map PadicInt.Coe.ringHom).eval (PadicInt.Coe.ringHom qz.z₂) ≠ 0
      rw [Polynomial.eval_map_apply, hev_AZ.2.2.2]
      exact hne_of_mod1 _ (toZMod_y2Branch qz.hz₂)
    -- Cancel the 4 linear factors one by one from `(AQ - AZQ) * (AQ + AZQ)`
    have hlin_ne : ∀ r : Q3, (Polynomial.X - Polynomial.C r : Polynomial Q3) ≠ 0 :=
      fun r => Polynomial.X_sub_C_ne_zero r
    obtain ⟨K0, hK0⟩ := hQ4_dvd_prod
    have hd1 : (Polynomial.X - Polynomial.C r1) ∣ (AQ - AZQ) :=
      dvd_linear_cancel ⟨(Polynomial.X - Polynomial.C r2) * (Polynomial.X - Polynomial.C r3) *
        (Polynomial.X - Polynomial.C r4) * K0, by linear_combination hK0⟩ hne1
    obtain ⟨D1, hD1⟩ := hd1
    have hK1 : D1 * (AQ + AZQ) = (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) * K0 := by
      apply mul_left_cancel₀ (hlin_ne r1)
      linear_combination hK0 - (AQ + AZQ) * hD1
    have hd2 : (Polynomial.X - Polynomial.C r2) ∣ D1 :=
      dvd_linear_cancel ⟨(Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) * K0,
        by linear_combination hK1⟩ hne2
    obtain ⟨D2, hD2⟩ := hd2
    have hK2 : D2 * (AQ + AZQ) = (Polynomial.X - Polynomial.C r3) *
        (Polynomial.X - Polynomial.C r4) * K0 := by
      apply mul_left_cancel₀ (hlin_ne r2)
      linear_combination hK1 - (AQ + AZQ) * hD2
    have hd3 : (Polynomial.X - Polynomial.C r3) ∣ D2 :=
      dvd_linear_cancel ⟨(Polynomial.X - Polynomial.C r4) * K0, by linear_combination hK2⟩ hne3
    obtain ⟨D3, hD3⟩ := hd3
    have hK3 : D3 * (AQ + AZQ) = (Polynomial.X - Polynomial.C r4) * K0 := by
      apply mul_left_cancel₀ (hlin_ne r3)
      linear_combination hK2 - (AQ + AZQ) * hD3
    have hd4 : (Polynomial.X - Polynomial.C r4) ∣ D3 :=
      dvd_linear_cancel ⟨K0, hK3⟩ hne4
    obtain ⟨D4, hD4⟩ := hd4
    have hQ4_dvd_diff : ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)) ∣ (AQ - AZQ) :=
      ⟨D4, by rw [hD1, hD2, hD3, hD4]; ring⟩
    have hdiff_deg : (AQ - AZQ).degree <
        ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
         (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)).degree := by
      have hQ4d : ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
          (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)).degree = 4 := by
        simp only [Polynomial.degree_mul, Polynomial.degree_X_sub_C]; rfl
      rw [hQ4d]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_map_le).trans_lt hA_deg
      · have hAZd : A_Z3.degree ≤ 3 := by
          refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
          refine (Polynomial.degree_add_le _ _).trans (max_le ?_
            ((Polynomial.degree_C_mul_X_le _).trans (by decide)))
          refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans le_rfl
          · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by decide)
        exact (Polynomial.degree_map_le).trans_lt (hAZd.trans_lt (by decide))
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hQ4_dvd_diff hdiff_deg)
  -- Extract coefficients of `A` and match with `d1`
  set a3Q : ℚ := A.coeff 3
  set A2Q : ℚ := A.coeff 2
  set A1Q : ℚ := A.coeff 1
  set A0Q : ℚ := A.coeff 0
  have hA_form : A = Polynomial.C a3Q * Polynomial.X ^ 3 + Polynomial.C A2Q * Polynomial.X ^ 2 +
      Polynomial.C A1Q * Polynomial.X + Polynomial.C A0Q := by
    ext n
    rcases n with _ | _ | _ | _ | n
    · simp [A0Q]
    · simp [A1Q]
    · simp [A2Q]
    · simp [a3Q]
    · have hn4 : (4 : ℕ) ≤ n + 4 := by omega
      have hlt : A.degree < ((n + 4 : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hA_deg (WithBot.coe_le_coe.mpr hn4)
      rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
      simp
  have hcA : (a3Q : Q3) = (d1.a3 : Q3) ∧ (A2Q : Q3) = (d1.A2 : Q3) ∧
      (A1Q : Q3) = (d1.A1 : Q3) ∧ (A0Q : Q3) = (d1.A0 : Q3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congrArg (fun P => P.coeff 3) hAQ_eq_AZQ
      simpa [AQ, AZQ, A_Z3, a3Q] using h
    · have h := congrArg (fun P => P.coeff 2) hAQ_eq_AZQ
      simpa [AQ, AZQ, A_Z3, A2Q] using h
    · have h := congrArg (fun P => P.coeff 1) hAQ_eq_AZQ
      simpa [AQ, AZQ, A_Z3, A1Q] using h
    · have h := congrArg (fun P => P.coeff 0) hAQ_eq_AZQ
      simpa [AQ, AZQ, A_Z3, A0Q] using h
  have ha3Q_ne : a3Q ≠ 0 := by
    intro h0
    have hZ : d1.a3 = 0 := PadicInt.coe_inj.mp (by rw [← hcA.1, h0, Rat.cast_zero, PadicInt.coe_zero])
    have ha3eq : d10.a3 = d1.a3 := rfl
    exact ha3_ne (by rw [ha3eq, hZ, map_zero])
  -- Compute Step-1 residual `(w1Q, w0Q, v1Q, v0Q)` over `ℚ` using `cubic_sq_sub_f_factor`
  set s3Q : ℚ := p.u₁ + q.u₁
  set s2Q : ℚ := p.u₀ + q.u₀ + p.u₁ * q.u₁
  set s1Q : ℚ := p.u₁ * q.u₀ + p.u₀ * q.u₁
  set s0Q : ℚ := p.u₀ * q.u₀
  have hUpUq_exp : p.U * q.U = Polynomial.X ^ 4 + Polynomial.C s3Q * Polynomial.X ^ 3 +
      Polynomial.C s2Q * Polynomial.X ^ 2 + Polynomial.C s1Q * Polynomial.X + Polynomial.C s0Q := by
    simp only [ChartUQ.U, s3Q, s2Q, s1Q, s0Q, map_add, map_mul]; ring
  have hfac1Q := cubic_sq_sub_f_factor a3Q A2Q A1Q A0Q a3Q⁻¹ s3Q s2Q s1Q s0Q
    (mul_inv_cancel₀ ha3Q_ne) (by
      rw [← hA_form, ← hUpUq_exp, ← fCurve_eq_fCurvePoly]
      exact dvd_neg.mp (by simpa [neg_sub] using hA_sq))
  set w1Q : ℚ := (2 * a3Q * A2Q + 16) * (a3Q⁻¹) ^ 2 - s3Q
  set w0Q : ℚ := (A2Q ^ 2 + 2 * a3Q * A1Q - 48) * (a3Q⁻¹) ^ 2 - s3Q * w1Q - s2Q
  set v1Q : ℚ := -(a3Q * (w1Q ^ 2 - w0Q) - A2Q * w1Q + A1Q)
  set v0Q : ℚ := -(a3Q * w1Q * w0Q - A2Q * w0Q + A0Q)
  set WQ : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C w1Q * Polynomial.X + Polynomial.C w0Q
  set VWQ : Polynomial ℚ := Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q
  have hfac1Q' : A ^ 2 - fCurve = Polynomial.C (a3Q ^ 2) * (p.U * q.U) * WQ := by
    simpa [← hA_form, ← hUpUq_exp, fCurve_eq_fCurvePoly, w1Q, w0Q, WQ] using hfac1Q
  have hWV1Q : WQ ∣ -A - VWQ := by
    refine ⟨Polynomial.C (-a3Q) * Polynomial.X + Polynomial.C (a3Q * w1Q - A2Q), ?_⟩
    rw [hA_form]
    exact (neg_cubic_mod_quad a3Q A2Q A1Q A0Q w1Q w0Q).trans (mul_comm _ _)
  have hW_dvd_Q : WQ ∣ fCurve - VWQ ^ 2 := by
    obtain ⟨kV, hkV⟩ := hWV1Q
    refine ⟨-Polynomial.C (a3Q ^ 2) * (p.U * q.U) + kV * (-A + VWQ), ?_⟩
    linear_combination -hfac1Q' + (-A + VWQ) * hkV
  -- Match `(w1Q, w0Q, v1Q, v0Q)` in `Q3` with `wZ := step1_U_U pz qz`
  set wZ : ChartW := step1_U_U pz qz
  have hinvA3_Q : ((a3Q⁻¹ : ℚ) : Q3) = (invA3 : Q3) := by
    have h1 : (a3Q : Q3) * ((a3Q⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ ha3Q_ne, Rat.cast_one]
    have h2 : (a3Q : Q3) * (invA3 : Q3) = 1 := by
      have ha3eq : d1.a3 = d10.a3 := rfl
      rw [hcA.1, ← PadicInt.coe_mul, ha3eq, mul_invUnitZ3 ha3_ne, PadicInt.coe_one]
    have ha3_Qne : (a3Q : Q3) ≠ 0 := Rat.cast_ne_zero.mpr ha3Q_ne
    exact mul_left_cancel₀ ha3_Qne (h1.trans h2.symm)
  have hs3Q_eq : (s3Q : Q3) = ((-(pz.z₁ + qz.z₁) + -(pz.z₂ + qz.z₂) : Z3) : Q3) := by
    have hp := p.toChartU_sum_prod
    have hq := q.toChartU_sum_prod
    have h1 := congrArg (fun x : Z3 => (x : Q3)) hp.1
    have h2 := congrArg (fun x : Z3 => (x : Q3)) hq.1
    simp only [s3Q, Rat.cast_add, PadicInt.coe_add, PadicInt.coe_neg, ratToZ3_coe] at h1 h2 ⊢
    linear_combination h1 + h2
  have hs2Q_eq : (s2Q : Q3) = ((pz.z₁ * qz.z₁ + pz.z₂ * qz.z₂ +
      -(pz.z₁ + qz.z₁) * -(pz.z₂ + qz.z₂) : Z3) : Q3) := by
    have hp := p.toChartU_sum_prod
    have hq := q.toChartU_sum_prod
    have h1 := congrArg (fun x : Z3 => (x : Q3)) hp.1
    have h2 := congrArg (fun x : Z3 => (x : Q3)) hp.2
    have h3 := congrArg (fun x : Z3 => (x : Q3)) hq.1
    have h4 := congrArg (fun x : Z3 => (x : Q3)) hq.2
    simp only [s2Q, Rat.cast_add, Rat.cast_mul, PadicInt.coe_add, PadicInt.coe_mul,
      PadicInt.coe_neg, ratToZ3_coe] at h1 h2 h3 h4 ⊢
    have hu1p : (p.u₁ : Q3) = -((pz.z₁ : Q3) + (pz.z₂ : Q3)) := by linear_combination h1
    have hu0p : (p.u₀ : Q3) = (pz.z₁ : Q3) * (pz.z₂ : Q3) := h2.symm
    have hu1q : (q.u₁ : Q3) = -((qz.z₁ : Q3) + (qz.z₂ : Q3)) := by linear_combination h3
    have hu0q : (q.u₀ : Q3) = (qz.z₁ : Q3) * (qz.z₂ : Q3) := h4.symm
    rw [hu1p, hu0p, hu1q, hu0q]; ring
  have hw1Q_eq : (w1Q : Q3) = (wZ.w₁ : Q3) := by
    have hwZ1 : wZ.w₁ = d1.w1 := rfl
    rw [hwZ1, coe_eq_ringHom_Z3]
    simp only [w1Q, d1, mkStep1, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat, map_sub, map_add, map_mul, map_pow, map_ofNat]
    change (2 * (a3Q : Q3) * (A2Q : Q3) + 16) * ((a3Q⁻¹ : ℚ) : Q3) ^ 2 - (s3Q : Q3) = _
    rw [hcA.1, hcA.2.1, hinvA3_Q, hs3Q_eq]
    simp only [coe_eq_ringHom_Z3, map_add, map_neg]
    rfl
  have hw0Q_eq : (w0Q : Q3) = (wZ.w₀ : Q3) := by
    have hwZ0 : wZ.w₀ = d1.w0 := rfl
    rw [hwZ0, coe_eq_ringHom_Z3]
    have hw1' : (w1Q : Q3) = (d1.w1 : Q3) := hw1Q_eq
    simp only [w0Q, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      hcA.1, hcA.2.1, hcA.2.2.1, hinvA3_Q, hs3Q_eq, hs2Q_eq, hw1']
    simp only [d1, mkStep1, coe_eq_ringHom_Z3, map_sub, map_add, map_mul, map_pow, map_ofNat,
      map_neg]
  have hv1Q_eq : (v1Q : Q3) = (wZ.v₁ : Q3) := by
    have hvZ1 : wZ.v₁ = d1.v1 := rfl
    rw [hvZ1]
    simp only [v1Q, Step1Data.v1, Rat.cast_neg, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, PadicInt.coe_neg, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
      PadicInt.coe_pow, hcA.1, hcA.2.1, hcA.2.2.1, hw1Q_eq, hw0Q_eq]
    rfl
  have hv0Q_eq : (v0Q : Q3) = (wZ.v₀ : Q3) := by
    have hvZ0 : wZ.v₀ = d1.v0 := rfl
    rw [hvZ0]
    simp only [v0Q, Step1Data.v0, Rat.cast_neg, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      PadicInt.coe_neg, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
      hcA.1, hcA.2.1, hcA.2.2.2, hw1Q_eq, hw0Q_eq]
    rfl
  -- Step 2 over `ℚ` using `mkStep2`, matching `step2_W_U wZ`
  have hW1_mod : PadicInt.toZMod (1 + wZ.w₁ + wZ.w₀) = 2 := by
    simp only [map_add, map_one, wZ.hw₁, wZ.hw₀]; decide
  have hW2_mod : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀) = 2 := by
    simp only [map_add, map_mul, map_pow, toZMod_inv2Z3, wZ.hw₁, wZ.hw₀]; decide
  have hW1_ne_Z : PadicInt.toZMod (1 + wZ.w₁ + wZ.w₀) ≠ 0 := by rw [hW1_mod]; decide
  have hW2_ne_Z : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀) ≠ 0 := by rw [hW2_mod]; decide
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3
    have h2ne : (2 : Q3) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne
    rw [h2]; norm_num
  have hW1Q_eq : ((1 + w1Q + w0Q : ℚ) : Q3) = ((1 + wZ.w₁ + wZ.w₀ : Z3) : Q3) := by
    simp [hw1Q_eq, hw0Q_eq]
  have hW2Q_eq : (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ) : Q3) =
      ((inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀ : Z3) : Q3) := by
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, PadicInt.coe_add, PadicInt.coe_mul,
      PadicInt.coe_pow, hinv2_Q, hw1Q_eq, hw0Q_eq]
  have hW1Q_ne : (1 + w1Q + w0Q : ℚ) ≠ 0 := fun h0 => by
    have hZ : (1 + wZ.w₁ + wZ.w₀ : Z3) = 0 :=
      PadicInt.coe_inj.mp (by rw [← hW1Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hW1_ne_Z (by rw [hZ, map_zero])
  have hW2Q_ne : ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ) ≠ 0 := fun h0 => by
    have hZ : (inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀ : Z3) = 0 :=
      PadicInt.coe_inj.mp (by rw [← hW2Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hW2_ne_Z (by rw [hZ, map_zero])
  set invW1Z := invUnitZ3 hW1_ne_Z
  set invW2Z := invUnitZ3 hW2_ne_Z
  have hinvW1_Q : (((1 + w1Q + w0Q : ℚ)⁻¹ : ℚ) : Q3) = (invW1Z : Q3) := by
    have hne : ((1 + w1Q + w0Q : ℚ) : Q3) ≠ 0 := Rat.cast_ne_zero.mpr hW1Q_ne
    apply mul_left_cancel₀ hne
    rw [← Rat.cast_mul, mul_inv_cancel₀ hW1Q_ne, Rat.cast_one, hW1Q_eq, ← PadicInt.coe_mul,
      mul_invUnitZ3 hW1_ne_Z, PadicInt.coe_one]
  have hinvW2_Q : ((((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ)⁻¹ : ℚ) : Q3) = (invW2Z : Q3) := by
    have hne : (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ) : Q3) ≠ 0 :=
      Rat.cast_ne_zero.mpr hW2Q_ne
    apply mul_left_cancel₀ hne
    rw [← Rat.cast_mul, mul_inv_cancel₀ hW2Q_ne, Rat.cast_one, hW2Q_eq, ← PadicInt.coe_mul,
      mul_invUnitZ3 hW2_ne_Z, PadicInt.coe_one]
  set d20Z := mkStep2 wZ.w₁ wZ.w₀ wZ.v₁ wZ.v₀ inv2Z3 invW1Z invW2Z 0
  have hb3_mod : PadicInt.toZMod d20Z.b3 = 1 := by
    have hinvW1 : PadicInt.toZMod invW1Z = 2 := toZMod_invUnitZ3_of_eq_two hW1_mod hW1_ne_Z
    have hinvW2 : PadicInt.toZMod invW2Z = 2 := toZMod_invUnitZ3_of_eq_two hW2_mod hW2_ne_Z
    simp only [d20Z, mkStep2, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hv₁, wZ.hv₀, hinvW1, hinvW2]
    decide
  have hb3_ne_Z : PadicInt.toZMod d20Z.b3 ≠ 0 := by rw [hb3_mod]; decide
  set invB3Z := invUnitZ3 hb3_ne_Z
  set d20Q := mkStep2 w1Q w0Q v1Q v0Q (1 / 2 : ℚ) (1 + w1Q + w0Q)⁻¹
    ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ 0
  have hb3Q_eq : (d20Q.b3 : Q3) = (d20Z.b3 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [d20Q, d20Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, hinv2_Q, hv1Q_eq, hv0Q_eq, hinvW1_Q, hinvW2_Q]
  have hb3Q_ne : d20Q.b3 ≠ 0 := fun h0 => by
    have hZ : d20Z.b3 = 0 := PadicInt.coe_inj.mp (by rw [← hb3Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hb3_ne_Z (by rw [hZ, map_zero])
  have hinvB3_Q : ((d20Q.b3⁻¹ : ℚ) : Q3) = (invB3Z : Q3) := by
    have hne : (d20Q.b3 : Q3) ≠ 0 := Rat.cast_ne_zero.mpr hb3Q_ne
    apply mul_left_cancel₀ hne
    rw [← Rat.cast_mul, mul_inv_cancel₀ hb3Q_ne, Rat.cast_one, hb3Q_eq, ← PadicInt.coe_mul,
      mul_invUnitZ3 hb3_ne_Z, PadicInt.coe_one]
  set d2Q := mkStep2 w1Q w0Q v1Q v0Q (1 / 2 : ℚ) (1 + w1Q + w0Q)⁻¹
    ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ d20Q.b3⁻¹
  set d2Z := mkStep2 wZ.w₁ wZ.w₀ wZ.v₁ wZ.v₀ inv2Z3 invW1Z invW2Z invB3Z
  have hspec2Q := mkStep2_spec w1Q w0Q v1Q v0Q (1 / 2 : ℚ) (1 + w1Q + w0Q)⁻¹
    ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ d20Q.b3⁻¹
    (by norm_num) (mul_inv_cancel₀ hW1Q_ne) (mul_inv_cancel₀ hW2Q_ne) (mul_inv_cancel₀ hb3Q_ne)
    (by rw [← fCurve_eq_fCurvePoly]; exact hW_dvd_Q)
  -- Match `d2Q` coefficients in `Q3` with `d2Z`
  have hu1Q_eq : (d2Q.u1 : Q3) = (d2Z.u1 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg, map_pow,
      map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hv1Q_eq, hv0Q_eq, hinvW1_Q, hinvW2_Q, hinvB3_Q]
  have hu0Q_eq : (d2Q.u0 : Q3) = (d2Z.u0 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg, map_pow,
      map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hw0Q_eq, hv1Q_eq, hv0Q_eq, hinvW1_Q, hinvW2_Q,
      hinvB3_Q]
  have hvu1Q_eq : (d2Q.vu1 : Q3) = (d2Z.vu1 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [Step2Data.vu1, d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul,
      map_neg, map_pow, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hw0Q_eq, hv1Q_eq, hv0Q_eq, hinvW1_Q, hinvW2_Q,
      hinvB3_Q]
  have hvu0Q_eq : (d2Q.vu0 : Q3) = (d2Z.vu0 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [Step2Data.vu0, d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul,
      map_neg, map_pow, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hw0Q_eq, hv1Q_eq, hv0Q_eq, hinvW1_Q, hinvW2_Q,
      hinvB3_Q]
  -- Mod-3 reductions of `d2Z`
  have hinvW1m : PadicInt.toZMod invW1Z = 2 := toZMod_invUnitZ3_of_eq_two hW1_mod hW1_ne_Z
  have hinvW2m : PadicInt.toZMod invW2Z = 2 := toZMod_invUnitZ3_of_eq_two hW2_mod hW2_ne_Z
  have hinvB3m : PadicInt.toZMod invB3Z = 1 := toZMod_invUnitZ3_of_eq_one hb3_mod hb3_ne_Z
  have hu1Z_mod : PadicInt.toZMod d2Z.u1 = 0 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m, hinvB3m]; decide
  have hu0Z_mod : PadicInt.toZMod d2Z.u0 = 2 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hw₀, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m, hinvB3m]; decide
  have hB2m : PadicInt.toZMod d2Z.B2 = 1 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m]; decide
  have hB1m : PadicInt.toZMod d2Z.B1 = 2 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hw₀, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m]; decide
  have hB0m : PadicInt.toZMod d2Z.B0 = 1 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₀, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m]; decide
  have hvu1Z_mod : PadicInt.toZMod d2Z.vu1 = 0 := by
    simp only [Step2Data.vu1, map_neg, map_add, map_sub, map_mul, map_pow,
      show PadicInt.toZMod d2Z.b3 = 1 from hb3_mod, hu1Z_mod, hu0Z_mod, hB2m, hB1m]; decide
  have hvu0Z_mod : PadicInt.toZMod d2Z.vu0 = 1 := by
    simp only [Step2Data.vu0, map_neg, map_add, map_sub, map_mul,
      show PadicInt.toZMod d2Z.b3 = 1 from hb3_mod, hu1Z_mod, hu0Z_mod, hB2m, hB0m]; decide
  obtain ⟨hu1_int, hu1_r⟩ := ratToZ3_of_eq_Z3 hu1Q_eq
  obtain ⟨hu0_int, hu0_r⟩ := ratToZ3_of_eq_Z3 hu0Q_eq
  obtain ⟨hvu1_int, hvu1_r⟩ := ratToZ3_of_eq_Z3 hvu1Q_eq
  obtain ⟨hvu0_int, hvu0_r⟩ := ratToZ3_of_eq_Z3 hvu0Q_eq
  let r : ChartUQ :=
    { u₁ := d2Q.u1
      u₀ := d2Q.u0
      v₁ := d2Q.vu1
      v₀ := d2Q.vu0
      hu₁_int := hu1_int
      hu₀_int := hu0_int
      hv₁_int := hvu1_int
      hv₀_int := hvu0_int
      hu₁_mod := by rw [hu1_r]; exact hu1Z_mod
      hu₀_mod := by rw [hu0_r]; exact hu0Z_mod
      hv₁_mod := by rw [hvu1_r]; exact hvu1Z_mod
      hv₀_mod := by rw [hvu0_r]; exact hvu0Z_mod
      hdvd := by rw [fCurve_eq_fCurvePoly]; exact hspec2Q.2.2.2.2.2 }
  refine ⟨r, ?_, ?_⟩
  · -- `r.toChartU = addU p.toChartU q.toChartU`
    apply ChartU.ext
    · change (-ratToZ3 d2Q.u1 hu1_int - sqrtUnit3 (ratToZ3 d2Q.u1 hu1_int ^ 2 -
          4 * ratToZ3 d2Q.u0 hu0_int)) * inv2Z3 = (step2_W_U wZ).z₁
      rw [hu1_r, hu0_r]; rfl
    · change (-ratToZ3 d2Q.u1 hu1_int + sqrtUnit3 (ratToZ3 d2Q.u1 hu1_int ^ 2 -
          4 * ratToZ3 d2Q.u0 hu0_int)) * inv2Z3 = (step2_W_U wZ).z₂
      rw [hu1_r, hu0_r]; rfl
  · -- `IdealEquiv (p.toIdeal * q.toIdeal) (E0_z_ideal * r.toIdeal)`
    have hStep1_eq : p.toIdeal * q.toIdeal = mumfordIdeal (p.U * q.U) A :=
      mumfordIdeal_mul_of_coprime hA_p hA_q hA_sq hcop3
    have hWQ_ne : WQ ≠ 0 := fun h0 => by
      have := congrArg (fun P => P.coeff 2) h0; simp [WQ] at this
    have hStep1_red : IdealEquiv (p.toIdeal * q.toIdeal) (mumfordIdeal WQ VWQ) := by
      rw [hStep1_eq]
      exact mumfordIdeal_reduce (pow_ne_zero 2 ha3Q_ne) hWQ_ne hfac1Q' hWV1Q
    -- Step 2 ideal relation: `mumfordIdeal WQ VWQ * mumfordIdeal E0UQ.U (-E0UQ.V) ~ r.toIdeal`
    set BQ : Polynomial ℚ := Polynomial.C d2Q.b3 * Polynomial.X ^ 3 +
      Polynomial.C d2Q.B2 * Polynomial.X ^ 2 + Polynomial.C d2Q.B1 * Polynomial.X +
      Polynomial.C d2Q.B0
    have hE0P_eq : ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) : Polynomial ℚ) =
        E0UQ.U := by
      rw [E0UQ_U_eq]
      have h32 : Polynomial.C (-3 / 2 : ℚ) = -(1 + Polynomial.C (1 / 2 : ℚ)) := by
        rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl, ← map_add, ← map_neg]; norm_num
      rw [h32]; ring
    have hE0V_eq : (-E0UQ.V : Polynomial ℚ) = Polynomial.C (-1 : ℚ) := by
      rw [E0UQ_V_eq, map_neg]
    have hB_E0 : E0UQ.U ∣ BQ - (-E0UQ.V) := by
      rw [← hE0P_eq, hE0V_eq]
      have hB1 : BQ.eval 1 = -1 := hspec2Q.2.1
      have hB2 : BQ.eval (1 / 2 : ℚ) = -1 := hspec2Q.2.2.1
      have h12 : ((1 : ℚ) - 1 / 2) * 2 = 1 := by norm_num
      have hd := poly_dvd_of_two_roots_unit (BQ - Polynomial.C (-1 : ℚ)) 1 (1 / 2 : ℚ) 2 h12
        (by rw [Polynomial.eval_sub, Polynomial.eval_C, hB1, sub_self])
        (by rw [Polynomial.eval_sub, Polynomial.eval_C, hB2, sub_self])
      simpa [map_one] using hd
    have hcop_WE0 : ∃ S₁ S₂ : Polynomial ℚ, S₁ * WQ + S₂ * E0UQ.U = 1 := by
      have hres : quadRes (-3 / 2 : ℚ) (1 / 2 : ℚ) (w1Q - (-3 / 2 : ℚ)) (w0Q - 1 / 2 : ℚ) *
          ((1 + w1Q + w0Q)⁻¹ * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹) = 1 := by
        have hq : quadRes (-3 / 2 : ℚ) (1 / 2 : ℚ) (w1Q - (-3 / 2 : ℚ)) (w0Q - 1 / 2 : ℚ) =
            (1 + w1Q + w0Q) * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q) := by
          simp only [quadRes]; ring
        rw [hq]
        calc (1 + w1Q + w0Q) * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q) *
              ((1 + w1Q + w0Q)⁻¹ * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹)
            = ((1 + w1Q + w0Q) * (1 + w1Q + w0Q)⁻¹) *
              (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q) *
               ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hW1Q_ne, mul_inv_cancel₀ hW2Q_ne, mul_one]
      have hcop := quad_coprime_of_res_unit w1Q w0Q (-3 / 2 : ℚ) (1 / 2 : ℚ) _ hres
      rw [← E0UQ_U_eq] at hcop
      exact ⟨_, _, hcop⟩
    obtain ⟨SW, SE, hcopWE⟩ := hcop_WE0
    have hfac2Q : BQ ^ 2 - fCurve = Polynomial.C (d2Q.b3 ^ 2) * (WQ * E0UQ.U) * r.U := by
      have h := hspec2Q.2.2.2.1
      rw [← fCurve_eq_fCurvePoly, hE0P_eq] at h
      exact h
    have hStep2_eq : mumfordIdeal WQ VWQ * mumfordIdeal E0UQ.U (-E0UQ.V) =
        mumfordIdeal (WQ * E0UQ.U) BQ :=
      mumfordIdeal_mul_of_coprime (S₁ := SW) (S₂ := SE) (S₃ := 0) hspec2Q.1 hB_E0
        ⟨-Polynomial.C (d2Q.b3 ^ 2) * r.U, by linear_combination -hfac2Q⟩
        (by rw [zero_mul, add_zero]; exact hcopWE)
    have hStep2_red : IdealEquiv (mumfordIdeal WQ VWQ * mumfordIdeal E0UQ.U (-E0UQ.V)) r.toIdeal := by
      rw [hStep2_eq]
      exact mumfordIdeal_reduce (pow_ne_zero 2 hb3Q_ne) r.U_monic.ne_zero hfac2Q hspec2Q.2.2.2.2.1
    -- Combine Step 1 and Step 2 and cancel `E0_z_ideal * mumfordIdeal E0UQ.U (-E0UQ.V)`
    have hcomb := ta_idealEquiv_trans
      (ta_idealEquiv_mul hStep1_red (ta_idealEquiv_refl (mumfordIdeal E0UQ.U (-E0UQ.V))))
      hStep2_red
    have hmulE0 := ta_idealEquiv_mul (ta_idealEquiv_refl E0_z_ideal) hcomb
    have hL : E0_z_ideal * (p.toIdeal * q.toIdeal * mumfordIdeal E0UQ.U (-E0UQ.V)) =
        Ideal.span {CoordRing.ofPoly E0UQ.U} * (p.toIdeal * q.toIdeal) := by
      calc E0_z_ideal * (p.toIdeal * q.toIdeal * mumfordIdeal E0UQ.U (-E0UQ.V))
          = (E0_z_ideal * mumfordIdeal E0UQ.U (-E0UQ.V)) * (p.toIdeal * q.toIdeal) := by ring
        _ = Ideal.span {CoordRing.ofPoly E0UQ.U} * (p.toIdeal * q.toIdeal) := by
            rw [E0_z_ideal_mul_conj]
    rw [hL] at hmulE0
    exact ta_idealEquiv_trans
      (ta_idealEquiv_symm (idealEquiv_principal_mul_left (ofPoly_ne_zero E0UQ.U_monic.ne_zero) _))
      hmulE0

/-- Concrete addition on `ChartUQ`. -/
noncomputable def addUQ (p q : ChartUQ) : ChartUQ :=
  Classical.choose (exists_addUQ p q)

lemma addUQ_toChartU (p q : ChartUQ) :
    (addUQ p q).toChartU = addU p.toChartU q.toChartU :=
  (Classical.choose_spec (exists_addUQ p q)).1

lemma addUQ_idealEquiv (p q : ChartUQ) :
    IdealEquiv (p.toIdeal * q.toIdeal) (E0_z_ideal * (addUQ p q).toIdeal) :=
  (Classical.choose_spec (exists_addUQ p q)).2

/-- Scalar multiplication `n • p` on `ChartUQ` (with `0 • p = E0UQ`). -/
noncomputable def smulUQ : ℕ → ChartUQ → ChartUQ
  | 0, _ => E0UQ
  | n + 1, p => addUQ p (smulUQ n p)

lemma smulUQ_idealEquiv (p : ChartUQ) (n : ℕ) :
    IdealEquiv (p.toIdeal ^ n * E0_z_ideal) (E0_z_ideal ^ n * (smulUQ n p).toIdeal) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, smulUQ, ← E0_z_ideal_eq_E0UQ]
    exact ta_idealEquiv_refl _
  | succ n ih =>
    have h1 : p.toIdeal ^ (n + 1) * E0_z_ideal = p.toIdeal * (p.toIdeal ^ n * E0_z_ideal) := by ring
    rw [h1]
    refine ta_idealEquiv_trans (ta_idealEquiv_mul (ta_idealEquiv_refl p.toIdeal) ih) ?_
    have h2 : p.toIdeal * (E0_z_ideal ^ n * (smulUQ n p).toIdeal) =
        E0_z_ideal ^ n * (p.toIdeal * (smulUQ n p).toIdeal) := by ring
    rw [h2]
    refine ta_idealEquiv_trans (ta_idealEquiv_mul (ta_idealEquiv_refl (E0_z_ideal ^ n))
      (addUQ_idealEquiv p (smulUQ n p))) ?_
    have h3 : E0_z_ideal ^ n * (E0_z_ideal * (addUQ p (smulUQ n p)).toIdeal) =
        E0_z_ideal ^ (n + 1) * (smulUQ (n + 1) p).toIdeal := by
      simp only [smulUQ]; ring
    rw [h3]
    exact ta_idealEquiv_refl _

lemma log0_smulUQ (p : ChartUQ) (n : ℕ) :
    log0 (smulUQ n p).toChartU = (n : Q3) * log0 p.toChartU := by
  induction n with
  | zero => simp [smulUQ, E0UQ_toChartU]
  | succ n ih =>
    rw [smulUQ, addUQ_toChartU, log0_addU, ih, Nat.cast_succ]
    ring

lemma log1_smulUQ (p : ChartUQ) (n : ℕ) :
    log1 (smulUQ n p).toChartU = (n : Q3) * log1 p.toChartU := by
  induction n with
  | zero => simp [smulUQ, E0UQ_toChartU]
  | succ n ih =>
    rw [smulUQ, addUQ_toChartU, log1_addU, ih, Nat.cast_succ]
    ring


end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
