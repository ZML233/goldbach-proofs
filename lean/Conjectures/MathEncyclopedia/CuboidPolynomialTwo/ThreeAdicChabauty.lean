import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicIdeal

/-!
# 11A + E0 Certification, Mod-27 Integrals, and Chabauty Bridge Theorem

This module certifies IdealEquiv (A_z_ideal ^ 11 * E0_z_ideal) p11A.toIdeal, computes
log0 and log1 on p11A modulo 27, constructs aChab and logOmega, and proves
A_z_infinite_order (unconditionally) and logOmega_eq_of_idealEquiv_mul (from RankLeOneOnFZ).
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

/-! ### Section 4: 6-Step Binary Cantor Certification of `11 A + E₀` -/

lemma poly_eq_of_eval_seven {P Q : Polynomial ℚ}
    (hP : P.natDegree ≤ 6) (hQ : Q.natDegree ≤ 6)
    (he : ∀ k : Fin 7, P.eval (k : ℚ) = Q.eval (k : ℚ)) : P = Q := by
  apply sub_eq_zero.mp
  by_contra hne
  set R := P - Q
  have hR_deg : R.natDegree ≤ 6 := (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  have hcard : (Finset.univ.image (fun k : Fin 7 => ((k : ℕ) : ℚ))).card ≤ R.roots.toFinset.card := by
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, he k, sub_self]
  have hinj : Function.Injective (fun k : Fin 7 => ((k : ℕ) : ℚ)) := fun a b h =>
    Fin.ext (Nat.cast_injective h)
  have h7 : (Finset.univ.image (fun k : Fin 7 => ((k : ℕ) : ℚ))).card = 7 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hle : R.roots.toFinset.card ≤ R.natDegree :=
    (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
  omega

lemma natDegree_linear_le (a b : ℚ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

lemma natDegree_quad_le (a b c : ℚ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

lemma natDegree_monic_quad_le (b c : ℚ) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

lemma natDegree_cubic_le (a b c d : ℚ) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree ≤ 3 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

/-- Explicit rational point `p11A = 11 A + E₀ = (z^2 - 63/64 z - 1/16, 129/128 z - 1/32)`
    in `ChartUQ`. -/
noncomputable def p11A : ChartUQ where
  u₁ := (-63 : ℤ) / (64 : ℕ)
  u₀ := (-1 : ℤ) / (16 : ℕ)
  v₁ := (129 : ℤ) / (128 : ℕ)
  v₀ := (-1 : ℤ) / (32 : ℕ)
  hu₁_int := norm_int_div_nat_le_one (by decide)
  hu₀_int := norm_int_div_nat_le_one (by decide)
  hv₁_int := norm_int_div_nat_le_one (by decide)
  hv₀_int := norm_int_div_nat_le_one (by decide)
  hu₁_mod := toZMod_ratToZ3 (by decide) _ 0 (by decide)
  hu₀_mod := toZMod_ratToZ3 (by decide) _ 2 (by decide)
  hv₁_mod := toZMod_ratToZ3 (by decide) _ 0 (by decide)
  hv₀_mod := toZMod_ratToZ3 (by decide) _ 1 (by decide)
  hdvd := by
    refine ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (129 / 4 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (-4417 / 256 : ℚ) * Polynomial.X + Polynomial.C (1 / 64 : ℚ), ?_⟩
    apply poly_eq_of_eval_seven
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega) ?_)
      exact (Polynomial.natDegree_pow_le).trans (by have := natDegree_linear_le ((129 : ℤ) / (128 : ℕ)) ((-1 : ℤ) / (32 : ℕ)); omega)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := natDegree_monic_quad_le ((-63 : ℤ) / (64 : ℕ)) ((-1 : ℤ) / (16 : ℕ))
      have h2 := natDegree_cubic_le (-16) (129 / 4) (-4417 / 256) (1 / 64)
      omega
    · intro k; fin_cases k <;> simp [fCurve] <;> norm_num

lemma pointIdeal_zero_sq :
    (pointIdeal (0 : ℚ) (0 : ℚ) : Ideal (CoordRing fCurve)) ^ 2 =
      Ideal.span {CoordRing.ofPoly Polynomial.X} := by
  rw [sq, pointIdeal_eq_mumfordIdeal]
  simp only [map_zero, sub_zero]
  apply le_antisymm
  · rw [mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp ha]
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · rw [mul_comm]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [Set.mem_singleton_iff.mp hb]
        have hsq : (CoordRing.genW : CoordRing fCurve) * CoordRing.genW =
            CoordRing.ofPoly Polynomial.X * CoordRing.ofPoly
              (Polynomial.C (-16 : ℚ) * Polynomial.X ^ 4 + Polynomial.C (48 : ℚ) * Polynomial.X ^ 3 +
               Polynomial.C (-48 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (16 : ℚ) * Polynomial.X + 1) := by
          rw [← sq, CoordRing.genW_sq, ← map_mul]
          congr 1; simp [fCurve]; ring
        rw [map_zero, sub_zero, hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    have hX : (CoordRing.ofPoly Polynomial.X : CoordRing fCurve) ∈ mumfordIdeal Polynomial.X 0 :=
      Ideal.subset_span (by simp)
    have hW : (CoordRing.genW : CoordRing fCurve) ∈ mumfordIdeal Polynomial.X 0 := by
      have h : (CoordRing.genW - CoordRing.ofPoly 0 : CoordRing fCurve) ∈ mumfordIdeal Polynomial.X 0 :=
        Ideal.subset_span (by simp)
      rwa [map_zero, sub_zero] at h
    have hcomb : (CoordRing.ofPoly Polynomial.X : CoordRing fCurve) =
        CoordRing.genW * CoordRing.genW +
        CoordRing.ofPoly (Polynomial.C (16 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (48 : ℚ) * Polynomial.X + Polynomial.C (-16 : ℚ)) *
          (CoordRing.ofPoly Polynomial.X * CoordRing.ofPoly Polynomial.X) := by
      rw [← sq, CoordRing.genW_sq, ← map_mul, ← map_mul, ← map_add]
      congr 1; simp [fCurve]; ring
    rw [hcomb]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hW hW)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hX hX))

private noncomputable def U1_11A : Polynomial ℚ := Polynomial.X - Polynomial.C (1 / 2 : ℚ)
private noncomputable def V1_11A : Polynomial ℚ := Polynomial.C 1
private noncomputable def U2_11A : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C (1 / 4 : ℚ)
private noncomputable def V2_11A : Polynomial ℚ := Polynomial.C 1
private noncomputable def U4_11A : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C 0
private noncomputable def V4_11A : Polynomial ℚ :=
  Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C 0
private noncomputable def U8_11A : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (-2 : ℚ) * Polynomial.X + Polynomial.C 1
private noncomputable def V8_11A : Polynomial ℚ :=
  Polynomial.C (-1 / 2 : ℚ) * Polynomial.X + Polynomial.C (-1 / 2 : ℚ)
private noncomputable def U10_11A : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (-341 / 225 : ℚ) * Polynomial.X + Polynomial.C (289 / 900 : ℚ)
private noncomputable def V10_11A : Polynomial ℚ :=
  Polynomial.C (-5792 / 3375 : ℚ) * Polynomial.X + Polynomial.C (4267 / 3375 : ℚ)
private noncomputable def U11_11A : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (-69 / 196 : ℚ) * Polynomial.X + Polynomial.C (-9 / 392 : ℚ)
private noncomputable def V11_11A : Polynomial ℚ :=
  Polynomial.C (-4085 / 2058 : ℚ) * Polynomial.X + Polynomial.C (-233 / 1372 : ℚ)

private lemma natDegree_sub_C_le (a : ℚ) : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

private lemma A2_eq_11A : A_z_ideal ^ 2 = mumfordIdeal U2_11A V2_11A := by
  have h1A : A_z_ideal = mumfordIdeal U1_11A V1_11A := rfl
  have hU1d : U1_11A.natDegree ≤ 1 := natDegree_sub_C_le (1 / 2)
  rw [sq, h1A]
  have h := mumfordIdeal_mul_of_coprime (U₁ := U1_11A) (V₁ := V1_11A) (U₂ := U1_11A) (V₂ := V1_11A)
    (A := V2_11A) (S₁ := 0) (S₂ := 0) (S₃ := Polynomial.C (1 / 2 : ℚ))
    ⟨0, by simp [V1_11A, V2_11A]⟩ ⟨0, by simp [V1_11A, V2_11A]⟩
    ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (32 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (-12 : ℚ) * Polynomial.X + Polynomial.C (-4 : ℚ), by
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega) (by simp [V2_11A]))
      · refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : (U1_11A * U1_11A).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
        have h2 := natDegree_cubic_le (-16) 32 (-12) (-4)
        omega
      · intro k; fin_cases k <;> simp [fCurve, U1_11A, V2_11A] <;> norm_num⟩
    (by simp only [V1_11A, zero_mul, zero_add, ← map_add, ← map_mul]; norm_num)
  rw [h]
  congr 1
  apply poly_eq_of_eval_seven
  · exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact (natDegree_monic_quad_le (-1) (1 / 4)).trans (by omega)
  · intro k; fin_cases k <;> simp [U1_11A, U2_11A] <;> norm_num

private lemma A4_equiv_11A : IdealEquiv (A_z_ideal ^ 4) (mumfordIdeal U4_11A V4_11A) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, A2_eq_11A]
  set A4 : Polynomial ℚ := Polynomial.C (4 : ℚ) * Polynomial.X ^ 3 +
    Polynomial.C (-8 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (5 : ℚ) * Polynomial.X + Polynomial.C 0
  have hA4d : A4.natDegree ≤ 3 := natDegree_cubic_le 4 (-8) 5 0
  have hU2d : U2_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-1) (1 / 4)
  have hU4d : U4_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-1) 0
  have hV4d : V4_11A.natDegree ≤ 1 := natDegree_linear_le (-1) 0
  have hmul : mumfordIdeal U2_11A V2_11A * mumfordIdeal U2_11A V2_11A =
      mumfordIdeal (U2_11A * U2_11A) A4 := by
    refine mumfordIdeal_mul_of_coprime (S₁ := 0) (S₂ := 0) (S₃ := Polynomial.C (1 / 2 : ℚ)) ?_ ?_ ?_ ?_
    · refine ⟨Polynomial.C (4 : ℚ) * Polynomial.X + Polynomial.C (-4 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp [V2_11A]))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le 4 (-4); omega)
      · intro k; fin_cases k <;> simp [A4, U2_11A, V2_11A] <;> norm_num
    · refine ⟨Polynomial.C (4 : ℚ) * Polynomial.X + Polynomial.C (-4 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp [V2_11A]))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le 4 (-4); omega)
      · intro k; fin_cases k <;> simp [A4, U2_11A, V2_11A] <;> norm_num
    · refine ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (16 : ℚ) * Polynomial.X + Polynomial.C 0, ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega)
          (Polynomial.natDegree_pow_le.trans (by omega)))
      · exact Polynomial.natDegree_mul_le.trans (by
          have h1 : (U2_11A * U2_11A).natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans (by omega)
          have h2 := natDegree_quad_le (-16) 16 0; omega)
      · intro k; fin_cases k <;> simp [fCurve, A4, U2_11A] <;> norm_num
    · simp only [V2_11A, zero_mul, zero_add, ← map_add, ← map_mul]; norm_num
  rw [hmul]
  refine mumfordIdeal_reduce (c := 16) (by norm_num) (fun h0 => by
    have := congrArg (Polynomial.eval 2) h0; simp [U4_11A] at this; norm_num at this) ?_ ?_
  · apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_pow_le.trans (by omega))
        (by rw [natDegree_fCurve]; omega))
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 : (Polynomial.C (16 : ℚ) * (U2_11A * U2_11A)).natDegree ≤ 4 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by omega))
        omega)
    · intro k; fin_cases k <;> simp [fCurve, A4, U2_11A, U4_11A] <;> norm_num
  · refine ⟨Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C (4 : ℚ), ?_⟩
    apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_neg]; omega) (by omega))
    · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-4) 4; omega)
    · intro k; fin_cases k <;> simp [A4, U4_11A, V4_11A] <;> norm_num

private lemma A8_equiv_11A : IdealEquiv (A_z_ideal ^ 8) (mumfordIdeal U8_11A V8_11A) := by
  have hV4d : V4_11A.natDegree ≤ 1 := natDegree_linear_le (-1) 0
  have hU8d : U8_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-2) 1
  have hV8d : V8_11A.natDegree ≤ 1 := natDegree_linear_le (-1 / 2) (-1 / 2)
  have h4A_split : mumfordIdeal U4_11A V4_11A = pointIdeal (0 : ℚ) 0 * pointIdeal (1 : ℚ) (-1) := by
    rw [pointIdeal_eq_mumfordIdeal, pointIdeal_eq_mumfordIdeal]
    have h := mumfordIdeal_mul_of_coprime
      (U₁ := Polynomial.X - Polynomial.C 0) (V₁ := Polynomial.C 0)
      (U₂ := Polynomial.X - Polynomial.C 1) (V₂ := Polynomial.C (-1))
      (A := V4_11A) (S₁ := 0) (S₂ := 0) (S₃ := Polynomial.C (-1))
      ⟨Polynomial.C (-1), by simp [V4_11A]⟩
      ⟨Polynomial.C (-1), by simp [V4_11A]; ring⟩
      ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (32 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (-16 : ℚ) * Polynomial.X + Polynomial.C (-1 : ℚ), by
        apply poly_eq_of_eval_seven
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega)
            (Polynomial.natDegree_pow_le.trans (by omega)))
        · exact Polynomial.natDegree_mul_le.trans (by
            have h1 : ((Polynomial.X - Polynomial.C (0 : ℚ)) * (Polynomial.X - Polynomial.C 1)).natDegree ≤ 2 :=
              Polynomial.natDegree_mul_le.trans (by
                have ha := natDegree_sub_C_le 0; have hb := natDegree_sub_C_le 1; omega)
            have h2 := natDegree_cubic_le (-16) 32 (-16) (-1); omega)
        · intro k; fin_cases k <;> simp [fCurve, V4_11A] <;> norm_num⟩
      (by simp)
    rw [h]
    congr 1
    simp [U4_11A]; ring
  have h8A_part : (pointIdeal (1 : ℚ) (-1) : Ideal (CoordRing fCurve)) ^ 2 = mumfordIdeal U8_11A V8_11A := by
    rw [sq, pointIdeal_eq_mumfordIdeal]
    have hX1d : (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree ≤ 1 := natDegree_sub_C_le 1
    have h := mumfordIdeal_mul_of_coprime
      (U₁ := Polynomial.X - Polynomial.C 1) (V₁ := Polynomial.C (-1))
      (U₂ := Polynomial.X - Polynomial.C 1) (V₂ := Polynomial.C (-1))
      (A := V8_11A) (S₁ := 0) (S₂ := 0) (S₃ := Polynomial.C (-1 / 2 : ℚ))
      ⟨Polynomial.C (-1 / 2 : ℚ), by
        apply poly_eq_of_eval_seven
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp))
        · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; omega)
        · intro k; fin_cases k <;> simp [V8_11A] <;> norm_num⟩
      ⟨Polynomial.C (-1 / 2 : ℚ), by
        apply poly_eq_of_eval_seven
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp))
        · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; omega)
        · intro k; fin_cases k <;> simp [V8_11A] <;> norm_num⟩
      ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (16 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C 0 * Polynomial.X + Polynomial.C (-1 / 4 : ℚ), by
        apply poly_eq_of_eval_seven
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega)
            (Polynomial.natDegree_pow_le.trans (by omega)))
        · exact Polynomial.natDegree_mul_le.trans (by
            have h1 : ((Polynomial.X - Polynomial.C (1 : ℚ)) * (Polynomial.X - Polynomial.C 1)).natDegree ≤ 2 :=
              Polynomial.natDegree_mul_le.trans (by omega)
            have h2 := natDegree_cubic_le (-16) 16 0 (-1 / 4); omega)
        · intro k; fin_cases k <;> simp [fCurve, V8_11A] <;> norm_num⟩
      (by simp only [zero_mul, zero_add, ← map_add, ← map_mul]; norm_num)
    rw [h]
    congr 1
    apply poly_eq_of_eval_seven
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · omega
    · intro k; fin_cases k <;> simp [U8_11A] <;> norm_num
  rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]
  refine ta_idealEquiv_trans (ta_idealEquiv_mul A4_equiv_11A A4_equiv_11A) ?_
  rw [h4A_split]
  have hrew : (pointIdeal (0 : ℚ) 0 * pointIdeal (1 : ℚ) (-1) : Ideal (CoordRing fCurve)) *
      (pointIdeal 0 0 * pointIdeal 1 (-1)) =
      (pointIdeal (0 : ℚ) 0) ^ 2 * (pointIdeal 1 (-1)) ^ 2 := by ring
  rw [hrew, pointIdeal_zero_sq, h8A_part]
  exact idealEquiv_principal_mul_left (ofPoly_ne_zero Polynomial.X_ne_zero) _

private lemma A10_equiv_11A : IdealEquiv (A_z_ideal ^ 10) (mumfordIdeal U10_11A V10_11A) := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, pow_add, A2_eq_11A]
  refine ta_idealEquiv_trans (ta_idealEquiv_mul A8_equiv_11A (ta_idealEquiv_refl _)) ?_
  set A10 : Polynomial ℚ := Polynomial.C (30 : ℚ) * Polynomial.X ^ 3 +
    Polynomial.C (-68 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (91 / 2 : ℚ) * Polynomial.X +
    Polynomial.C (-17 / 2 : ℚ)
  have hA10d : A10.natDegree ≤ 3 := natDegree_cubic_le 30 (-68) (91 / 2) (-17 / 2)
  have hU8d : U8_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-2) 1
  have hV8d : V8_11A.natDegree ≤ 1 := natDegree_linear_le (-1 / 2) (-1 / 2)
  have hU2d : U2_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-1) (1 / 4)
  have hU10d : U10_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-341 / 225) (289 / 900)
  have hV10d : V10_11A.natDegree ≤ 1 := natDegree_linear_le (-5792 / 3375) (4267 / 3375)
  have hmul : mumfordIdeal U8_11A V8_11A * mumfordIdeal U2_11A V2_11A =
      mumfordIdeal (U8_11A * U2_11A) A10 := by
    refine mumfordIdeal_mul_of_coprime
      (S₁ := Polynomial.C (16 : ℚ) * Polynomial.X + Polynomial.C (-4 : ℚ))
      (S₂ := Polynomial.C (-16 : ℚ) * Polynomial.X + Polynomial.C (20 : ℚ)) (S₃ := 0) ?_ ?_ ?_ ?_
    · refine ⟨Polynomial.C (30 : ℚ) * Polynomial.X + Polynomial.C (-8 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le 30 (-8); omega)
      · intro k; fin_cases k <;> simp [A10, U8_11A, V8_11A] <;> norm_num
    · refine ⟨Polynomial.C (30 : ℚ) * Polynomial.X + Polynomial.C (-38 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp [V2_11A]))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le 30 (-38); omega)
      · intro k; fin_cases k <;> simp [A10, U2_11A, V2_11A] <;> norm_num
    · refine ⟨Polynomial.C (-900 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (1364 : ℚ) * Polynomial.X +
        Polynomial.C (-289 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega)
          (Polynomial.natDegree_pow_le.trans (by omega)))
      · exact Polynomial.natDegree_mul_le.trans (by
          have h1 : (U8_11A * U2_11A).natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans (by omega)
          have h2 := natDegree_quad_le (-900) 1364 (-289); omega)
      · intro k; fin_cases k <;> simp [fCurve, A10, U8_11A, U2_11A] <;> norm_num
    · apply poly_eq_of_eval_seven
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le 16 (-4); omega)
        · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-16) 20; omega)
      · simp
      · intro k; fin_cases k <;> simp [U8_11A, U2_11A] <;> norm_num
  rw [hmul]
  refine mumfordIdeal_reduce (c := 900) (by norm_num) (fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [U10_11A] at this) ?_ ?_
  · apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_pow_le.trans (by omega))
        (by rw [natDegree_fCurve]; omega))
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 : (Polynomial.C (900 : ℚ) * (U8_11A * U2_11A)).natDegree ≤ 4 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by omega))
        omega)
    · intro k; fin_cases k <;> simp [fCurve, A10, U8_11A, U2_11A, U10_11A] <;> norm_num
  · refine ⟨Polynomial.C (-30 : ℚ) * Polynomial.X + Polynomial.C (338 / 15 : ℚ), ?_⟩
    apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_neg]; omega) (by omega))
    · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-30) (338 / 15); omega)
    · intro k; fin_cases k <;> simp [A10, U10_11A, V10_11A] <;> norm_num

private lemma A11_equiv_11A : IdealEquiv (A_z_ideal ^ 11) (mumfordIdeal U11_11A V11_11A) := by
  have h1A : A_z_ideal = mumfordIdeal U1_11A V1_11A := rfl
  rw [show (11 : ℕ) = 10 + 1 from rfl, pow_add, pow_one, h1A]
  refine ta_idealEquiv_trans (ta_idealEquiv_mul A10_equiv_11A (ta_idealEquiv_refl _)) ?_
  set A11 : Polynomial ℚ := Polynomial.C (-334 / 105 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (326 / 105 : ℚ) * Polynomial.X + Polynomial.C (17 / 70 : ℚ)
  have hA11d : A11.natDegree ≤ 2 := natDegree_quad_le (-334 / 105) (326 / 105) (17 / 70)
  have hU1d : U1_11A.natDegree ≤ 1 := natDegree_sub_C_le (1 / 2)
  have hU10d : U10_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-341 / 225) (289 / 900)
  have hV10d : V10_11A.natDegree ≤ 1 := natDegree_linear_le (-5792 / 3375) (4267 / 3375)
  have hU11d : U11_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-69 / 196) (-9 / 392)
  have hV11d : V11_11A.natDegree ≤ 1 := natDegree_linear_le (-4085 / 2058) (-233 / 1372)
  have hmul : mumfordIdeal U10_11A V10_11A * mumfordIdeal U1_11A V1_11A =
      mumfordIdeal (U10_11A * U1_11A) A11 := by
    refine mumfordIdeal_mul_of_coprime
      (S₁ := Polynomial.C (-75 / 14 : ℚ))
      (S₂ := Polynomial.C (75 / 14 : ℚ) * Polynomial.X + Polynomial.C (-457 / 84 : ℚ)) (S₃ := 0) ?_ ?_ ?_ ?_
    · refine ⟨Polynomial.C (-334 / 105 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; omega)
      · intro k; fin_cases k <;> simp [A11, U10_11A, V10_11A] <;> norm_num
    · refine ⟨Polynomial.C (-334 / 105 : ℚ) * Polynomial.X + Polynomial.C (53 / 35 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp [V1_11A]))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-334 / 105) (53 / 35); omega)
      · intro k; fin_cases k <;> simp [A11, U1_11A, V1_11A] <;> norm_num
    · refine ⟨Polynomial.C (-16 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (276 / 49 : ℚ) * Polynomial.X +
        Polynomial.C (18 / 49 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega)
          (Polynomial.natDegree_pow_le.trans (by omega)))
      · exact Polynomial.natDegree_mul_le.trans (by
          have h1 : (U10_11A * U1_11A).natDegree ≤ 3 := Polynomial.natDegree_mul_le.trans (by omega)
          have h2 := natDegree_quad_le (-16) (276 / 49) (18 / 49); omega)
      · intro k; fin_cases k <;> simp [fCurve, A11, U10_11A, U1_11A] <;> norm_num
    · apply poly_eq_of_eval_seven
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
        · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (75 / 14) (-457 / 84); omega)
      · simp
      · intro k; fin_cases k <;> simp [U10_11A, U1_11A] <;> norm_num
  rw [hmul]
  refine mumfordIdeal_reduce (c := 16) (by norm_num) (fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [U11_11A] at this) ?_ ?_
  · apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_pow_le.trans (by omega))
        (by rw [natDegree_fCurve]; omega))
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 : (Polynomial.C (16 : ℚ) * (U10_11A * U1_11A)).natDegree ≤ 3 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by omega))
        omega)
    · intro k; fin_cases k <;> simp [fCurve, A11, U10_11A, U1_11A, U11_11A] <;> norm_num
  · refine ⟨Polynomial.C (334 / 105 : ℚ), ?_⟩
    apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_neg]; omega) (by omega))
    · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; omega)
    · intro k; fin_cases k <;> simp [A11, U11_11A, V11_11A] <;> norm_num

/-- Explicit certification of `11 A + E₀ = p11A` in `CoordRing fCurve` via 6 binary Cantor steps. -/
theorem A11_E0_equiv : IdealEquiv (A_z_ideal ^ 11 * E0_z_ideal) p11A.toIdeal := by
  rw [E0_z_ideal_eq_E0UQ]
  refine ta_idealEquiv_trans (ta_idealEquiv_mul A11_equiv_11A (ta_idealEquiv_refl _)) ?_
  set A11E : Polynomial ℚ := Polynomial.C (-224 / 3 : ℚ) * Polynomial.X ^ 3 +
    Polynomial.C (106 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (-85 / 3 : ℚ) * Polynomial.X +
    Polynomial.C (-2 : ℚ)
  have hA11Ed : A11E.natDegree ≤ 3 := natDegree_cubic_le (-224 / 3) 106 (-85 / 3) (-2)
  have hU11d : U11_11A.natDegree ≤ 2 := natDegree_monic_quad_le (-69 / 196) (-9 / 392)
  have hV11d : V11_11A.natDegree ≤ 1 := natDegree_linear_le (-4085 / 2058) (-233 / 1372)
  have hE0Ud : E0UQ.U.natDegree = 2 := E0UQ.U_natDegree
  have hp11Ud : p11A.U.natDegree = 2 := p11A.U_natDegree
  have hp11Vd : p11A.V.natDegree ≤ 1 := natDegree_linear_le p11A.v₁ p11A.v₀
  have hmul : mumfordIdeal U11_11A V11_11A * E0UQ.toIdeal = mumfordIdeal (U11_11A * E0UQ.U) A11E := by
    unfold ChartUQ.toIdeal
    refine mumfordIdeal_mul_of_coprime
      (S₁ := Polynomial.C (-36 : ℚ) * Polynomial.X + Polynomial.C (188 / 5 : ℚ))
      (S₂ := Polynomial.C (36 : ℚ) * Polynomial.X + Polynomial.C (913 / 245 : ℚ)) (S₃ := 0) ?_ ?_ ?_ ?_
    · refine ⟨Polynomial.C (-224 / 3 : ℚ) * Polynomial.X + Polynomial.C (558 / 7 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-224 / 3) (558 / 7); omega)
      · intro k; fin_cases k <;> simp [A11E, U11_11A, V11_11A] <;> norm_num
    · refine ⟨Polynomial.C (-224 / 3 : ℚ) * Polynomial.X + Polynomial.C (-6 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega)
          (by rw [E0UQ_V_eq, Polynomial.natDegree_C]; omega))
      · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-224 / 3) (-6); omega)
      · intro k; fin_cases k <;> simp [A11E, E0UQ_U_eq, E0UQ_V_eq] <;> norm_num
    · refine ⟨Polynomial.C (-50176 / 9 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (5488 : ℚ) * Polynomial.X +
        Polynomial.C (3136 / 9 : ℚ), ?_⟩
      apply poly_eq_of_eval_seven
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [natDegree_fCurve]; omega)
          (Polynomial.natDegree_pow_le.trans (by omega)))
      · exact Polynomial.natDegree_mul_le.trans (by
          have h1 : (U11_11A * E0UQ.U).natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans (by omega)
          have h2 := natDegree_quad_le (-50176 / 9) 5488 (3136 / 9); omega)
      · intro k; fin_cases k <;> simp [fCurve, A11E, U11_11A, E0UQ_U_eq] <;> norm_num
    · apply poly_eq_of_eval_seven
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (-36) (188 / 5); omega)
        · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le 36 (913 / 245); omega)
      · simp
      · intro k; fin_cases k <;> simp [U11_11A, E0UQ_U_eq] <;> norm_num
  rw [hmul]
  refine mumfordIdeal_reduce (c := 50176 / 9) (by norm_num) p11A.U_monic.ne_zero ?_ ?_
  · apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_pow_le.trans (by omega))
        (by rw [natDegree_fCurve]; omega))
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 : (Polynomial.C (50176 / 9 : ℚ) * (U11_11A * E0UQ.U)).natDegree ≤ 4 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by omega))
        omega)
    · intro k; rw [E0UQ_U_eq]; fin_cases k <;> simp [fCurve, A11E, U11_11A, ChartUQ.U, p11A] <;> norm_num
  · refine ⟨Polynomial.C (224 / 3 : ℚ) * Polynomial.X + Polynomial.C (-65 / 2 : ℚ), ?_⟩
    apply poly_eq_of_eval_seven
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_neg]; omega) (by omega))
    · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_linear_le (224 / 3) (-65 / 2); omega)
    · intro k; fin_cases k <;> simp [A11E, ChartUQ.U, ChartUQ.V, p11A] <;> norm_num

/-! ### Section 5: Mod-27 Integrals on `p11A`, `aChab`, `A_z_infinite_order`, and `logOmega` -/

lemma multiplicity_add_four_le (j : ℕ) : multiplicity 3 (j + 4) ≤ j := by
  cases j with
  | zero =>
    rw [zero_add]
    exact le_of_eq (Nat.eq_zero_of_not_pos fun hp =>
      (by decide : ¬ 3 ∣ 4) (dvd_trans (dvd_pow_self 3 (by omega)) (pow_multiplicity_dvd 3 4)))
  | succ k =>
    have hlt : k + 1 + 4 < 3 ^ (k + 1 + 1) := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        have : 3 ^ (m + 1 + 1 + 1) = 3 * 3 ^ (m + 1 + 1) := by ring
        omega
    have hle : 3 ^ multiplicity 3 (k + 1 + 4) ≤ k + 1 + 4 :=
      three_pow_multiplicity_le (by omega)
    have hpow : 3 ^ multiplicity 3 (k + 1 + 4) < 3 ^ (k + 1 + 1) := lt_of_le_of_lt hle hlt
    have hltv : multiplicity 3 (k + 1 + 4) < k + 1 + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hpow
    omega

/-- Any `intEval3 F (3 * r)` lies in `ℤ_[3]` and matches its 3-term truncation modulo 27. -/
lemma intEval3_mod27 (F : PowerSeries Z3) (r : Z3) :
    ∃ val : Z3,
      (val : Q3) = intEval3 F (3 * r) ∧
      PadicInt.toZModPow 3 val =
        PadicInt.toZModPow 3 (3 * PowerSeries.coeff 0 F * r +
          9 * inv2Z3 * PowerSeries.coeff 1 F * r ^ 2 +
          9 * PowerSeries.coeff 2 F * r ^ 3) := by
  set q : Z3 := 3 * r
  have hq : ‖q‖ < 1 := by
    rw [norm_mul, norm_three_Z3]
    have hr := PadicInt.norm_le_one r
    linarith
  have hsplit := (summable_intEval3 F hq).sum_add_tsum_nat_add 3
  set R : Q3 := ∑' j : ℕ, (((PowerSeries.coeff (j + 3) F : Z3) : Q3) /
    (((j + 3) + 1 : ℕ) : Q3)) * (q : Q3) ^ ((j + 3) + 1)
  have hR_norm : ‖R‖ ≤ ((3 : ℝ)⁻¹) ^ 4 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, PadicInt.norm_coe, PadicInt.norm_coe,
      norm_inv_natCast_succ_Q3_eq (j + 3)]
    have hc : ‖PowerSeries.coeff (j + 3) F‖ ≤ 1 := PadicInt.norm_le_one _
    have hqle : ‖q‖ ≤ (3 : ℝ)⁻¹ := norm_le_inv_three_of_lt_one hq
    have hm : multiplicity 3 (j + 4) ≤ j := multiplicity_add_four_le j
    have h3pow : (3 : ℝ) ^ multiplicity 3 (j + 3 + 1) ≤ (3 : ℝ) ^ j := by
      have : j + 3 + 1 = j + 4 := by omega
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) hm
    have hqpow : ‖q‖ ^ (j + 3 + 1) ≤ ((3 : ℝ)⁻¹) ^ (j + 4) := by
      have : j + 3 + 1 = j + 4 := by omega
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) hqle (j + 4)
    calc ‖PowerSeries.coeff (j + 3) F‖ * (3 : ℝ) ^ multiplicity 3 (j + 3 + 1) * ‖q‖ ^ (j + 3 + 1)
        ≤ 1 * (3 : ℝ) ^ j * ((3 : ℝ)⁻¹) ^ (j + 4) := by
          refine mul_le_mul (mul_le_mul hc h3pow (by positivity) zero_le_one) hqpow
            (by positivity) (by positivity)
      _ = ((3 : ℝ)⁻¹) ^ 4 := by
          rw [pow_add, one_mul, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
  set RZ : Z3 := ⟨R, le_trans hR_norm (by norm_num)⟩
  have hRZ_mod : PadicInt.toZModPow 3 RZ = 0 := by
    have hRZ_n : ‖RZ‖ ≤ ((3 : ℝ)⁻¹) ^ 4 := by
      rw [← PadicInt.norm_coe]; exact hR_norm
    have hlt1 : ‖RZ‖ < 1 := by linarith [show ((3 : ℝ)⁻¹) ^ 4 < 1 by norm_num]
    obtain ⟨r1, hr1⟩ := dvd_three_of_norm_lt_one hlt1
    have hr1_n : ‖r1‖ ≤ ((3 : ℝ)⁻¹) ^ 3 := by
      have h := hRZ_n; rw [hr1, norm_mul, norm_three_Z3] at h; linarith
    have hlt2 : ‖r1‖ < 1 := by linarith [show ((3 : ℝ)⁻¹) ^ 3 < 1 by norm_num]
    obtain ⟨r2, hr2⟩ := dvd_three_of_norm_lt_one hlt2
    have hr2_n : ‖r2‖ ≤ ((3 : ℝ)⁻¹) ^ 2 := by
      have h := hr1_n; rw [hr2, norm_mul, norm_three_Z3] at h; linarith
    have hlt3 : ‖r2‖ < 1 := by linarith [show ((3 : ℝ)⁻¹) ^ 2 < 1 by norm_num]
    obtain ⟨r3, hr3⟩ := dvd_three_of_norm_lt_one hlt3
    have h27 : RZ = 27 * r3 := by rw [hr1, hr2, hr3]; ring
    rw [h27, map_mul, map_ofNat]
    have h27z : (27 : ZMod (3 ^ 3)) = 0 := by decide
    rw [h27z, zero_mul]
  set T3 : Z3 := 3 * PowerSeries.coeff 0 F * r +
    9 * inv2Z3 * PowerSeries.coeff 1 F * r ^ 2 +
    9 * PowerSeries.coeff 2 F * r ^ 3
  refine ⟨T3 + RZ, ?_, ?_⟩
  · unfold intEval3
    rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have h2Q : (2 : Q3) * (inv2Z3 : Q3) = 1 := two_mul_inv2Z3_Q3
    have hq_coe : ((q : Z3) : Q3) = 3 * (r : Q3) := by
      rw [coe_eq_ringHom_Z3]; simp only [q, map_mul, map_ofNat, ← coe_eq_ringHom_Z3]
    have h2ne : (2 : Q3) ≠ 0 := by norm_num
    have h3ne : (3 : Q3) ≠ 0 := by norm_num
    change (T3 : Q3) + R = _
    rw [coe_eq_ringHom_Z3, hq_coe]
    simp only [T3, map_add, map_mul, map_pow, map_ofNat,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    simp only [← coe_eq_ringHom_Z3]
    field_simp [h2ne, h3ne]
    linear_combination 27 * ((PowerSeries.coeff 1 F : Z3) : Q3) * (r : Q3) ^ 2 * h2Q
  · rw [map_add, hRZ_mod, add_zero]

lemma coeff_two_y1Series : PowerSeries.coeff 2 y1Series = -(inv2Z3 ^ 3) := by
  have h := congrArg (PowerSeries.coeff 2) y1Series_sq
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  have hg2 : PowerSeries.coeff 2 (1 + g1Series) = 0 := by
    simp [g1Series, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  rw [hg2, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_y1Series,
    coeff_one_y1Series] at h
  have h2 := two_mul_inv2Z3
  linear_combination inv2Z3 * h - PowerSeries.coeff 2 y1Series * h2

lemma coeff_one_invY1Series : PowerSeries.coeff 1 invY1Series = -inv2Z3 := by
  have h := congrArg (PowerSeries.coeff 1) y1Series_mul_invY1Series
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_one] at h
  simp only [Nat.zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_y1Series,
    constantCoeff_invY1Series, coeff_one_y1Series, one_mul, mul_one,
    show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  linear_combination h

lemma coeff_two_invY1Series : PowerSeries.coeff 2 invY1Series = 3 * inv2Z3 ^ 3 := by
  have h := congrArg (PowerSeries.coeff 2) y1Series_mul_invY1Series
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_one] at h
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  simp only [Nat.zero_add, h11, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_y1Series, constantCoeff_invY1Series, coeff_one_y1Series, coeff_two_y1Series,
    coeff_one_invY1Series, one_mul, mul_one, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  have h2 := two_mul_inv2Z3
  linear_combination h - inv2Z3 ^ 2 * h2

lemma coeff_two_y2Series : PowerSeries.coeff 2 y2Series = -2 := by
  have h := congrArg (PowerSeries.coeff 2) y2Series_sq
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  have hg2 : PowerSeries.coeff 2 (1 + g2Series) = -4 := by
    simp [g2Series, PowerSeries.coeff_X_pow]
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  simp only [Nat.zero_add, h11, hg2, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_y2Series, coeff_one_y2Series] at h
  have h2 := two_mul_inv2Z3
  linear_combination inv2Z3 * h - (PowerSeries.coeff 2 y2Series + 2) * h2

lemma coeff_one_invY2Series : PowerSeries.coeff 1 invY2Series = 0 := by
  have h := congrArg (PowerSeries.coeff 1) y2Series_mul_invY2Series
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_one] at h
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_y2Series,
    constantCoeff_invY2Series, coeff_one_y2Series, one_mul, mul_one, zero_add,
    show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  exact h

lemma coeff_two_invY2Series : PowerSeries.coeff 2 invY2Series = 2 := by
  have h := congrArg (PowerSeries.coeff 2) y2Series_mul_invY2Series
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_one] at h
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  simp only [h11, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_y2Series, constantCoeff_invY2Series, coeff_one_y2Series, coeff_two_y2Series,
    coeff_one_invY2Series, one_mul, mul_one, mul_zero, zero_add,
    show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  linear_combination h

lemma toZModPow3_inv2Z3 : PadicInt.toZModPow 3 inv2Z3 = 14 := by
  have h := congrArg (PadicInt.toZModPow 3) two_mul_inv2Z3
  rw [map_mul, map_ofNat, map_one] at h
  have h14 : (14 : ZMod (3 ^ 3)) * 2 = 1 := by decide
  calc PadicInt.toZModPow 3 inv2Z3
      = 1 * PadicInt.toZModPow 3 inv2Z3 := (one_mul _).symm
    _ = 14 * (2 * PadicInt.toZModPow 3 inv2Z3) := by rw [← mul_assoc, h14]
    _ = 14 := by rw [h, mul_one]

/-- Exact mod-27 computation of `L0 := log0 p11A.toChartU` and `L1 := log1 p11A.toChartU`. -/
lemma log_p11A_mod27 :
    ∃ L0Z L1Z : Z3,
      (L0Z : Q3) = log0 p11A.toChartU ∧
      (L1Z : Q3) = log1 p11A.toChartU ∧
      PadicInt.toZModPow 3 L0Z = 24 ∧
      PadicInt.toZModPow 3 L1Z = 9 := by
  set z₁ := p11A.toChartU.z₁
  set z₂ := p11A.toChartU.z₂
  have hsp := rootsToChartU_sum_prod (ratToZ3 p11A.u₁ p11A.hu₁_int)
    (ratToZ3 p11A.u₀ p11A.hu₀_int) p11A.hu₁_mod p11A.hu₀_mod
  have hsum : z₁ + z₂ = -ratToZ3 p11A.u₁ p11A.hu₁_int := hsp.1
  have hprod : z₁ * z₂ = ratToZ3 p11A.u₀ p11A.hu₀_int := hsp.2
  have hu1_27 : PadicInt.toZModPow 3 (ratToZ3 p11A.u₁ p11A.hu₁_int) = 18 :=
    toZModPow_ratToZ3 (by decide) p11A.hu₁_int 18 (by decide)
  have hu0_27 : PadicInt.toZModPow 3 (ratToZ3 p11A.u₀ p11A.hu₀_int) = 5 :=
    toZModPow_ratToZ3 (by decide) p11A.hu₀_int 5 (by decide)
  have hz1_27 : PadicInt.toZModPow 3 z₁ = 25 := by
    have hq : z₁ ^ 2 + ratToZ3 p11A.u₁ p11A.hu₁_int * z₁ + ratToZ3 p11A.u₀ p11A.hu₀_int = 0 := by
      have h1 : ratToZ3 p11A.u₁ p11A.hu₁_int = -(z₁ + z₂) := by linear_combination hsum
      rw [h1, ← hprod]; ring
    have hm := congrArg (PadicInt.toZModPow 3) hq
    simp only [map_add, map_mul, map_pow, map_zero, hu1_27, hu0_27] at hm
    have hfac : (PadicInt.toZModPow 3 z₁ - 25) * (PadicInt.toZModPow 3 z₁ - 11) = 0 := by
      have h18 : (18 : ZMod (3 ^ 3)) = -(25 + 11) := by decide
      have h5 : (5 : ZMod (3 ^ 3)) = 25 * 11 := by decide
      rw [h18, h5] at hm
      linear_combination hm
    have hu : IsUnit (PadicInt.toZModPow 3 (z₁ - 11)) := by
      have hz11 : PadicInt.toZMod (z₁ - 11) ≠ 0 := by
        rw [map_sub, map_ofNat, p11A.toChartU.hz₁]; decide
      exact (isUnit_of_toZMod_ne_zero hz11).map (PadicInt.toZModPow 3)
    rw [map_sub, map_ofNat] at hu
    have hzero : PadicInt.toZModPow 3 z₁ - 25 = 0 :=
      hu.mul_right_cancel (by rw [hfac, zero_mul])
    exact sub_eq_zero.mp hzero
  have hz2_27 : PadicInt.toZModPow 3 z₂ = 11 := by
    have hm := congrArg (PadicInt.toZModPow 3) hsum
    rw [map_add, map_neg, hz1_27, hu1_27] at hm
    have hneg : -(18 : ZMod (3 ^ 3)) - 25 = 11 := by decide
    linear_combination hm + hneg
  -- Write `z₁ - 1 = 3 * r₁` and `z₂ - inv2Z3 = 3 * r₂`
  have hlt1 : ‖z₁ - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, map_one, p11A.toChartU.hz₁, sub_self]
  have hlt2 : ‖z₂ - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, toZMod_inv2Z3, p11A.toChartU.hz₂, sub_self]
  obtain ⟨r₁, hr₁⟩ := dvd_three_of_norm_lt_one hlt1
  obtain ⟨r₂, hr₂⟩ := dvd_three_of_norm_lt_one hlt2
  have h3r1 : PadicInt.toZModPow 3 (3 * r₁) = 24 := by
    rw [← hr₁, map_sub, map_one, hz1_27]; decide
  have h3r2 : PadicInt.toZModPow 3 (3 * r₂) = 24 := by
    rw [← hr₂, map_sub, hz2_27, toZModPow3_inv2Z3]; decide
  have h9r1 : ∀ r : Z3, PadicInt.toZModPow 3 (3 * r) = 24 →
      PadicInt.toZModPow 3 (9 * r ^ 2) = 9 ∧ PadicInt.toZModPow 3 (9 * r ^ 3) = 18 := by
    intro r hr
    have hrm : (3 : ZMod (3 ^ 3)) * PadicInt.toZModPow 3 r = 24 := by
      simpa [map_mul, map_ofNat] using hr
    have hcube : (9 : ZMod (3 ^ 3)) * (PadicInt.toZModPow 3 r) ^ 2 = 9 ∧
        (9 : ZMod (3 ^ 3)) * (PadicInt.toZModPow 3 r) ^ 3 = 18 := by
      generalize PadicInt.toZModPow 3 r = x at hrm ⊢
      fin_cases x <;> revert hrm <;> decide
    simpa [map_mul, map_pow, map_ofNat] using hcube
  have hr1_pows := h9r1 r₁ h3r1
  have hr2_pows := h9r1 r₂ h3r2
  -- Compute coefficients 0, 1, 2 of `w0Branch1, w0Branch2, w1Branch1, w1Branch2`
  have hw01_c : PowerSeries.coeff 0 w0Branch1 = inv2Z3 ∧
      PowerSeries.coeff 1 w0Branch1 = -inv2Z3 ^ 2 ∧
      PowerSeries.coeff 2 w0Branch1 = 3 * inv2Z3 ^ 4 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [w0Branch1, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invY1Series]
    · simp [w0Branch1, coeff_one_invY1Series]; ring
    · simp [w0Branch1, coeff_two_invY1Series]; ring
  have hw02_c : PowerSeries.coeff 0 w0Branch2 = inv2Z3 ∧
      PowerSeries.coeff 1 w0Branch2 = 0 ∧
      PowerSeries.coeff 2 w0Branch2 = 2 * inv2Z3 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [w0Branch2, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invY2Series]
    · simp [w0Branch2, coeff_one_invY2Series]
    · simp [w0Branch2, coeff_two_invY2Series]
  have hw11_c : PowerSeries.coeff 0 w1Branch1 = inv2Z3 ∧
      PowerSeries.coeff 1 w1Branch1 = inv2Z3 * (1 - inv2Z3) ∧
      PowerSeries.coeff 2 w1Branch1 = inv2Z3 * (3 * inv2Z3 ^ 3 - inv2Z3) := by
    have hmul : w1Branch1 = PowerSeries.C inv2Z3 * (invY1Series + PowerSeries.X * invY1Series) := by
      unfold w1Branch1; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul]
      simp only [PowerSeries.coeff_C_mul, map_add, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_invY1Series, PowerSeries.constantCoeff_X, add_zero, mul_one]
    · rw [hmul]
      simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invY1Series,
        coeff_one_invY1Series]
      ring
    · rw [hmul]
      simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_succ_X_mul,
        coeff_one_invY1Series, coeff_two_invY1Series]
      ring
  have hw12_c : PowerSeries.coeff 0 w1Branch2 = inv2Z3 ^ 2 ∧
      PowerSeries.coeff 1 w1Branch2 = inv2Z3 ∧
      PowerSeries.coeff 2 w1Branch2 = inv2Z3 := by
    have hmul : w1Branch2 = PowerSeries.C inv2Z3 *
        (PowerSeries.C inv2Z3 * invY2Series + PowerSeries.X * invY2Series) := by
      unfold w1Branch2; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul]
      simp only [PowerSeries.coeff_C_mul, map_add, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_invY2Series, PowerSeries.constantCoeff_X, add_zero, mul_one]
      ring
    · rw [hmul]
      simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invY2Series,
        coeff_one_invY2Series, mul_zero, zero_add, mul_one]
    · rw [hmul]
      simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_succ_X_mul,
        coeff_one_invY2Series, coeff_two_invY2Series, add_zero]
      have h2 := two_mul_inv2Z3
      linear_combination inv2Z3 * h2
  -- Assemble `L0Z` and `L1Z`
  obtain ⟨i01, hi01_eq, hi01_27⟩ := intEval3_mod27 w0Branch1 r₁
  obtain ⟨i02, hi02_eq, hi02_27⟩ := intEval3_mod27 w0Branch2 r₂
  obtain ⟨i11, hi11_eq, hi11_27⟩ := intEval3_mod27 w1Branch1 r₁
  obtain ⟨i12, hi12_eq, hi12_27⟩ := intEval3_mod27 w1Branch2 r₂
  refine ⟨i01 + i02, i11 + i12, ?_, ?_, ?_, ?_⟩
  · rw [PadicInt.coe_add, hi01_eq, hi02_eq, ← hr₁, ← hr₂]; rfl
  · rw [PadicInt.coe_add, hi11_eq, hi12_eq, ← hr₁, ← hr₂]; rfl
  · rw [map_add, hi01_27, hi02_27]
    have h1 : 3 * PowerSeries.coeff 0 w0Branch1 * r₁ +
        9 * inv2Z3 * PowerSeries.coeff 1 w0Branch1 * r₁ ^ 2 +
        9 * PowerSeries.coeff 2 w0Branch1 * r₁ ^ 3 =
        PowerSeries.coeff 0 w0Branch1 * (3 * r₁) +
        (inv2Z3 * PowerSeries.coeff 1 w0Branch1) * (9 * r₁ ^ 2) +
        PowerSeries.coeff 2 w0Branch1 * (9 * r₁ ^ 3) := by ring
    have h2 : 3 * PowerSeries.coeff 0 w0Branch2 * r₂ +
        9 * inv2Z3 * PowerSeries.coeff 1 w0Branch2 * r₂ ^ 2 +
        9 * PowerSeries.coeff 2 w0Branch2 * r₂ ^ 3 =
        PowerSeries.coeff 0 w0Branch2 * (3 * r₂) +
        (inv2Z3 * PowerSeries.coeff 1 w0Branch2) * (9 * r₂ ^ 2) +
        PowerSeries.coeff 2 w0Branch2 * (9 * r₂ ^ 3) := by ring
    rw [h1, h2]
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, map_zero,
      h3r1, h3r2, hr1_pows.1, hr1_pows.2, hr2_pows.1, hr2_pows.2,
      hw01_c.1, hw01_c.2.1, hw01_c.2.2, hw02_c.1, hw02_c.2.1, hw02_c.2.2, toZModPow3_inv2Z3]
    decide
  · rw [map_add, hi11_27, hi12_27]
    have h1 : 3 * PowerSeries.coeff 0 w1Branch1 * r₁ +
        9 * inv2Z3 * PowerSeries.coeff 1 w1Branch1 * r₁ ^ 2 +
        9 * PowerSeries.coeff 2 w1Branch1 * r₁ ^ 3 =
        PowerSeries.coeff 0 w1Branch1 * (3 * r₁) +
        (inv2Z3 * PowerSeries.coeff 1 w1Branch1) * (9 * r₁ ^ 2) +
        PowerSeries.coeff 2 w1Branch1 * (9 * r₁ ^ 3) := by ring
    have h2 : 3 * PowerSeries.coeff 0 w1Branch2 * r₂ +
        9 * inv2Z3 * PowerSeries.coeff 1 w1Branch2 * r₂ ^ 2 +
        9 * PowerSeries.coeff 2 w1Branch2 * r₂ ^ 3 =
        PowerSeries.coeff 0 w1Branch2 * (3 * r₂) +
        (inv2Z3 * PowerSeries.coeff 1 w1Branch2) * (9 * r₂ ^ 2) +
        PowerSeries.coeff 2 w1Branch2 * (9 * r₂ ^ 3) := by ring
    rw [h1, h2]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      h3r1, h3r2, hr1_pows.1, hr1_pows.2, hr2_pows.1, hr2_pows.2,
      hw11_c.1, hw11_c.2.1, hw11_c.2.2, hw12_c.1, hw12_c.2.1, hw12_c.2.2, toZModPow3_inv2Z3]
    decide

lemma toZMod_eq_cast_toZModPow {n : ℕ} (hn : 1 ≤ n) (x : Z3) :
    PadicInt.toZMod x = ZMod.cast (PadicInt.toZModPow n x) := by
  rw [PadicInt.cast_toZModPow 1 n hn x]
  have h1 : (PadicInt.toZModPow 1 : Z3 →+* ZMod (3 ^ 1)) = PadicInt.toZMod := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  exact (congrArg (fun f : Z3 →+* ZMod 3 => f x) h1).symm

lemma log0_p11A_ne_zero : log0 p11A.toChartU ≠ 0 := by
  obtain ⟨L0Z, _, h0, _, h24, _⟩ := log_p11A_mod27
  intro hzero
  have hZ : L0Z = 0 := PadicInt.coe_inj.mp (by rw [h0, hzero, PadicInt.coe_zero])
  rw [hZ, map_zero] at h24
  exact (by decide : (0 : ZMod (3 ^ 3)) ≠ 24) h24

/-- Existence of the annihilating Chabauty parameter `aChab ∈ 3 ℤ_[3]` with `aChab ≡ 3 (mod 9)`. -/
lemma exists_aChab :
    ∃ a : Z3, PadicInt.toZModPow 2 a = 3 ∧
      (a : Q3) * log0 p11A.toChartU + log1 p11A.toChartU = 0 := by
  obtain ⟨L0Z, L1Z, h0, h1, h24, h9⟩ := log_p11A_mod27
  have hL0_lt : ‖L0Z‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eq_cast_toZModPow (by omega : 1 ≤ 3), h24]
    decide
  obtain ⟨u0, hu0⟩ := dvd_three_of_norm_lt_one hL0_lt
  have hu0_mod : PadicInt.toZMod u0 = 2 := by
    have h3u0 : (3 : ZMod (3 ^ 3)) * PadicInt.toZModPow 3 u0 = 24 := by
      have h3m : (PadicInt.toZModPow 3) (3 : Z3) = 3 := map_ofNat _ 3
      rw [← h3m, ← map_mul, ← hu0, h24]
    rw [toZMod_eq_cast_toZModPow (by omega : 1 ≤ 3)]
    generalize PadicInt.toZModPow 3 u0 = x at h3u0 ⊢
    fin_cases x <;> revert h3u0 <;> decide
  have hu0_ne : PadicInt.toZMod u0 ≠ 0 := by rw [hu0_mod]; decide
  have hL1_lt : ‖L1Z‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eq_cast_toZModPow (by omega : 1 ≤ 3), h9]
    decide
  obtain ⟨v1, hv1⟩ := dvd_three_of_norm_lt_one hL1_lt
  have hv1_lt : ‖v1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero]
    have h3v1 : (3 : ZMod (3 ^ 3)) * PadicInt.toZModPow 3 v1 = 9 := by
      have h3m : (PadicInt.toZModPow 3) (3 : Z3) = 3 := map_ofNat _ 3
      rw [← h3m, ← map_mul, ← hv1, h9]
    rw [toZMod_eq_cast_toZModPow (by omega : 1 ≤ 3)]
    generalize PadicInt.toZModPow 3 v1 = x at h3v1 ⊢
    fin_cases x <;> revert h3v1 <;> decide
  obtain ⟨u1, hu1⟩ := dvd_three_of_norm_lt_one hv1_lt
  have hL1_9 : L1Z = 9 * u1 := by rw [hv1, hu1]; ring
  have hu1_mod : PadicInt.toZMod u1 = 1 := by
    have h9u1 : (9 : ZMod (3 ^ 3)) * PadicInt.toZModPow 3 u1 = 9 := by
      calc (9 : ZMod (3 ^ 3)) * PadicInt.toZModPow 3 u1
          = PadicInt.toZModPow 3 (9 * u1) := by rw [map_mul, map_ofNat]
        _ = 9 := by rw [← hL1_9, h9]
    rw [toZMod_eq_cast_toZModPow (by omega : 1 ≤ 3)]
    generalize PadicInt.toZModPow 3 u1 = x at h9u1 ⊢
    fin_cases x <;> revert h9u1 <;> decide
  set a : Z3 := -(3 * u1 * invUnitZ3 hu0_ne)
  refine ⟨a, ?_, ?_⟩
  · have hprod_mod : PadicInt.toZMod (-(u1 * invUnitZ3 hu0_ne)) = 1 := by
      rw [map_neg, map_mul, hu1_mod, toZMod_invUnitZ3_of_eq_two hu0_mod hu0_ne]; decide
    have hsub_lt : ‖-(u1 * invUnitZ3 hu0_ne) - 1‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hprod_mod, map_one, sub_self]
    obtain ⟨k, hk⟩ := dvd_three_of_norm_lt_one hsub_lt
    have ha_eq : a = 3 + 9 * k := by
      have : -(u1 * invUnitZ3 hu0_ne) = 1 + 3 * k := by linear_combination hk
      calc a = 3 * (-(u1 * invUnitZ3 hu0_ne)) := by simp only [a]; ring
        _ = 3 * (1 + 3 * k) := by rw [this]
        _ = 3 + 9 * k := by ring
    rw [ha_eq, map_add, map_mul, map_ofNat, map_ofNat]
    have h9zero : (9 : ZMod (3 ^ 2)) = 0 := by decide
    rw [h9zero, zero_mul, add_zero]
  · rw [← h0, ← h1, ← PadicInt.coe_mul, ← PadicInt.coe_add]
    have hZ : a * L0Z + L1Z = 0 := by
      rw [hu0, hL1_9]
      have hinv := mul_invUnitZ3 hu0_ne
      simp only [a]
      linear_combination -9 * u1 * hinv
    rw [hZ, PadicInt.coe_zero]

/-- The Chabauty differential coefficient `aChab ∈ 3 ℤ_[3]` (`aChab ≡ 3 (mod 9)`). -/
noncomputable def aChab : Z3 := Classical.choose exists_aChab

lemma toZModPow2_aChab : PadicInt.toZModPow 2 aChab = 3 :=
  (Classical.choose_spec exists_aChab).1

lemma toZMod_aChab : PadicInt.toZMod aChab = 0 := by
  rw [toZMod_eq_cast_toZModPow (by omega : 1 ≤ 2), toZModPow2_aChab]
  decide

/-- Annihilating 3-adic logarithm `logOmega p = aChab * log0 p + log1 p` on Chart `U`. -/
noncomputable def logOmega (p : ChartU) : Q3 :=
  (aChab : Q3) * log0 p + log1 p

@[simp] lemma logOmega_E0U : logOmega E0U = 0 := by
  simp [logOmega]

lemma logOmega_addU (p q : ChartU) : logOmega (addU p q) = logOmega p + logOmega q := by
  unfold logOmega
  rw [log0_addU, log1_addU]
  ring

lemma logOmega_smulUQ (p : ChartUQ) (n : ℕ) :
    logOmega (smulUQ n p).toChartU = (n : Q3) * logOmega p.toChartU := by
  unfold logOmega
  rw [log0_smulUQ, log1_smulUQ]
  ring

lemma logOmega_p11A : logOmega p11A.toChartU = 0 :=
  (Classical.choose_spec exists_aChab).2

/-- Unconditional infinite-order theorem for `A_z_ideal`: for all `k > 0`, `A^k` is not principal. -/
theorem A_z_infinite_order : ∀ k : ℕ, 0 < k → ¬ IdealEquiv (A_z_ideal ^ k) ⊤ := by
  intro k hk htriv
  have h11 : IdealEquiv ((A_z_ideal ^ 11) ^ k) ⊤ := by
    have h := idealEquiv_pow htriv 11
    rw [← pow_mul, mul_comm k 11, pow_mul, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top] at h
    exact h
  have hmulE : IdealEquiv ((A_z_ideal ^ 11 * E0_z_ideal) ^ k * E0_z_ideal)
      (E0_z_ideal ^ k * E0UQ.toIdeal) := by
    rw [mul_pow, ← E0_z_ideal_eq_E0UQ]
    have h1 := ta_idealEquiv_mul h11 (ta_idealEquiv_refl (E0_z_ideal ^ k * E0_z_ideal))
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1
  have hp11 : IdealEquiv (p11A.toIdeal ^ k * E0_z_ideal) (E0_z_ideal ^ k * E0UQ.toIdeal) :=
    ta_idealEquiv_trans (ta_idealEquiv_mul (idealEquiv_pow (ta_idealEquiv_symm A11_E0_equiv) k)
      (ta_idealEquiv_refl E0_z_ideal)) hmulE
  have hsmul : IdealEquiv (E0_z_ideal ^ k * (smulUQ k p11A).toIdeal)
      (E0_z_ideal ^ k * E0UQ.toIdeal) :=
    ta_idealEquiv_trans (ta_idealEquiv_symm (smulUQ_idealEquiv p11A k)) hp11
  have hcancel : IdealEquiv (smulUQ k p11A).toIdeal E0UQ.toIdeal :=
    idealEquiv_cancel_mul_of_inv (ofPoly_ne_zero (pow_ne_zero k E0UQ.U_monic.ne_zero))
      (E0_z_ideal_pow_inv k) hsmul
  have heqU : (smulUQ k p11A).toChartU = E0UQ.toChartU := ChartUQ.toChartU_eq_of_idealEquiv hcancel
  have hlog := congrArg log0 heqU
  rw [log0_smulUQ, E0UQ_toChartU, log0_E0U] at hlog
  have hkQ : (k : Q3) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  exact log0_p11A_ne_zero ((mul_eq_zero.mp hlog).resolve_left hkQ)

/-- Master Chabauty bridge theorem: under `RankLeOneOnFZ`, any nonzero ideal `I` relating
    two `ChartUQ` points `p, q` forces `logOmega p.toChartU = logOmega q.toChartU`. -/
theorem logOmega_eq_of_idealEquiv_mul (hrank : RankLeOneOnFZ)
    {I : Ideal (CoordRing fCurve)} (hI : I ≠ ⊥)
    {p q : ChartUQ} (hrel : IdealEquiv (I * p.toIdeal) q.toIdeal) :
    logOmega p.toChartU = logOmega q.toChartU := by
  obtain ⟨m, k, hm, hcase⟩ := hrank I hI
  have hmQ : ((11 * m : ℕ) : Q3) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel_pow : IdealEquiv (I ^ (11 * m) * p.toIdeal ^ (11 * m)) (q.toIdeal ^ (11 * m)) := by
    rw [← mul_pow]; exact idealEquiv_pow hrel (11 * m)
  rcases hcase with hIm | hIm
  · -- Case 1: `I ^ m ~ A ^ k`
    have hI11 : IdealEquiv (I ^ (11 * m)) ((A_z_ideal ^ 11) ^ k) := by
      have h := idealEquiv_pow hIm 11
      rw [← pow_mul, ← pow_mul, mul_comm m 11, mul_comm k 11, pow_mul A_z_ideal 11 k] at h
      exact h
    have hstep1 : IdealEquiv ((A_z_ideal ^ 11) ^ k * p.toIdeal ^ (11 * m)) (q.toIdeal ^ (11 * m)) :=
      ta_idealEquiv_trans (ta_idealEquiv_mul (ta_idealEquiv_symm hI11) (ta_idealEquiv_refl _)) hrel_pow
    have hstep2 : IdealEquiv
        ((A_z_ideal ^ 11 * E0_z_ideal) ^ k * E0_z_ideal * (p.toIdeal ^ (11 * m) * E0_z_ideal))
        (E0_z_ideal ^ (k + 1) * (q.toIdeal ^ (11 * m) * E0_z_ideal)) := by
      have h := ta_idealEquiv_mul hstep1 (ta_idealEquiv_refl (E0_z_ideal ^ (k + 2)))
      have hL : (A_z_ideal ^ 11) ^ k * p.toIdeal ^ (11 * m) * E0_z_ideal ^ (k + 2) =
          (A_z_ideal ^ 11 * E0_z_ideal) ^ k * E0_z_ideal * (p.toIdeal ^ (11 * m) * E0_z_ideal) := by
        rw [mul_pow, pow_add, pow_two]; ring
      have hR : q.toIdeal ^ (11 * m) * E0_z_ideal ^ (k + 2) =
          E0_z_ideal ^ (k + 1) * (q.toIdeal ^ (11 * m) * E0_z_ideal) := by
        rw [pow_add, pow_add, pow_one, pow_two]; ring
      rw [hL, hR] at h; exact h
    have hstep3 : IdealEquiv
        ((p11A.toIdeal ^ k * E0_z_ideal) * (p.toIdeal ^ (11 * m) * E0_z_ideal))
        (E0_z_ideal ^ (k + 1) * (q.toIdeal ^ (11 * m) * E0_z_ideal)) :=
      ta_idealEquiv_trans
        (ta_idealEquiv_mul (ta_idealEquiv_mul (idealEquiv_pow (ta_idealEquiv_symm A11_E0_equiv) k)
          (ta_idealEquiv_refl E0_z_ideal)) (ta_idealEquiv_refl _))
        hstep2
    have hstep4 : IdealEquiv
        (E0_z_ideal ^ (k + 11 * m) * ((smulUQ k p11A).toIdeal * (smulUQ (11 * m) p).toIdeal))
        (E0_z_ideal ^ (k + 11 * m + 1) * (smulUQ (11 * m) q).toIdeal) := by
      have hL := ta_idealEquiv_mul (smulUQ_idealEquiv p11A k) (smulUQ_idealEquiv p (11 * m))
      have hR := ta_idealEquiv_mul (ta_idealEquiv_refl (E0_z_ideal ^ (k + 1))) (smulUQ_idealEquiv q (11 * m))
      have hL_rew : E0_z_ideal ^ k * (smulUQ k p11A).toIdeal *
          (E0_z_ideal ^ (11 * m) * (smulUQ (11 * m) p).toIdeal) =
          E0_z_ideal ^ (k + 11 * m) * ((smulUQ k p11A).toIdeal * (smulUQ (11 * m) p).toIdeal) := by
        rw [pow_add]; ring
      have hR_rew : E0_z_ideal ^ (k + 1) * (E0_z_ideal ^ (11 * m) * (smulUQ (11 * m) q).toIdeal) =
          E0_z_ideal ^ (k + 11 * m + 1) * (smulUQ (11 * m) q).toIdeal := by
        rw [show k + 11 * m + 1 = (k + 1) + 11 * m by omega, pow_add]; ring
      rw [hL_rew] at hL; rw [hR_rew] at hR
      exact ta_idealEquiv_trans (ta_idealEquiv_symm hL) (ta_idealEquiv_trans hstep3 hR)
    have hstep5 : IdealEquiv
        (E0_z_ideal ^ (k + 11 * m + 1) * (addUQ (smulUQ k p11A) (smulUQ (11 * m) p)).toIdeal)
        (E0_z_ideal ^ (k + 11 * m + 1) * (smulUQ (11 * m) q).toIdeal) := by
      have hadd := ta_idealEquiv_mul (ta_idealEquiv_refl (E0_z_ideal ^ (k + 11 * m)))
        (addUQ_idealEquiv (smulUQ k p11A) (smulUQ (11 * m) p))
      have hrew : E0_z_ideal ^ (k + 11 * m) * (E0_z_ideal *
          (addUQ (smulUQ k p11A) (smulUQ (11 * m) p)).toIdeal) =
          E0_z_ideal ^ (k + 11 * m + 1) * (addUQ (smulUQ k p11A) (smulUQ (11 * m) p)).toIdeal := by
        rw [pow_succ]; ring
      rw [hrew] at hadd
      exact ta_idealEquiv_trans (ta_idealEquiv_symm hadd) hstep4
    have hcancel := idealEquiv_cancel_mul_of_inv
      (ofPoly_ne_zero (pow_ne_zero (k + 11 * m + 1) E0UQ.U_monic.ne_zero))
      (E0_z_ideal_pow_inv (k + 11 * m + 1)) hstep5
    have hlog := congrArg logOmega (ChartUQ.toChartU_eq_of_idealEquiv hcancel)
    rw [addUQ_toChartU, logOmega_addU, logOmega_smulUQ, logOmega_smulUQ, logOmega_smulUQ,
      logOmega_p11A, mul_zero, zero_add] at hlog
    exact mul_left_cancel₀ hmQ hlog
  · -- Case 2: `I ^ m * A ^ k ~ ⊤`
    have hI11 : IdealEquiv (I ^ (11 * m) * (A_z_ideal ^ 11) ^ k) ⊤ := by
      have h := idealEquiv_pow hIm 11
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 11, mul_comm k 11, pow_mul A_z_ideal 11 k,
        ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top] at h
      exact h
    have hstep1 : IdealEquiv (p.toIdeal ^ (11 * m)) ((A_z_ideal ^ 11) ^ k * q.toIdeal ^ (11 * m)) := by
      have h1 := ta_idealEquiv_mul (ta_idealEquiv_refl ((A_z_ideal ^ 11) ^ k)) hrel_pow
      have hL : (A_z_ideal ^ 11) ^ k * (I ^ (11 * m) * p.toIdeal ^ (11 * m)) =
          (I ^ (11 * m) * (A_z_ideal ^ 11) ^ k) * p.toIdeal ^ (11 * m) := by ring
      rw [hL] at h1
      have h2 := ta_idealEquiv_trans (ta_idealEquiv_symm (ta_idealEquiv_mul hI11 (ta_idealEquiv_refl _))) h1
      simpa [one_mul] using h2
    have hstep2 : IdealEquiv
        (E0_z_ideal ^ (k + 1) * (p.toIdeal ^ (11 * m) * E0_z_ideal))
        ((A_z_ideal ^ 11 * E0_z_ideal) ^ k * E0_z_ideal * (q.toIdeal ^ (11 * m) * E0_z_ideal)) := by
      have h := ta_idealEquiv_mul hstep1 (ta_idealEquiv_refl (E0_z_ideal ^ (k + 2)))
      have hL : p.toIdeal ^ (11 * m) * E0_z_ideal ^ (k + 2) =
          E0_z_ideal ^ (k + 1) * (p.toIdeal ^ (11 * m) * E0_z_ideal) := by
        rw [pow_add, pow_add, pow_one, pow_two]; ring
      have hR : (A_z_ideal ^ 11) ^ k * q.toIdeal ^ (11 * m) * E0_z_ideal ^ (k + 2) =
          (A_z_ideal ^ 11 * E0_z_ideal) ^ k * E0_z_ideal * (q.toIdeal ^ (11 * m) * E0_z_ideal) := by
        rw [mul_pow, pow_add, pow_two]; ring
      rw [hL, hR] at h; exact h
    have hstep3 : IdealEquiv
        (E0_z_ideal ^ (k + 1) * (p.toIdeal ^ (11 * m) * E0_z_ideal))
        ((p11A.toIdeal ^ k * E0_z_ideal) * (q.toIdeal ^ (11 * m) * E0_z_ideal)) :=
      ta_idealEquiv_trans hstep2
        (ta_idealEquiv_mul (ta_idealEquiv_mul (idealEquiv_pow A11_E0_equiv k)
          (ta_idealEquiv_refl E0_z_ideal)) (ta_idealEquiv_refl _))
    have hstep4 : IdealEquiv
        (E0_z_ideal ^ (k + 11 * m + 1) * (smulUQ (11 * m) p).toIdeal)
        (E0_z_ideal ^ (k + 11 * m) * ((smulUQ k p11A).toIdeal * (smulUQ (11 * m) q).toIdeal)) := by
      have hL := ta_idealEquiv_mul (ta_idealEquiv_refl (E0_z_ideal ^ (k + 1))) (smulUQ_idealEquiv p (11 * m))
      have hR := ta_idealEquiv_mul (smulUQ_idealEquiv p11A k) (smulUQ_idealEquiv q (11 * m))
      have hL_rew : E0_z_ideal ^ (k + 1) * (E0_z_ideal ^ (11 * m) * (smulUQ (11 * m) p).toIdeal) =
          E0_z_ideal ^ (k + 11 * m + 1) * (smulUQ (11 * m) p).toIdeal := by
        rw [show k + 11 * m + 1 = (k + 1) + 11 * m by omega, pow_add]; ring
      have hR_rew : E0_z_ideal ^ k * (smulUQ k p11A).toIdeal *
          (E0_z_ideal ^ (11 * m) * (smulUQ (11 * m) q).toIdeal) =
          E0_z_ideal ^ (k + 11 * m) * ((smulUQ k p11A).toIdeal * (smulUQ (11 * m) q).toIdeal) := by
        rw [pow_add]; ring
      rw [hL_rew] at hL; rw [hR_rew] at hR
      exact ta_idealEquiv_trans (ta_idealEquiv_symm hL) (ta_idealEquiv_trans hstep3 hR)
    have hstep5 : IdealEquiv
        (E0_z_ideal ^ (k + 11 * m + 1) * (smulUQ (11 * m) p).toIdeal)
        (E0_z_ideal ^ (k + 11 * m + 1) * (addUQ (smulUQ k p11A) (smulUQ (11 * m) q)).toIdeal) := by
      have hadd := ta_idealEquiv_mul (ta_idealEquiv_refl (E0_z_ideal ^ (k + 11 * m)))
        (addUQ_idealEquiv (smulUQ k p11A) (smulUQ (11 * m) q))
      have hrew : E0_z_ideal ^ (k + 11 * m) * (E0_z_ideal *
          (addUQ (smulUQ k p11A) (smulUQ (11 * m) q)).toIdeal) =
          E0_z_ideal ^ (k + 11 * m + 1) * (addUQ (smulUQ k p11A) (smulUQ (11 * m) q)).toIdeal := by
        rw [pow_succ]; ring
      rw [hrew] at hadd
      exact ta_idealEquiv_trans hstep4 hadd
    have hcancel := idealEquiv_cancel_mul_of_inv
      (ofPoly_ne_zero (pow_ne_zero (k + 11 * m + 1) E0UQ.U_monic.ne_zero))
      (E0_z_ideal_pow_inv (k + 11 * m + 1)) hstep5
    have hlog := congrArg logOmega (ChartUQ.toChartU_eq_of_idealEquiv hcancel)
    rw [addUQ_toChartU, logOmega_addU, logOmega_smulUQ, logOmega_smulUQ, logOmega_smulUQ,
      logOmega_p11A, mul_zero, zero_add] at hlog
    exact mul_left_cancel₀ hmQ hlog

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
