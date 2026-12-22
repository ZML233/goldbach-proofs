import Mathlib

namespace ClosureTransferenceMainProof

private lemma summable_int_inv_sq :
    Summable (fun k : ℤ => ((k : ℝ) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
  refine ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using hnat
  · convert hnat using 1
    funext n
    simp

private lemma summable_int_gaussian {A : ℝ} (hA : 0 < A) (B : ℝ) :
    Summable (fun k : ℤ => Real.exp (-A * ((k : ℝ) - B) ^ 2)) := by
  let g : ℤ → ℝ := fun k =>
    (if k = 0 then Real.exp (A * B ^ 2) else 0) +
      (Real.exp (A * B ^ 2) * (2 / A)) * ((k : ℝ) ^ 2)⁻¹
  have hg : Summable g :=
    ((hasSum_ite_eq (0 : ℤ) (Real.exp (A * B ^ 2))).summable).add
      (summable_int_inv_sq.mul_left _)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hg
  by_cases hk : k = 0
  · subst hk
    dsimp only [g]
    have h0pow : ((0 : ℝ) ^ 2)⁻¹ = 0 := by norm_num
    simp only [↓reduceIte, Int.cast_zero, zero_sub, h0pow, mul_zero, add_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg B])
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hsq_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hkR
    have hquad : -A * ((k : ℝ) - B) ^ 2 ≤ A * B ^ 2 - (A / 2) * (k : ℝ) ^ 2 := by
      have h1 : 0 ≤ ((k : ℝ) - 2 * B) ^ 2 := sq_nonneg _
      nlinarith
    have hexp1 : Real.exp (-A * ((k : ℝ) - B) ^ 2) ≤
        Real.exp (A * B ^ 2) * Real.exp (-((A / 2) * (k : ℝ) ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hy_pos : 0 < (A / 2) * (k : ℝ) ^ 2 := by positivity
    have hexp2 : Real.exp (-((A / 2) * (k : ℝ) ^ 2)) ≤ (2 / A) * ((k : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      have hle : (A / 2) * (k : ℝ) ^ 2 ≤ Real.exp ((A / 2) * (k : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp ((A / 2) * (k : ℝ) ^ 2)]
      have hinv : (Real.exp ((A / 2) * (k : ℝ) ^ 2))⁻¹ ≤ ((A / 2) * (k : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ hy_pos hle
      have hEq : ((A / 2) * (k : ℝ) ^ 2)⁻¹ = (2 / A) * ((k : ℝ) ^ 2)⁻¹ := by
        field_simp [hA.ne', hsq_pos.ne']
      rwa [hEq] at hinv
    dsimp only [g]
    simp only [hk, ↓reduceIte, zero_add]
    calc
      Real.exp (-A * ((k : ℝ) - B) ^ 2)
        ≤ Real.exp (A * B ^ 2) * Real.exp (-((A / 2) * (k : ℝ) ^ 2)) := hexp1
      _ ≤ Real.exp (A * B ^ 2) * ((2 / A) * ((k : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
      _ = Real.exp (A * B ^ 2) * (2 / A) * ((k : ℝ) ^ 2)⁻¹ := by ring

private lemma tsum_cexp_shifted_gaussian {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (α θ : ℝ) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * t * (α - (k : ℝ) * c) ^ 2)) ∧
    Summable (fun n : ℤ => Real.exp (-Real.pi / t * (c⁻¹ * ((n : ℝ) - θ)) ^ 2)) ∧
    (∑' k : ℤ, Complex.exp (((-Real.pi * t * (α - (k : ℝ) * c) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))) =
      ((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' n : ℤ, Complex.exp (((-Real.pi / t * (c⁻¹ * ((n : ℝ) - θ)) ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((c⁻¹ * ((n : ℝ) - θ) * α : ℝ) : ℂ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum1 : Summable (fun k : ℤ => Real.exp (-Real.pi * t * (α - (k : ℝ) * c) ^ 2)) := by
    have hA : 0 < Real.pi * t * c ^ 2 := by positivity
    refine (summable_int_gaussian hA (α / c)).congr fun k => ?_
    congr 1
    field_simp [hc.ne']
    ring
  have hsum2 : Summable (fun n : ℤ => Real.exp (-Real.pi / t * (c⁻¹ * ((n : ℝ) - θ)) ^ 2)) := by
    have hA : 0 < Real.pi / (t * c ^ 2) := by positivity
    refine (summable_int_gaussian hA θ).congr fun n => ?_
    congr 1
    field_simp [ht.ne', hc.ne']
  refine ⟨hsum1, hsum2, ?_⟩
  let aR : ℝ := t * c ^ 2
  have haR : 0 < aR := by positivity
  let a : ℂ := (aR : ℂ)
  have ha : 0 < a.re := by simpa [a] using haR
  let b : ℂ := ((t * α * c : ℝ) : ℂ) - Complex.I * (θ : ℂ)
  have hquad := Complex.tsum_exp_neg_quadratic ha b
  have hlhs : (∑' k : ℤ, Complex.exp (((-Real.pi * t * (α - (k : ℝ) * c) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))) =
      Complex.exp ((-Real.pi * t * α ^ 2 : ℝ) : ℂ) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (k : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (k : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← Complex.exp_add]
    congr 1
    dsimp only [a, aR, b]
    push_cast
    ring
  rw [hlhs, hquad]
  have hfactor : (1 : ℂ) / a ^ (1 / 2 : ℂ) = ((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have hpow : a ^ (1 / 2 : ℂ) = ((aR ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hhalf, ← Complex.ofReal_cpow haR.le]
    have haR_sqrt : aR ^ ((1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) * c := by
      dsimp only [aR]
      rw [Real.mul_rpow ht.le (sq_nonneg c), ← Real.sqrt_eq_rpow (c ^ 2), Real.sqrt_sq hc.le]
    have hinvR : (t ^ ((1 : ℝ) / 2) * c)⁻¹ = c⁻¹ * t ^ (-(1 : ℝ) / 2) := by
      rw [mul_inv, mul_comm, ← Real.rpow_neg ht.le]
      ring_nf
    rw [hpow, haR_sqrt, one_div, ← Complex.ofReal_inv, hinvR]
  rw [hfactor, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← tsum_mul_left]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply]
  rw [← Complex.exp_add]
  congr 1
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hnb : (-(n : ℂ) + Complex.I * b) ^ 2 =
      (((n : ℂ) - (θ : ℂ)) ^ 2 - (t : ℂ) ^ 2 * (α : ℂ) ^ 2 * (c : ℂ) ^ 2) -
        2 * Complex.I * (t : ℂ) * (α : ℂ) * (c : ℂ) * ((n : ℂ) - (θ : ℂ)) := by
    have h1 : -(n : ℂ) + Complex.I * b =
        -((n : ℂ) - (θ : ℂ)) + Complex.I * ((t : ℂ) * (α : ℂ) * (c : ℂ)) := by
      dsimp only [b]
      push_cast
      linear_combination -(θ : ℂ) * Complex.I_sq
    rw [h1]
    linear_combination ((t : ℂ) * (α : ℂ) * (c : ℂ)) ^ 2 * Complex.I_sq
  rw [Int.cast_neg, hnb]
  dsimp only [a, aR]
  push_cast
  field_simp [htC, hcC]
  ring

private noncomputable def bDual {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin m) ℝ F) (i : Fin m) : F :=
  (InnerProductSpace.toDual ℝ F).symm (b.coord i).toContinuousLinearMap

private lemma inner_bDual_basis {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin m) ℝ F) (i j : Fin m) :
    inner ℝ (bDual b i) (b j) = if i = j then 1 else 0 := by
  dsimp only [bDual]
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h']

private lemma eq_sum_bDual {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin m) ℝ F) (y : F) :
    y = ∑ i : Fin m, inner ℝ y (b i) • bDual b i := by
  apply sub_eq_zero.mp
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left, ← b.sum_repr w, inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [real_inner_smul_right, inner_sub_left, sum_inner]
  have hsum : (∑ i : Fin m, inner ℝ (inner ℝ y (b i) • bDual b i) (b j)) = inner ℝ y (b j) := by
    have hterm : ∀ i : Fin m,
        inner ℝ (inner ℝ y (b i) • bDual b i) (b j) =
          if i = j then inner ℝ y (b i) else 0 := by
      intro i
      rw [real_inner_smul_left, inner_bDual_basis]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  rw [hsum, sub_self, mul_zero]

private noncomputable def zBasis {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : Module.Basis (Fin m) ℝ F) (k : Fin m → ℤ) : F :=
  ∑ i : Fin m, (k i : ℝ) • b i

private noncomputable def yBasis {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin m) ℝ F) (n : Fin m → ℤ) : F :=
  ∑ i : Fin m, (n i : ℝ) • bDual b i

private lemma cexp_add_im_norm (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ = Real.exp x := by
  rw [Complex.norm_exp]
  have hre : ((x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)).re = x := by
    simp [mul_assoc]
  rw [hre]

private lemma cexp_add_im_re (x y : ℝ) :
    (Complex.exp ((x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))).re =
      Real.exp x * Real.cos (2 * Real.pi * y) := by
  have hEq : (x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) =
      (x : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hEq, Complex.exp_add, Complex.mul_re]
  have hexp_im : (Complex.exp (x : ℂ)).im = 0 := by
    rw [← Complex.ofReal_exp, Complex.ofReal_im]
  have hexp_re : (Complex.exp (x : ℂ)).re = Real.exp x := by
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hexp_re, hexp_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

private lemma unit_orth_decomp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : F} (he : ‖e‖ = 1) (x : F) :
    let W := (Submodule.span ℝ ({e} : Set F))ᗮ
    x - inner ℝ e x • e ∈ W ∧
      ‖x‖ ^ 2 = ‖x - inner ℝ e x • e‖ ^ 2 + (inner ℝ e x) ^ 2 := by
  intro W
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hmem : x - inner ℝ e x • e ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_sub_left, real_inner_smul_left, hee, mul_one, real_inner_comm x e, sub_self]
  refine ⟨hmem, ?_⟩
  have horth : inner ℝ (x - inner ℝ e x • e) (inner ℝ e x • e) = 0 := by
    rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem, mul_zero]
  have hsum : x = (x - inner ℝ e x • e) + inner ℝ e x • e := (sub_add_cancel x _).symm
  conv_lhs => rw [hsum]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

private lemma unit_orth_finrank {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {e : F} (he : ‖e‖ = 1) :
    Module.finrank ℝ (Submodule.span ℝ ({e} : Set F))ᗮ + 1 = Module.finrank ℝ F := by
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he
    norm_num at he
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({e} : Set F)) = 1 :=
    finrank_span_singleton he_ne
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e} : Set F))
  omega

private lemma basis_snoc_split {m : ℕ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (m + 1)) ℝ F) :
    ∃ (W : Submodule ℝ F) (bW : Module.Basis (Fin m) ℝ W) (w₀ : W) (c : ℝ),
      0 < c ∧
      ∀ u : F, ∃ (u' : W) (α : ℝ),
        (∀ (k_last : ℤ) (k' : Fin m → ℤ),
          ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2 =
            ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2 + (α - (k_last : ℝ) * c) ^ 2) ∧
        (∀ (n_last : ℤ) (n' : Fin m → ℤ),
          ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2 =
            ‖yBasis bW n'‖ ^ 2 + (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2 ∧
          inner ℝ (yBasis b (Fin.snoc n' n_last)) u =
            inner ℝ (yBasis bW n') u' +
              (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) * α) := by
    let vStar : F := bDual b (Fin.last m)
    have hvStar_inner : inner ℝ vStar (b (Fin.last m)) = 1 := by
      simpa [vStar] using inner_bDual_basis b (Fin.last m) (Fin.last m)
    have hvStar_pos : 0 < ‖vStar‖ := by
      rw [norm_pos_iff]
      intro h0
      rw [h0, inner_zero_left] at hvStar_inner
      norm_num at hvStar_inner
    let c : ℝ := ‖vStar‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hvStar_pos
    let e : F := c • vStar
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e, c]
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hvStar_pos.ne']
    have hee : inner ℝ e e = 1 := by
      rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
    let W : Submodule ℝ F := (Submodule.span ℝ ({e} : Set F))ᗮ
    have hfinF : Module.finrank ℝ F = m + 1 := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hfinW : Module.finrank ℝ W = m := by
      have h1 : Module.finrank ℝ W + 1 = Module.finrank ℝ F := unit_orth_finrank he_norm
      omega
    have hb_in_W : ∀ i : Fin m, b i.castSucc ∈ W := by
      intro i
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
      dsimp only [e, vStar]
      rw [real_inner_smul_left, inner_bDual_basis]
      have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp [hne]
    let vW : Fin m → W := fun i => ⟨b i.castSucc, hb_in_W i⟩
    have hvW_li : LinearIndependent ℝ vW := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgF : ∑ i : Fin m, g i • b i.castSucc = 0 := by
        have h1 := congr_arg Subtype.val hg
        simpa [vW] using h1
      let g' : Fin (m + 1) → ℝ := Fin.snoc g 0
      have hg' : ∑ i : Fin (m + 1), g' i • b i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [g', hgF]
      have hall := Fintype.linearIndependent_iff.mp b.linearIndependent g' hg'
      intro i
      simpa [g'] using hall i.castSucc
    have hvW_span : ⊤ ≤ Submodule.span ℝ (Set.range vW) := by
      have eq_fin : Module.finrank ℝ (Submodule.span ℝ (Set.range vW)) = Module.finrank ℝ W := by
        rw [finrank_span_eq_card hvW_li, Fintype.card_fin, hfinW]
      rw [Submodule.eq_top_of_finrank_eq eq_fin]
    let bW : Module.Basis (Fin m) ℝ W := Module.Basis.mk hvW_li hvW_span
    have hbW_coe : ∀ i : Fin m, ((bW i : W) : F) = b i.castSucc := by
      intro i
      simp [bW]
      rfl
    have heb_last : inner ℝ e (b (Fin.last m)) = c := by
      dsimp only [e]
      rw [real_inner_smul_left, hvStar_inner, mul_one]
    have hw0_mem : b (Fin.last m) - c • e ∈ W := by
      rw [← heb_last]
      exact (unit_orth_decomp he_norm (b (Fin.last m))).1
    let w₀ : W := ⟨b (Fin.last m) - c • e, hw0_mem⟩
    have hb_last : b (Fin.last m) = (w₀ : F) + c • e := by
      simp [w₀]
    have hbDual_last : bDual b (Fin.last m) = c⁻¹ • e := by
      dsimp only [e, vStar]
      rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    have hbDual_cast : ∀ i : Fin m,
        bDual b i.castSucc = ((bDual bW i : W) : F) - (c⁻¹ * inner ℝ (bDual bW i) w₀) • e := by
      intro i
      apply sub_eq_zero.mp
      apply ext_inner_right ℝ
      intro w
      rw [inner_zero_left, ← b.sum_repr w, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_smul_right, inner_sub_left]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hne : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
        rw [inner_bDual_basis]
        simp only [hne, ↓reduceIte]
        rw [hb_last, inner_sub_left, inner_add_right, inner_add_right]
        have hW_e : inner ℝ ((bDual bW i : W) : F) (c • e) = 0 := by
          rw [real_inner_smul_right,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bDual bW i).2, mul_zero]
        have he_w0 : inner ℝ ((c⁻¹ * inner ℝ (bDual bW i) w₀) • e) (w₀ : F) = 0 := by
          rw [real_inner_smul_left,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.2, mul_zero]
        have he_ce : inner ℝ ((c⁻¹ * inner ℝ (bDual bW i) w₀) • e) (c • e) =
            inner ℝ (bDual bW i) w₀ := by
          rw [real_inner_smul_left, real_inner_smul_right, hee, mul_one]
          field_simp [hc_pos.ne']
        have h1 : inner ℝ ((bDual bW i : W) : F) (w₀ : F) = inner ℝ (bDual bW i) w₀ := rfl
        rw [hW_e, he_w0, he_ce, h1]
        ring
      · rw [inner_bDual_basis]
        simp only [Fin.castSucc_inj]
        rw [inner_sub_left, real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hb_in_W j'), mul_zero, sub_zero,
          ← hbW_coe j']
        have h1 : inner ℝ ((bDual bW i : W) : F) ((bW j' : W) : F) =
            inner ℝ (bDual bW i) (bW j') := rfl
        rw [h1, inner_bDual_basis, sub_self, mul_zero]
    refine ⟨W, bW, w₀, c, hc_pos, fun u => ?_⟩
    let α : ℝ := inner ℝ e u
    let u' : W := ⟨u - α • e, (unit_orth_decomp he_norm u).1⟩
    have hu_eq : u = (u' : F) + α • e := by simp [u', α]
    have hz_snoc : ∀ (k_last : ℤ) (k' : Fin m → ℤ),
        ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2 =
          ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2 + (α - (k_last : ℝ) * c) ^ 2 := by
      intro k_last k'
      have hz_eq : zBasis b (Fin.snoc k' k_last) =
          (((zBasis bW k' + (k_last : ℝ) • w₀ : W) : F)) + ((k_last : ℝ) * c) • e := by
        dsimp only [zBasis]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hb_last, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Submodule.coe_sum]
        have hsum_coe : (∑ i : Fin m, (k' i : ℝ) • ((bW i : W) : F)) =
            ∑ i : Fin m, (k' i : ℝ) • b i.castSucc := by
          refine Finset.sum_congr rfl fun i _ => by rw [hbW_coe]
        rw [hsum_coe, smul_add, smul_smul, add_assoc]
      have hdiff : u - zBasis b (Fin.snoc k' k_last) =
          (((u' - (k_last : ℝ) • w₀ - zBasis bW k' : W) : F)) +
            (α - (k_last : ℝ) * c) • e := by
        rw [hu_eq, hz_eq, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_add,
          Submodule.coe_smul_of_tower, sub_smul]
        abel
      have hproj : inner ℝ e (u - zBasis b (Fin.snoc k' k_last)) = α - (k_last : ℝ) * c := by
        rw [hdiff, inner_add_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp
            (u' - (k_last : ℝ) • w₀ - zBasis bW k').2,
          zero_add, real_inner_smul_right, hee, mul_one]
      have hrem : (u - zBasis b (Fin.snoc k' k_last)) -
            inner ℝ e (u - zBasis b (Fin.snoc k' k_last)) • e =
          ((u' - (k_last : ℝ) • w₀ - zBasis bW k' : W) : F) := by
        rw [hproj, hdiff, add_sub_cancel_right]
      have hpyth := (unit_orth_decomp he_norm (u - zBasis b (Fin.snoc k' k_last))).2
      rw [hrem, hproj] at hpyth
      exact hpyth
    have hy_snoc : ∀ (n_last : ℤ) (n' : Fin m → ℤ),
        ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2 =
          ‖yBasis bW n'‖ ^ 2 + (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2 ∧
        inner ℝ (yBasis b (Fin.snoc n' n_last)) u =
          inner ℝ (yBasis bW n') u' +
            (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) * α := by
      intro n_last n'
      let γ : ℝ := c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)
      have hy_eq : yBasis b (Fin.snoc n' n_last) = ((yBasis bW n' : W) : F) + γ • e := by
        dsimp only [yBasis]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hbDual_cast, hbDual_last, smul_sub,
          Finset.sum_sub_distrib, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        have hsum_e : (∑ x : Fin m, (n' x : ℝ) • ((c⁻¹ * inner ℝ (bDual bW x) w₀) • e)) =
            (c⁻¹ * inner ℝ (yBasis bW n') w₀) • e := by
          have hcoeff : c⁻¹ * inner ℝ (yBasis bW n') w₀ =
              ∑ x : Fin m, (n' x : ℝ) * (c⁻¹ * inner ℝ (bDual bW x) w₀) := by
            dsimp only [yBasis]
            rw [sum_inner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [real_inner_smul_left]
            ring
          rw [hcoeff, Finset.sum_smul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_smul]
        rw [hsum_e]
        have hγ : γ • e = (n_last : ℝ) • (c⁻¹ • e) - (c⁻¹ * inner ℝ (yBasis bW n') w₀) • e := by
          rw [smul_smul (n_last : ℝ) c⁻¹ e, ← sub_smul]
          congr 1
          dsimp only [γ]
          ring
        rw [hγ]
        abel
      have hproj : inner ℝ e (yBasis b (Fin.snoc n' n_last)) = γ := by
        rw [hy_eq, inner_add_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (yBasis bW n').2,
          zero_add, real_inner_smul_right, hee, mul_one]
      have hrem : yBasis b (Fin.snoc n' n_last) -
            inner ℝ e (yBasis b (Fin.snoc n' n_last)) • e = ((yBasis bW n' : W) : F) := by
        rw [hproj, hy_eq, add_sub_cancel_right]
      constructor
      · have hpyth := (unit_orth_decomp he_norm (yBasis b (Fin.snoc n' n_last))).2
        rw [hrem, hproj] at hpyth
        exact hpyth
      · rw [hy_eq, hu_eq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (yBasis bW n').2, mul_zero, add_zero,
          real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp u'.2, mul_zero, zero_add,
          real_inner_smul_left, real_inner_smul_right, hee, mul_one]
        rfl
    exact ⟨u', α, hz_snoc, hy_snoc⟩

private lemma gaussian_poisson_step_primal (m : ℕ) {F W : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (b : Module.Basis (Fin (m + 1)) ℝ F) (bW : Module.Basis (Fin m) ℝ W)
    (w₀ : W) (c : ℝ) (hc_pos : 0 < c) (CW : ℝ) (hCW_pos : 0 < CW)
    {t : ℝ} (ht : 0 < t) (u : F) (u' : W) (α : ℝ)
    (hz_snoc : ∀ (k_last : ℤ) (k' : Fin m → ℤ),
      ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2 =
        ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2 + (α - (k_last : ℝ) * c) ^ 2)
    (hsum_dual_W : Summable (fun n' : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2)))
    (hIH : ∀ (t : ℝ), 0 < t → ∀ (u : W),
      Summable (fun k : Fin m → ℤ => Real.exp (-Real.pi * t * ‖u - zBasis bW k‖ ^ 2)) ∧
      Summable (fun n : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis bW n‖ ^ 2)) ∧
      (∑' k : Fin m → ℤ, ((Real.exp (-Real.pi * t * ‖u - zBasis bW k‖ ^ 2) : ℝ) : ℂ)) =
        ((CW * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∑' n : Fin m → ℤ,
            Complex.exp (((-Real.pi / t * ‖yBasis bW n‖ ^ 2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis bW n) u : ℝ) : ℂ))) :
    Summable (fun p : ℤ × (Fin m → ℤ) =>
      Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc p.2 p.1)‖ ^ 2)) := by
      rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
      have hrow : ∀ k_last : ℤ, Summable (fun k' : Fin m → ℤ =>
          Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2)) := by
        intro k_last
        simp_rw [hz_snoc k_last]
        have hsplit : (fun k' : Fin m → ℤ =>
            Real.exp (-Real.pi * t *
              (‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2 + (α - (k_last : ℝ) * c) ^ 2))) =
            fun k' => Real.exp (-Real.pi * t * (α - (k_last : ℝ) * c) ^ 2) *
              Real.exp (-Real.pi * t * ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2) := by
          funext k'
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsplit]
        exact (hIH t ht (u' - (k_last : ℝ) • w₀)).1.mul_left _
      refine ⟨hrow, ?_⟩
      let M : ℝ := CW * t ^ (-(m : ℝ) / 2) *
        ∑' n' : Fin m → ℤ, Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2)
      have h1d := (tsum_cexp_shifted_gaussian ht hc_pos α 0).1
      refine Summable.of_nonneg_of_le
        (fun k_last => tsum_nonneg fun _ => (Real.exp_pos _).le)
        (fun k_last => ?_) (h1d.mul_left M)
      have hrow_eq : (∑' k' : Fin m → ℤ,
          Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2)) =
          Real.exp (-Real.pi * t * (α - (k_last : ℝ) * c) ^ 2) *
            ∑' k' : Fin m → ℤ,
              Real.exp (-Real.pi * t * ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k' => ?_
        rw [hz_snoc, ← Real.exp_add]
        congr 1
        ring
      rw [hrow_eq, mul_comm M]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hIH_k := (hIH t ht (u' - (k_last : ℝ) • w₀)).2.2
      have hre := congr_arg Complex.re hIH_k
      have hlhs_re : (∑' k' : Fin m → ℤ,
          ((Real.exp (-Real.pi * t * ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2) : ℝ) : ℂ)).re =
          ∑' k' : Fin m → ℤ,
            Real.exp (-Real.pi * t * ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2) := by
        rw [← Complex.ofReal_tsum, Complex.ofReal_re]
      rw [hlhs_re] at hre
      have hsumC : Summable (fun n' : Fin m → ℤ =>
          Complex.exp (((-Real.pi / t * ‖yBasis bW n'‖ ^ 2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((inner ℝ (yBasis bW n') (u' - (k_last : ℝ) • w₀) : ℝ) : ℂ))) := by
        refine Summable.of_norm ?_
        simpa only [cexp_add_im_norm] using hsum_dual_W
      have hrhs_re : (((CW * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∑' n' : Fin m → ℤ,
            Complex.exp (((-Real.pi / t * ‖yBasis bW n'‖ ^ 2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((inner ℝ (yBasis bW n') (u' - (k_last : ℝ) • w₀) : ℝ) : ℂ))).re =
          (CW * t ^ (-(m : ℝ) / 2)) *
            ∑' n' : Fin m → ℤ,
              Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2) *
                Real.cos (2 * Real.pi * inner ℝ (yBasis bW n') (u' - (k_last : ℝ) • w₀)) := by
        rw [Complex.re_ofReal_mul, Complex.re_tsum hsumC]
        apply congr_arg ((CW * t ^ (-(m : ℝ) / 2)) * ·)
        exact tsum_congr fun n' => cexp_add_im_re _ _
      rw [hrhs_re] at hre
      rw [hre]
      dsimp only [M]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcos_sum : Summable (fun n' : Fin m → ℤ =>
          Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2) *
            Real.cos (2 * Real.pi * inner ℝ (yBasis bW n') (u' - (k_last : ℝ) • w₀))) := by
        refine Summable.of_norm_bounded hsum_dual_W fun n' => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      refine hcos_sum.tsum_le_tsum (fun n' => ?_) hsum_dual_W
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

private lemma gaussian_poisson_step_dual (m : ℕ) {F W : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (b : Module.Basis (Fin (m + 1)) ℝ F) (bW : Module.Basis (Fin m) ℝ W)
    (w₀ : W) (c : ℝ) (hc_pos : 0 < c) {t : ℝ} (ht : 0 < t) (u : F) (u' : W) (α : ℝ)
    (hy_snoc : ∀ (n_last : ℤ) (n' : Fin m → ℤ),
      ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2 =
        ‖yBasis bW n'‖ ^ 2 + (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2 ∧
      inner ℝ (yBasis b (Fin.snoc n' n_last)) u =
        inner ℝ (yBasis bW n') u' +
          (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) * α)
    (hsum_dual_W : Summable (fun n' : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2))) :
    Summable (fun p : (Fin m → ℤ) × ℤ =>
      Real.exp (-Real.pi / t * ‖yBasis b (Fin.snoc p.1 p.2)‖ ^ 2)) := by
      rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
      have hrow : ∀ n' : Fin m → ℤ, Summable (fun n_last : ℤ =>
          Real.exp (-Real.pi / t * ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2)) := by
        intro n'
        have hrow_congr : (fun n_last : ℤ =>
            Real.exp (-Real.pi / t * ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2)) =
            fun n_last : ℤ => Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2) *
              Real.exp (-Real.pi / t * (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2) := by
          funext n_last
          rw [(hy_snoc n_last n').1, ← Real.exp_add]
          congr 1
          ring
        rw [hrow_congr]
        exact ((tsum_cexp_shifted_gaussian ht hc_pos 0 (inner ℝ (yBasis bW n') w₀)).2.1).mul_left _
      refine ⟨hrow, ?_⟩
      let M1 : ℝ := (c⁻¹ * t ^ (-(1 : ℝ) / 2))⁻¹ *
        ∑' k_last : ℤ, Real.exp (-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2)
      refine Summable.of_nonneg_of_le
        (fun n' => tsum_nonneg fun _ => (Real.exp_pos _).le)
        (fun n' => ?_) (hsum_dual_W.mul_right M1)
      have hrow_eq : (∑' n_last : ℤ,
          Real.exp (-Real.pi / t * ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2)) =
          Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2) *
            ∑' n_last : ℤ,
              Real.exp (-Real.pi / t * (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n_last => ?_
        rw [(hy_snoc n_last n').1, ← Real.exp_add]
        congr 1
        ring
      rw [hrow_eq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h1d := tsum_cexp_shifted_gaussian ht hc_pos 0 (inner ℝ (yBasis bW n') w₀)
      have hre := congr_arg Complex.re h1d.2.2
      have hrhs_re : (((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∑' n_last : ℤ, Complex.exp (((-Real.pi / t *
              (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀) * 0 : ℝ) : ℂ))).re =
          (c⁻¹ * t ^ (-(1 : ℝ) / 2)) *
            ∑' n_last : ℤ,
              Real.exp (-Real.pi / t * (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2) := by
        simp only [mul_zero, Complex.ofReal_zero, add_zero, Complex.re_ofReal_mul]
        apply congr_arg ((c⁻¹ * t ^ (-(1 : ℝ) / 2)) * ·)
        have hEq : (fun n_last : ℤ =>
            Complex.exp ((-Real.pi / t *
              (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2 : ℝ) : ℂ)) =
            fun n_last : ℤ => ((Real.exp (-Real.pi / t *
              (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2) : ℝ) : ℂ) := by
          funext n_last
          rw [Complex.ofReal_exp]
        rw [hEq, ← Complex.ofReal_tsum, Complex.ofReal_re]
      rw [hrhs_re] at hre
      have hsum1dC : Summable (fun k_last : ℤ =>
          Complex.exp (((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
              ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ))) := by
        refine Summable.of_norm ?_
        refine h1d.1.congr fun k_last => ?_
        have hEq : ((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
              2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
                ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ) =
            ((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((-(k_last : ℝ) * inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hEq, cexp_add_im_norm]
      have hlhs_le : (∑' k_last : ℤ,
          Complex.exp (((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
              ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ))).re ≤
          ∑' k_last : ℤ, Real.exp (-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2) := by
        calc
          _ ≤ ‖∑' k_last : ℤ,
                Complex.exp (((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
                  2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
                    ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ))‖ := Complex.re_le_norm _
          _ ≤ ∑' k_last : ℤ,
                ‖Complex.exp (((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
                  2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
                    ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ))‖ :=
              norm_tsum_le_tsum_norm hsum1dC.norm
          _ = ∑' k_last : ℤ, Real.exp (-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2) := by
              refine tsum_congr fun k_last => ?_
              have hEq : ((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
                    2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
                      ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ) =
                  ((-Real.pi * t * (0 - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) +
                    2 * (Real.pi : ℂ) * Complex.I *
                      ((-(k_last : ℝ) * inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ) := by
                push_cast
                ring
              rw [hEq, cexp_add_im_norm]
      rw [hre] at hlhs_le
      have hfac_pos : 0 < c⁻¹ * t ^ (-(1 : ℝ) / 2) := by positivity
      dsimp only [M1]
      exact (le_inv_mul_iff₀ hfac_pos).mpr hlhs_le

private lemma exp_step_inner_combine (t α c : ℝ) (k_last : ℤ) (y_norm_sq y_u y_w : ℝ) :
    Complex.exp ((-Real.pi * t * (α - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((-Real.pi / t * y_norm_sq : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((y_u - (k_last : ℝ) * y_w : ℝ) : ℂ)) =
    Complex.exp (((-Real.pi / t * y_norm_sq : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (y_u : ℂ)) *
    Complex.exp (((-Real.pi * t * (α - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) * (y_w : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  apply congr_arg Complex.exp
  push_cast
  ring

private lemma cexp_sub_im_norm (a : ℝ) (k : ℤ) (b : ℝ) :
    ‖Complex.exp ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ))‖ =
      Real.exp a := by
  have hEq : (a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) =
      (a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℝ) * b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hEq, cexp_add_im_norm]

private lemma exp_eval_k_combine (t α : ℝ) (y_norm_sq y_u d : ℝ) :
    Complex.exp (((-Real.pi / t * y_norm_sq : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (y_u : ℂ)) *
    Complex.exp (((-Real.pi / t * d ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((d * α : ℝ) : ℂ)) =
    Complex.exp (((-Real.pi / t * (y_norm_sq + d ^ 2) : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((y_u + d * α : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  apply congr_arg Complex.exp
  push_cast
  ring

private lemma step_rpow_const (m : ℕ) (CW c t : ℝ) (ht : 0 < t) :
    ((CW * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * ((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      (((CW * c⁻¹) * t ^ (-((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  apply congr_arg Complex.ofReal
  have hrpow : t ^ (-((m + 1 : ℕ) : ℝ) / 2) = t ^ (-(m : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]
    apply congr_arg (t ^ ·)
    push_cast
    ring
  rw [hrpow]
  ring

private lemma gaussian_poisson_step (m : ℕ) {F W : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (b : Module.Basis (Fin (m + 1)) ℝ F) (bW : Module.Basis (Fin m) ℝ W)
    (w₀ : W) (c : ℝ) (hc_pos : 0 < c)
    (hsplit_u : ∀ u : F, ∃ (u' : W) (α : ℝ),
      (∀ (k_last : ℤ) (k' : Fin m → ℤ),
        ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2 =
          ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2 + (α - (k_last : ℝ) * c) ^ 2) ∧
      (∀ (n_last : ℤ) (n' : Fin m → ℤ),
        ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2 =
          ‖yBasis bW n'‖ ^ 2 + (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) ^ 2 ∧
        inner ℝ (yBasis b (Fin.snoc n' n_last)) u =
          inner ℝ (yBasis bW n') u' +
            (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀)) * α))
    (CW : ℝ) (hCW_pos : 0 < CW)
    (hIH : ∀ (t : ℝ), 0 < t → ∀ (u : W),
      Summable (fun k : Fin m → ℤ => Real.exp (-Real.pi * t * ‖u - zBasis bW k‖ ^ 2)) ∧
      Summable (fun n : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis bW n‖ ^ 2)) ∧
      (∑' k : Fin m → ℤ, ((Real.exp (-Real.pi * t * ‖u - zBasis bW k‖ ^ 2) : ℝ) : ℂ)) =
        ((CW * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∑' n : Fin m → ℤ,
            Complex.exp (((-Real.pi / t * ‖yBasis bW n‖ ^ 2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis bW n) u : ℝ) : ℂ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (u : F),
      Summable (fun k : Fin (m + 1) → ℤ => Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2)) ∧
      Summable (fun n : Fin (m + 1) → ℤ => Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2)) ∧
      (∑' k : Fin (m + 1) → ℤ, ((Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2) : ℝ) : ℂ)) =
        ((C * t ^ (-((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ∑' n : Fin (m + 1) → ℤ,
            Complex.exp (((-Real.pi / t * ‖yBasis b n‖ ^ 2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis b n) u : ℝ) : ℂ)) := by
    refine ⟨CW * c⁻¹, mul_pos hCW_pos (inv_pos.mpr hc_pos), fun t ht u => ?_⟩
    rcases hsplit_u u with ⟨u', α, hz_snoc, hy_snoc⟩
    have hsum_dual_W : Summable (fun n' : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis bW n'‖ ^ 2)) :=
      (hIH t ht 0).2.1
    have hprimal_prod := gaussian_poisson_step_primal m b bW w₀ c hc_pos CW hCW_pos ht u u' α hz_snoc hsum_dual_W hIH
    have hdual_swap := gaussian_poisson_step_dual m b bW w₀ c hc_pos ht u u' α hy_snoc hsum_dual_W
    have hprimal : Summable (fun k : Fin (m + 1) → ℤ =>
        Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2)) := by
      rwa [← (Fin.snocEquiv (fun _ : Fin (m + 1) => ℤ)).summable_iff]
    have hdual : Summable (fun n : Fin (m + 1) → ℤ =>
        Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2)) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => ℤ)).summable_iff]
      exact (Equiv.prodComm ℤ (Fin m → ℤ)).summable_iff.mpr hdual_swap
    refine ⟨hprimal, hdual, ?_⟩
    have hsnoc_lhs : (∑' k : Fin (m + 1) → ℤ,
        ((Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2) : ℝ) : ℂ)) =
        ∑' p : ℤ × (Fin m → ℤ),
          ((Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc p.2 p.1)‖ ^ 2) : ℝ) : ℂ) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => ℤ)).tsum_eq]
      exact tsum_congr fun _ => rfl
    rw [hsnoc_lhs]
    have hprimalC : Summable (fun p : ℤ × (Fin m → ℤ) =>
        ((Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc p.2 p.1)‖ ^ 2) : ℝ) : ℂ)) :=
      Complex.summable_ofReal.mpr hprimal_prod
    rw [hprimalC.tsum_prod]
    let G : ℤ → (Fin m → ℤ) → ℂ := fun k_last n' =>
      Complex.exp (((-Real.pi / t * ‖yBasis bW n'‖ ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis bW n') u' : ℝ) : ℂ)) *
      Complex.exp (((-Real.pi * t * (α - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (k_last : ℂ) *
          ((inner ℝ (yBasis bW n') w₀ : ℝ) : ℂ))
    have hstep_inner : ∀ k_last : ℤ,
        (∑' k' : Fin m → ℤ,
          ((Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2) : ℝ) : ℂ)) =
        ((CW * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * ∑' n' : Fin m → ℤ, G k_last n' := by
      intro k_last
      dsimp only [G]
      have hfactor_out : (∑' k' : Fin m → ℤ,
          ((Real.exp (-Real.pi * t * ‖u - zBasis b (Fin.snoc k' k_last)‖ ^ 2) : ℝ) : ℂ)) =
          Complex.exp ((-Real.pi * t * (α - (k_last : ℝ) * c) ^ 2 : ℝ) : ℂ) *
            ∑' k' : Fin m → ℤ,
              ((Real.exp (-Real.pi * t * ‖(u' - (k_last : ℝ) • w₀) - zBasis bW k'‖ ^ 2) : ℝ) : ℂ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k' => ?_
        rw [hz_snoc, mul_add, Real.exp_add, Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm]
      rw [hfactor_out, (hIH t ht (u' - (k_last : ℝ) • w₀)).2.2, ← mul_assoc,
        mul_comm (Complex.exp _), mul_assoc, ← tsum_mul_left]
      apply congr_arg (((CW * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * ·)
      refine tsum_congr fun n' => ?_
      rw [inner_sub_right, real_inner_smul_right]
      exact exp_step_inner_combine t α c k_last (‖yBasis bW n'‖ ^ 2)
        (inner ℝ (yBasis bW n') u') (inner ℝ (yBasis bW n') w₀)
    rw [tsum_congr hstep_inner, tsum_mul_left]
    have hG_norm : ∀ p : ℤ × (Fin m → ℤ),
        ‖G p.1 p.2‖ = Real.exp (-Real.pi * t * (α - (p.1 : ℝ) * c) ^ 2) *
          Real.exp (-Real.pi / t * ‖yBasis bW p.2‖ ^ 2) := by
      intro p
      dsimp only [G]
      rw [norm_mul, cexp_add_im_norm, cexp_sub_im_norm, mul_comm]
    have hG_sum : Summable (Function.uncurry G) := by
      refine Summable.of_norm ?_
      refine (Summable.mul_of_nonneg
        (tsum_cexp_shifted_gaussian ht hc_pos α 0).1 hsum_dual_W
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr ?_
      intro p
      exact (hG_norm p).symm
    have heval_k : ∀ n' : Fin m → ℤ,
        (∑' k_last : ℤ, G k_last n') =
          ((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' n_last : ℤ,
              Complex.exp (((-Real.pi / t * ‖yBasis b (Fin.snoc n' n_last)‖ ^ 2 : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((inner ℝ (yBasis b (Fin.snoc n' n_last)) u : ℝ) : ℂ)) := by
      intro n'
      dsimp only [G]
      rw [tsum_mul_left,
        (tsum_cexp_shifted_gaussian ht hc_pos α (inner ℝ (yBasis bW n') w₀)).2.2,
        ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← tsum_mul_left]
      apply congr_arg (((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ·)
      refine tsum_congr fun n_last => ?_
      rw [(hy_snoc n_last n').1, (hy_snoc n_last n').2]
      exact exp_eval_k_combine t α (‖yBasis bW n'‖ ^ 2) (inner ℝ (yBasis bW n') u')
        (c⁻¹ * ((n_last : ℝ) - inner ℝ (yBasis bW n') w₀))
    have hsnoc_rhs : (∑' n : Fin (m + 1) → ℤ,
        Complex.exp (((-Real.pi / t * ‖yBasis b n‖ ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis b n) u : ℝ) : ℂ))) =
        ∑' p : (Fin m → ℤ) × ℤ,
          Complex.exp (((-Real.pi / t * ‖yBasis b (Fin.snoc p.1 p.2)‖ ^ 2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((inner ℝ (yBasis b (Fin.snoc p.1 p.2)) u : ℝ) : ℂ)) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => ℤ)).tsum_eq,
        ← (Equiv.prodComm (Fin m → ℤ) ℤ).tsum_eq]
      exact tsum_congr fun _ => rfl
    have hdualC_swap : Summable (fun p : (Fin m → ℤ) × ℤ =>
        Complex.exp (((-Real.pi / t * ‖yBasis b (Fin.snoc p.1 p.2)‖ ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((inner ℝ (yBasis b (Fin.snoc p.1 p.2)) u : ℝ) : ℂ))) := by
      refine Summable.of_norm ?_
      simpa only [cexp_add_im_norm] using hdual_swap
    have hswap_eval : (∑' (k_last : ℤ) (n' : Fin m → ℤ), G k_last n') =
        ((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∑' n : Fin (m + 1) → ℤ,
            Complex.exp (((-Real.pi / t * ‖yBasis b n‖ ^ 2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis b n) u : ℝ) : ℂ)) := by
      rw [← hG_sum.tsum_comm, tsum_congr heval_k, tsum_mul_left]
      apply congr_arg (((c⁻¹ * t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ·)
      rw [hsnoc_rhs]
      exact hdualC_swap.tsum_prod.symm
    rw [hswap_eval, ← mul_assoc, step_rpow_const m CW c t ht]

private lemma gaussian_poisson_basis_complex (m : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (b : Module.Basis (Fin m) ℝ F),
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (u : F),
        Summable (fun k : Fin m → ℤ => Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2)) ∧
        Summable (fun n : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2)) ∧
        (∑' k : Fin m → ℤ, ((Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2) : ℝ) : ℂ)) =
          ((C * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            ∑' n : Fin m → ℤ,
              Complex.exp (((-Real.pi / t * ‖yBasis b n‖ ^ 2 : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis b n) u : ℝ) : ℂ)) := by
  induction m with
  | zero =>
    intro F _ _ _ b
    refine ⟨1, zero_lt_one, fun t _ u => ?_⟩
    have hsub : Subsingleton F := b.equivFun.toEquiv.subsingleton
    have hu : u = 0 := Subsingleton.elim u 0
    refine ⟨Summable.of_finite, Summable.of_finite, ?_⟩
    rw [tsum_fintype, tsum_fintype]
    have hcard : (Finset.univ : Finset (Fin 0 → ℤ)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [hcard, Finset.sum_singleton, Finset.sum_singleton]
    have hz0 : zBasis b Fin.elim0 = 0 := by simp [zBasis]
    have hy0 : yBasis b Fin.elim0 = 0 := by simp [yBasis]
    rw [hu, hz0, hy0]
    simp
  | succ m ih =>
    intro F _ _ _ b
    obtain ⟨W, bW, w₀, c, hc_pos, hsplit_u⟩ := basis_snoc_split b
    obtain ⟨CW, hCW_pos, hIH⟩ := ih bW
    exact gaussian_poisson_step m b bW w₀ c hc_pos hsplit_u CW hCW_pos hIH

private lemma gaussian_poisson_basis_real (m : ℕ) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (b : Module.Basis (Fin m) ℝ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (u : F),
      Summable (fun k : Fin m → ℤ => Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2)) ∧
      Summable (fun n : Fin m → ℤ => Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2)) ∧
      (∑' k : Fin m → ℤ, Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2)) =
        (C * t ^ (-(m : ℝ) / 2)) *
          ∑' n : Fin m → ℤ,
            Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) *
              Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u) := by
  obtain ⟨C, hC, hcomplex⟩ := gaussian_poisson_basis_complex m b
  refine ⟨C, hC, fun t ht u => ?_⟩
  obtain ⟨hsum1, hsum2, heq⟩ := hcomplex t ht u
  refine ⟨hsum1, hsum2, ?_⟩
  have hre := congr_arg Complex.re heq
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  have hsumC : Summable (fun n : Fin m → ℤ =>
      Complex.exp (((-Real.pi / t * ‖yBasis b n‖ ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (yBasis b n) u : ℝ) : ℂ))) := by
    refine Summable.of_norm ?_
    simpa only [cexp_add_im_norm] using hsum2
  rw [Complex.re_tsum hsumC] at hre
  rw [hre]
  apply congr_arg ((C * t ^ (-(m : ℝ) / 2)) * ·)
  exact tsum_congr fun n => cexp_add_im_re _ _

private lemma sqrt_two_mul_exp_neg_pi_le :
    Real.sqrt 2 * Real.exp (-Real.pi) ≤ 1 / 4 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_half : (5 : ℝ) / 2 ≤ Real.exp (Real.pi / 2) := by
    linarith [Real.add_one_le_exp (Real.pi / 2)]
  have hexp_pi : (25 : ℝ) / 4 ≤ Real.exp Real.pi := by
    have hsq : ((5 : ℝ) / 2) * ((5 : ℝ) / 2) ≤ Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2) :=
      mul_le_mul hexp_half hexp_half (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hsq
    ring_nf at hsq ⊢
    exact hsq
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [Real.exp_neg]
  have hinv : (Real.exp Real.pi)⁻¹ ≤ 4 / 25 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 25 / 4) hexp_pi
    norm_num at h1
    exact h1
  calc
    Real.sqrt 2 * (Real.exp Real.pi)⁻¹
      ≤ (3 / 2) * (4 / 25) :=
        mul_le_mul hsqrt2 hinv (inv_nonneg.mpr (Real.exp_pos _).le) (by norm_num)
    _ ≤ 1 / 4 := by norm_num

private lemma cos_two_pi_ge_half {x : ℝ} (h : ∃ n : ℤ, |x - (n : ℝ)| ≤ 1 / 8) :
    1 / 2 ≤ Real.cos (2 * Real.pi * x) := by
  rcases h with ⟨n, hn⟩
  have hsplit : 2 * Real.pi * x = 2 * Real.pi * (x - (n : ℝ)) + (n : ℝ) * (2 * Real.pi) := by ring
  rw [hsplit, Real.cos_add_int_mul_two_pi, ← Real.cos_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_le : |2 * Real.pi * (x - (n : ℝ))| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith
  have hanti : Real.cos (Real.pi / 3) ≤ Real.cos |2 * Real.pi * (x - (n : ℝ))| :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ habs_le
  rwa [Real.cos_pi_div_three] at hanti

private lemma full_lattice_case_ge_two {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin N) ℝ F) (u : F)
    (hdual : ∀ n : Fin N → ℤ, ‖yBasis b n‖ ^ 2 ≤ (N : ℝ) * h ^ 2 →
      ∃ m : ℤ, |inner ℝ (yBasis b n) u - (m : ℝ)| ≤ 1 / 8) :
    ∃ k : Fin N → ℤ, ‖u - zBasis b k‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨C, hC_pos, hP⟩ := gaussian_poisson_basis_real N b
  let t : ℝ := h ^ 2 / 2
  have ht : 0 < t := by positivity
  have ht2 : 0 < 2 * t := by positivity
  have hthalf : 0 < t / 2 := by positivity
  let S_dual : ℝ → ℝ := fun s => ∑' n : Fin N → ℤ, Real.exp (-Real.pi / s * ‖yBasis b n‖ ^ 2)
  have hsum_dt : Summable (fun n : Fin N → ℤ => Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2)) :=
    (hP t ht 0).2.1
  have hsum_d2t : Summable (fun n : Fin N → ℤ => Real.exp (-Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2)) :=
    (hP (2 * t) ht2 0).2.1
  have hsum_dhalf : Summable (fun n : Fin N → ℤ => Real.exp (-Real.pi / (t / 2) * ‖yBasis b n‖ ^ 2)) :=
    (hP (t / 2) hthalf 0).2.1
  have hSt_pos : 0 < S_dual t := by
    have h0 : (1 : ℝ) ≤ S_dual t := by
      have hle := hsum_dt.le_tsum (0 : Fin N → ℤ) (fun _ _ => (Real.exp_pos _).le)
      have hy0 : yBasis b 0 = 0 := by simp [yBasis]
      simpa [hy0] using hle
    linarith
  have hS2t_le : S_dual (2 * t) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * S_dual t := by
    have h0_t := (hP t ht 0).2.2
    have h0_2t := (hP (2 * t) ht2 0).2.2
    simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one, zero_sub, norm_neg] at h0_t h0_2t
    have hprimal_le : (∑' k : Fin N → ℤ, Real.exp (-Real.pi * (2 * t) * ‖zBasis b k‖ ^ 2)) ≤
        ∑' k : Fin N → ℤ, Real.exp (-Real.pi * t * ‖zBasis b k‖ ^ 2) := by
      refine ((hP (2 * t) ht2 0).1.congr (fun k => by simp)).tsum_le_tsum (fun k => ?_)
        ((hP t ht 0).1.congr (fun k => by simp))
      apply Real.exp_le_exp.mpr
      have hprod : 0 ≤ Real.pi * t * ‖zBasis b k‖ ^ 2 := by positivity
      linarith
    rw [h0_2t, h0_t] at hprimal_le
    have hrpow2 : (2 * t) ^ (-(N : ℝ) / 2) = (2 : ℝ) ^ (-(N : ℝ) / 2) * t ^ (-(N : ℝ) / 2) :=
      Real.mul_rpow zero_le_two ht.le
    have hfac_pos : 0 < C * (2 * t) ^ (-(N : ℝ) / 2) := by positivity
    have hinv2 : ((2 : ℝ) ^ (-(N : ℝ) / 2))⁻¹ = (2 : ℝ) ^ ((N : ℝ) / 2) := by
      rw [← Real.rpow_neg zero_le_two]
      congr 1
      ring
    have h1 : S_dual (2 * t) * (C * (2 * t) ^ (-(N : ℝ) / 2)) ≤
        ((2 : ℝ) ^ ((N : ℝ) / 2) * S_dual t) * (C * (2 * t) ^ (-(N : ℝ) / 2)) := by
      calc
        S_dual (2 * t) * (C * (2 * t) ^ (-(N : ℝ) / 2))
          = C * (2 * t) ^ (-(N : ℝ) / 2) * S_dual (2 * t) := mul_comm _ _
        _ ≤ C * t ^ (-(N : ℝ) / 2) * S_dual t := hprimal_le
        _ = ((2 : ℝ) ^ ((N : ℝ) / 2) * S_dual t) * (C * (2 * t) ^ (-(N : ℝ) / 2)) := by
            rw [hrpow2, ← hinv2]
            have hne2 : (2 : ℝ) ^ (-(N : ℝ) / 2) ≠ 0 := by positivity
            field_simp [hne2]
    exact le_of_mul_le_mul_right h1 hfac_pos
  have hShalf_le : S_dual (t / 2) ≤ S_dual t := by
    refine hsum_dhalf.tsum_le_tsum (fun n => ?_) hsum_dt
    apply Real.exp_le_exp.mpr
    have hdiv : -Real.pi / (t / 2) = -2 * (Real.pi / t) := by field_simp [ht.ne']
    have hdiv1 : -Real.pi / t = -(Real.pi / t) := neg_div _ _
    rw [hdiv, hdiv1]
    have hpos : 0 < Real.pi / t := div_pos Real.pi_pos ht
    nlinarith [sq_nonneg ‖yBasis b n‖]
  have hratio_bound : (2 : ℝ) ^ ((N : ℝ) / 2) * Real.exp (-Real.pi * (N : ℝ)) ≤ 1 / 16 := by
    have hpow_eq : (2 : ℝ) ^ ((N : ℝ) / 2) * Real.exp (-Real.pi * (N : ℝ)) =
        (Real.sqrt 2 * Real.exp (-Real.pi)) ^ N := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.exp_nat_mul]
      congr 2 <;> ring
    rw [hpow_eq]
    have hbase := sqrt_two_mul_exp_neg_pi_le
    have hbase_nn : 0 ≤ Real.sqrt 2 * Real.exp (-Real.pi) := by positivity
    calc
      (Real.sqrt 2 * Real.exp (-Real.pi)) ^ N
        ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_left₀ hbase_nn hbase N
      _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      _ = 1 / 16 := by norm_num
  have hcos_term : ∀ n : Fin N → ℤ,
      (1 / 2 : ℝ) * Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) -
        (3 / 2 : ℝ) * (Real.exp (-Real.pi * (N : ℝ)) *
          Real.exp (-Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2)) ≤
      Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) *
        Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u) := by
    intro n
    by_cases hle : ‖yBasis b n‖ ^ 2 ≤ (N : ℝ) * h ^ 2
    · have hcos := cos_two_pi_ge_half (hdual n hle)
      have h1 : (1 / 2 : ℝ) * Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) ≤
          Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) *
            Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u) := by
        nlinarith [Real.exp_pos (-Real.pi / t * ‖yBasis b n‖ ^ 2)]
      have h2 : 0 ≤ (3 / 2 : ℝ) * (Real.exp (-Real.pi * (N : ℝ)) *
          Real.exp (-Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2)) := by positivity
      linarith
    · push Not at hle
      have hcos : -1 ≤ Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u) :=
        Real.neg_one_le_cos _
      have hexp_tail : Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) ≤
          Real.exp (-Real.pi * (N : ℝ)) *
            Real.exp (-Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ht_eq : h ^ 2 = 2 * t := by dsimp only [t]; ring
        rw [ht_eq] at hle
        have h1 : Real.pi * (N : ℝ) < Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2 := by
          have hpi : 0 < Real.pi / (2 * t) := div_pos Real.pi_pos ht2
          have hmul := mul_lt_mul_of_pos_left hle hpi
          field_simp [ht.ne'] at hmul ⊢
          linarith
        have hsplit : -Real.pi / t * ‖yBasis b n‖ ^ 2 =
            -(Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2) +
              (-Real.pi / (2 * t) * ‖yBasis b n‖ ^ 2) := by
          field_simp [ht.ne']
          ring
        linarith
      nlinarith [Real.exp_pos (-Real.pi / t * ‖yBasis b n‖ ^ 2)]
  have hcos_sum : Summable (fun n : Fin N → ℤ =>
      Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) *
        Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u)) := by
    refine Summable.of_norm_bounded hsum_dt fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hrhs_lower : (1 / 3 : ℝ) * (C * t ^ (-(N : ℝ) / 2) * S_dual t) ≤
      ∑' k : Fin N → ℤ, Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2) := by
    rw [(hP t ht u).2.2]
    have hlow_sum := (hsum_dt.mul_left (1 / 2 : ℝ)).sub
        ((hsum_d2t.mul_left (Real.exp (-Real.pi * (N : ℝ)))).mul_left (3 / 2 : ℝ))
    have htsum_le := hlow_sum.tsum_le_tsum hcos_term hcos_sum
    rw [Summable.tsum_sub (hsum_dt.mul_left _) ((hsum_d2t.mul_left _).mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at htsum_le
    change (1 / 2 : ℝ) * S_dual t -
      (3 / 2 : ℝ) * (Real.exp (-Real.pi * (N : ℝ)) * S_dual (2 * t)) ≤ _ at htsum_le
    have htail_le : Real.exp (-Real.pi * (N : ℝ)) * S_dual (2 * t) ≤ (1 / 16 : ℝ) * S_dual t := by
      calc
        Real.exp (-Real.pi * (N : ℝ)) * S_dual (2 * t)
          ≤ Real.exp (-Real.pi * (N : ℝ)) * ((2 : ℝ) ^ ((N : ℝ) / 2) * S_dual t) :=
            mul_le_mul_of_nonneg_left hS2t_le (Real.exp_pos _).le
        _ = ((2 : ℝ) ^ ((N : ℝ) / 2) * Real.exp (-Real.pi * (N : ℝ))) * S_dual t := by ring
        _ ≤ (1 / 16 : ℝ) * S_dual t := mul_le_mul_of_nonneg_right hratio_bound hSt_pos.le
    have h13 : (1 / 3 : ℝ) * S_dual t ≤
        ∑' n : Fin N → ℤ, Real.exp (-Real.pi / t * ‖yBasis b n‖ ^ 2) *
          Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u) := by
      linarith
    have hfac_pos : 0 ≤ C * t ^ (-(N : ℝ) / 2) := by positivity
    nlinarith
  have hlhs_upper : (∑' k : Fin N → ℤ, Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2)) ≤
      (1 / 16 : ℝ) * (C * t ^ (-(N : ℝ) / 2) * S_dual t) := by
    have hterm_le : ∀ k : Fin N → ℤ,
        Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2) ≤
          Real.exp (-Real.pi * (N : ℝ)) *
            Real.exp (-Real.pi * (t / 2) * ‖u - zBasis b k‖ ^ 2) := by
      intro k
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk := hnot k
      have ht_eq : h ^ 2 = 2 * t := by dsimp only [t]; ring
      rw [ht_eq] at hk
      have hN3 : (4 : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        have hN_R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hcube : (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * (N : ℝ) := by ring
        rw [hcube]
        nlinarith
      have h1 : (N : ℝ) ≤ (t / 2) * ‖u - zBasis b k‖ ^ 2 := by linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hle1 := (hP t ht u).1.tsum_le_tsum hterm_le ((hP (t / 2) hthalf u).1.mul_left _)
    rw [tsum_mul_left, (hP (t / 2) hthalf u).2.2] at hle1
    have hcos_half : Summable (fun n : Fin N → ℤ =>
        Real.exp (-Real.pi / (t / 2) * ‖yBasis b n‖ ^ 2) *
          Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u)) := by
      refine Summable.of_norm_bounded hsum_dhalf fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hcos_le : (∑' n : Fin N → ℤ,
        Real.exp (-Real.pi / (t / 2) * ‖yBasis b n‖ ^ 2) *
          Real.cos (2 * Real.pi * inner ℝ (yBasis b n) u)) ≤ S_dual (t / 2) :=
      hcos_half.tsum_le_tsum
        (fun n => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hsum_dhalf
    have hrpow_half : (t / 2) ^ (-(N : ℝ) / 2) = (2 : ℝ) ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
      congr 2
      ring
    calc
      (∑' k : Fin N → ℤ, Real.exp (-Real.pi * t * ‖u - zBasis b k‖ ^ 2))
        ≤ Real.exp (-Real.pi * (N : ℝ)) *
            (C * (t / 2) ^ (-(N : ℝ) / 2) * S_dual (t / 2)) := by
          refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_left hcos_le (by positivity)
      _ ≤ Real.exp (-Real.pi * (N : ℝ)) *
            (C * ((2 : ℝ) ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2)) * S_dual t) := by
          rw [hrpow_half]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hShalf_le (by positivity)
      _ = ((2 : ℝ) ^ ((N : ℝ) / 2) * Real.exp (-Real.pi * (N : ℝ))) *
            (C * t ^ (-(N : ℝ) / 2) * S_dual t) := by ring
      _ ≤ (1 / 16 : ℝ) * (C * t ^ (-(N : ℝ) / 2) * S_dual t) :=
          mul_le_mul_of_nonneg_right hratio_bound (by positivity)
  have hX_pos : 0 < C * t ^ (-(N : ℝ) / 2) * S_dual t := by positivity
  linarith

private lemma no_int_within_eighth {m : ℤ} {r : ℝ} (hr1 : 1 / 8 < |r|) (hr2 : |r| ≤ 1 / 2) :
    ¬ ∃ n : ℤ, |((m : ℝ) + r) - (n : ℝ)| ≤ 1 / 8 := by
  rintro ⟨n, hn⟩
  by_cases hmn : n = m
  · subst hmn
    have hEq : ((n : ℝ) + r) - (n : ℝ) = r := by ring
    rw [hEq] at hn
    linarith
  · have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hmn))
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using h2
    have htri : |(m : ℝ) - (n : ℝ)| ≤ |((m : ℝ) + r) - (n : ℝ)| + |r| := by
      have hEq : (m : ℝ) - (n : ℝ) = (((m : ℝ) + r) - (n : ℝ)) + (-r) := by ring
      calc
        |(m : ℝ) - (n : ℝ)| = |(((m : ℝ) + r) - (n : ℝ)) + (-r)| := by rw [hEq]
        _ ≤ |((m : ℝ) + r) - (n : ℝ)| + |-r| := abs_add_le _ _
        _ = |((m : ℝ) + r) - (n : ℝ)| + |r| := by rw [abs_neg]
    linarith

private lemma full_lattice_case_one {h : ℝ} (hh : 0 < h)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin 1) ℝ F) (u : F)
    (hdual : ∀ n : Fin 1 → ℤ, ‖yBasis b n‖ ^ 2 ≤ (1 : ℝ) * h ^ 2 →
      ∃ m : ℤ, |inner ℝ (yBasis b n) u - (m : ℝ)| ≤ 1 / 8) :
    ∃ k : Fin 1 → ℤ, ‖u - zBasis b k‖ ^ 2 * h ^ 2 ≤ (1 : ℝ) ^ 3 := by
  let v : F := b 0
  have hv_ne : v ≠ 0 := b.ne_zero 0
  let d : ℝ := ‖v‖
  have hd_pos : 0 < d := norm_pos_iff.mpr hv_ne
  have hu_span : u = (inner ℝ (bDual b 0) u) • v := by
    have hu_repr : u = (b.repr u 0) • v := by
      conv_lhs => rw [← b.sum_repr u]
      rw [Fin.sum_univ_one]
    have hinner : inner ℝ (bDual b 0) u = b.repr u 0 := by
      conv_lhs => rw [hu_repr]
      rw [real_inner_smul_right, inner_bDual_basis]
      simp
    rwa [← hinner] at hu_repr
  have hbDual_norm : ‖bDual b 0‖ = d⁻¹ := by
    have h1 : bDual b 0 = (b.repr (bDual b 0) 0) • v := by
      conv_lhs => rw [← b.sum_repr (bDual b 0)]
      rw [Fin.sum_univ_one]
    have h2 : inner ℝ (bDual b 0) v = 1 := by
      simpa [v] using inner_bDual_basis b 0 0
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
    have hcoeff_pos : 0 < b.repr (bDual b 0) 0 := by nlinarith [sq_pos_of_pos hd_pos]
    have hcoeff : b.repr (bDual b 0) 0 = (d ^ 2)⁻¹ := by
      field_simp [hd_pos.ne'] at h2 ⊢
      linarith
    rw [h1, norm_smul, Real.norm_of_nonneg hcoeff_pos.le, hcoeff]
    change (d ^ 2)⁻¹ * d = d⁻¹
    field_simp [hd_pos.ne']
  let α : ℝ := inner ℝ (bDual b 0) u
  let n₁ : ℤ := ⌊α + 1 / 2⌋
  let δ : ℝ := α - (n₁ : ℝ)
  have hδ_le : |δ| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (n₁ : ℝ) ≤ α + 1 / 2 := Int.floor_le (α + 1 / 2)
    have h2 : α + 1 / 2 < (n₁ : ℝ) + 1 := Int.lt_floor_add_one (α + 1 / 2)
    dsimp only [δ]
    constructor <;> linarith
  let k₁ : Fin 1 → ℤ := fun _ => n₁
  have hdiff : u - zBasis b k₁ = δ • v := by
    have hz : zBasis b k₁ = (n₁ : ℝ) • v := by simp [zBasis, k₁, v]
    change u - zBasis b k₁ = (α - (n₁ : ℝ)) • v
    rw [sub_smul, hz]
    congr 1
  have hnorm_diff : ‖u - zBasis b k₁‖ = |δ| * d := by
    rw [hdiff, norm_smul, Real.norm_eq_abs]
  by_cases hclose : (|δ| * d) * h ≤ 1
  · refine ⟨k₁, ?_⟩
    rw [hnorm_diff]
    have hnn : 0 ≤ (|δ| * d) * h := by positivity
    nlinarith
  · push Not at hclose
    have hδ_pos : 0 < |δ| := by
      by_contra h0
      have h0' : |δ| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [h0', zero_mul, zero_mul] at hclose
      linarith
    have hd_gt : 2 / h < d := by
      have h1 : 1 < (1 / 2) * d * h := by nlinarith
      exact (div_lt_iff₀ hh).mpr (by linarith)
    have hexists_k : ∃ k : ℕ, 0 < k ∧ (k : ℝ) * d⁻¹ ≤ h ∧
        1 / 6 < |(k : ℝ) * δ| ∧ |(k : ℝ) * δ| ≤ 1 / 2 := by
      by_cases hbig : 1 / 6 < |δ|
      · refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
        · simp only [Nat.cast_one, one_mul]
          have h1 : d⁻¹ < h / 2 := by
            rw [inv_lt_iff_one_lt_mul₀ hd_pos]
            have h2 := (div_lt_iff₀ hh).mp hd_gt
            linarith
          linarith
        · simpa using hbig
        · simpa using hδ_le
      · push Not at hbig
        let k : ℕ := ⌊1 / (3 * |δ|)⌋₊ + 1
        have harg_ge : (2 : ℝ) ≤ 1 / (3 * |δ|) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hk_gt : 1 / (3 * |δ|) < (k : ℝ) := by
          dsimp only [k]
          push_cast
          exact Nat.lt_floor_add_one _
        have hk_le : (k : ℝ) ≤ 1 / (2 * |δ|) := by
          have hfl : (⌊1 / (3 * |δ|)⌋₊ : ℝ) ≤ 1 / (3 * |δ|) :=
            Nat.floor_le (by positivity)
          dsimp only [k]
          push_cast
          have hhalf : 1 / (3 * |δ|) + 1 ≤ 1 / (2 * |δ|) := by
            have h1 : (1 : ℝ) ≤ (1 / 2) * (1 / (3 * |δ|)) := by linarith
            have hEq : 1 / (3 * |δ|) + (1 / 2) * (1 / (3 * |δ|)) = 1 / (2 * |δ|) := by
              field_simp [hδ_pos.ne']
              norm_num
            linarith
          linarith
        refine ⟨k, Nat.succ_pos _, ?_, ?_, ?_⟩
        · calc
            (k : ℝ) * d⁻¹ ≤ (1 / (2 * |δ|)) * d⁻¹ :=
              mul_le_mul_of_nonneg_right hk_le (inv_nonneg.mpr hd_pos.le)
            _ = 1 / (2 * (|δ| * d)) := by field_simp [hδ_pos.ne', hd_pos.ne']
            _ ≤ h / 2 := by
              rw [div_le_div_iff₀ (by positivity) two_pos]
              linarith
            _ ≤ h := by linarith
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          have h1 := (div_lt_iff₀ (by positivity : 0 < 3 * |δ|)).mp hk_gt
          nlinarith
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * |δ|)).mp hk_le
          nlinarith
    rcases hexists_k with ⟨k, _, hkd, hk_low, hk_high⟩
    let nvec : Fin 1 → ℤ := fun _ => (k : ℤ)
    have hy_norm : ‖yBasis b nvec‖ ^ 2 ≤ (1 : ℝ) * h ^ 2 := by
      have hy : yBasis b nvec = (k : ℝ) • bDual b 0 := by simp [yBasis, nvec]
      rw [hy, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), hbDual_norm, one_mul]
      exact pow_le_pow_left₀ (by positivity) hkd 2
    have hy_inner : inner ℝ (yBasis b nvec) u = (((k : ℤ) * n₁ : ℤ) : ℝ) + (k : ℝ) * δ := by
      have hy : yBasis b nvec = (k : ℝ) • bDual b 0 := by simp [yBasis, nvec]
      rw [hy, real_inner_smul_left]
      change (k : ℝ) * α = (((k : ℤ) * n₁ : ℤ) : ℝ) + (k : ℝ) * (α - (n₁ : ℝ))
      push_cast
      ring
    have hnear := hdual nvec hy_norm
    rw [hy_inner] at hnear
    exact False.elim (no_int_within_eighth (by linarith) hk_high hnear)

private lemma full_lattice_submod {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hfin : Module.finrank ℝ F = N)
    (Λ : Submodule ℤ F)
    (hdisc : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Λ, z ≠ 0 → r ≤ ‖z‖)
    (hspan : Submodule.span ℝ (Λ : Set F) = ⊤)
    (u : F)
    (hdual : ∀ y : F, (∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n) → ‖y‖ ^ 2 ≤ (N : ℝ) * h ^ 2 →
      ∃ n : ℤ, |inner ℝ y u - n| ≤ 1 / 8) :
    ∃ z ∈ Λ, ‖u - z‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3 := by
  rcases hdisc with ⟨r, hr_pos, hr_bound⟩
  have hdisc_top : DiscreteTopology Λ := by
    apply discreteTopology_of_isOpen_singleton_zero
    have hset : ({0} : Set Λ) = (Subtype.val : Λ → F) ⁻¹' Metric.ball (0 : F) r := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hz0
        rw [hz0, Submodule.coe_zero, norm_zero]
        exact hr_pos
      · intro hlt
        by_contra hne
        have hcoe_ne : (z : F) ≠ 0 := fun h0 => hne (Subtype.ext h0)
        linarith [hr_bound (z : F) z.2 hcoe_ne]
    rw [hset]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hzlatt : IsZLattice ℝ Λ := ⟨hspan⟩
  have hfin_Z : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have hfree_Z : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have hrank_Z : Module.finrank ℤ Λ = N := by
    rw [ZLattice.rank ℝ Λ, hfin]
  let bZ : Module.Basis (Fin N) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ hrank_Z
  let bR : Module.Basis (Fin N) ℝ F := bZ.ofZLatticeBasis ℝ Λ
  have hz_mem : ∀ k : Fin N → ℤ, zBasis bR k ∈ Λ := by
    intro k
    dsimp only [zBasis]
    refine Λ.sum_mem fun i _ => ?_
    have hcoe : bR i = (bZ i : F) := bZ.ofZLatticeBasis_apply ℝ Λ i
    rw [hcoe, Int.cast_smul_eq_zsmul ℝ (k i) (bZ i : F)]
    exact Λ.smul_mem (k i) (bZ i).2
  have hy_int : ∀ (n : Fin N → ℤ) (z : F), z ∈ Λ →
      ∃ m : ℤ, inner ℝ (yBasis bR n) z = (m : ℝ) := by
    intro n z hz
    let zL : Λ := ⟨z, hz⟩
    refine ⟨∑ i : Fin N, n i * bZ.repr zL i, ?_⟩
    have hz_eq : z = ∑ j : Fin N, ((bZ.repr zL j : ℤ) : ℝ) • bR j := by
      have h1 := congr_arg Λ.subtype (bZ.sum_repr zL).symm
      rw [map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
      have hcoe : (bZ j : F) = bR j := (bZ.ofZLatticeBasis_apply ℝ Λ j).symm
      rw [LinearMap.map_smul_of_tower, Submodule.subtype_apply, ← Int.cast_smul_eq_zsmul ℝ, hcoe]
    rw [hz_eq]
    dsimp only [yBasis]
    rw [sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have hterm : (∑ j : Fin N, inner ℝ (bDual bR i) (((bZ.repr zL j : ℤ) : ℝ) • bR j)) =
        ((bZ.repr zL i : ℤ) : ℝ) := by
      have h2 : ∀ j : Fin N,
          inner ℝ (bDual bR i) (((bZ.repr zL j : ℤ) : ℝ) • bR j) =
            if i = j then ((bZ.repr zL j : ℤ) : ℝ) else 0 := by
        intro j
        rw [real_inner_smul_right, inner_bDual_basis]
        split_ifs <;> ring
      simp_rw [h2]
      simp
    rw [hterm]
  have hdual_bR : ∀ n : Fin N → ℤ, ‖yBasis bR n‖ ^ 2 ≤ (N : ℝ) * h ^ 2 →
      ∃ m : ℤ, |inner ℝ (yBasis bR n) u - (m : ℝ)| ≤ 1 / 8 :=
    fun n hnorm => hdual (yBasis bR n) (hy_int n) hnorm
  by_cases hN1 : N = 1
  · subst hN1
    obtain ⟨k, hk⟩ := full_lattice_case_one hh bR u hdual_bR
    exact ⟨zBasis bR k, hz_mem k, by simpa using hk⟩
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨k, hk⟩ := full_lattice_case_ge_two hN2 hh bR u hdual_bR
    exact ⟨zBasis bR k, hz_mem k, hk⟩

private lemma non_discrete_unit_dir {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Λ : Submodule ℤ F)
    (hndisc : ¬ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Λ, z ≠ 0 → r ≤ ‖z‖) :
    ∃ e : F, ‖e‖ = 1 ∧
      (∀ y : F, (∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n) → inner ℝ e y = 0) ∧
      (∀ (t ε : ℝ), 0 < ε → ∃ w ∈ Λ, ‖t • e - w‖ < ε) := by
  have hex_seq : ∀ k : ℕ, ∃ z : F, z ∈ Λ ∧ z ≠ 0 ∧ ‖z‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra hnot
    apply hndisc
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun z hz hzne => ?_⟩
    by_contra hlt
    exact hnot ⟨z, hz, hzne, not_le.mp hlt⟩
  choose v hv_mem hv_ne hv_lt using hex_seq
  have hv_pos : ∀ k : ℕ, 0 < ‖v k‖ := fun k => norm_pos_iff.mpr (hv_ne k)
  let x : ℕ → F := fun k => ‖v k‖⁻¹ • v k
  have hx_norm : ∀ k : ℕ, ‖x k‖ = 1 := by
    intro k
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv_pos k).le),
      inv_mul_cancel₀ (hv_pos k).ne']
  have hx_mem : ∀ k : ℕ, x k ∈ Metric.sphere (0 : F) 1 := by
    intro k
    simp [hx_norm k]
  obtain ⟨e, _, φ, hφ, he_lim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_sphere (x := (0 : F)) (r := 1)) hx_mem
  have he_norm : ‖e‖ = 1 := by
    have hnorm_lim : Filter.Tendsto (fun j => ‖x (φ j)‖) Filter.atTop (nhds ‖e‖) :=
      (continuous_norm.tendsto e).comp he_lim
    have hconst : (fun j : ℕ => ‖x (φ j)‖) = fun _ => (1 : ℝ) := funext fun j => hx_norm (φ j)
    rw [hconst] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hv_lim : Filter.Tendsto (fun j => ‖v (φ j)‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (hv_lt (φ j)).le.trans ?_
    have hj : (j : ℝ) + 1 ≤ (φ j : ℝ) + 1 := by
      have h1 : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
      linarith
    exact one_div_le_one_div_of_le (by positivity) hj
  refine ⟨e, he_norm, ?_, ?_⟩
  · intro y hy
    have hinner_lim : Filter.Tendsto (fun j => inner ℝ (x (φ j)) y) Filter.atTop
        (nhds (inner ℝ e y)) :=
      ((Continuous.inner continuous_id continuous_const).tendsto e).comp he_lim
    have hev0 : ∀ᶠ j in Filter.atTop, inner ℝ (x (φ j)) y = 0 := by
      have hsmall : ∀ᶠ j in Filter.atTop, ‖v (φ j)‖ < 1 / (‖y‖ + 1) :=
        hv_lim.eventually (gt_mem_nhds (by positivity))
      refine hsmall.mono fun j hj => ?_
      obtain ⟨n, hn⟩ := hy (v (φ j)) (hv_mem (φ j))
      have habs : |(n : ℝ)| < 1 := by
        rw [← hn]
        calc
          |inner ℝ y (v (φ j))|
            ≤ ‖y‖ * ‖v (φ j)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖y‖ + 1) * ‖v (φ j)‖ := by nlinarith [norm_nonneg (v (φ j))]
          _ < (‖y‖ + 1) * (1 / (‖y‖ + 1)) :=
              mul_lt_mul_of_pos_left hj (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      have hn_abs : |n| < 1 := by exact_mod_cast habs
      have hn0 : n = 0 := by
        rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      dsimp only [x]
      rw [real_inner_smul_left, real_inner_comm, hn, hn0, Int.cast_zero, mul_zero]
    exact tendsto_nhds_unique hinner_lim
      (tendsto_const_nhds.congr' (hev0.mono fun _ h0 => h0.symm))
  · intro t ε hε
    have hev1 : ∀ᶠ j in Filter.atTop, ‖v (φ j)‖ < min 1 (ε / 2) :=
      hv_lim.eventually (gt_mem_nhds (lt_min zero_lt_one (half_pos hε)))
    have hev2 : ∀ᶠ j in Filter.atTop, ‖x (φ j) - e‖ < ε / (2 * (|t| + 1)) := by
      have hdist := Metric.tendsto_nhds.mp he_lim (ε / (2 * (|t| + 1))) (by positivity)
      refine hdist.mono fun j hj => ?_
      rwa [dist_eq_norm] at hj
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    let δ : ℝ := ‖v (φ j)‖
    have hδ_pos : 0 < δ := hv_pos (φ j)
    have hδ_lt1 : δ < 1 := (lt_min_iff.mp hj1).1
    have hδ_eps : δ < ε / 2 := (lt_min_iff.mp hj1).2
    let m : ℤ := ⌊t / δ⌋
    let w : F := m • v (φ j)
    have hw_mem : w ∈ Λ := Λ.smul_mem m (hv_mem (φ j))
    let s : ℝ := (m : ℝ) * δ
    have hw_eq : w = s • x (φ j) := by
      dsimp only [w, s, x, δ]
      rw [← Int.cast_smul_eq_zsmul ℝ m (v (φ j)), smul_smul,
        mul_inv_cancel_right₀ hδ_pos.ne']
    have hs_le : s ≤ t := by
      dsimp only [s]
      exact (le_div_iff₀ hδ_pos).mp (Int.floor_le (t / δ))
    have ht_lt : t < s + δ := by
      have h1 : t / δ < (m : ℝ) + 1 := Int.lt_floor_add_one (t / δ)
      have h2 := (div_lt_iff₀ hδ_pos).mp h1
      dsimp only [s]
      linarith
    have hts_abs : |t - s| < ε / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hs_abs : |s| ≤ |t| + 1 := by
      have hts1 : |t - s| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hEq : s = t - (t - s) := by ring
      calc
        |s| = |t + -(t - s)| := by rw [hEq]; ring_nf
        _ ≤ |t| + |-(t - s)| := abs_add_le _ _
        _ = |t| + |t - s| := by rw [abs_neg]
        _ ≤ |t| + 1 := by linarith
    refine ⟨w, hw_mem, ?_⟩
    have hdecomp : t • e - w = (t - s) • e - s • (x (φ j) - e) := by
      rw [hw_eq, sub_smul, smul_sub]
      abel
    rw [hdecomp]
    calc
      ‖(t - s) • e - s • (x (φ j) - e)‖
        ≤ ‖(t - s) • e‖ + ‖s • (x (φ j) - e)‖ := norm_sub_le _ _
      _ = |t - s| + |s| * ‖x (φ j) - e‖ := by
          rw [norm_smul, he_norm, mul_one, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + (|t| + 1) * (ε / (2 * (|t| + 1))) := by
          have hmul : |s| * ‖x (φ j) - e‖ ≤ (|t| + 1) * (ε / (2 * (|t| + 1))) :=
            mul_le_mul hs_abs hj2.le (norm_nonneg _) (by positivity)
          linarith
      _ = ε := by
          have hpos : (|t| + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
          ring

private noncomputable def projUnitOrth {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : F} (he : ‖e‖ = 1) : F →ₗ[ℝ] (Submodule.span ℝ ({e} : Set F))ᗮ where
  toFun x := ⟨x - inner ℝ e x • e, (unit_orth_decomp he x).1⟩
  map_add' x₁ x₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, inner_add_right, add_smul]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, real_inner_smul_right, smul_sub, mul_smul]

private lemma inner_orth_eq_proj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : F} (he : ‖e‖ = 1) (yW : (Submodule.span ℝ ({e} : Set F))ᗮ) (x : F) :
    inner ℝ (yW : F) x = inner ℝ yW (projUnitOrth he x) := by
  have hx : x = ((projUnitOrth he x : (Submodule.span ℝ ({e} : Set F))ᗮ) : F) + inner ℝ e x • e := by
    simp [projUnitOrth]
  conv_lhs => rw [hx]
  rw [inner_add_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp yW.2, mul_zero, add_zero]
  rfl

private lemma transference_ind (N : ℕ) :
    ∀ {h : ℝ}, 0 < h →
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
        Module.finrank ℝ F = N →
        ∀ (Λ : Submodule ℤ F) (u : F),
          (∀ y : F, (∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n) → ‖y‖ ^ 2 ≤ (N : ℝ) * h ^ 2 →
            ∃ n : ℤ, |inner ℝ y u - n| ≤ 1 / 8) →
          ∃ z ∈ Λ, ‖u - z‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3 := by
  induction N with
  | zero =>
    intro h _ F _ _ _ hfin Λ u _
    have hsub : Subsingleton F := Module.finrank_zero_iff.mp hfin
    have hu : u = 0 := Subsingleton.elim u 0
    refine ⟨0, Λ.zero_mem, ?_⟩
    rw [hu]
    simp
  | succ N ih =>
    intro h hh F _ _ _ hfin Λ u hdual
    have hN_cast_le : (N : ℝ) * h ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * h ^ 2 := by
      have h1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg h)
    have hcube_step : (N : ℝ) ^ 3 + 1 ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith [sq_nonneg (N : ℝ)]
    by_cases hdisc : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Λ, z ≠ 0 → r ≤ ‖z‖
    · by_cases hspan : Submodule.span ℝ (Λ : Set F) = ⊤
      · exact full_lattice_submod (Nat.succ_pos N) hh hfin Λ hdisc hspan u hdual
      · let K : Submodule ℝ F := Submodule.span ℝ (Λ : Set F)
        have hK_orth_ne : Kᗮ ≠ ⊥ := by
          intro hbot
          apply hspan
          have h1 : Kᗮᗮ = ⊤ := by rw [hbot, Submodule.bot_orthogonal_eq_top]
          rwa [K.orthogonal_orthogonal] at h1
        have hex_v0 : ∃ v₀ ∈ Kᗮ, v₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hK_orth_ne ((Submodule.eq_bot_iff Kᗮ).mpr hall)
        rcases hex_v0 with ⟨v₀, hv₀_mem, hv₀_ne⟩
        have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
        let e : F := ‖v₀‖⁻¹ • v₀
        have he_norm : ‖e‖ = 1 := by
          dsimp only [e]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le),
            inv_mul_cancel₀ hv₀_pos.ne']
        have hee : inner ℝ e e = 1 := by
          rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
        have he_orth_Λ : ∀ z ∈ Λ, inner ℝ e z = 0 := by
          intro z hz
          have heK : e ∈ Kᗮ := Kᗮ.smul_mem _ hv₀_mem
          have h0 := (Submodule.mem_orthogonal K e).mp heK z (Submodule.subset_span hz)
          rwa [real_inner_comm] at h0
        let t : ℝ := inner ℝ e u
        have ht_small : |t| * h ≤ 1 / 8 := by
          by_contra hbig
          push Not at hbig
          have ht_ne : t ≠ 0 := by
            intro h0
            rw [h0, abs_zero, zero_mul] at hbig
            linarith
          have ht_abs_pos : 0 < |t| := abs_pos.mpr ht_ne
          by_cases hhalf : |t| * h ≤ 1 / 2
          · let sgn : ℝ := if 0 ≤ t then h else -h
            have hsgn_sq : sgn ^ 2 = h ^ 2 := by
              dsimp only [sgn]
              split_ifs <;> ring
            have hsgn_t : sgn * t = |t| * h := by
              dsimp only [sgn]
              split_ifs with ht0
              · rw [abs_of_nonneg ht0]; ring
              · rw [abs_of_neg (not_le.mp ht0)]; ring
            let y : F := sgn • e
            have hy_Λ : ∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n := by
              intro z hz
              refine ⟨0, ?_⟩
              rw [real_inner_smul_left, he_orth_Λ z hz, mul_zero, Int.cast_zero]
            have hy_norm : ‖y‖ ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * h ^ 2 := by
              dsimp only [y]
              rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs, hsgn_sq]
              have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
              nlinarith
            have hnear := hdual y hy_Λ hy_norm
            have hyu : inner ℝ y u = ((0 : ℤ) : ℝ) + |t| * h := by
              dsimp only [y, t]
              rw [real_inner_smul_left, hsgn_t, Int.cast_zero, zero_add]
            rw [hyu] at hnear
            have habs_th : |(|t| * h)| = |t| * h := abs_of_pos (by positivity)
            exact no_int_within_eighth (by rw [habs_th]; exact hbig)
              (by rw [habs_th]; exact hhalf) hnear
          · push Not at hhalf
            let y : F := (1 / (2 * t)) • e
            have hy_Λ : ∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n := by
              intro z hz
              refine ⟨0, ?_⟩
              rw [real_inner_smul_left, he_orth_Λ z hz, mul_zero, Int.cast_zero]
            have hy_norm : ‖y‖ ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * h ^ 2 := by
              dsimp only [y]
              rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, one_div, abs_inv,
                abs_mul, abs_of_pos two_pos]
              have hinv_lt : (2 * |t|)⁻¹ < h := by
                rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
                linarith
              have hsq_le : ((2 * |t|)⁻¹) ^ 2 ≤ h ^ 2 :=
                pow_le_pow_left₀ (by positivity) hinv_lt.le 2
              have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
              nlinarith
            have hnear := hdual y hy_Λ hy_norm
            have hyu : inner ℝ y u = ((0 : ℤ) : ℝ) + (1 / 2 : ℝ) := by
              dsimp only [y]
              rw [real_inner_smul_left, Int.cast_zero, zero_add]
              change (1 / (2 * t)) * t = 1 / 2
              field_simp [ht_ne]
            rw [hyu] at hnear
            exact no_int_within_eighth (by norm_num) (by norm_num) hnear
        let W := (Submodule.span ℝ ({e} : Set F))ᗮ
        have hfinW : Module.finrank ℝ W = N := by
          have h1 : Module.finrank ℝ W + 1 = Module.finrank ℝ F := unit_orth_finrank he_norm
          omega
        let projW : F →ₗ[ℝ] W := projUnitOrth he_norm
        let ΛW : Submodule ℤ W := Λ.map (projW.restrictScalars ℤ)
        let uW : W := projW u
        have hdualW : ∀ yW : W, (∀ zW ∈ ΛW, ∃ n : ℤ, inner ℝ yW zW = n) →
            ‖yW‖ ^ 2 ≤ (N : ℝ) * h ^ 2 → ∃ n : ℤ, |inner ℝ yW uW - n| ≤ 1 / 8 := by
          intro yW hyW hnormW
          refine (inner_orth_eq_proj he_norm yW u) ▸ hdual (yW : F) (fun z hz => ?_) ?_
          · rw [inner_orth_eq_proj he_norm yW z]
            exact hyW (projW z) (Submodule.mem_map_of_mem hz)
          · change ‖yW‖ ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * h ^ 2
            exact hnormW.trans hN_cast_le
        obtain ⟨zW, hzW_mem, hzW_bound⟩ := ih hh hfinW ΛW uW hdualW
        rcases hzW_mem with ⟨z, hz_mem, rfl⟩
        change ‖uW - projW z‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3 at hzW_bound
        refine ⟨z, hz_mem, ?_⟩
        have hproj_z : (projW z : F) = z := by
          change z - inner ℝ e z • e = z
          rw [he_orth_Λ z hz_mem, zero_smul, sub_zero]
        have huW_coe : (uW : F) = u - t • e := rfl
        have he_uz : inner ℝ e (u - z) = t := by
          rw [inner_sub_right, he_orth_Λ z hz_mem, sub_zero]
        have hrem_uz : (u - z) - inner ℝ e (u - z) • e = ((uW - projW z : W) : F) := by
          rw [he_uz, Submodule.coe_sub, hproj_z, huW_coe]
          abel
        have hpyth := (unit_orth_decomp he_norm (u - z)).2
        rw [hrem_uz, he_uz] at hpyth
        have hnorm_sub : ‖((uW - projW z : W) : F)‖ = ‖uW - projW z‖ := rfl
        rw [hpyth, hnorm_sub, add_mul]
        have hth_sq : t ^ 2 * h ^ 2 ≤ 1 := by
          have h1 : (|t| * h) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) ht_small 2
          have h2 : t ^ 2 * h ^ 2 = (|t| * h) ^ 2 := by rw [mul_pow, sq_abs]
          nlinarith
        linarith
    · obtain ⟨e, he_norm, _, hline_approx⟩ := non_discrete_unit_dir Λ hdisc
      let W := (Submodule.span ℝ ({e} : Set F))ᗮ
      have hfinW : Module.finrank ℝ W = N := by
        have h1 : Module.finrank ℝ W + 1 = Module.finrank ℝ F := unit_orth_finrank he_norm
        omega
      let projW : F →ₗ[ℝ] W := projUnitOrth he_norm
      let ΛW : Submodule ℤ W := Λ.map (projW.restrictScalars ℤ)
      let uW : W := projW u
      have hdualW : ∀ yW : W, (∀ zW ∈ ΛW, ∃ n : ℤ, inner ℝ yW zW = n) →
          ‖yW‖ ^ 2 ≤ (N : ℝ) * h ^ 2 → ∃ n : ℤ, |inner ℝ yW uW - n| ≤ 1 / 8 := by
        intro yW hyW hnormW
        refine (inner_orth_eq_proj he_norm yW u) ▸ hdual (yW : F) (fun z hz => ?_) ?_
        · rw [inner_orth_eq_proj he_norm yW z]
          exact hyW (projW z) (Submodule.mem_map_of_mem hz)
        · change ‖yW‖ ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * h ^ 2
          exact hnormW.trans hN_cast_le
      obtain ⟨zW, hzW_mem, hzW_bound⟩ := ih hh hfinW ΛW uW hdualW
      rcases hzW_mem with ⟨z₀, hz₀_mem, rfl⟩
      change ‖uW - projW z₀‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3 at hzW_bound
      let R : ℝ := Real.sqrt (((N + 1 : ℕ) : ℝ) ^ 3) / h
      have hR_pos : 0 < R := by positivity
      have hR_sq : R ^ 2 * h ^ 2 = ((N + 1 : ℕ) : ℝ) ^ 3 := by
        dsimp only [R]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hh.ne'),
          Real.sq_sqrt (by positivity)]
      have hlt_R_sq : ‖uW - projW z₀‖ ^ 2 < R ^ 2 := by
        have h1 : ‖uW - projW z₀‖ ^ 2 * h ^ 2 < R ^ 2 * h ^ 2 := by linarith
        exact lt_of_mul_lt_mul_right h1 (sq_nonneg h)
      have hlt_R : ‖uW - projW z₀‖ < R := by
        nlinarith [norm_nonneg (uW - projW z₀)]
      let ε : ℝ := R - ‖uW - projW z₀‖
      have hε_pos : 0 < ε := sub_pos.mpr hlt_R
      let t : ℝ := inner ℝ e (u - z₀)
      obtain ⟨w, hw_mem, hw_close⟩ := hline_approx t ε hε_pos
      refine ⟨z₀ + w, Λ.add_mem hz₀_mem hw_mem, ?_⟩
      have huz_decomp : u - (z₀ + w) = ((uW - projW z₀ : W) : F) + (t • e - w) := by
        have huW_coe : (uW : F) = u - inner ℝ e u • e := rfl
        have hz0_coe : (projW z₀ : F) = z₀ - inner ℝ e z₀ • e := rfl
        have ht_eq : t • e = inner ℝ e u • e - inner ℝ e z₀ • e := by
          dsimp only [t]
          rw [inner_sub_right, sub_smul]
        rw [Submodule.coe_sub, huW_coe, hz0_coe, ht_eq]
        abel
      have hnorm_le_R : ‖u - (z₀ + w)‖ ≤ R := by
        rw [huz_decomp]
        have hnormW : ‖((uW - projW z₀ : W) : F)‖ = ‖uW - projW z₀‖ := rfl
        calc
          ‖((uW - projW z₀ : W) : F) + (t • e - w)‖
            ≤ ‖((uW - projW z₀ : W) : F)‖ + ‖t • e - w‖ := norm_add_le _ _
          _ ≤ ‖uW - projW z₀‖ + ε := by rw [hnormW]; linarith
          _ = R := by dsimp only [ε]; ring
      calc
        ‖u - (z₀ + w)‖ ^ 2 * h ^ 2
          ≤ R ^ 2 * h ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_R 2) (sq_nonneg h)
        _ = ((N + 1 : ℕ) : ℝ) ^ 3 := hR_sq

end ClosureTransferenceMainProof

namespace HwBridgeClean

private lemma sum_abs_sq_le_card_mul_sum_sq {X : Type} [Fintype X] (y : X → ℝ) :
    (∑ x : X, |y x|) ^ 2 ≤ (Fintype.card X : ℝ) * ∑ x : X, (y x) ^ 2 := by
  have h0 : 0 ≤ ∑ x₁ : X, ∑ x₂ : X, (|y x₁| - |y x₂|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ x₁ : X, ∑ x₂ : X, (|y x₁| - |y x₂|) ^ 2) =
      2 * (Fintype.card X : ℝ) * (∑ x : X, (y x) ^ 2) - 2 * (∑ x : X, |y x|) ^ 2 := by
    have hpt : ∀ x₁ x₂ : X, (|y x₁| - |y x₂|) ^ 2 =
        (y x₁) ^ 2 + (y x₂) ^ 2 - 2 * (|y x₁| * |y x₂|) := by
      intro x₁ x₂
      have h1 : |y x₁| ^ 2 = (y x₁) ^ 2 := sq_abs (y x₁)
      have h2 : |y x₂| ^ 2 = (y x₂) ^ 2 := sq_abs (y x₂)
      linarith [show (|y x₁| - |y x₂|) ^ 2 = |y x₁| ^ 2 + |y x₂| ^ 2 - 2 * (|y x₁| * |y x₂|) by ring]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ x₁ : X, ∑ _x₂ : X, (y x₁) ^ 2) =
        (Fintype.card X : ℝ) * ∑ x₁ : X, (y x₁) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hs2 : (∑ _x₁ : X, ∑ x₂ : X, (y x₂) ^ 2) =
        (Fintype.card X : ℝ) * ∑ x₂ : X, (y x₂) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs3 : (∑ x₁ : X, ∑ x₂ : X, (2 * (|y x₁| * |y x₂|))) =
        2 * (∑ x : X, |y x|) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hs1, hs2, hs3]
    ring
  linarith

private lemma bridge_from_transference
    (transf : ∀ (N : ℕ) {h : ℝ}, 0 < h →
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ F = N →
      ∀ (Λ : Submodule ℤ F) (u : F),
        (∀ y : F, (∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n) → ‖y‖ ^ 2 ≤ (N : ℝ) * h ^ 2 →
          ∃ n : ℤ, |inner ℝ y u - (n : ℝ)| ≤ 1 / 8) →
        ∃ z ∈ Λ, ‖u - z‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3) :
    let Coeff : ℕ → ℚ → Prop := fun n x => (∃ d : ℤ, x = ↑d) ∧ |x| ≤ 2 ^ n
    ∀ {X I : Type} [Fintype X] [Fintype I] {w : I → X → ℚ} {h : ℕ} {g : X → ℚ} {p q : ℕ} {d : ℕ},
      Fintype.card X ≤ 2 ^ p → Fintype.card I ≤ 2 ^ p →
      (∀ x, Coeff 0 (g x)) → (∀ i x, Coeff q (w i x)) →
      (∀ f : X → ℚ, (∀ x, Coeff h (f x)) → (∀ i, dotProduct f (w i) = 0) → dotProduct f g = 0) →
      3 * p + q + 1 ≤ d →
      ∃ (lo up : X → ℚ) (a : I → ℚ),
        (∀ x, Coeff (3 * p + q + 1) (lo x)) ∧
        (∀ x, Coeff (d + h + 2) (up x)) ∧
        (∀ i, Coeff h (a i)) ∧
        ∀ x, lo x + 2 ^ h * up x + ∑ i, a i * w i x = 2 ^ d * g x := by
  classical
  intro Coeff X I _ _ w h g p q d hcardX hcardI hg hw horth hdpq
  by_cases h_le_d : h ≤ d
  · refine ⟨fun _ => 0, fun x => (2 : ℚ) ^ (d - h) * g x, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨⟨0, by simp⟩, by simp⟩
    · intro x
      rcases (hg x).1 with ⟨gx, hgx⟩
      have hgx_abs : |g x| ≤ 1 := by simpa using (hg x).2
      refine ⟨⟨(2 : ℤ) ^ (d - h) * gx, ?_⟩, ?_⟩
      · push_cast
        rw [← hgx]
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ (d - h))]
        calc
          (2 : ℚ) ^ (d - h) * |g x| ≤ (2 : ℚ) ^ (d - h) * 1 :=
            mul_le_mul_of_nonneg_left hgx_abs (by positivity)
          _ = (2 : ℚ) ^ (d - h) := mul_one _
          _ ≤ (2 : ℚ) ^ (d + h + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    · intro i
      exact ⟨⟨0, by simp⟩, by simp⟩
    · intro x
      simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, ← mul_assoc, ← pow_add]
      rw [Nat.add_sub_of_le h_le_d]
  · have hd_lt_h : d < h := lt_of_not_ge h_le_d
    have hpq_le_h : p + q + 1 ≤ h := by omega
    let k_exp : ℕ := h - (p + q + 1)
    have hh_split : p + q + 1 + k_exp = h := by omega
    let gZ : X → ℤ := fun x => Classical.choose (hg x).1
    have hgZ_eq : ∀ x, g x = (gZ x : ℚ) := fun x => Classical.choose_spec (hg x).1
    have hgZ_le : ∀ x, |(gZ x : ℚ)| ≤ 1 := by
      intro x
      simpa [hgZ_eq x] using (hg x).2
    let wZ : I → X → ℤ := fun i x => Classical.choose (hw i x).1
    have hwZ_eq : ∀ i x, w i x = (wZ i x : ℚ) := fun i x => Classical.choose_spec (hw i x).1
    have hwZ_le_Q : ∀ i x, |(wZ i x : ℚ)| ≤ (2 : ℚ) ^ q := by
      intro i x
      simpa [hwZ_eq i x] using (hw i x).2
    have hwZ_le_R : ∀ i x, |(wZ i x : ℝ)| ≤ (2 : ℝ) ^ q := by
      intro i x
      have hq := hwZ_le_Q i x
      have hZ : |wZ i x| ≤ (2 : ℤ) ^ q := by exact_mod_cast hq
      exact_mod_cast hZ
    let eVec : X → EuclideanSpace ℝ X := fun x => EuclideanSpace.single x (1 : ℝ)
    have hinner_e : ∀ (v : EuclideanSpace ℝ X) (x : X), inner ℝ v (eVec x) = v x := by
      intro v x
      simp [eVec, PiLp.inner_apply]
    have hinner_ee : ∀ x₁ x₂ : X,
        inner ℝ (eVec x₁) (eVec x₂) = if x₂ = x₁ then (1 : ℝ) else 0 := by
      intro x₁ x₂
      rw [hinner_e]
      simp [eVec, EuclideanSpace.single, PiLp.single_apply]
    let wVec : I → EuclideanSpace ℝ X := fun i => ∑ x : X, (wZ i x : ℝ) • eVec x
    have hinner_wVec : ∀ (y : EuclideanSpace ℝ X) (i : I),
        inner ℝ y (wVec i) = ∑ x : X, y x * (wZ i x : ℝ) := by
      intro y i
      dsimp only [wVec]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [real_inner_smul_right, hinner_e, mul_comm]
    let wScaled : I → EuclideanSpace ℝ X := fun i => ((2 : ℝ) ^ h)⁻¹ • wVec i
    let Λ₀ : Submodule ℤ (EuclideanSpace ℝ X) :=
      { carrier := {v | ∃ (c : I → ℤ) (b : X → ℤ),
          v = (∑ i : I, c i • wScaled i) + (∑ x : X, b x • eVec x)}
        zero_mem' := ⟨0, 0, by simp⟩, add_mem' := by
          rintro _ _ ⟨c₁, b₁, rfl⟩ ⟨c₂, b₂, rfl⟩
          refine ⟨c₁ + c₂, b₁ + b₂, ?_⟩
          simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
          abel
        smul_mem' := by
          rintro r _ ⟨c, b, rfl⟩
          refine ⟨r • c, r • b, ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, ← Finset.smul_sum, smul_add] }
    have heVec_mem : ∀ x₀ : X, eVec x₀ ∈ Λ₀ := by
      intro x₀
      refine ⟨0, fun x => if x = x₀ then 1 else 0, ?_⟩
      simp
    have hwScaled_mem : ∀ i₀ : I, wScaled i₀ ∈ Λ₀ := by
      intro i₀
      refine ⟨fun i => if i = i₀ then 1 else 0, 0, ?_⟩
      simp
    let N : ℕ := Fintype.card X
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hcardX
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ X) = N := finrank_euclideanSpace
    let h_B : ℝ := (2 : ℝ) ^ k_exp
    have hh_B_pos : 0 < h_B := by positivity
    let u : EuclideanSpace ℝ X :=
      (((2 : ℝ) ^ d) / ((2 : ℝ) ^ h)) • (∑ x : X, (gZ x : ℝ) • eVec x)
    have hdual : ∀ y : EuclideanSpace ℝ X,
        (∀ z ∈ Λ₀, ∃ n : ℤ, inner ℝ y z = (n : ℝ)) →
        ‖y‖ ^ 2 ≤ (N : ℝ) * h_B ^ 2 →
        ∃ n : ℤ, |inner ℝ y u - (n : ℝ)| ≤ 1 / 8 := by
      intro y hy_int hy_norm
      have hy_coord : ∀ x : X, ∃ n : ℤ, y x = (n : ℝ) := by
        intro x
        rcases hy_int (eVec x) (heVec_mem x) with ⟨n, hn⟩
        rw [hinner_e] at hn
        exact ⟨n, hn⟩
      let yZ : X → ℤ := fun x => Classical.choose (hy_coord x)
      have hyZ_eq : ∀ x : X, y x = (yZ x : ℝ) := fun x => Classical.choose_spec (hy_coord x)
      let f : X → ℚ := fun x => (yZ x : ℚ)
      have hf_coeff : ∀ x : X, Coeff h (f x) := by
        intro x
        refine ⟨⟨yZ x, rfl⟩, ?_⟩
        have hcoord_sq : (y x) ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simpa only [Real.norm_eq_abs, sq_abs] using
            Finset.single_le_sum (fun x' _ => sq_nonneg (y x')) (Finset.mem_univ x)
        have hsq_ub : (y x) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 := by
          calc
            (y x) ^ 2 ≤ ‖y‖ ^ 2 := hcoord_sq
            _ ≤ (N : ℝ) * h_B ^ 2 := hy_norm
            _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ k_exp) ^ 2 :=
              mul_le_mul_of_nonneg_right hN_le (sq_nonneg _)
            _ ≤ ((2 : ℝ) ^ p) ^ 2 * ((2 : ℝ) ^ k_exp) ^ 2 := by
              have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
              have hpp : (2 : ℝ) ^ p ≤ ((2 : ℝ) ^ p) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hpp (sq_nonneg _)
            _ = ((2 : ℝ) ^ (p + k_exp)) ^ 2 := by rw [pow_add]; ring
            _ ≤ ((2 : ℝ) ^ h) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega : p + k_exp ≤ h)) 2
        have habs_R : |(yZ x : ℝ)| ≤ (2 : ℝ) ^ h := by
          rw [← hyZ_eq x]
          have h1 : |y x| ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 := by rwa [sq_abs]
          nlinarith [abs_nonneg (y x), show (0 : ℝ) ≤ (2 : ℝ) ^ h by positivity]
        have habs_Z : |yZ x| ≤ (2 : ℤ) ^ h := by exact_mod_cast habs_R
        dsimp only [f]
        exact_mod_cast habs_Z
      have hf_orth_w : ∀ i : I, dotProduct f (w i) = 0 := by
        intro i
        rcases hy_int (wScaled i) (hwScaled_mem i) with ⟨m, hm⟩
        dsimp only [wScaled] at hm
        rw [real_inner_smul_right, hinner_wVec] at hm
        have hm_prod : (∑ x : X, y x * (wZ i x : ℝ)) = (2 : ℝ) ^ h * (m : ℝ) := by
          have h2h_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
          have h1 := congr_arg ((2 : ℝ) ^ h * ·) hm
          dsimp only at h1
          rwa [← mul_assoc, mul_inv_cancel₀ h2h_ne, one_mul] at h1
        have hsum_abs_y : (∑ x : X, |y x|) ≤ (2 : ℝ) ^ (p + k_exp) := by
          have hcs : (∑ x : X, |y x|) ^ 2 ≤ (N : ℝ) * ‖y‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simpa only [Real.norm_eq_abs, sq_abs] using sum_abs_sq_le_card_mul_sum_sq fun x => y x
          have hsq2 : (∑ x : X, |y x|) ^ 2 ≤ ((2 : ℝ) ^ (p + k_exp)) ^ 2 := by
            calc
              (∑ x : X, |y x|) ^ 2 ≤ (N : ℝ) * ‖y‖ ^ 2 := hcs
              _ ≤ (N : ℝ) * ((N : ℝ) * h_B ^ 2) :=
                mul_le_mul_of_nonneg_left hy_norm (Nat.cast_nonneg N)
              _ = ((N : ℝ) * h_B) ^ 2 := by ring
              _ ≤ ((2 : ℝ) ^ p * (2 : ℝ) ^ k_exp) ^ 2 := by
                refine pow_le_pow_left₀ (by positivity) ?_ 2
                exact mul_le_mul_of_nonneg_right hN_le hh_B_pos.le
              _ = ((2 : ℝ) ^ (p + k_exp)) ^ 2 := by rw [pow_add]
          have hnn : 0 ≤ ∑ x : X, |y x| := Finset.sum_nonneg fun x _ => abs_nonneg _
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (p + k_exp) by positivity]
        have hdot_lt : |∑ x : X, y x * (wZ i x : ℝ)| < (2 : ℝ) ^ h := by
          calc
            |∑ x : X, y x * (wZ i x : ℝ)| ≤ ∑ x : X, |y x * (wZ i x : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x : X, |y x| * |(wZ i x : ℝ)| := by
              refine Finset.sum_congr rfl fun x _ => abs_mul _ _
            _ ≤ ∑ x : X, |y x| * (2 : ℝ) ^ q := by
              refine Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hwZ_le_R i x) (abs_nonneg _)
            _ = (∑ x : X, |y x|) * (2 : ℝ) ^ q := (Finset.sum_mul _ _ _).symm
            _ ≤ (2 : ℝ) ^ (p + k_exp) * (2 : ℝ) ^ q :=
              mul_le_mul_of_nonneg_right hsum_abs_y (by positivity)
            _ = (2 : ℝ) ^ (p + q + k_exp) := by rw [← pow_add]; ring_nf
            _ < (2 : ℝ) ^ h :=
              pow_lt_pow_right₀ (by norm_num) (by omega : p + q + k_exp < h)
        rw [hm_prod, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ h)] at hdot_lt
        have hm_abs_lt : |(m : ℝ)| < 1 :=
          lt_of_mul_lt_mul_left (by simpa only [mul_one] using hdot_lt) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h)
        have hm_Z_lt : |m| < 1 := by exact_mod_cast hm_abs_lt
        have hm_bounds := abs_lt.mp hm_Z_lt
        have hm0 : m = 0 := by omega
        rw [hm0, Int.cast_zero, mul_zero] at hm_prod
        simp_rw [hyZ_eq] at hm_prod
        have hm_Z_sum : (∑ x : X, yZ x * wZ i x) = 0 := by exact_mod_cast hm_prod
        dsimp only [dotProduct, f]
        simp_rw [hwZ_eq i]
        exact_mod_cast hm_Z_sum
      have hfg0 : dotProduct f g = 0 := horth f hf_coeff hf_orth_w
      have hfg_Z : (∑ x : X, yZ x * gZ x) = 0 := by
        dsimp only [dotProduct, f] at hfg0
        simp_rw [hgZ_eq] at hfg0
        exact_mod_cast hfg0
      have hyu0 : inner ℝ y u = 0 := by
        dsimp only [u]
        rw [real_inner_smul_right, inner_sum]
        have hsum0 : (∑ x : X, inner ℝ y ((gZ x : ℝ) • eVec x)) = 0 := by
          have h1 : (∑ x : X, inner ℝ y ((gZ x : ℝ) • eVec x)) =
              ∑ x : X, (yZ x : ℝ) * (gZ x : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [real_inner_smul_right, hinner_e, hyZ_eq, mul_comm]
          rw [h1]
          exact_mod_cast hfg_Z
        rw [hsum0, mul_zero]
      refine ⟨0, ?_⟩
      rw [hyu0]
      norm_num
    rcases transf N hh_B_pos hfin Λ₀ u hdual with ⟨z₀, hz₀_mem, hz₀_dist⟩
    rcases hz₀_mem with ⟨c, b, rfl⟩
    let zZ : X → ℤ := fun x => (∑ i : I, c i * wZ i x) + (2 : ℤ) ^ h * b x
    let loZ : X → ℤ := fun x => (2 : ℤ) ^ d * gZ x - zZ x
    have hloZ_real : ∀ x : X,
        (loZ x : ℝ) = (2 : ℝ) ^ h * inner ℝ (u - ((∑ i : I, c i • wScaled i) + (∑ x' : X, b x' • eVec x'))) (eVec x) := by
      intro x
      rw [inner_sub_left, inner_add_left, sum_inner, sum_inner]
      have hu_x : inner ℝ u (eVec x) = (((2 : ℝ) ^ d) / ((2 : ℝ) ^ h)) * (gZ x : ℝ) := by
        dsimp only [u]
        rw [real_inner_smul_left, sum_inner]
        have h1 : (∑ x' : X, inner ℝ ((gZ x' : ℝ) • eVec x') (eVec x)) =
            ∑ x' : X, (if x = x' then (gZ x' : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [real_inner_smul_left, hinner_ee]
          split_ifs <;> ring
        rw [h1, Finset.sum_ite_eq]
        simp
      have hw_x : (∑ i : I, inner ℝ (c i • wScaled i) (eVec x)) =
          ((2 : ℝ) ^ h)⁻¹ * ∑ i : I, (c i : ℝ) * (wZ i x : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ (c i), real_inner_smul_left]
        dsimp only [wScaled, wVec]
        rw [real_inner_smul_left, sum_inner]
        have h1 : (∑ x' : X, inner ℝ ((wZ i x' : ℝ) • eVec x') (eVec x)) =
            ∑ x' : X, (if x = x' then (wZ i x' : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [real_inner_smul_left, hinner_ee]
          split_ifs <;> ring
        rw [h1, Finset.sum_ite_eq]
        simp
        ring
      have hb_x : (∑ x' : X, inner ℝ (b x' • eVec x') (eVec x)) = (b x : ℝ) := by
        have h1 : (∑ x' : X, inner ℝ (b x' • eVec x') (eVec x)) =
            ∑ x' : X, (if x = x' then (b x' : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [← Int.cast_smul_eq_zsmul ℝ (b x'), real_inner_smul_left, hinner_ee]
          split_ifs <;> ring
        rw [h1, Finset.sum_ite_eq]
        simp
      rw [hu_x, hw_x, hb_x]
      dsimp only [loZ, zZ]
      push_cast
      have h2h_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
      field_simp
    have hloZ_bound : ∀ x : X, |loZ x| ≤ (2 : ℤ) ^ (3 * p + q + 1) := by
      intro x
      set diffVec := u - ((∑ i : I, c i • wScaled i) + (∑ x' : X, b x' • eVec x'))
      have hcoord_sq : (inner ℝ diffVec (eVec x)) ^ 2 ≤ ‖diffVec‖ ^ 2 := by
        rw [hinner_e, PiLp.norm_sq_eq_of_L2]
        simpa only [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun x' _ => sq_nonneg (diffVec x')) (Finset.mem_univ x)
      have hsq_step : (|inner ℝ diffVec (eVec x)| * h_B) ^ 2 ≤ ((2 : ℝ) ^ (2 * p)) ^ 2 := by
        calc
          (|inner ℝ diffVec (eVec x)| * h_B) ^ 2 = (inner ℝ diffVec (eVec x)) ^ 2 * h_B ^ 2 := by
            rw [mul_pow, sq_abs]
          _ ≤ ‖diffVec‖ ^ 2 * h_B ^ 2 :=
            mul_le_mul_of_nonneg_right hcoord_sq (sq_nonneg _)
          _ ≤ (N : ℝ) ^ 3 := hz₀_dist
          _ ≤ ((2 : ℝ) ^ p) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 3
          _ = (2 : ℝ) ^ (3 * p) := by rw [← pow_mul]; ring_nf
          _ ≤ (2 : ℝ) ^ (4 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((2 : ℝ) ^ (2 * p)) ^ 2 := by rw [← pow_mul]; ring_nf
      have hlin_step : |inner ℝ diffVec (eVec x)| * h_B ≤ (2 : ℝ) ^ (2 * p) := by
        have hnn1 : 0 ≤ |inner ℝ diffVec (eVec x)| * h_B := by positivity
        have hnn2 : 0 ≤ (2 : ℝ) ^ (2 * p) := by positivity
        nlinarith
      have hscaled_step : (2 : ℝ) ^ h * |inner ℝ diffVec (eVec x)| ≤ (2 : ℝ) ^ (3 * p + q + 1) := by
        have hm := mul_le_mul_of_nonneg_left hlin_step (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (p + q + 1))
        have hl : (2 : ℝ) ^ (p + q + 1) * (|inner ℝ diffVec (eVec x)| * h_B) =
            (2 : ℝ) ^ h * |inner ℝ diffVec (eVec x)| := by
          dsimp only [h_B]
          calc
            (2 : ℝ) ^ (p + q + 1) * (|inner ℝ diffVec (eVec x)| * (2 : ℝ) ^ k_exp) =
                ((2 : ℝ) ^ (p + q + 1) * (2 : ℝ) ^ k_exp) * |inner ℝ diffVec (eVec x)| := by ring
            _ = (2 : ℝ) ^ h * |inner ℝ diffVec (eVec x)| := by rw [← pow_add, hh_split]
        have hr : (2 : ℝ) ^ (p + q + 1) * (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (3 * p + q + 1) := by
          rw [← pow_add]
          apply congr_arg ((2 : ℝ) ^ ·)
          omega
        rwa [hl, hr] at hm
      have habs_R : |(loZ x : ℝ)| ≤ (2 : ℝ) ^ (3 * p + q + 1) := by
        rw [hloZ_real x, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ h)]
        exact hscaled_step
      exact_mod_cast habs_R
    let M_h : ℤ := (2 : ℤ) ^ h
    have hMh_pos : 0 < M_h := by positivity
    let aZ : I → ℤ := fun i => c i % M_h
    let qZ : I → ℤ := fun i => c i / M_h
    have hcq_eq : ∀ i : I, M_h * qZ i + aZ i = c i :=
      fun i => Int.mul_ediv_add_emod (c i) M_h
    have haZ_bound : ∀ i : I, |aZ i| ≤ (2 : ℤ) ^ h := by
      intro i
      have h0 : 0 ≤ aZ i := Int.emod_nonneg (c i) hMh_pos.ne'
      have hlt : aZ i < M_h := Int.emod_lt_of_pos (c i) hMh_pos
      rw [abs_of_nonneg h0]
      exact le_of_lt hlt
    let upZ : X → ℤ := fun x => b x + ∑ i : I, qZ i * wZ i x
    have hmain_Z : ∀ x : X,
        loZ x + (2 : ℤ) ^ h * upZ x + ∑ i : I, aZ i * wZ i x = (2 : ℤ) ^ d * gZ x := by
      intro x
      have hz_split : (2 : ℤ) ^ h * upZ x + ∑ i : I, aZ i * wZ i x = zZ x := by
        dsimp only [upZ, zZ]
        have hsum_eq : (∑ i : I, ((2 : ℤ) ^ h * (qZ i * wZ i x) + aZ i * wZ i x)) =
            ∑ i : I, c i * wZ i x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hci := hcq_eq i
          dsimp only [M_h] at hci
          calc
            (2 : ℤ) ^ h * (qZ i * wZ i x) + aZ i * wZ i x =
                ((2 : ℤ) ^ h * qZ i + aZ i) * wZ i x := by ring
            _ = c i * wZ i x := by rw [hci]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_eq
        linarith
      dsimp only [loZ]
      linarith
    let lo : X → ℚ := fun x => (loZ x : ℚ)
    let up : X → ℚ := fun x => (upZ x : ℚ)
    let a : I → ℚ := fun i => (aZ i : ℚ)
    have hmain_Q : ∀ x : X, lo x + (2 : ℚ) ^ h * up x + ∑ i : I, a i * w i x = (2 : ℚ) ^ d * g x := by
      intro x
      dsimp only [lo, up, a]
      simp_rw [hwZ_eq, hgZ_eq]
      exact_mod_cast hmain_Z x
    have hlo_Q : ∀ x : X, |lo x| ≤ (2 : ℚ) ^ (3 * p + q + 1) := by
      intro x
      dsimp only [lo]
      exact_mod_cast hloZ_bound x
    have ha_Q : ∀ i : I, |a i| ≤ (2 : ℚ) ^ h := by
      intro i
      dsimp only [a]
      exact_mod_cast haZ_bound i
    refine ⟨lo, up, a, ?_, ?_, ?_, hmain_Q⟩
    · intro x
      exact ⟨⟨loZ x, rfl⟩, hlo_Q x⟩
    · intro x
      refine ⟨⟨upZ x, rfl⟩, ?_⟩
      have h2h_up : (2 : ℚ) ^ h * up x = (2 : ℚ) ^ d * g x - lo x - ∑ i : I, a i * w i x := by
        linarith [hmain_Q x]
      have h1_le_2h : (1 : ℚ) ≤ (2 : ℚ) ^ h := one_le_pow₀ (by norm_num)
      have hup_le_scaled : |up x| ≤ |(2 : ℚ) ^ h * up x| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ h)]
        nlinarith [abs_nonneg (up x)]
      have hg_Q : |g x| ≤ 1 := by simpa [hgZ_eq x] using hgZ_le x
      have hsum_aw : |∑ i : I, a i * w i x| ≤ (2 : ℚ) ^ (p + h + q) := by
        calc
          |∑ i : I, a i * w i x| ≤ ∑ i : I, |a i * w i x| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : I, ((2 : ℚ) ^ h * (2 : ℚ) ^ q) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hwi : |w i x| ≤ (2 : ℚ) ^ q := by simpa [hwZ_eq i x] using hwZ_le_Q i x
            exact mul_le_mul (ha_Q i) hwi (abs_nonneg _) (by positivity)
          _ = (Fintype.card I : ℚ) * ((2 : ℚ) ^ h * (2 : ℚ) ^ q) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 : ℚ) ^ p * ((2 : ℚ) ^ h * (2 : ℚ) ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hcardI
          _ = (2 : ℚ) ^ (p + h + q) := by rw [← pow_add, ← pow_add, add_assoc]
      have h3_bounds : |(2 : ℚ) ^ h * up x| ≤ (2 : ℚ) ^ (d + h + 2) := by
        rw [h2h_up]
        have htri1 : |(2 : ℚ) ^ d * g x - lo x - ∑ i : I, a i * w i x| ≤
            |(2 : ℚ) ^ d * g x - lo x| + |∑ i : I, a i * w i x| := abs_sub _ _
        have htri2 : |(2 : ℚ) ^ d * g x - lo x| ≤ |(2 : ℚ) ^ d * g x| + |lo x| := abs_sub _ _
        have hdg : |(2 : ℚ) ^ d * g x| ≤ (2 : ℚ) ^ (d + h) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ d)]
          calc
            (2 : ℚ) ^ d * |g x| ≤ (2 : ℚ) ^ d * 1 :=
              mul_le_mul_of_nonneg_left hg_Q (by positivity)
            _ = (2 : ℚ) ^ d := mul_one _
            _ ≤ (2 : ℚ) ^ (d + h) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hlo_dh : |lo x| ≤ (2 : ℚ) ^ (d + h) :=
          le_trans (hlo_Q x) (pow_le_pow_right₀ (by norm_num) (by omega))
        have haw_dh : |∑ i : I, a i * w i x| ≤ (2 : ℚ) ^ (d + h) :=
          le_trans hsum_aw (pow_le_pow_right₀ (by norm_num) (by omega))
        have h4 : (2 : ℚ) ^ (d + h + 2) = 4 * (2 : ℚ) ^ (d + h) := by
          rw [show d + h + 2 = (d + h) + 2 by omega, pow_add]
          ring
        linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (d + h) by positivity]
      exact le_trans hup_le_scaled h3_bounds
    · intro i
      exact ⟨⟨aZ i, rfl⟩, ha_Q i⟩

end HwBridgeClean

theorem Conjectures.Bsd.ClosureHwStampLatticeTransfer : (by classical exact (let Coeff : ℕ → ℚ → Prop := fun n x => (∃ d : ℤ, x = ↑d) ∧ |x| ≤ 2 ^ n;
∀ {X I : Type} [Fintype X] [Fintype I] {w : I → X → ℚ} {h : ℕ} {g : X → ℚ} {p q : ℕ} {d : ℕ},
  Fintype.card X ≤ 2 ^ p → Fintype.card I ≤ 2 ^ p →
  (∀ x, Coeff 0 (g x)) → (∀ i x, Coeff q (w i x)) →
  (∀ f : X → ℚ, (∀ x, Coeff h (f x)) → (∀ i, dotProduct f (w i) = 0) → dotProduct f g = 0) →
  3 * p + q + 1 ≤ d →
  ∃ (lo up : X → ℚ) (a : I → ℚ),
    (∀ x, Coeff (3 * p + q + 1) (lo x)) ∧
    (∀ x, Coeff (d + h + 2) (up x)) ∧
    (∀ i, Coeff h (a i)) ∧
    ∀ x, lo x + 2 ^ h * up x + ∑ i, a i * w i x = 2 ^ d * g x)) := by
  exact HwBridgeClean.bridge_from_transference
    (fun N _ hh F _ _ _ hfin Λ u hdual =>
      ClosureTransferenceMainProof.transference_ind N hh hfin Λ u hdual)
