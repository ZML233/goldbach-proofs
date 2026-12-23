import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M097
import Conjectures.Erdos.MerelAllDimensions.M099

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.GaloisOrbit.Families.ShortSpan
section
open Matrix Metric Module Real Set Submodule
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ} {B : Matrix (Fin m) κ ℤ}
namespace Matrix
omit [Fintype κ] [DecidableEq κ] in
theorem mem_rowSaturation_of_nsmul_mem {v} {n : ℕ} (ne : n ≠ 0) (mem : n • v ∈ B.rowSaturation) :
    v ∈ B.rowSaturation := by
  rwa [rowSaturation, mem_comap, map_nsmul, restrictScalars_mem, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_mem_iff _ (mod_cast ne)] at mem
variable {Q : Matrix κ κ ℝ} {a : Matrix κ κ ℤ} {C : ℝ} {D : ℕ} {Λ : Submodule ℤ (κ → ℤ)}
def shortVectors (Q : Matrix κ κ ℝ) (ρ : ℝ) (Λ : Submodule ℤ (κ → ℤ)) : Set (κ → ℤ) :=
  {v ∈ Λ | (↑) ∘ v ⬝ᵥ Q *ᵥ (↑) ∘ v ≤ ρ}
theorem dotProduct_gramCols_one_mulVec (a : Matrix κ κ ℤ) (v : κ → ℤ) :
    (↑) ∘ v ⬝ᵥ gramCols 1 a *ᵥ (↑) ∘ v = ∑ i, ((a *ᵥ v) i : ℝ) ^ 2 := by
  rw [gramCols, dotProduct_transpose_mul_mul_mulVec, ← intCast_comp_mulVec]
  simp [dotProduct, sq]
theorem PosDef.pluckerNormSq_cons_le (pos : Q.PosDef) (v : κ → ℤ) :
    Q.pluckerNormSq (of (vecCons v B.row)) ≤
      (m + 1) ^ 2 * ((↑) ∘ v ⬝ᵥ Q *ᵥ (↑) ∘ v * Q.pluckerNormSq B) := by
  let w (j : Fin (m + 1)) (u : κ → ℝ) (P : (Fin m → κ) → ℝ) (I : Fin (m + 1) → κ) :=
    u (I j) * P (I ∘ j.succAbove)
  have dot (j u P u' P') : w j u P ⬝ᵥ w j u' P' = u ⬝ᵥ u' * P ⬝ᵥ P' := by
    simp [w, dotProduct, ← (Fin.insertNthEquiv _ j).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul_sum, mul_mul_mul_comm]
  have acts (j u P) : Q.tensorPower _ *ᵥ w j u P = w j (Q *ᵥ u) (Q.tensorPower _ *ᵥ P) := by
    ext I
    simpa [w, mulVec, dotProduct, piKronecker, Fin.prod_univ_succAbove _ j] using
      dot j (Q (I j)) (Q.tensorPower _ (I ∘ j.succAbove)) u P
  have laplace : ((of (vecCons v B.row)).map (↑)).maximalMinor =
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 • w j ((↑) ∘ v) (B.map (↑)).maximalMinor := by
    ext I
    rw [maximalMinor, det_succ_row_zero]
    simp [w, mul_assoc]
    rfl
  rw [pluckerNormSq, laplace]
  refine ((pos.tensorPower _).posSemidef.dotProduct_mulVec_sum_smul_le (T := 1)
    (fun j ↦ by rw [acts, dot]) (by simp)).trans_eq ?_
  simp [pluckerNormSq]
variable (frame : IsComparable C Q (gramCols 1 a))
include frame
theorem IsComparable.abs_mulVec_le {ρ v} (short : v ∈ Q.shortVectors ρ Λ) (i) :
    (|(a *ᵥ v) i| : ℝ) ≤ C * ρ := by
  have := frame.nonneg
  calc _ ≤ ((a *ᵥ v) i : ℝ) ^ 2 := Int.abs_cast_le_sq _
    _ ≤ ∑ j, ((a *ᵥ v) j : ℝ) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ((a *ᵥ v) j : ℝ)) (Finset.mem_univ i)
    _ ≤ C * ρ := by grw [← dotProduct_gramCols_one_mulVec, (frame.le _).2, short.2]
omit [DecidableEq κ] frame in
theorem det_smul_mem_span_adjugate_mul (P : Matrix κ (Fin m) ℤ) {v} (hv : v ∈ B.rowSaturation) :
    (B * P).det • v ∈ span ℤ (range ((B * P).adjugate * B).row) := by
  let T := P * ((B * P).adjugate * B)
  suffices v ᵥ* T = (B * P).det • v from
    (range_vecMulLinear _).le ⟨v ᵥ* P, (vecMul_vecMul ..).trans this⟩
  have multiplies : B * T = (B * P).det • B := by
    simp only [T, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  obtain ⟨c, eq : c ᵥ* B.map (↑) = (↑) ∘ v⟩ := (range_vecMulLinear _).ge (mem_rowSaturation.1 hv)
  apply (Int.cast_injective (α := ℝ)).comp_left
  calc (↑) ∘ (v ᵥ* T) = (↑) ∘ v ᵥ* T.map (↑) := funext ((Int.castRingHom ℝ).map_vecMul T v)
    _ = c ᵥ* (B * T).map (↑) := by rw [← eq, vecMul_vecMul, map_mul_intCast B]
    _ = (↑) ∘ ((B * P).det • v) := by
      rw [multiplies, Matrix.map_smul _ _ (by simp), vecMul_smul, eq]
      simp [funext_iff]
theorem IsComparable.exists_smul_mem_span_shortVectors (mem : range B.row ⊆ Λ)
    (pos : 0 < Q.pluckerNormSq B) (le : C ^ (m + 1) * Q.pluckerNormSq B ≤ D) :
    ∃ n ∈ Icc 1 D, ∀ v ∈ B.rowSaturation, n • v ∈ span ℤ (Q.shortVectors D Λ) := by
  have one_le := frame.one_le
  let minor := (B * aᵀ).maximalMinor
  obtain ⟨n, n_eq⟩ := Int.eq_ofNat_of_zero_le (a := ∑ I, minor I ^ 2) (by positivity)
  have n_cast : (n : ℝ) = ∑ I, (minor I : ℝ) ^ 2 := mod_cast n_eq.symm
  obtain ⟨le_n, n_le⟩ : Q.pluckerNormSq B ≤ C ^ m * n ∧ n ≤ C ^ m * Q.pluckerNormSq B := by
    simpa only [n_cast, minor, ← pluckerNormSq_one, pluckerNormSq_mul] using!
      (frame.tensorPower m).le _
  have small : C * n ≤ D := by grw [n_le, ← le, pow_succ', mul_assoc]
  have n_pos : 0 < n := Nat.pos_of_ne_zero fun zero ↦ by simpa [zero] using pos.trans_le le_n
  have bound : (n : ℝ) ≤ D := (le_mul_of_one_le_left n.cast_nonneg one_le).trans small
  let V (I) := ((B * aᵀ).submatrix id I).adjugate * B
  have short (I j) : (V I).row j ∈ Q.shortVectors D Λ := by
    have entry (i) : (a *ᵥ (V I).row j) i = (B * aᵀ).maximalMinor (Function.update I j i) := by
      rw [← adjugate_submatrix_mul_apply_eq_maximalMinor, ← Matrix.mul_assoc, ← vecMul_transpose]
      rfl
    refine ⟨span_le.2 mem ((range_vecMulLinear B).le ⟨_, rfl⟩), ?_⟩
    grw [(frame.le _).1, dotProduct_gramCols_one_mulVec, ← small, n_cast]
    gcongr C * ?_
    exact Finset.sum_le_sum_of_injOn _ (Function.update_injective I j).injOn (by simp)
      (by simp [entry, minor]) fun _ _ _ ↦ sq_nonneg _
  refine ⟨n, ⟨n_pos, mod_cast bound⟩, fun v hv ↦ ?_⟩
  have cramer (I) : minor I • v ∈ span ℤ (Q.shortVectors D Λ) := span_mono
    (range_subset_iff.2 (short I)) (det_smul_mem_span_adjugate_mul (aᵀ.submatrix id I) hv)
  rw [← natCast_zsmul, ← n_eq, Finset.sum_smul]
  exact sum_mem fun I _ ↦ by simpa only [sq, mul_smul] using smul_mem _ (minor I) (cramer I)
end Matrix
namespace IsNearlyHodgeMetric
open UniversalCover
variable {p : UniversalCover ι} {G : Subgroup (deck p)}
  {τ : G →* Matrix κ κ ℤ} {H : p.Y → Matrix κ κ ℝ} {σ : GrowthScale} {s t r : ℕ} {q x : p.Y}
  (metric : IsNearlyHodgeMetric 32 (σ (t + 10)) (σ r) τ H (p.IsDiscBelow (σ t)) ⊤)
  [G.FiniteIndex] {Λ : Submodule ℤ (κ → ℤ)}
  (bounded : p.discr ∈ Size.smallPolysOver (σ s) ∅ ι) (base_le : Fintype.card ι ≤ σ.dim s)
  (degree_le : G.index ≤ σ s)
include metric bounded base_le degree_le
theorem pluckerNormSq_le (ht : s + 68 ≤ t) (hm : 2 * m + 5 ≤ t)
    (hx : p x ∈ p.sublevelSet (σ s)) (hq : p q ∈ p.sublevelSet (σ s))
    (ne : (B.map ((↑) : ℤ → ℝ)).maximalMinor ≠ 0) {ρ : ℝ} :
    let D (y) := (H y).pluckerNormSq B
    (∀ (γ : G) y, p y ∈ p.sublevelSet (σ (s + 68)) → D y ≤ ρ → D (γ • y) ≤ ρ →
      ∀ z, D (γ • z) = D z) →
    σ (t + 2) * D x ≤ ρ → D q ≤ ρ := by
  intro D preserves start
  have D_pos (y) : 0 < D y := pluckerNormSq_pos (metric.posDef y) ne
  have ρ_pos : 0 < ρ := start.trans_lt' (mul_pos (σ.cast_pos _) (D_pos x))
  let e := 4 ^ m * 32
  have e_le : e ≤ σ.dim t := σ.le_dim_of_le_two_pow (k := 2 * m + 5) (by simp [e, pow_add, pow_mul])
    (by omega)
  let T := σ (s + 68)
  have T_pos : (0 : ℝ) < T := σ.cast_pos _
  have T_le : T ≤ σ t := σ.mono (by omega)
  let φ (v : ℝ) := (T : ℝ)⁻¹ * ρ ^ (e : ℝ)⁻¹ * v ^ (-(e : ℝ)⁻¹)
  have le_iff {y a} (ha : 0 ≤ a) : a ≤ φ (D y) ↔ (T * a) ^ e * D y ≤ ρ := by
    have := D_pos y
    simp (disch := positivity) only [φ, mul_assoc, le_inv_mul_iff₀, rpow_neg, ← div_eq_mul_inv,
      ← div_rpow, le_rpow_inv_iff_of_pos, rpow_natCast, le_div_iff₀]
  have large : T ≤ φ (D x) := by
    have := D_pos x
    grw [le_iff T_pos.le, ← start, T_le]
    gcongr
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))
  have short {y} (le : (T : ℝ)⁻¹ ≤ φ (D y)) : D y ≤ ρ := by
    simpa [T_pos.ne'] using (le_iff (by positivity)).1 le
  have superharmonic : p.IsNearlySuperharmonicBelow T (φ ∘ D) := fun c hc ↦
    have hodge : IsNearlyHodge 32 (σ (t + 10)) (H ∘ c) :=
      (metric.disc c ⟨hc.1, hc.2.mono_right (sublevelSet_mono (by omega))⟩).1
    hodge.isNearlySuperharmonic_tensorPower ne (by positivity) inv_mul_le_one
      (inv_anti₀ T_pos (mod_cast σ.mono (by omega))) (by positivity)
  have continuous : Continuous (φ ∘ D) := by
    refine .const_mul (.rpow_const ?_ fun _ ↦ .inl (D_pos ..).ne') _
    have := metric.continuous
    simp only [D, pluckerNormSq, piKronecker, dotProduct, mulVec, of_apply]
    fun_prop
  have invariant (γ : G) (y) (low : p y ∈ p.sublevelSet T) (le : (T : ℝ)⁻¹ ≤ φ (D y))
      (le' : (T : ℝ)⁻¹ ≤ φ (D (γ • y))) (z) : φ (D (γ • z)) = φ (D z) :=
    congrArg φ (preserves γ y low (short le) (short le') z)
  have nonneg (y) : 0 ≤ φ (D y) := by
    have := D_pos y
    positivity
  exact short <| inv_le_of_isNearlySuperharmonic (g := φ ∘ D) bounded base_le degree_le
    nonneg continuous superharmonic invariant hx hq large
theorem exists_smul_mem_span_shortVectors {n : ℕ} (card : Fintype.card κ < n)
    (ht : s + 68 * n ≤ t) (hr : t ≤ r) (hq : p q ∈ p.sublevelSet (σ s)) {I : Type} {u : I → κ → ℤ}
    (short : ∀ i, (↑) ∘ u i ⬝ᵥ H q *ᵥ (↑) ∘ u i ≤ σ r)
    (generated : Λ = span ℤ {τ γ *ᵥ u i | (γ) (i)}) :
    let C := σ (r + 20 * n)
    ∃ D ∈ Icc 1 C, ∀ v, ∀ c ≠ 0, c • v ∈ Λ → D • v ∈ span ℤ ((H q).shortVectors C Λ) := by
  let Low (m y) := p y ∈ p.sublevelSet (σ (s + 68 * m))
  have base (m) : Low m q := sublevelSet_mono le_self_add hq
  have smul (γ : G) {m y} (low : Low m y) : Low m (γ • y) := mem_of_eq_of_mem (p.apply_smul γ y) low
  let Small (m) := ∃ B : Matrix (Fin m) κ ℤ, LinearIndependent ℝ (B.map ((↑) : ℤ → ℝ)).row ∧
    range B.row ⊆ Λ ∧ ∃ o, Low m o ∧ (H o).pluckerNormSq B ≤ σ (r + 20 * m)
  have empty : Small 0 := ⟨0, linearIndependent_empty_type, by simp, q, hq,
    by simpa [pluckerNormSq, maximalMinor, piKronecker_zero, dotProduct] using σ.one_le r⟩
  classical
  obtain ⟨m, greatest⟩ : ∃ m, Nat.findGreatest Small n = m := exists_eq'
  obtain ⟨B, independent, mem, o, ho, covolume⟩ : Small m :=
    greatest ▸ Nat.findGreatest_spec n.zero_le empty
  have m_lt : m < n := card.trans_le' (by simpa using independent.fintype_card_le_finrank)
  have maximal : ¬Small (m + 1) := Nat.findGreatest_is_greatest (by omega) m_lt
  have dim_le : m ≤ σ.dim r := σ.le_dim_of_le_add_two (by omega)
  have ne := maximalMinor_ne_zero_iff.2 independent
  let D (y) := (H y).pluckerNormSq B
  have D_pos (y) : 0 < D y := pluckerNormSq_pos (metric.posDef y) ne
  let V := B.rowSaturation
  let ρ : ℝ := σ (r + 20 * m + 3)
  have contains {y} (low : Low (m + 1) y) (le : D y ≤ ρ) :
      (H y).shortVectors (σ (r + 20 * m + 10)) Λ ⊆ V := by
    refine fun v short ↦ by_contra fun outside ↦ ?_
    have hadamard : (H y).pluckerNormSq (of (vecCons v B.row)) ≤ σ (r + 20 * m + 20) := by
      have := D_pos y
      grw [(metric.posDef y).pluckerNormSq_cons_le, short.2, show (H y).pluckerNormSq B ≤ ρ from le]
      (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.one_le_cast _ _); exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible exact Nat.cast_nonneg _); positivity))
    exact maximal ⟨of (vecCons v B.row),
      linearIndependent_finSucc.2 ⟨independent, mt mem_rowSaturation.2 outside⟩,
      Fin.range_cons .. ▸ insert_subset short.1 mem, y, low, hadamard⟩
  have cramer {y w} (low : Low (m + 1) y) (le : D y ≤ ρ) (hw : r + 20 * m + 10 ≤ w) :
      ∃ d ∈ Icc 1 (σ w), ∀ v ∈ V, d • v ∈ span ℤ ((H y).shortVectors (σ w) Λ) := by
    obtain ⟨-, a, -, frame⟩ := metric.disc _ (.const (sublevelSet_mono (by omega) low))
    refine frame.exists_smul_mem_span_shortVectors mem (D_pos y) ?_
    grw [show (H y).pluckerNormSq B ≤ ρ from le, ← σ.mono hw]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible exact Nat.cast_nonneg _)))
  have orbit (γ i) : τ γ *ᵥ u i ∈ Λ := generated.ge (subset_span ⟨γ, i, rfl⟩)
  have stable (δ) : Λ ≤ Λ.comap (τ δ).mulVecLin := by
    refine generated.trans_le (span_le.2 ?_)
    rintro _ ⟨γ, i, rfl⟩
    simpa using orbit (δ * γ) i
  have carries (γ : G) {y c} :
      MapsTo (τ γ).mulVec ((H y).shortVectors c Λ) ((H (γ • y)).shortVectors c Λ) := by
    refine fun v short ↦ ⟨stable γ short.1, short.2.trans_eq' ?_⟩
    rw [intCast_comp_mulVec, ← dotProduct_transpose_mul_mul_mulVec, ← gramCols, metric.invariant]
  have preserves (γ : G) (y) (low : Low (m + 1) y) (le : D y ≤ ρ) (le' : D (γ • y) ≤ ρ) (z) :
      D (γ • z) = D z := by
    obtain ⟨d, ⟨pos, -⟩, multiple⟩ := cramer low le le_rfl
    have image : span ℤ ((H y).shortVectors _ Λ) ≤ V.comap (τ γ).mulVecLin :=
      span_le.2 ((carries γ).mono_right (contains (smul γ low) le'))
    have keeps {v} (hv : v ∈ V) : τ γ *ᵥ v ∈ V := mem_rowSaturation_of_nsmul_mem (n := d) (by omega)
      (by simpa only [mem_comap, map_nsmul] using! image (multiple v hv))
    have rows (i) : (B * (τ γ)ᵀ).row i ∈ V :=
      mem_of_eq_of_mem (vecMul_transpose ..) (keeps (subset_span ⟨i, rfl⟩))
    have same : (H (γ • z)).pluckerNormSq (B * (τ γ)ᵀ) = D (γ • z) :=
      pluckerNormSq_mul_of_mem_rowSaturation _ ne rows
    rw [← same, pluckerNormSq_mul, metric.invariant]
  have margin : σ (t + 2) * D o ≤ ρ := by
    grw [show D o ≤ _ from covolume, σ.mono (show t + 2 ≤ r + 20 * m + 2 by omega)]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have D_le {y} (low : Low m y) : D y ≤ ρ := metric.pluckerNormSq_le (s := s + 68 * m)
    (bounded := by (focus have := (bounded); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (base_le := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (degree_le := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (ht := by omega)
    (hm := by omega) ho low ne preserves margin
  have Λ_le : Λ ≤ V := by
    refine generated.trans_le (span_le.2 ?_)
    rintro _ ⟨γ, i, rfl⟩
    exact contains (smul γ (base _)) (D_le (smul γ (base _)))
      (carries γ ⟨by simpa using orbit 1 i, (short i).trans (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))⟩)
  obtain ⟨d, hd, generates⟩ := cramer (w := r + 20 * n) (base _) (D_le (base _)) (by omega)
  exact ⟨d, hd, fun v c ne multiple ↦
    generates v (mem_rowSaturation_of_nsmul_mem ne (Λ_le multiple))⟩
end IsNearlyHodgeMetric
end

-- Lib.Ramification.Arc
section
open Set LaurentSeries Modular Size FunctionField PlaceOver IntermediateField AffineBranch
open MvPolynomial Valuation.IsRankOneDiscrete
noncomputable section
namespace Ramification
variable {w : ValuationSubring ℂ} {s : ℂ} {m : ℤ} {p : ℕ} [Fact p.Prime] {v : PadicPlace p}
  {e : ℕ}
variable {π : PlaceOver AlgebraicNumber ℂ ℂ} {k : IntermediateField ℚ ℂ}
section Uniformizer
variable [NumberField k]
instance : Valuation.IsRankOneDiscrete (Valuation.comap (algebraMap k ℂ) (ValuationSubring.valuation v.ring)) := by
  obtain ⟨l, -, below⟩ := v.isPadic_abs.exists_liesOver k
  have above : v.ring.LiesOver l.valuationRing := below.comap_valuationSubring
  have : (l.valuation k).IsRankOneDiscrete := .mk' _
  exact .of_isEquiv above.comap_isEquiv.symm
variable (v k) in
abbrev uniformizerSize : v.ring.ValueGroup := generator (Valuation.comap (algebraMap k ℂ) (ValuationSubring.valuation v.ring))
theorem uniformizerSize_mem_Ioo : (uniformizerSize v k) ∈ Ioo 0 1 := ⟨Units.zero_lt _, generator_lt_one (Valuation.comap (algebraMap k ℂ) (ValuationSubring.valuation v.ring))⟩
variable (v k) in
theorem exists_valuation_eq_uniformizerSize : ∃ ϖ : k, v.ring.valuation ϖ = (uniformizerSize v k) :=
  generator_mem_range k (Valuation.comap (algebraMap k ℂ) (ValuationSubring.valuation v.ring))
variable (v k) in
structure HasOrder (c : ℂ) (n : ℕ) : Prop where
  mem : c ∈ k
  valuation_eq : v.ring.valuation c = (uniformizerSize v k) ^ n
theorem HasOrder.valuation_pow (h : HasOrder v k (s ^ e) 1) : v.ring.valuation s ^ e = (uniformizerSize v k) := by
  simpa using h.valuation_eq
theorem HasOrder.valuation_mem_Ioo [NeZero e] (h : HasOrder v k (s ^ e) 1) :
    v.ring.valuation s ∈ Ioo 0 1 := by
  have mem : (uniformizerSize v k) ∈ Ioo 0 1 := uniformizerSize_mem_Ioo
  simpa [← h.valuation_pow, pow_pos_iff, pow_lt_one_iff, NeZero.ne e] using mem
theorem exists_valuation_eq_zpow (c : k) (ne : v.ring.valuation c ≠ 0) :
    ∃ n : ℤ, v.ring.valuation c = (uniformizerSize v k) ^ n := by
  simpa [Subgroup.mem_zpowers_iff, eq_comm] using
    (generator_zpowers_eq_range k (Valuation.comap (algebraMap k ℂ) (ValuationSubring.valuation v.ring))).ge ⟨⟨c, rfl⟩, ne⟩
theorem exists_lt_hasOrder {c : ℂ} (rational : c ∈ k) (integral : c ∈ v.ring) {n : ℕ}
    (large : (uniformizerSize v k) ^ n < v.ring.valuation c) : ∃ l < n, HasOrder v k c l := by
  obtain ⟨pos, lt⟩ : (uniformizerSize v k) ∈ Ioo 0 1 := uniformizerSize_mem_Ioo
  obtain ⟨l, eq : v.ring.valuation c = (uniformizerSize v k) ^ l⟩ :=
    exists_valuation_eq_zpow ⟨c, rational⟩ (ne_zero_of_lt large)
  have le_one : (uniformizerSize v k) ^ l ≤ 1 := eq.ge.trans ((v.ring.valuation_le_one_iff c).2 integral)
  lift l to ℕ using (zpow_le_one_iff_right_of_lt_one₀ pos lt).1 le_one
  rw [zpow_natCast] at eq
  exact ⟨l, (pow_lt_pow_iff_right_of_lt_one₀ pos lt).1 (large.trans_eq eq), rational, eq⟩
theorem exists_inertia_apply_eq [NeZero e] (h : HasOrder v k (s ^ e) 1) {r : ℂ}
    (hr : r ^ e = s ^ e) : ∃ τ : v.ring.inertia Gal(ℂ/k), τ.1 s = r := by
  let G := v.ring.inertia Gal(ℂ/k)
  let O := MulAction.orbit G s
  let P : Polynomial k := .X ^ e - .C ⟨s ^ e, h.mem⟩
  have mem_iff {r} : r ∈ P.rootSet ℂ ↔ r ^ e = s ^ e := by
    simp [P, Polynomial.mem_rootSet, Polynomial.X_pow_sub_C_ne_zero (NeZero.pos e), sub_eq_zero]
  have subset : O ⊆ P.rootSet ℂ :=
    range_subset_iff.2 (Polynomial.smul_mem_rootSet · (mem_iff.2 rfl))
  have finite : O.Finite := (P.rootSet_finite ℂ).subset subset
  have := finite.fintype
  let c := ∏ r : O, r.1
  have fixed (τ : G) : τ • c = c :=
    Finset.smul_prod'.trans (Equiv.prod_comp (MulAction.toPerm τ) Subtype.val)
  have value (r : O) : v.ring.valuation r = v.ring.valuation s := by
    simpa [NeZero.ne e] using congrArg v.ring.valuation (mem_iff.1 (subset r.2))
  have size : v.ring.valuation c = v.ring.valuation s ^ O.ncard := by simp [c, value]
  obtain ⟨pos, lt⟩ := h.valuation_mem_Ioo
  obtain ⟨a, same : v.ring.valuation c = v.ring.valuation a⟩ :=
    v.exists_valuation_eq_of_mem_inertiaField
      (.prod _ fun r _ ↦ (isAlgebraic_of_mem_rootSet (subset r.2)).isIntegral) fixed
  obtain ⟨n, eq⟩ := exists_valuation_eq_zpow (v := v) a (by simp [← same, size, pos.ne'])
  have count : (O.ncard : ℤ) = e * n :=
    (zpow_right_inj₀ pos lt.ne).1
      (by simpa [← h.valuation_pow, ← same, size, zpow_mul] using eq)
  have card : (P.rootSet ℂ).ncard ≤ O.ncard :=
    ((P.ncard_rootSet_le ℂ).trans_eq (Polynomial.natDegree_X_pow_sub_C _)).trans <|
      Nat.le_of_dvd ((MulAction.nonempty_orbit s).ncard_pos finite)
        (Int.natCast_dvd_natCast.1 ⟨n, count⟩)
  have all : O = P.rootSet ℂ := eq_of_subset_of_ncard_le subset card
  exact all.ge (mem_iff.2 hr)
end Uniformizer
theorem mem_coeffSubring_inertiaIntegers_of_free {G C : Type} [Group G] [Finite G] [CommRing C]
    [MulSemiringAction G C] {χ : C →+* ℂ⸨X⸩}
    (invariants : ∀ b, (∀ g : G, g • b = b) →
      χ b ∈ coeffSubring (w.inertiaIntegers k).toSubring)
    (free : ∀ (P : Ideal C) [P.IsPrime], ∀ g ∈ P.inertia G, ∀ b : C, g • b = b) (b : C) :
    χ b ∈ coeffSubring (w.inertiaIntegers k).toSubring := by
  obtain ⟨ψ, lifts⟩ := RingHom.exists_comp_eq_of_forall_mem_range
    (mapRingHom_injective w.subtype_injective) χ fun b ↦ (coeffSubring_eq_range _).le <|
      mem_coeffSubring_of_free (fun b hb n ↦ (invariants b hb n).1) free b
  have coeff (b n) : (χ b).coeff n = (ψ b).coeff n := (have eqStep1 := lifts b; congr((($eqStep1)).coeff n)).symm
  refine fun n ↦ ⟨coeff b n ▸ ((ψ b).coeff n).2, fun τ ↦ ?_⟩
  obtain ⟨g, moves⟩ : ∃ g : G, ∀ b, (mapRingHom τ.1.toRingHom).comp χ b = χ (g • b) :=
    RingHom.exists_eq_comp_smul_of_finite fun b hb ↦
      HahnSeries.ext (funext fun n ↦ (invariants b hb n).2 τ)
  replace moves (b n) : τ.1 ((χ b).coeff n) = (χ (g • b)).coeff n := (have eqStep1 := moves b; congr((($eqStep1)).coeff n))
  let residue := (mapRingHom (IsLocalRing.residue w)).comp ψ
  have keeps (b) : residue (g • b) = residue b := by
    ext n
    refine w.residue_eq_iff_valuation_sub_lt_one.2 ?_
    rw [← coeff, ← moves, coeff]
    exact τ.2 _ ((ψ b).coeff n).2
  have := RingHom.ker_isPrime residue
  have fixes : g • b = b := free (RingHom.ker residue) g (by simp [keeps]) b
  exact (moves b n).trans (by rw [fixes])
variable {ι : Type} {t : ι → ℂ} {b : ι → ℕ} {N : IntermediateField (adjoin ℚ (range t)) ℂ}
  {c c' : N} {μ : ℂˣ} [NumberField k]
variable (v π k e b N) in
structure PadicBranch where
  s : ℂˣ
  χ : N →+* ℂ⸨X⸩
  uniformizer : HasOrder v k (s ^ e) 1
  hasOrder i : HasOrder v k (π.toSpecialization (t i)) (b i)
  isPuiseuxBranch : IsPuiseuxBranch e b t χ
theorem nonempty_padicBranch [NeZero e]
    (orders : ∀ i, HasOrder v k (π.toSpecialization (t i)) (b i)) {χ : N →+* ℂ⸨X⸩}
    (branch : IsPuiseuxBranch e b t χ) : Nonempty (PadicBranch v e π k b N) := by
  obtain ⟨⟨ϖ, mem⟩, size : v.ring.valuation ϖ = _⟩ := exists_valuation_eq_uniformizerSize v k
  obtain ⟨s, rfl⟩ := Complex.exists_units_pow_eq e
    ((Valuation.ne_zero_iff _).1 (size.trans_ne uniformizerSize_mem_Ioo.1.ne'))
  have uniformizer : HasOrder v k (s ^ e) 1 := ⟨mem, by simpa using size⟩
  exact ⟨s, χ, uniformizer, orders, branch⟩
namespace PadicBranch
variable [NeZero e] {β : PadicBranch v e π k b N} {f : ℂ⸨X⸩}
theorem valuation_mem_Ioo : v.ring.valuation β.s ∈ Ioo 0 1 := β.uniformizer.valuation_mem_Ioo
theorem abs_lt_one : v.abs β.s < 1 := PadicPlace.ring_valuation_lt_one_iff.1 valuation_mem_Ioo.2
omit [NeZero e] in
theorem abs_term_le (mem : f ∈ coeffSubring (v.ring.inertiaIntegers k).toSubring) (n : ℤ) :
    v.abs (f.coeff n * β.s ^ n) ≤ v.abs β.s ^ n := by
  have integral : v.abs (f.coeff n) ≤ 1 := (mem n).1
  simpa using mul_le_of_le_one_left (by positivity) integral
theorem summable_norm_term (mem : f ∈ coeffSubring (v.ring.inertiaIntegers k).toSubring) :
    Summable fun n : ℤ ↦ ‖v (f.coeff n * β.s ^ n)‖ := by
  obtain ⟨d, pole⟩ := exists_neg_le_orderTop f
  refine .of_nat_of_neg (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (abs_term_le mem ·) ?_) ?_
  · simpa using summable_geometric_of_lt_one (v.abs.nonneg _) β.abs_lt_one
  · exact summable_of_ne_finset_zero (s := .Iic d) fun n hn ↦ by
      simp [le_orderTop_iff.1 pole (-n) (by simpa using hn)]
variable (β) in
def sum : Specialization ℂ⸨X⸩ ℂ where
  domain := coeffSubring (v.ring.inertiaIntegers k).toSubring
  toFun f := v.symm (∑' n : ℤ, v (f.coeff n * β.s ^ n))
  map_one := by
    rw [tsum_eq_single 0 (by simp +contextual [HahnSeries.coeff_one])]
    simp
  map_add hf hg := by
    rw [← map_add, ← (summable_norm_term hf).of_norm.tsum_add (summable_norm_term hg).of_norm]
    simp [add_mul]
  map_mul {f g} hf hg := by
    have product := hasSum_coeff_mul_mul_zpow_of_summable_norm
      (f := mapRingHom v.toRingHom f) (g := mapRingHom v.toRingHom g) (s := v β.s) (by simp)
      (by simpa using summable_norm_term hf) (by simpa using summable_norm_term hg)
    rw [← map_mul (mapRingHom _)] at product
    simpa [v.map_mul, v.symm.map_mul, -map_mul] using congrArg v.symm product.tsum_eq
@[simp] theorem sum_single (a : ℂ) : β.sum (.single m a) = a * β.s ^ m := by
  refine v.symm_apply_eq.2 (?_ : ∑' n : ℤ, v ((HahnSeries.single m a).coeff n * β.s ^ n) = _)
  rw [tsum_eq_single m (by simp +contextual)]
  simp
theorem valuation_sum_le (mem : f ∈ β.sum.domain) (pole : m ≤ f.orderTop) :
    v.ring.valuation (β.sum f) ≤ v.ring.valuation β.s ^ m := by
  have term (n : ℤ) : v.abs (f.coeff n * β.s ^ n) ≤ v.abs β.s ^ m := by
    obtain low | high := lt_or_ge n m
    · simp [le_orderTop_iff.1 pole n low, zpow_nonneg]
    · exact (abs_term_le mem n).trans (zpow_le_zpow_right_of_le_one₀ (by simp) abs_lt_one.le high)
  rw [← map_zpow₀, PadicPlace.ring_valuation_le_iff, map_zpow₀, v.abs_apply, sum,
    RingEquiv.apply_symm_apply]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le term
theorem one_le_valuation_coeff (mem : f ∈ β.sum.domain) (pole : m ≤ f.orderTop)
    (large : v.ring.valuation β.s ^ m ≤ v.ring.valuation (β.sum f)) :
    1 ≤ v.ring.valuation (f.coeff m) := by
  obtain ⟨pos, lt⟩ := β.valuation_mem_Ioo
  have first : .single m (f.coeff m) ∈ β.sum.domain := single_mem_coeffSubring m (mem m)
  have tail : (m + 1 : ℤ) ≤ (HahnSeries.single m (f.coeff m) - f).orderTop :=
    (startsWith_single ..).le_orderTop_sub ⟨pole, rfl⟩
  have rest := calc v.ring.valuation (f.coeff m * β.s ^ m - β.sum f)
    _ ≤ v.ring.valuation β.s ^ (m + 1) := by
      simpa [β.sum.map_sub first mem] using β.valuation_sum_le (sub_mem first mem) tail
    _ < v.ring.valuation (β.sum f) :=
      (zpow_lt_zpow_right_of_lt_one₀ pos lt (by simp)).trans_le large
  simpa [zpow_pos pos] using large.trans (Valuation.map_eq_of_sub_lt _ rest).ge
variable (β) in
def series : Specialization N ℂ⸨X⸩ where
  domain := (coeffSubring π.ring.toSubring).comap β.χ
  toFun c := rescale β.s⁻¹ ((β.χ c).map (ZeroHom.mk π.toSpecialization Specialization.map_zero))
  map_one := by simp [← HahnSeries.single_zero_one]
  map_add hf hg := by
    ext n
    simp [π.toSpecialization.map_add (hf n) (hg n), mul_add]
  map_mul hf hg := by
    obtain ⟨f, f_eq⟩ := (coeffSubring_eq_range _).le hf
    obtain ⟨g, g_eq⟩ := (coeffSubring_eq_range _).le hg
    rw [map_mul, ← f_eq, ← g_eq, ← map_mul]
    exact map_mul ((rescale β.s⁻¹).toRingHom.comp (mapRingHom π.toSpecialization.toRingHom)) f g
omit [NeZero e] in
@[simp] theorem coeff_series (n : ℤ) :
    (β.series c).coeff n = π.toSpecialization ((β.χ c).coeff n) / β.s ^ n := by
  simp [series, div_eq_inv_mul]
omit [NeZero e] in
theorem le_orderTop_series (pole : m ≤ (β.χ c).orderTop) : m ≤ (β.series c).orderTop :=
  le_orderTop_iff.2 fun n lt ↦ by simp [le_orderTop_iff.1 pole n lt]
variable (β) in
def summable : Subring ℂ :=
  let z := β.sum.comp β.series
  { carrier := {a ∈ π.ring | ∃ c : N, c = a ∧ c ∈ z.domain ∧ z c = π.toSpecialization a}
    zero_mem' := ⟨zero_mem _, 0, by simp⟩
    one_mem' := ⟨one_mem _, 1, by simp⟩
    neg_mem' := fun ⟨finite, c, eq, mem, sums⟩ ↦ ⟨neg_mem finite, -c,
      by simp [eq, mem, sums, z.map_neg, π.toSpecialization.map_neg finite]⟩, add_mem' := fun ⟨finite, c, eq, mem, sums⟩ ⟨finite', c', eq', mem', sums'⟩ ↦
      ⟨add_mem finite finite', c + c', by simp [*, add_mem, z.map_add, π.toSpecialization.map_add]⟩
    mul_mem' := fun ⟨finite, c, eq, mem, sums⟩ ⟨finite', c', eq', mem', sums'⟩ ↦
      ⟨mul_mem finite finite',
        c * c', by simp [*, mul_mem, z.map_mul, π.toSpecialization.map_mul]⟩ }
theorem mem_summable : ↑c ∈ β.summable ↔ ↑c ∈ π.ring ∧
    (c ∈ β.series.domain ∧ β.series c ∈ β.sum.domain) ∧ β.sum (β.series c) = π.toSpecialization c :=
  and_congr_right' ⟨fun ⟨_, eq, h⟩ ↦ Subtype.ext eq ▸ h, fun h ↦ ⟨c, rfl, h⟩⟩
theorem valuation_le (mem : ↑c ∈ β.summable) (pole : m ≤ (β.χ c).orderTop) :
    v.ring.valuation (π.toSpecialization c) ≤ v.ring.valuation β.s ^ m := by
  obtain ⟨-, ⟨-, unramified⟩, sum_eq⟩ := mem_summable.1 mem
  exact sum_eq ▸ valuation_sum_le unramified (le_orderTop_series pole)
theorem valuation_eq (ne : c ≠ 0) (unit : ↑c ∈ β.summable.unitsOrZero) :
    v.ring.valuation (π.toSpecialization c) = v.ring.valuation β.s ^ (β.χ c).order := by
  obtain ⟨mem, inv_mem⟩ := unit
  have start := startsWith_order (β.χ c)
  have inverse :
      v.ring.valuation (π.toSpecialization c⁻¹) ≤ v.ring.valuation β.s ^ (-(β.χ c).order) :=
    valuation_le (c := c⁻¹) inv_mem (by simpa only [map_inv₀] using (start.inv (by simpa)).le)
  have value_ne : π.toSpecialization c ≠ 0 :=
    π.toSpecialization.map_ne_zero mem.1 inv_mem.1 (by simpa)
  refine (valuation_le mem start.le).antisymm ?_
  simpa [inv_le_inv₀, Valuation.pos_iff, value_ne, zpow_pos valuation_mem_Ioo.1] using inverse
theorem inv_mem_summable (mem : ↑c ∈ β.summable) (pole : m ≤ (β.χ c).orderTop)
    (large : v.ring.valuation β.s ^ m ≤ v.ring.valuation (π.toSpecialization c)) :
    (c : ℂ)⁻¹ ∈ β.summable := by
  obtain ⟨-, ⟨finite, unramified⟩, sum_eq⟩ := mem_summable.1 mem
  set f := β.series c
  let a := f.coeff m
  have start : StartsWith f m a := ⟨le_orderTop_series pole, rfl⟩
  have one_le : 1 ≤ v.ring.valuation a :=
    one_le_valuation_coeff unramified start.le (by rwa [sum_eq])
  have ne : a ≠ 0 := fun zero ↦ by simp [zero] at one_le
  have unit : a⁻¹ ∈ v.ring.inertiaIntegers k :=
    ⟨v.ring.mem_of_valuation_le_one _ (by simp [inv_le_one_of_one_le₀ one_le]),
      (v.ring.inertiaField k).inv_mem (unramified m).2⟩
  have value_ne : π.toSpecialization ((β.χ c).coeff m) ≠ 0 := fun zero ↦ by simp [a, f, zero] at ne
  have inv_finite : c⁻¹ ∈ β.series.domain := by
    simpa [series] using StartsWith.zpow_mem_coeffSubring ⟨pole, rfl⟩ finite (-1)
      (π.inv_mem value_ne) fun zero ↦ by simp [zero] at value_ne
  have inv_unramified : f⁻¹ ∈ β.sum.domain := by
    simpa using! start.zpow_mem_coeffSubring unramified (-1) unit ne
  have inverse : (c : ℂ)⁻¹ ∈ π.ring :=
    π.inv_mem fun zero ↦ by simpa [zero] using (zpow_pos valuation_mem_Ioo.1 m).trans_le large
  refine (mem_summable (c := c⁻¹)).2 ⟨inverse, ?_⟩
  rw [β.series.map_inv finite inv_finite, β.sum.map_inv unramified inv_unramified, sum_eq]
  exact ⟨⟨inv_finite, inv_unramified⟩, by simp⟩
theorem inv_natCast_mem_summable {n : ℕ} (unit : v.ring.valuation n = 1) :
    (n : ℂ)⁻¹ ∈ β.summable := by
  have value : π.toSpecialization n = n := by simpa using π.toSpecialization_algebraMap n
  simpa using β.inv_mem_summable (c := n) (m := 0) (by simp)
    (β.isPuiseuxBranch.zero_le_orderTop (by simp)) (by simp [value, unit])
theorem coord_mem_unitsOrZero (i) : t i ∈ β.summable.unitsOrZero := by
  let c : N := ⟨t i, generator_mem_intermediateField N i⟩
  let n : ℤ := e * b i
  have size : v.ring.valuation (π.toSpecialization (t i)) = v.ring.valuation β.s ^ n := by
    simpa [n, zpow_mul, ← β.uniformizer.valuation_pow] using (β.hasOrder i).valuation_eq
  have finite : t i ∈ π.ring := π.mem_of_toSpecialization_ne_zero <|
    (Valuation.ne_zero_iff _).1 (size.trans_ne (zpow_pos β.valuation_mem_Ioo.1 n).ne')
  have monomial : β.χ c = .single n (t i) := β.isPuiseuxBranch i
  let y := π.toSpecialization (t i) / (β.s ^ e) ^ b i
  have series_eq : β.series c = .single n y := by
    simp [series, monomial, y, n, zpow_mul, div_eq_inv_mul]
  have integral : y ∈ v.ring := v.ring.div_mem_of_valuation_le (by simp [size, n, zpow_mul])
  have in_k : y ∈ k := div_mem (β.hasOrder i).mem (pow_mem β.uniformizer.mem _)
  have defined : β.χ c ∈ coeffSubring π.ring.toSubring :=
    monomial ▸ single_mem_coeffSubring n finite
  have unramified : β.series c ∈ β.sum.domain := series_eq ▸
    single_mem_coeffSubring n ⟨integral, (v.ring.inertiaField k).algebraMap_mem ⟨y, in_k⟩⟩
  have sum_eq : β.sum (β.series c) = π.toSpecialization (t i) := by simp [series_eq, y, n, zpow_mul]
  have mem : ↑c ∈ β.summable := mem_summable.2 ⟨finite, ⟨defined, unramified⟩, sum_eq⟩
  have start : StartsWith (β.χ c) n (t i) := monomial ▸ startsWith_single ..
  exact ⟨mem, inv_mem_summable (c := c) mem start.le size.ge⟩
theorem inv_add_mem_summable {a a' : ℂ} (unit : a ∈ β.summable.unitsOrZero)
    (unit' : a' ∈ β.summable.unitsOrZero)
    (le' : v.ring.valuation (π.toSpecialization a') ≤
      v.ring.valuation (π.toSpecialization (a + a'))) : (a + a')⁻¹ ∈ β.summable := by
  obtain ⟨-, c, rfl, -⟩ := unit.1
  obtain ⟨-, c', rfl, -⟩ := unit'.1
  have le : v.ring.valuation (π.toSpecialization c) ≤
      v.ring.valuation (π.toSpecialization (c + c')) := by
    simpa [π.toSpecialization.map_add unit.1.1 unit'.1.1] using Valuation.map_sub_le _ le_rfl le'
  wlog lower : (β.χ c).order ≤ (β.χ c').order generalizing c c'
  · simp only [add_comm c.1] at le le' ⊢
    exact this c' unit' c unit le le' (le_of_not_ge lower)
  obtain rfl | ne := eq_or_ne c 0
  · simpa using unit'.2
  have pole : (β.χ c).order ≤ (β.χ (c + c')).orderTop := by
    simpa using le_orderTop_add (startsWith_order _).le (startsWith_order _).le_orderTop
  exact inv_mem_summable (c := c + c') (add_mem unit.1 unit'.1) pole (valuation_eq ne unit ▸ le)
theorem zero_le_orderTop_and_coeff_zero_eq_zero_iff (unit : ↑c ∈ β.summable.unitsOrZero)
    (integral : π.toSpecialization c ∈ v.ring) :
    0 ≤ (β.χ c).orderTop ∧
      ((β.χ c).coeff 0 = 0 ↔ v.ring.valuation (π.toSpecialization c) < 1) := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  obtain ⟨pos, lt_one⟩ := β.valuation_mem_Ioo
  have order := valuation_eq ne unit
  have nonneg : 0 ≤ (β.χ c).order := by
    rwa [← zpow_le_one_iff_right_of_lt_one₀ pos lt_one, ← order, v.ring.valuation_le_one_iff]
  have pos_iff : (β.χ c).coeff 0 = 0 ↔ 0 < (β.χ c).order :=
    ⟨fun zero ↦ nonneg.lt_of_ne fun eq ↦ by simp [eq, ne] at zero,
      HahnSeries.coeff_eq_zero_of_lt_order⟩
  rw [pos_iff, order, zpow_lt_one_iff_right_of_lt_one₀ pos lt_one]
  exact ⟨(startsWith_order _).le_orderTop, .rfl⟩
variable (β) in
theorem exists_inertia_sum_eq (hμ : μ ^ e = 1) :
    ∃ τ : v.ring.inertia Gal(ℂ/k), ∀ c c' : N, ↑c ∈ β.summable → ↑c' ∈ β.summable →
      rescale μ (β.χ c) = β.χ c' → τ.1 (π.toSpecialization c) = π.toSpecialization c' := by
  have root : (μ : ℂ) ^ e = 1 := congrArg Units.val hμ
  obtain ⟨τ, moves⟩ :=
    exists_inertia_apply_eq β.uniformizer (r := μ * β.s) (by simp [mul_pow, root])
  have isometry : ∀ a, v.abs (τ.1 a) = v.abs a := v.isPadic_abs.apply_map_eq v.isPadic_abs
    τ.1.toRingHom fun _ ↦ (v.ring.smul_mem_iff_of_mem_inertia τ.2).2
  let T := (v.symm.trans τ.1.toRingEquiv).trans v
  have continuous : Continuous T := (AddMonoidHomClass.isometry_of_norm T
    fun a ↦ by simpa [v.abs_apply, T] using isometry (v.symm a)).continuous
  have algebraic : μ.1 ∈ algebraicClosure ℚ ℂ :=
    IsIntegral.of_pow (NeZero.pos e) (by simp [root, isIntegral_one])
  refine ⟨τ, fun c c' mem mem' rotates ↦ ?_⟩
  obtain ⟨-, ⟨finite, unramified⟩, sum_eq⟩ := mem_summable.1 mem
  obtain ⟨-, -, sum_eq'⟩ := mem_summable.1 mem'
  have term (n : ℤ) :
      T (v ((β.series c).coeff n * β.s ^ n)) = v ((β.series c').coeff n * β.s ^ n) := by
    have fixed : τ.1 ((β.series c).coeff n) = (β.series c).coeff n := (unramified n).2 τ
    have value : π.toSpecialization (μ ^ n * (β.χ c).coeff n) =
        μ ^ n * π.toSpecialization ((β.χ c).coeff n) :=
      π.isAlgHomOn.map_smul (⟨_, zpow_mem algebraic n⟩ : AlgebraicNumber) (finite n)
    have rotated : (β.series c').coeff n = μ ^ n * (β.series c).coeff n := by
      simp [← rotates, value, mul_div_assoc]
    simp [T, rotated, fixed, moves, mul_zpow, mul_left_comm, mul_assoc, -coeff_series]
  have sums := (summable_norm_term (β := β) unramified).of_norm.hasSum.map T continuous
  rw [← sum_eq, ← sum_eq']
  exact v.eq_symm_apply.2 (sums.tsum_eq.symm.trans (tsum_congr term))
variable [FiniteDimensional (adjoin ℚ (range t)) N]
theorem exists_forall_mem_summable {H : Subgroup Gal(N/adjoin ℚ (range t))} {R : Subring N}
    [IsInvariantSubring H R] (finite : ∀ c : R, ↑c ∈ π.ring)
    (free : ∀ (P : Ideal R) [P.IsPrime], ∀ g ∈ P.inertia H, ∀ c : R, g • c = c)
    (invariants : ∀ c : R, (∀ g : H, g • c = c) → ↑c ∈ β.summable) :
    ∃ β' : PadicBranch v e π k b N, ∀ c : R, ↑c ∈ β'.summable := by
  simp only [mem_summable, imp_and, forall_and] at invariants
  obtain ⟨-, ⟨defined₀, unramified₀⟩, sum_eq⟩ := invariants
  have defined (c : R) : R.subtype c ∈ β.series.domain :=
    mem_coeffSubring_of_free (χ := β.χ.comp R.subtype) defined₀ free c
  let f : R →+* ℂ⸨X⸩ := β.series.toRingHom.comp (.codRestrict _ _ defined)
  have unramified (c : R) : f c ∈ β.sum.domain :=
    mem_coeffSubring_inertiaIntegers_of_free unramified₀ free c
  let value : R →+* ℂ :=
    π.toSpecialization.toRingHom.comp (((algebraMap N ℂ).comp R.subtype).codRestrict _ finite)
  obtain ⟨γ, moves : ∀ c : R, π.toSpecialization c = β.sum (f (γ • c))⟩ :=
    RingHom.exists_eq_comp_smul_of_finite (f := β.sum.toRingHom.comp (.codRestrict _ _ unramified))
      (f' := value) fun c fixed ↦ (sum_eq c fixed).symm
  exact ⟨{ β with χ := _, isPuiseuxBranch := β.isPuiseuxBranch.comp γ.1.toAlgHom }, fun c ↦
    mem_summable.2 ⟨finite c, ⟨defined (γ • c), unramified (γ • c)⟩, (moves c).symm⟩⟩
include β in
theorem exists_isRingOfGerms [IsGalois (adjoin ℚ (range t)) N]
    (independent : AlgebraicIndependent ℚ t) :
    ∃ β' : PadicBranch v e π k b N, ∃ C ≤ β'.summable, range t ⊆ C.unitsOrZero ∧
      IsRingOfGerms v.ring π.toSpecialization N C := by
  let E (H : Subgroup Gal(N/adjoin ℚ (range t))) := lift (fixedField H)
  let Sums (H) := ∃ β' : PadicBranch v e π k b N,
    ∀ z ∈ E H, z ∈ integralOver ℤ (range t) → z ∈ β'.summable
  have whole : Sums ⊤ := by
    refine ⟨β, fun z mem integral ↦ ?_⟩
    have rational : z ∈ adjoin ℚ (range t) := by
      simpa [E, IsGalois.fixedField_top, mem_bot] using mem
    obtain ⟨F, rfl⟩ := independent.exists_aeval_eq_of_isIntegral integral rational
    exact eval₂_mem (by simp) (coord_mem_unitsOrZero · |>.1)
  obtain ⟨H, ⟨β', sums⟩, minimal : ∀ ⦃H'⦄, Sums H' → H' ≤ H → H ≤ H'⟩ :=
    exists_minimal_of_wellFoundedLT Sums ⟨⊤, whole⟩
  obtain ⟨C, both, base : range t ⊆ C, unit : ∀ c ∈ C, c⁻¹ ∈ β'.summable → c ∈ C.unitsOrZero,
      normal : ∀ z ∈ E H, z ∈ integralOver ℤ (C : Set ℂ) → z ∈ C⟩ :=
    exists_subring_mem_unitsOrZero (E := (E H).toSubfield)
      (range_subset_iff.2 (generator_mem_intermediateField _)) sums
  obtain ⟨le : C ≤ β'.summable, fixed : (C : Set ℂ) ⊆ E H⟩ := le_inf_iff.1 both
  have closed {Φ : Set ℂ} (cover : IsUnramified C Φ) (inside : Φ ⊆ N) : Φ ⊆ C := by
    obtain ⟨H', H'_le, fixes : Φ ⊆ E H', R, _, mem_iff, free⟩ :=
      cover.exists_isInvariantSubring inside fixed
    have integral (c : R) : ↑c ∈ integralOver ℤ (C : Set ℂ) := ((mem_iff c).1 c.2).2
    have finite (c : R) : ↑c ∈ π.ring := integralOver_subset (fun _ hz ↦ (le hz).1) (integral c)
    have invariants (c : R) (invariant : ∀ g : H, g • c = c) : ↑c ∈ β'.summable :=
      have mem : (c : ℂ) ∈ E H := ⟨c, fun g ↦ (have eqStep1 := invariant g; congr(($eqStep1))), rfl⟩
      le (normal _ mem (integral c))
    obtain ⟨β'', sums' : ∀ c : R, (c : ℂ) ∈ β''.summable⟩ :=
      β'.exists_forall_mem_summable finite free invariants
    have smaller : Sums H' := by
      refine ⟨β'', forall_mem_image.2 fun c invariant over_t ↦ ?_⟩
      have mem : c ∈ R :=
        (mem_iff c).2 ⟨invariant, integralOver_le (base.trans subset_integralOver) over_t⟩
      exact sums' ⟨c, mem⟩
    obtain rfl : H' = H := H'_le.antisymm (minimal smaller H'_le)
    exact fun z hz ↦ normal z (fixes hz) (cover.subset hz)
  have units {c} (hc : c ∈ C.unitsOrZero) : c ∈ β'.summable.unitsOrZero := ⟨le hc.1, le hc.2⟩
  have coords : range t ⊆ C.unitsOrZero :=
    range_subset_iff.2 fun i ↦ unit _ (base ⟨i, rfl⟩) (coord_mem_unitsOrZero i).2
  have fractions : adjoin ℚ (C : Set ℂ) ≤ (E H).restrictScalars ℚ := adjoin_le_iff.2 fixed
  exact ⟨β', C, le, coords,
    { mem_of_mem_integralOver rational := normal _ (fractions rational)
      subset_of_isUnramified := closed, add_mem hc hc' large :=
        unit _ (add_mem hc.1 hc'.1) (inv_add_mem_summable (units hc) (units hc') large)
      natCast_mem prime := unit _ (natCast_mem ..) (inv_natCast_mem_summable prime) }⟩
end PadicBranch
end Ramification
end
end
