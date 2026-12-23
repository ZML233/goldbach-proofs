import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M018
import Conjectures.Erdos.MerelAllDimensions.M041
import Conjectures.Erdos.MerelAllDimensions.M070

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.PositiveForm.WeaklyReduced
section
namespace Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {C C' : ℝ}
  {σ : GrowthScale} {s : ℕ}
theorem PosSemidef.dotProduct_mulVec_sum_smul_le (hQ : Q.PosSemidef) {v : κ → ι → ℝ}
    {t : κ → ℝ} {b T : ℝ} (short : ∀ k, v k ⬝ᵥ Q *ᵥ v k ≤ b) (ht : ∀ k, |t k| ≤ T) :
    (∑ k, t k • v k) ⬝ᵥ Q *ᵥ ∑ k, t k • v k ≤ (Fintype.card κ * T) ^ 2 * b := by
  let G := (of v)ᵀᵀ * Q * (of v)ᵀ
  have gram : G.PosSemidef := hQ.conjTranspose_mul_mul_same _
  have entry_le : ∀ k l, |G k l| ≤ b :=
    gram.abs_apply_le fun k => (dotProduct_mulVec ..).ge.trans (short k)
  calc _ = t ⬝ᵥ G *ᵥ t := by
        simp only [G, dotProduct_transpose_mul_mul_mulVec, mulVec_transpose, vecMul_eq_sum]
        rfl
    _ ≤ _ := dotProduct_mulVec_self_le entry_le ht
def cell (Q : Matrix ι ι ℝ) (c : ℝ) : Set (ι → ℝ) :=
  {v | ∀ m : ι → ℤ, v ⬝ᵥ Q *ᵥ (↑) ∘ m ≤ c * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)}
theorem PosSemidef.abs_dotProduct_mulVec_le_mul_self (hQ : Q.PosSemidef) {r : ℝ} {p v}
    (long : 1 ≤ r * (p ⬝ᵥ Q *ᵥ p)) (hv : r * (v ⬝ᵥ Q *ᵥ v) ≤ C ^ 2) (hC : 0 ≤ C) :
    |v ⬝ᵥ Q *ᵥ p| ≤ C * (p ⬝ᵥ Q *ᵥ p) := by
  have nonneg (v) : 0 ≤ v ⬝ᵥ Q *ᵥ v := hQ.dotProduct_mulVec_nonneg v
  set M := p ⬝ᵥ Q *ᵥ p
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hC (nonneg _))
  calc _ ≤ v ⬝ᵥ Q *ᵥ v * M := hQ.dotProduct_mulVec_sq_le ..
    _ ≤ v ⬝ᵥ Q *ᵥ v * M * (r * M) := le_mul_of_one_le_right (mul_nonneg (nonneg _) (nonneg _)) long
    _ ≤ (C * M) ^ 2 := by linear_combination M ^ 2 * hv
theorem PosSemidef.mem_cell (hQ : Q.PosSemidef) {r : ℝ}
    (long : ∀ m : ι → ℤ, m ≠ 0 → 1 ≤ r * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)) {v}
    (hv : r * (v ⬝ᵥ Q *ᵥ v) ≤ C ^ 2) (hC : 0 ≤ C) : v ∈ Q.cell C := fun m => by
  obtain rfl | ne := eq_or_ne m 0
  · simp
  · exact le_of_abs_le (hQ.abs_dotProduct_mulVec_le_mul_self (long m ne) hv hC)
theorem mem_cell_gramCols {A : Matrix ι κ ℤ} {v} (mem : A.map (↑) *ᵥ v ∈ Q.cell C) :
    v ∈ (Q.gramCols A).cell C := fun m => by
  simpa only [gramCols, dotProduct_transpose_mul_mul_mulVec, intCast_comp_mulVec] using mem (A *ᵥ m)
structure IsWeaklyReduced (C : ℝ) (Q : Matrix ι ι ℝ) : Prop where
  posDef : Q.PosDef
  abs_le : ∀ (m : ι → ℤ) i, |(Q *ᵥ (↑) ∘ m) i| ≤ C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)
theorem PosDef.isWeaklyReduced_gramCols [DecidableEq ι] (hQ : Q.PosDef) {P : GL ι ℤ}
    (mem : ∀ j, (↑) ∘ P.1.col j ∈ Q.cell C) : (Q.gramCols P.1).IsWeaklyReduced C where
  posDef := hQ.gramCols P
  abs_le m j := by
    have unit : Pi.single j 1 ∈ (Q.gramCols P.1).cell C :=
      mem_cell_gramCols (by simpa using! mem j)
    have neg : (↑) ∘ (-m) = -((↑) ∘ m : ι → ℝ) := by simp [funext_iff]
    exact abs_le'.2 ⟨by simpa using unit m, by simpa [neg, mulVec_neg] using unit (-m)⟩
namespace IsWeaklyReduced
theorem mono (hQ : Q.IsWeaklyReduced C) (le : C ≤ C') : Q.IsWeaklyReduced C' where
  posDef := hQ.posDef
  abs_le m i := (hQ.abs_le m i).trans
    (mul_le_mul_of_nonneg_right le (hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _))
theorem one_le (hQ : Q.IsWeaklyReduced C) (i : ι) : 1 ≤ C := by
  classical
  have le : |Q i i| ≤ C * Q i i := by
    simpa [Function.comp_def, Pi.single_apply, mulVec, dotProduct] using hQ.abs_le (Pi.single i 1) i
  exact (le_mul_iff_one_le_left hQ.posDef.diag_pos).1 (le_of_abs_le le)
theorem gramCols [DecidableEq ι] (hQ : Q.IsWeaklyReduced C) {P : GL ι ℤ} {a : ℝ}
    (entry_le : ∀ i j, |(P.1 i j : ℝ)| ≤ a) :
    (Q.gramCols P.1).IsWeaklyReduced (Fintype.card ι * a * C) :=
  hQ.posDef.isWeaklyReduced_gramCols fun j m =>
    (le_of_abs_le (abs_dotProduct_le_card_mul (entry_le · j) (hQ.abs_le m))).trans_eq (by ring)
theorem submatrix (hQ : Q.IsWeaklyReduced C) (e : κ ≃ ι) : (Q.submatrix e e).IsWeaklyReduced C where
  posDef := hQ.posDef.submatrix e.injective
  abs_le m i := by
    simpa only [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct] using!
      hQ.abs_le (m ∘ e.symm) (e i)
theorem fromBlocks_zero (hQ : Q.IsWeaklyReduced C) (hR : R.IsWeaklyReduced C) :
    (fromBlocks Q 0 0 R).IsWeaklyReduced C := by
  refine ⟨hQ.posDef.fromBlocks_zero hR.posDef, fun m i => ?_⟩
  have one_le : 1 ≤ C := i.rec hQ.one_le hR.one_le
  simp only [fromBlocks_mulVec, dotProduct_block (_ ∘ m), zero_mulVec, add_zero, zero_add, mul_add]
  obtain i | i := i
  · exact le_add_of_le_of_nonneg (hQ.abs_le (m ∘ .inl) i)
      (mul_nonneg (by positivity) (hR.posDef.posSemidef.dotProduct_mulVec_nonneg _))
  · exact le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _))
      (hR.abs_le (m ∘ .inr) i)
theorem diagonal [DecidableEq ι] {d : ι → ℝ} (pos : ∀ i, 0 < d i) :
    (diagonal d).IsWeaklyReduced 1 := by
  refine ⟨.diagonal pos, fun m i => ?_⟩
  simp only [dotProduct, mulVec_diagonal, mul_left_comm _ (d _), ← sq, one_mul, abs_mul]
  calc |d i| * |(m i : ℝ)| ≤ d i * m i ^ 2 := by
        grw [abs_of_pos (pos i), Int.abs_cast_le_sq]
        exact (pos i).le
    _ ≤ ∑ j, d j * m j ^ 2 := by
        grw [← Finset.single_le_sum (fun j _ => by positivity [pos j]) (Finset.mem_univ i)]
variable [DecidableEq ι]
theorem transpose_mul_mul (hQ : Q.IsWeaklyReduced C) {r : ι → ℕ}
    (block : ∀ i j, r i ≠ r j → Q i j = 0)
    (gap : ∀ i j, r j < r i → Q i i * Q⁻¹ j j ≤ 1) {g : Matrix ι ι ℝ}
    (unipotent : ∀ i j, r i ≤ r j → g i j = (1 : Matrix ι ι ℝ) i j) {a : ℝ}
    (entry_le : ∀ i j, |g i j| ≤ a) : (gᵀ * Q * g).IsWeaklyReduced (Fintype.card ι * a * C) := by
  have posDef := hQ.posDef
  have det_eq : g.det = 1 :=
    (blockTriangular_one.det_congr (b := OrderDual.toDual ∘ r) unipotent).trans det_one
  refine ⟨posDef.conjTranspose_mul_mul_same
    (mulVec_injective_of_det_ne_zero (det_eq.trans_ne one_ne_zero)), fun m j => ?_⟩
  rw [dotProduct_transpose_mul_mul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  set v := g *ᵥ (↑) ∘ m
  set N := v ⬝ᵥ Q *ᵥ v
  have nonneg : 0 ≤ N := posDef.posSemidef.dotProduct_mulVec_nonneg v
  suffices entry : ∀ i, |(Q *ᵥ v) i| ≤ C * N from
    (abs_dotProduct_le_card_mul (entry_le · j) entry).trans_eq (by ring)
  have same (i) (zero : ∀ l, r l < r i → m l = 0) : v i = m i := calc
    ∑ l, g i l * m l = ∑ l, (1 : Matrix ι ι ℝ) i l * m l :=
      Finset.sum_congr rfl fun l _ => by
        obtain le | lt := le_or_gt (r i) (r l)
        · rw [unipotent i l le]
        · simp [zero l lt]
    _ = m i := by simp [Matrix.one_apply]
  intro i
  have one_le := hQ.one_le i
  by_cases! before : ∀ l, r l < r i → m l = 0
  ·
    let u (l) := if r l = r i then m l else 0
    set M := (↑) ∘ u ⬝ᵥ Q *ᵥ (↑) ∘ u
    have agree {j} (inside : r j = r i) : (Q *ᵥ v) j = (Q *ᵥ (↑) ∘ u) j := by
      refine Finset.sum_congr rfl fun l _ => show Q j l * v l = Q j l * u l from ?_
      by_cases eq : r l = r i
      · simp [u, eq, same l (by rwa [eq])]
      · simp [block j l (by omega)]
    have pairing : (↑) ∘ u ⬝ᵥ Q *ᵥ v = M :=
      Finset.sum_congr rfl fun l _ => by by_cases inside : r l = r i <;> simp [u, agree, inside]
    have schwarz : M ^ 2 ≤ M * N := by
      simpa only [pairing] using posDef.posSemidef.dotProduct_mulVec_sq_le ((↑) ∘ u) v
    have shorter : M ≤ N := by nlinarith
    grw [agree rfl, hQ.abs_le u i, ← shorter]
  ·
    obtain ⟨k, ⟨earlier, nonzero⟩, first⟩ := exists_minimalFor_of_wellFoundedLT _ r before
    have integer : v k = m k := same k fun l lt =>
      by_contra fun ne => lt.not_ge (first ⟨lt.trans earlier, ne⟩ lt.le)
    have long : 1 ≤ Q⁻¹ k k * N := by
      grw [← posDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec, integer, one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs nonzero
    have short : Q⁻¹ k k * Q i i ≤ C ^ 2 := by grw [mul_comm, gap i k earlier, ← one_le, one_pow]
    simpa using posDef.posSemidef.abs_dotProduct_mulVec_le_mul_self long (v := Pi.single i 1)
      (by simpa) (by positivity)
theorem eventually (hQ : Q.IsWeaklyReduced C) :
    ∀ᶠ Q' in nhds Q, Q'.PosDef → Q'.IsWeaklyReduced (4 * Fintype.card ι * C) := by
  have := hQ.posDef.isUnit.invertible
  have entries : ∀ᶠ Q' in nhds Q, ∀ i j, |(Q' * Q⁻¹) i j| ≤ 2 := by
    simp only [Filter.eventually_all]
    exact fun i j => (Continuous.tendsto (by fun_prop) Q).eventually_le_const
      (by simp [Matrix.one_apply, apply_ite abs, apply_ite (· < (2 : ℝ))])
  filter_upwards [entries, hQ.posDef.eventually_le_two_mul] with Q' entries le posDef
  refine ⟨posDef, fun m i => ?_⟩
  have one_le := hQ.one_le i
  set v : ι → ℝ := (↑) ∘ m
  calc |(Q' *ᵥ v) i| = |((Q' * Q⁻¹) *ᵥ Q *ᵥ v) i| := by simp
    _ ≤ Fintype.card ι * (2 * (C * (v ⬝ᵥ Q *ᵥ v))) :=
      abs_dotProduct_le_card_mul (entries i) (hQ.abs_le m)
    _ ≤ _ := by linear_combination 2 * Fintype.card ι * C * le v
omit [DecidableEq ι]
theorem norm_le_of_mem_cell {C : ℕ} (hQ : Q.IsWeaklyReduced C) {v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ Q.cell c) : ‖v‖ ≤ 2 * (2 * (Fintype.card ι * C) : ℕ) ^ Fintype.card ι * c := by
  obtain rfl | ne := eq_or_ne v 0
  · grw [norm_zero, ← hc, mul_zero]
  let u := ‖v‖⁻¹ • v
  obtain ⟨i, -⟩ := Function.ne_iff.1 ne
  have : Nonempty ι := ⟨i⟩
  have C_pos : 0 < C := mod_cast hQ.one_le i
  let N := 2 * (Fintype.card ι * C)
  obtain ⟨q, ⟨q_pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (N := N) u (by positivity)
  let m (i) := round (q * u i)
  let w : ι → ℝ := (q : ℝ) • u - (↑) ∘ m
  have w_lt : ‖w‖ < 1 :=
    (pi_norm_lt_iff one_pos).2 fun i => (abs_sub_round _).trans_lt one_half_lt_one
  have m_ne : ((↑) ∘ m : ι → ℝ) ≠ 0 := fun zero => by
    simp [w, u, zero, norm_smul, ne, Nat.ne_of_gt q_pos] at w_lt
  set M := (↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m
  have M_pos : 0 < M := hQ.posDef.dotProduct_mulVec_pos m_ne
  have error_le : |w ⬝ᵥ Q *ᵥ (↑) ∘ m| ≤ M / 2 :=
    calc _ ≤ Fintype.card ι * (1 / N * (C * M)) := abs_dotProduct_le_card_mul close (hQ.abs_le m)
      _ = M / 2 := by simp [N, field]
  refine le_of_mul_le_mul_right ?_ (half_pos M_pos)
  calc ‖v‖ * (M / 2) ≤ ‖v‖ * (M + w ⬝ᵥ Q *ᵥ (↑) ∘ m) := by
        grw [← neg_le_of_abs_le error_le, ← sub_eq_add_neg, sub_half]
    _ = q * (v ⬝ᵥ Q *ᵥ (↑) ∘ m) := by simp [w, u, M, field]
    _ ≤ N ^ Fintype.card ι * (c * M) := by grw [hv m, q_le, Nat.cast_pow]
    _ = _ := by ring
theorem norm_le_mul (hQ : Q.IsWeaklyReduced (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    {v} (hv : v ∈ Q.cell C) (hC : 0 ≤ C) : ‖v‖ ≤ σ (s + 4) * C :=
  (hQ.norm_le_of_mem_cell hC hv).trans (mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity)) hC)
theorem abs_le_of_adjoint (hQ : Q.IsWeaklyReduced (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (hR : R.IsWeaklyReduced C) {A : Matrix ι κ ℝ}
    {B : Matrix κ ι ℤ} (adjoint : Aᵀ * Q = R * B.map ((↑) : ℤ → ℝ)) {T : ℝ}
    (trace_le : trace (A * B.map ((↑) : ℤ → ℝ)) ≤ T) (i : ι) (j : κ) :
    |A i j| ≤ σ (s + 4) * C * T := by
  classical
  have one_le := hR.one_le j
  have transposed : (B.map (↑))ᵀ * R = Q * A := by
    simpa [hR.posDef.isHermitian.isSymm.eq, hQ.posDef.isHermitian.isSymm.eq]
      using! congr(($adjoint)ᵀ).symm
  have form_le (v) : B.map (↑) *ᵥ v ⬝ᵥ R *ᵥ B.map (↑) *ᵥ v ≤ T * (v ⬝ᵥ Q *ᵥ v) := by
    grw [hQ.posDef.form_mulVec_le_trace_mul hR.posDef.posSemidef transposed,
      trace_mul_comm, trace_le]
    exact hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _
  have nonneg : 0 ≤ T := nonneg_of_mul_nonneg_left
    ((hR.posDef.posSemidef.dotProduct_mulVec_nonneg _).trans (form_le (Pi.single i 1)))
    (by simpa using hQ.posDef.diag_pos)
  have cell : A.col j ∈ Q.cell (C * T) := fun m => by
    let v : ι → ℝ := (↑) ∘ m
    let w := B.map (↑) *ᵥ v
    calc A.col j ⬝ᵥ Q *ᵥ v = (R *ᵥ w) j := by
          rw [mulVec_mulVec, ← adjoint, ← mulVec_mulVec]
          rfl
      _ ≤ C * (w ⬝ᵥ R *ᵥ w) := by
          simpa only [intCast_comp_mulVec] using le_of_abs_le (hR.abs_le (B *ᵥ m) j)
      _ ≤ C * T * (v ⬝ᵥ Q *ᵥ v) := by grw [form_le v, mul_assoc]
  rw [mul_assoc]
  exact (norm_le_pi_norm _ i).trans (hQ.norm_le_mul card cell (by positivity))
end IsWeaklyReduced
end Matrix
end

-- Lib.LinearAlgebra.Denominator.Projector
section
noncomputable section
open Submodule
namespace Matrix
variable {ι κ R K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [Fintype ι] [DecidableEq ι] in
theorem map_intCast_nsmul_eq_smul {R : Type*} [Ring R] (k : ℕ) (A : Matrix ι ι ℤ) :
    (k • A).map ((↑) : ℤ → R) = (k : R) • A.map (↑) := by
  ext
  simp [-nsmul_eq_mul]
section Ring
variable [CommRing R] {G : Matrix ι ι R} {G' : Matrix κ κ R} {U : Submodule R (ι → R)}
  {U' : Submodule R (κ → R)} {a : ι → R}
theorem mulVec_mem_perp {A : Matrix κ ι R} {A' : Matrix ι κ R} (adjoint : G' * A = A'ᵀ * G)
    (maps : ∀ x ∈ U', A' *ᵥ x ∈ U) (ha : a ∈ G.perp U) : A *ᵥ a ∈ G'.perp U' :=
  mem_perp.2 fun x hx ↦ by
    rw [mulVec_mulVec, adjoint, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      mem_perp.1 ha _ (maps x hx)]
theorem mulVec_mem_perp_of_skew {A : Matrix ι ι R} {W} (skew : Aᵀ * G = -(G * A))
    (maps : ∀ x ∈ U, A *ᵥ x ∈ W) (ha : a ∈ G.perp W) : A *ᵥ a ∈ G.perp U :=
  mulVec_mem_perp (A' := -A) (by simp [skew]) (by simpa [neg_mulVec] using maps) ha
variable (G U) in
abbrev NondegenerateOn : Prop := Disjoint U (G.perp U)
end Ring
section Field
variable [Field K] {G : Matrix ι ι K} {G' : Matrix κ κ K} {U : Submodule K (ι → K)}
  {U' : Submodule K (κ → K)} {a x : ι → K} (L : Type)
variable [Field L] [Algebra K L]
theorem nondegenerateOn_piBaseChange_iff :
    (G.map (algebraMap K L)).NondegenerateOn (U.piBaseChange L) ↔ G.NondegenerateOn U := by
  simp only [NondegenerateOn, perp_piBaseChange, disjoint_iff_inf_le, ← piBaseChange_inf]
  rw [← piBaseChange_bot (K := K), piBaseChange_le_piBaseChange_iff]
alias ⟨_, NondegenerateOn.piBaseChange⟩ := nondegenerateOn_piBaseChange_iff
theorem NondegenerateOn.isCompl (hU : G.NondegenerateOn U) : IsCompl U (G.perp U) :=
  ⟨hU, codisjoint_iff.2 <| eq_top_of_disjoint _ _
    (le_self_add.trans (G.toBilin'.finrank_add_finrank_orthogonal' U).ge) hU⟩
variable (G U) in
open Classical in
protected def orthogonalProj : Matrix ι ι K :=
  if hU : G.NondegenerateOn U then (U.projection _ hU.isCompl).toMatrix' else 0
theorem orthogonalProj_eq_zero (hU : ¬ G.NondegenerateOn U) : G.orthogonalProj U = 0 :=
  dite_eq_right hU
theorem orthogonalProj_mem (x : ι → K) : G.orthogonalProj U *ᵥ x ∈ U := by
  rw [Matrix.orthogonalProj]
  split_ifs <;> simp
namespace NondegenerateOn
variable (hU : G.NondegenerateOn U)
include hU
theorem orthogonalProj_eq_iff : G.orthogonalProj U *ᵥ x = a ↔ a ∈ U ∧ x - a ∈ G.perp U := by
  have compl := hU.isCompl
  rw [Matrix.orthogonalProj, dite_eq_left hU, LinearMap.toMatrix'_mulVec]
  refine ⟨fun eq ↦ eq ▸ ⟨U.projection_apply_mem compl x, U.sub_projection_mem compl x⟩,
    fun ⟨mem, perp⟩ ↦ ?_⟩
  simpa [sub_eq_zero, U.projection_apply_of_mem_left compl mem] using
    U.projection_apply_of_mem_right compl perp
theorem sub_orthogonalProj_mem (x : ι → K) :
    x - G.orthogonalProj U *ᵥ x ∈ G.perp U := (hU.orthogonalProj_eq_iff.1 rfl).2
theorem orthogonalProj_eq_self_iff : G.orthogonalProj U *ᵥ x = x ↔ x ∈ U := by
    simp [hU.orthogonalProj_eq_iff]
theorem mulVec_mem_of_commute {A} (commute : Commute A (G.orthogonalProj U)) (hx : x ∈ U) :
    A *ᵥ x ∈ U := by
  rw [← hU.orthogonalProj_eq_self_iff.2 hx, mulVec_mulVec, commute, ← mulVec_mulVec]
  exact orthogonalProj_mem _
theorem orthogonalProj_eq_zero_iff : G.orthogonalProj U *ᵥ x = 0 ↔ x ∈ G.perp U := by
    simp [hU.orthogonalProj_eq_iff]
theorem range_orthogonalProj : (G.orthogonalProj U).mulVecLin.range = U :=
  le_antisymm (Set.forall_mem_range.2 orthogonalProj_mem) fun x hx ↦
    ⟨x, hU.orthogonalProj_eq_self_iff.2 hx⟩
theorem dotProduct_orthogonalProj (ha : a ∈ U) (x : ι → K) :
    a ⬝ᵥ G *ᵥ G.orthogonalProj U *ᵥ x = a ⬝ᵥ G *ᵥ x := by
  rw [eq_comm, ← sub_eq_zero, ← dotProduct_sub, ← mulVec_sub,
    mem_perp.1 (hU.sub_orthogonalProj_mem x) a ha]
variable {B : Matrix ι κ K} (injective : Function.Injective B.mulVec)
    (range_eq : B.mulVecLin.range = U)
include injective range_eq
theorem det_gram_ne_zero : (Bᵀ * G * B).det ≠ 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨c, ne, zero⟩
  subst range_eq
  have image : B *ᵥ c = 0 := hU.le_bot ⟨⟨c, rfl⟩, mem_perp_range.2 (by rwa [mulVec_mulVec])⟩
  exact ne (injective (by rw [image, mulVec_zero]))
theorem orthogonalProj_eq_mul_inv_gram_mul :
    G.orthogonalProj U = B * ((Bᵀ * G * B)⁻¹ * (Bᵀ * G)) := by
  refine ext_iff_mulVec.2 fun x ↦ hU.orthogonalProj_eq_iff.2 ⟨range_eq.le ⟨_, mulVec_mulVec ..⟩, ?_⟩
  rw [← range_eq, mem_perp_range, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (hU.det_gram_ne_zero injective range_eq).isUnit, sub_self]
end NondegenerateOn
variable (G U) in
theorem isIdempotentElem_orthogonalProj : IsIdempotentElem (G.orthogonalProj U) := by
  by_cases hU : G.NondegenerateOn U
  · exact ext_iff_mulVec.2 fun x ↦ by
      simpa using hU.orthogonalProj_eq_self_iff.2 (orthogonalProj_mem x)
  · exact orthogonalProj_eq_zero hU ▸ .zero
theorem transpose_orthogonalProj_mul (symm : Gᵀ = G ∨ Gᵀ = -G) :
    (G.orthogonalProj U)ᵀ * G = G * G.orthogonalProj U := by
  obtain hU | hU := em' (G.NondegenerateOn U)
  · simp [orthogonalProj_eq_zero hU]
  set π := G.orthogonalProj U
  have left : πᵀ * G * π = πᵀ * G := toBilin'.injective <| LinearMap.ext₂ fun x y ↦ by
    simpa [toBilin'_apply', dotProduct_mulVec x, vecMul_transpose, ← mulVec_mulVec] using
      hU.dotProduct_orthogonalProj (orthogonalProj_mem x) y
  have right : πᵀ * Gᵀ * π = Gᵀ * π := by simpa [mul_assoc] using congrArg transpose left
  obtain symm | symm := symm <;> simpa [symm, left] using right
theorem mul_orthogonalProj_comm (iff : G'.NondegenerateOn U' ↔ G.NondegenerateOn U)
    {A : Matrix κ ι K} (maps : ∀ x ∈ U, A *ᵥ x ∈ U')
    (maps' : ∀ x ∈ G.perp U, A *ᵥ x ∈ G'.perp U') :
    A * G.orthogonalProj U = G'.orthogonalProj U' * A := by
  by_cases hU : G.NondegenerateOn U
  · refine ext_iff_mulVec.2 fun x ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_comm, (iff.2 hU).orthogonalProj_eq_iff, ← mulVec_sub]
    exact ⟨maps _ (orthogonalProj_mem x), maps' _ (hU.sub_orthogonalProj_mem x)⟩
  ·
    simp [orthogonalProj_eq_zero, hU, iff]
theorem commute_orthogonalProj_of_skew {A : Matrix ι ι K} (skew : Aᵀ * G = -(G * A))
    (maps : ∀ x ∈ U, A *ᵥ x ∈ U) : Commute A (G.orthogonalProj U) :=
  mul_orthogonalProj_comm .rfl maps fun _ ↦ mulVec_mem_perp_of_skew skew maps
theorem semiconjBy_orthogonalProj {G' U'} {g : GL ι K} {c : K} (ne : c ≠ 0)
    (similitude : g.1ᵀ * G' * g.1 = c • G) (image : U.map g.1.mulVecLin = U') :
    SemiconjBy g.1 (G.orthogonalProj U) (G'.orthogonalProj U') := by
  subst image
  have perp {x} : g.1 *ᵥ x ∈ G'.perp (U.map g.1.mulVecLin) ↔ x ∈ G.perp U := by
    simp [mem_perp, ← dotProduct_transpose_mul_mul_mulVec, similitude, smul_mulVec, ne,
      -mulVec_mulVec]
  refine mul_orthogonalProj_comm ?_ (fun _ ↦ mem_map_of_mem) fun _ ↦ perp.2
  simp [disjoint_def, perp, (mulVec_injective_of_isUnit g.isUnit).eq_iff' (mulVec_zero _)]
variable (G U) in
theorem map_orthogonalProj : (G.orthogonalProj U).map (algebraMap K L) =
    (G.map (algebraMap K L)).orthogonalProj (U.piBaseChange L) := by
  by_cases hU : G.NondegenerateOn U
  ·
    refine ext_iff_mulVec.2 fun x ↦ .symm ?_
    rw [(hU.piBaseChange L).orthogonalProj_eq_iff, perp_piBaseChange]
    simp only [mem_piBaseChange_iff_forall_comp_mem, map_comp_sub, comp_map_mulVec]
    exact ⟨fun φ ↦ orthogonalProj_mem (φ ∘ x), fun φ ↦ hU.sub_orthogonalProj_mem (φ ∘ x)⟩
  ·
    simp [orthogonalProj_eq_zero, hU, nondegenerateOn_piBaseChange_iff]
end Field
variable {U V : Submodule ℚ (ι → ℚ)} {σ : GrowthScale} {s : ℕ}
omit [DecidableEq ι] [DecidableEq κ] in
theorem map_num_eq_smul [DivisionRing K] [CharZero K] (A : Matrix ι κ ℚ) :
    A.num.map (↑) = (A.den : K) • A.map ((↑) : ℚ → K) :=
  (map_num_eq_den_smul_map (Rat.castHom K) A).trans (Nat.cast_smul_eq_nsmul ..).symm
omit [DecidableEq ι] [DecidableEq κ] in
theorem mulVecLin_map_num (A : Matrix ι κ ℚ) :
    (A.num.map (↑)).mulVecLin = (A.den : ℚ) • A.mulVecLin :=
  LinearMap.ext fun _ ↦ by simp [map_num_eq_smul]
omit [DecidableEq ι] [DecidableEq κ] in
theorem den_le_and_natAbs_num_le {X : Matrix ι κ ℚ} {A : Matrix ι κ ℤ} {d : ℤ} (ne : d ≠ 0)
    (multiple : A.map (↑) = (d : ℚ) • X) :
    X.den ≤ d.natAbs ∧ ∀ i j, (X.num i j).natAbs ≤ (A i j).natAbs := by
  obtain ⟨k, rfl⟩ : (X.den : ℤ) ∣ d := by
    refine Int.natCast_dvd.2 (den_dvd_iff_exists_map_intCast_eq_smul.2 ⟨d.sign • A, ?_⟩)
    rw [Matrix.map_smul _ _ (by simp), multiple, ← smul_assoc]
    simp [← Int.cast_mul]
  obtain rfl : A = k • X.num := map_injective (Int.cast_injective (α := ℚ)) <| by
    simp [Matrix.map_smul, multiple, map_num_eq_smul, ← smul_assoc, mul_comm]
  have pos : 0 < k.natAbs := Int.natAbs_pos.2 (right_ne_zero_of_mul ne)
  simp [Int.natAbs_mul, Nat.le_mul_of_pos_right _ pos, Nat.le_mul_of_pos_left _ pos]
theorem den_eq_of_semiconjBy {S : Type} [CommRing R] [CommRing S] {f : R →+* S} {φ : ℚ →+* S}
    (integer : ∀ q r, φ q = f r → ∃ m : ℤ, q = m) {A A' : Matrix ι ι ℚ} {g : GL ι R}
    (conj : SemiconjBy (g.map f).1 (A.map φ) (A'.map φ)) : A'.den = A.den := by
  suffices dvd : ∀ {A A' : Matrix ι ι ℚ} {g : GL ι R},
      SemiconjBy (g.map f).1 (A.map φ) (A'.map φ) → A'.den ∣ A.den from
    (dvd conj).antisymm (dvd (g := g⁻¹) conj.units_inv_symm_left)
  intro A A' g conj
  have integral : (A.den • A').map φ = (g.1 * A.num.map Int.cast * g⁻¹.1).map f := by
    rw [Matrix.map_smul _ _ (map_nsmul φ _), ← (Units.mul_inv_eq_iff_eq_mul _).2 conj.eq]
    simp [map_num_eq_den_smul_map φ, Function.comp_def, ← map_inv, -nsmul_eq_mul, -coe_units_inv]
  refine den_dvd_iff.2 fun i j ↦ Rat.den_dvd_iff_exists_intCast_eq.2 ?_
  simpa [eq_comm] using integer _ _ (congrFun₂ integral i j)
theorem den_orthogonalProj_eq {G G' : Matrix ι ι ℚ} {g : GL ι ℤ}
    (isometry : (g.1.map (↑))ᵀ * G' * g.1.map (↑) = G)
    (image : U.map (g.1.map (↑)).mulVecLin = V) :
    (G'.orthogonalProj V).den = (G.orthogonalProj U).den :=
  den_eq_of_semiconjBy (f := Int.castRingHom ℚ) (φ := .id ℚ) (fun _ m eq ↦ ⟨m, eq⟩)
    (semiconjBy_orthogonalProj one_ne_zero (isometry.trans (one_smul ..).symm) image)
theorem NondegenerateOn.range_num_orthogonalProj {G : Matrix ι ι ℚ} (hU : G.NondegenerateOn U) :
    ((G.orthogonalProj U).num.map (↑)).mulVecLin.range = U := by
  rw [mulVecLin_map_num, LinearMap.range_smul _ _ (mod_cast den_ne_zero _), hU.range_orthogonalProj]
section Small
variable {G' : Matrix ι ι ℚ} {G : Matrix ι ι ℤ} (integral : G.map (↑) = G')
  (card : Fintype.card ι ≤ σ.dim s) (spanned : U.SpanSizeLE (σ s))
  (small : ∀ i j, (G i j).natAbs ≤ σ s)
include integral card spanned small
theorem NondegenerateOn.exists_small_mul_eq_smul_orthogonalProj (hU : G'.NondegenerateOn U) :
    ∃ r ≤ Fintype.card ι, ∃ (B : Matrix ι (Fin r) ℤ) (H : Matrix (Fin r) ι ℤ) (d : ℤ), d ≠ 0 ∧
      (H * B).map (↑) = (d : ℚ) • (1 : Matrix _ _ ℚ) ∧
      (B * H).map (↑) = (d : ℚ) • G'.orthogonalProj U ∧ d.natAbs ≤ σ (s + 6) ∧
        (∀ i k, (B i k).natAbs ≤ σ s) ∧ ∀ k i, (H k i).natAbs ≤ σ (s + 8) := by
  subst integral
  obtain ⟨r, r_le, B, B_le, range_eq, injective⟩ := spanned.exists_matrix_range_mulVecLin_eq
  have r_small := r_le.trans card
  obtain ⟨M, M_eq⟩ : ∃ M, M = Bᵀ * G * B := ⟨_, rfl⟩
  have gram : (B.map ((↑) : ℤ → ℚ))ᵀ * G.map ((↑) : ℤ → ℚ) * B.map ((↑) : ℤ → ℚ) = M.map (↑) := by
    simp [M_eq, map_mul_intCast, transpose_map]
  have det_ne : M.det ≠ 0 := by
    simpa [gram, ← Int.cast_det] using hU.det_gram_ne_zero injective range_eq
  have M_le (k l) : (M k l).natAbs ≤ σ (s + 4) := M_eq ▸ by (focus open Size in ((with_reducible apply natAbs_le_iff_norm_le.2); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply norm_sum_le_size); (try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
  have adjugate_le (k l) : (M.adjugate k l).natAbs ≤ σ (s + 6) :=
    σ.natAbs_adjugate_le (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) M_le k l
  refine ⟨r, r_le, B, M.adjugate * (Bᵀ * G), M.det, det_ne, ?_, ?_,
    σ.natAbs_det_le (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) M_le, B_le, by (focus open Size in ((with_reducible intro _); (with_reducible intro _); (with_reducible apply natAbs_le_iff_norm_le.2); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_sum_le_size); (try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg); (with_reducible apply norm_nonneg)))⟩
  ·
    simp [Matrix.mul_assoc M.adjugate, ← M_eq, adjugate_mul, smul_one_eq_diagonal, -zsmul_eq_mul]
  ·
    simp [hU.orthogonalProj_eq_mul_inv_gram_mul injective range_eq, gram, inv_map_intCast, det_ne,
      map_mul_intCast, transpose_map]
theorem den_orthogonalProj_le_of_spanSizeLE :
    letI π := G'.orthogonalProj U
    π.den ≤ σ (s + 6) ∧ ∀ i j, (π.num i j).natAbs ≤ σ (s + 10) := by
  obtain hU | hU := em' (G'.NondegenerateOn U)
  · simp [orthogonalProj_eq_zero hU, σ.one_le]
  obtain ⟨r, r_le, B, H, d, ne, -, multiple, d_le, B_le, H_le⟩ :=
    hU.exists_small_mul_eq_smul_orthogonalProj integral card spanned small
  obtain ⟨den_le, num_le⟩ := den_le_and_natAbs_num_le ne multiple
  exact ⟨den_le.trans d_le, fun i j ↦ (num_le i j).trans (by (focus have := (r_le.trans card); open Size in ((try unfold smallPolysOver at *); (with_reducible apply natAbs_le_iff_norm_le.2); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg))))⟩
end Small
variable {G : Matrix ι ι ℚ} {Q : Matrix ι ι ℝ}
structure SharesOrthogonalComplement (G : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ)
    (U : Submodule ℚ (ι → ℚ)) : Prop where
  posDef : Q.PosDef
  perp_le : (G.map (↑)).perp U.realSpan ≤ Q.perp U.realSpan
theorem PosDef.nondegenerateOn (hQ : Q.PosDef) (W : Submodule ℝ (ι → ℝ)) : Q.NondegenerateOn W :=
  disjoint_def.2 fun x hx perp ↦ hQ.eq_zero_of_dotProduct_mulVec_self_eq_zero (mem_perp.1 perp x hx)
theorem PosDef.sharesOrthogonalComplement (hQ : Q.PosDef) {C : Matrix ι ι ℝ}
    (eq : Q = Cᵀ * G.map (↑))
    (stable : ∀ x ∈ U.realSpan, C *ᵥ x ∈ U.realSpan) : G.SharesOrthogonalComplement Q U :=
  ⟨hQ, fun _ perp ↦ by simpa using mulVec_mem_perp (A := 1) (by simpa) stable perp⟩
namespace SharesOrthogonalComplement
variable (hU : G.SharesOrthogonalComplement Q U)
include hU
theorem nondegenerateOn : G.NondegenerateOn U :=
  (nondegenerateOn_piBaseChange_iff ℝ).1 ((hU.posDef.nondegenerateOn _).mono_right hU.perp_le)
theorem map_orthogonalProj : (G.orthogonalProj U).map (↑) = Q.orthogonalProj U.realSpan := by
  have regular := hU.nondegenerateOn.piBaseChange ℝ
  refine (G.map_orthogonalProj U ℝ).trans (ext_iff_mulVec.2 fun x ↦ .symm ?_)
  exact (hU.posDef.nondegenerateOn _).orthogonalProj_eq_iff.2
    ⟨orthogonalProj_mem x, hU.perp_le (regular.sub_orthogonalProj_mem x)⟩
theorem transpose_orthogonalProj_mul :
    ((G.orthogonalProj U).map (↑))ᵀ * Q = Q * (G.orthogonalProj U).map (↑) :=
  hU.map_orthogonalProj ▸ Matrix.transpose_orthogonalProj_mul (.inl hU.posDef.isHermitian)
theorem form_orthogonalProj_le (v : ι → ℝ) :
    (G.orthogonalProj U).map (↑) *ᵥ v ⬝ᵥ Q *ᵥ (G.orthogonalProj U).map (↑) *ᵥ v ≤ v ⬝ᵥ Q *ᵥ v := by
  have regular := hU.posDef.nondegenerateOn U.realSpan
  have symm := hU.posDef.isHermitian.isSymm
  have rest := hU.posDef.posSemidef.dotProduct_mulVec_nonneg (v - Q.orthogonalProj U.realSpan *ᵥ v)
  rw [star_trivial, symm.sub_dotProduct_mulVec_sub, symm.dotProduct_mulVec_comm] at rest
  rw [hU.map_orthogonalProj]
  linarith [regular.dotProduct_orthogonalProj (Q.orthogonalProj_mem v) v]
theorem form_num_le (v : ι → ℝ) :
    (G.orthogonalProj U).num.map (↑) *ᵥ v ⬝ᵥ Q *ᵥ (G.orthogonalProj U).num.map (↑) *ᵥ v ≤
    (G.orthogonalProj U).den ^ 2 * (v ⬝ᵥ Q *ᵥ v) := by
  grw [← hU.form_orthogonalProj_le v]
  simp [map_num_eq_smul, smul_mulVec, mulVec_smul, sq, mul_assoc]
theorem spanSizeLE_of_den_orthogonalProj_le (card : Fintype.card ι ≤ σ.dim s)
    (reduced : Q.IsWeaklyReduced (σ s))
    (den : (G.orthogonalProj U).den ≤ σ s) : U.SpanSizeLE (σ (s + 10)) := by
  set e := (G.orthogonalProj U).num
  have adjoint : (e.map (↑))ᵀ * Q = Q * e.map (↑) := by
    simp [e, map_num_eq_smul, hU.transpose_orthogonalProj_mul]
  have idem := Q.isIdempotentElem_orthogonalProj U.realSpan
  have trace_le : trace (R := ℝ) (e.map (↑) * e.map (↑)) ≤
      (G.orthogonalProj U).den ^ 2 * Fintype.card ι := by
    grw [map_num_eq_smul, hU.map_orthogonalProj, smul_mul_smul, idem.eq, trace_smul,
      idem.trace_eq_rank, smul_eq_mul, ← sq, rank_le_card_width]
  have entry (j i) : (e i j).natAbs ≤ σ (s + 10) := Int.natAbs_le_iff_abs_cast_le.2 <|
    (reduced.abs_le_of_adjoint card reduced adjoint trace_le i j).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity))
  rw [← hU.nondegenerateOn.range_num_orthogonalProj, range_mulVecLin]
  exact IsSpannedBy.span (Set.forall_mem_range.2 fun j ↦ ⟨e.col j, rfl, entry j⟩)
theorem mulVec_mem_of_isometry {Q'} (hU' : G.SharesOrthogonalComplement Q' U) {g : GL ι ℤ}
    (isometry : Q'.gramCols g.1 = Q)
    (level : g.1.map ((↑) : ℤ → ZMod (3 * (G.orthogonalProj U).den ^ 2)) = 1) {x}
    (hx : x ∈ U.complexSpan) : g.1.map (↑) *ᵥ x ∈ U.complexSpan := by
  have regular := hU.nondegenerateOn
  set π := G.orthogonalProj U
  let ρ := 1 - 2 • π
  have square : ρ * ρ = 1 := by
    simp only [ρ, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      (G.isIdempotentElem_orthogonalProj U).eq, π]
    module
  have reflects {Q} (hU : G.SharesOrthogonalComplement Q U) :
      (ρ.map (↑))ᵀ * Q * ρ.map (↑) = Q := by
    have adjoint : (ρ.map (↑))ᵀ * Q = Q * ρ.map (↑) := by
      simp [ρ, π, Matrix.map_sub, Matrix.map_add, two_smul, sub_mul, mul_sub, add_mul, mul_add,
        hU.transpose_orthogonalProj_mul]
    simp [adjoint, mul_assoc, ← map_mul_ratCast, square]
  have den : ρ.den ∣ π.den := den_dvd_iff_exists_map_intCast_eq_smul.2 ⟨π.den • 1 - 2 • π.num, by
    simp [ρ, Matrix.map_sub, map_intCast_nsmul_eq_smul, map_num_eq_smul, smul_sub, two_smul,
      Matrix.map_add, -nsmul_eq_mul, -nsmul_one]⟩
  obtain ⟨B, B_eq⟩ := exists_mul_mul_eq_add_smul den den level
  let h := 1 + 3 • B
  have h_eq (K : Type) [Field K] [CharZero K] :
      h.map ((↑) : ℤ → K) = ρ.map (↑) * g.1.map (↑) * ρ.map (↑) := by
    simp [h, B_eq, square, map_one_add_nsmul, -nsmul_eq_mul]
  have isometry' := calc Q'.gramCols h
    _ = (ρ.map (↑))ᵀ * gramCols ((ρ.map (↑))ᵀ * Q' * ρ.map (↑)) g.1 * ρ.map (↑) := by
      simp only [gramCols, h_eq, transpose_mul, mul_assoc]
    _ = Q := by rw [reflects hU', isometry, reflects hU]
  obtain ⟨T, product⟩ : ∃ T, g.1 * T = h := ⟨_, g.mul_inv_cancel_left h⟩
  have congruent : T.map ((↑) : ℤ → ZMod 3) = 1 := by
    obtain ⟨A, g_eq⟩ := map_zmod_eq_one_iff.1 level
    simpa [g_eq, h, map_mul_intCast, map_one_add_nsmul, CharP.ofNat_eq_zero, -nsmul_eq_mul] using
      congr(($product).map ((↑) : ℤ → ZMod 3))
  have T_one : T = 1 := hU.posDef.eq_one_of_isometry_of_map_eq_one le_rfl congruent <| by
    rw [← isometry, ← gramCols_mul, product, isometry', isometry]
  have commute : π * g.1.map (↑) = g.1.map (↑) * π := by
    have reflected : g.1.map (↑) * ρ = ρ * g.1.map (↑) := by
      simpa [← product, T_one, mul_assoc, square] using (have eqStep1 := h_eq ℚ; congr(($eqStep1) * ρ))
    simpa [ρ, mul_sub, sub_mul, -nsmul_eq_mul, eq_comm] using reflected
  rw [← map_intCast_map_ratCast]
  exact map_mulVec_mem_piBaseChange (fun _ ↦ regular.mulVec_mem_of_commute commute.symm) hx
end SharesOrthogonalComplement
end Matrix
end
end

-- Lib.LinearAlgebra.Denominator.TraceProjection
section
open Submodule
open scoped Kronecker
namespace Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [CommRing K] {S : Set (Matrix ι ι ℤ)}
  {x y : Matrix ι ι ℤ} {R : Subring (Matrix ι ι ℤ)} {N : ℕ} {σ : GrowthScale} {s : ℕ}
omit [DecidableEq ι] in
theorem trace_mul_eq_of_mem_span {c : ℤ} (eq : ∀ w ∈ S, (y * w).trace = c * (x * w).trace)
    {w : Matrix ι ι K} (hw : w ∈ spanOver ℤ K S) :
    (y.map (↑) * w : Matrix ι ι K).trace = c * (x.map (↑) * w : Matrix ι ι K).trace := by
  let form (x : Matrix ι ι ℤ) := traceLinearMap ι K K ∘ₗ .mulLeft K (x.map (↑))
  refine LinearMap.eqOn_span' (f := form y) (g := (c : K) • form x)
    (Set.forall_mem_image.2 fun w hw ↦ ?_) hw
  simpa [form, trace, Matrix.mul_apply] using congrArg (Int.cast (R := K)) (eq w hw)
variable (R N) in
structure HasTraceDenominator : Prop where
  pos : 0 < N
  exists_projection : ∀ x, ∃ y ∈ R, ∀ w ∈ R, (y * w).trace = N * (x * w).trace
theorem HasTraceDenominator.eq_of_trace_mul_eq (den : HasTraceDenominator R N) [IsDomain K]
    [CharZero K] {u v : Matrix ι ι K} (hu : u ∈ spanOver ℤ K R) (hv : v ∈ spanOver ℤ K R)
    (eq : ∀ w ∈ R, (u * w.map (↑) : Matrix ι ι K).trace = (v * w.map (↑) : Matrix ι ι K).trace) :
    u = v := by
  ext i j
  obtain ⟨e, mem, projection⟩ := den.exists_projection (single j i 1)
  have entries := eq e mem
  rw [trace_mul_comm u, trace_mul_comm v, trace_mul_eq_of_mem_span projection hu,
    trace_mul_eq_of_mem_span projection hv] at entries
  simpa [den.pos.ne', ← Int.coe_castRingHom, map_single, trace_single_mul] using entries
variable (K) in
theorem mem_centralizer_iff_forall_mem_adjoin [CharZero K] : x ∈ Subring.centralizer S ↔
    ∀ v ∈ Algebra.adjoin K ((·.map Int.cast) '' S), Commute v (x.map (↑) : Matrix ι ι K) := by
  let cast := (Int.castRingHom K).mapMatrix (m := ι)
  constructor
  · refine fun hx v hv ↦ (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hv ?_).symm
    exact Set.forall_mem_image.2 fun t ht ↦ (Commute.map (hx t ht) cast).symm
  · exact fun commute t ht ↦ Commute.of_map (f := cast) (map_injective Int.cast_injective)
      (commute _ (Algebra.subset_adjoin ⟨t, ht, rfl⟩))
theorem mem_spanOver_centralizer {w : Matrix ι ι ℝ} (hw : ∀ t ∈ S, Commute (t.map (↑)) w) :
    w ∈ spanOver ℤ ℝ (Subring.centralizer S) := by
  let U : Subalgebra ℚ (Matrix ι ι ℚ) := .centralizer ℚ ((·.map (↑)) '' S)
  have components (φ : ℝ →ₗ[ℚ] ℚ) : w.map φ ∈ U.toSubmodule :=
    Set.forall_mem_image.2 fun t ht ↦ ext fun i j ↦ by
      simpa [Matrix.mul_apply, mul_comm (w _ _), mul_comm (φ _), ← zsmul_eq_mul] using
        (have eqStep1 := (hw t ht).eq; congr(φ (($eqStep1) i j)))
  refine span_le.2 (Set.forall_mem_image.2 fun v hv ↦ ?_) (mem_spanOver_iff.2 components)
  have num_mem : v.num ∈ Subring.centralizer S := fun t ht ↦
    map_injective (Int.cast_injective (α := ℚ)) <| by
      simp [map_mul_intCast, map_num_eq_smul, hv _ ⟨t, ht, rfl⟩]
  exact (smul_mem_iff _ (mod_cast v.den_ne_zero)).1
    (subset_span ⟨v.num, num_mem, map_num_eq_smul v⟩)
theorem exists_hasTraceDenominator_centralizer {a : GL ι ℤ} (card : Fintype.card (ι × ι) ≤ σ.dim s)
    (small : ∀ t ∈ S, ∀ i j, ((a * t * a⁻¹.1) i j).natAbs ≤ σ s)
    (regular : ∀ z ∈ Subring.centralizer S,
      (∀ w ∈ Subring.centralizer S, (z * w).trace = 0) → z = 0) :
    ∃ N ≤ σ (s + 10), HasTraceDenominator (Subring.centralizer S) N := by
  let e := MulSemiringAction.toRingEquiv _ (Matrix ι ι ℤ) (ConjAct.toConjAct a)
  let v (z) : ι × ι → ℚ := (↑) ∘ (e z).vec
  have onto (b : ι × ι → ℤ) : ∃ z, v z = (↑) ∘ b :=
    (vec_bijective.2.comp e.surjective b).imp fun _ ↦ congrArg (_ ∘ ·)
  let G : Matrix (ι × ι) (ι × ι) ℤ := submatrix 1 id Prod.swap
  have form (y z) : v y ⬝ᵥ G.map (↑) *ᵥ v z = (z * y).trace := by
    have trace_eq : (e z * e y).trace = (z * y).trace := map_mul e z y ▸ trace_units_conj a _
    rw [← trace_eq]
    simp [v, G, trace, Matrix.mul_apply, dotProduct, mulVec, Matrix.one_apply, ite_and,
      Fintype.sum_prod_type, mul_comm]
  let commutator (t) := (1 : Matrix ι ι ℤ) ⊗ₖ e t - (e t)ᵀ ⊗ₖ (1 : Matrix ι ι ℤ)
  let A : Matrix (S × ι × ι) (ι × ι) ℤ := of fun p ↦ commutator p.1 p.2
  let U := (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have mem_iff {z} : v z ∈ U ↔ z ∈ Subring.centralizer S :=
    calc _ ↔ ∀ t ∈ S, commutator t *ᵥ (e z).vec = 0 := by
          simp [U, A, v, ← intCast_comp_mulVec, funext_iff, mulVec]
      _ ↔ _ := by
          simp [commutator, sub_mulVec, kronecker_mulVec_vec, sub_eq_zero, ← map_mul,
            vec_inj, Subring.mem_centralizer_iff]
  have A_le (p k) : (A p k).natAbs ≤ σ (s + 1) := by
    have t_le : ∀ i j, (e p.1 i j).natAbs ≤ σ s := small _ p.1.2
    refine (Int.natAbs_sub_le ..).trans (σ.add_le ?_ ?_) <;>
      simp [Matrix.one_apply, apply_ite (Int.natAbs · ≤ σ s), t_le]
  have spanned : U.SpanSizeLE (σ (s + 4)) :=
    spanSizeLE_of_mem_iff_mulVec_eq_zero (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) A_le fun _ ↦ .rfl
  have nondegenerate : (G.map (↑)).NondegenerateOn U := disjoint_def.2 fun x hx perp ↦ by
    obtain ⟨m, pos, b, eq⟩ := exists_intCast_eq_nsmul x
    obtain ⟨z, hz : v z = m • x⟩ := eq ▸ onto b
    obtain rfl : z = 0 := regular z (mem_iff.1 (hz ▸ nsmul_mem hx m)) fun w hw ↦ by
      simpa [hz, mulVec_smul, mem_perp.1 perp _ (mem_iff.2 hw), -nsmul_eq_mul]
        using (form w z).symm
    simpa [v, pos.ne', -nsmul_eq_mul] using hz.symm
  let π := (G.map (↑)).orthogonalProj U
  have den_le : π.den ≤ σ (s + 10) :=
    (den_orthogonalProj_le_of_spanSizeLE rfl (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) spanned
      fun i j ↦ (natAbs_one_apply_le i j.swap).trans (σ.one_le _)).1
  refine ⟨π.den, den_le, π.den_pos, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, v y = (π.den : ℚ) • π *ᵥ v x := by
    simpa [intCast_comp_mulVec, map_num_eq_smul, smul_mulVec] using onto (π.num *ᵥ (e x).vec)
  refine ⟨y, mem_iff.1 (hy ▸ U.smul_mem _ (orthogonalProj_mem _)), fun w hw ↦ ?_⟩
  qify
  rw [← form, ← form, hy, mulVec_smul, dotProduct_smul,
    nondegenerate.dotProduct_orthogonalProj (mem_iff.2 hw), smul_eq_mul]
end Matrix
end

-- Lib.Analysis.Fourier.GaussianSum
section
open Matrix Real
variable {ι : Type*} [Fintype ι]
noncomputable def Matrix.gaussian (Q : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := rexp (-π * (u ⬝ᵥ Q *ᵥ u))
theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ {Q : Matrix ι ι ℝ}, (∀ v, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v) →
        ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
          exp (c * ∑ i, |x i + n i|) * Q.gaussian (fun i ↦ x i + n i) ≤ b n := by
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  obtain ⟨G, G_le, geometric⟩ :=
    exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) (sum_exp_neg_pow_natAbs_le hs)
  have product := geometric.mul_left (exp (A + s * R) ^ Fintype.card ι)
  refine ⟨_, product.summable, by grw [product.tsum_eq, G_le, mul_pow], fun long n x hx => ?_⟩
  grw [gaussian, neg_mul, ← long, ← exp_add, ← sub_eq_add_neg]
  simp only [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add, dotProduct]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle
open Complex MeasureTheory
variable [DecidableEq ι]
open scoped FourierTransform MatrixOrder in
theorem Matrix.PosDef.integral_fourierChar_mul_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (y : ι → ℝ) :
    ∫ x, 𝐞 (-∑ i, y i * x i) * (Q.gaussian x : ℂ) = (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian y := by
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hQ.isUnit y
  have dual : Q⁻¹.gaussian (Q *ᵥ u) = Q.gaussian u := by
    simp [gaussian, hQ.det_pos.ne', dotProduct_comm]
  obtain ⟨P, rfl : Q = Pᵀ * P⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have det_ne : P.det ≠ 0 := by simpa using hQ.det_pos
  have form (x z : ι → ℝ) : x ⬝ᵥ (Pᵀ * P) *ᵥ z = ∑ i, (P *ᵥ x) i * (P *ᵥ z) i := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  let c (i) : ℂ := -2 * π * I * (P *ᵥ u) i
  let h (v : ι → ℝ) := cexp (-π * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  calc _ = ∫ x, h (P *ᵥ x) := by
        simp_rw [← dotProduct.eq_1, dotProduct_comm (_ *ᵥ u), gaussian, form]
        simp [fourierChar_apply, h, c, ← Complex.exp_add, Finset.mul_sum, sq, mul_comm,
          mul_left_comm, mul_assoc]
    _ = ∫ v, h v ∂volume.map (toLin' P) := (integral_map (by fun_prop) (by fun_prop)).symm
    _ = |P.det⁻¹| * cexp ((∑ i, c i ^ 2) / (4 * π)) := by
        rw [map_matrix_volume_pi_eq_smul_volume_pi det_ne, integral_smul_measure,
          GaussianFourier.integral_cexp_neg_mul_sum_add pi_pos]
        simp
    _ = _ := by
        rw [dual]
        simp [gaussian, form, Real.sqrt_sq_eq_abs, c, mul_pow, ← Finset.mul_sum, ← sq, det_ne]
        congr 1
        field
theorem Matrix.PosDef.integral_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∫ u, Q.gaussian u = (√Q.det)⁻¹ := by
  simpa [gaussian, ← ofReal_inj, ← integral_complex_ofReal] using
    hQ.integral_fourierChar_mul_gaussian 0
theorem Matrix.PosDef.integrable_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Integrable Q.gaussian :=
  .of_integral_ne_zero (hQ.integral_gaussian.trans_ne (by positivity [hQ.det_pos]))
end

-- Lib.Hermitian.Adele.ProfiniteMatrix
section
open Matrix
noncomputable section
section
namespace ProfiniteInt
end ProfiniteInt
open ProfiniteInt
variable {κ κ' : Type} {N N' : ℕ} [NeZero N] [NeZero N']
theorem ProfiniteInt.ext_map_reduce {u v : Matrix κ κ' ProfiniteInt}
    (congr : ∀ (N : ℕ) [NeZero N], u.map (reduce N) = v.map (reduce N)) : u = v :=
  Matrix.ext fun i j ↦ ext_reduce fun N _ ↦ congrFun₂ (congr N) i j
theorem ProfiniteInt.map_reduce_eq_of_dvd (dvd : N ∣ N') {u v : Matrix κ κ' ProfiniteInt}
    (congr : u.map (reduce N') = v.map (reduce N')) : u.map (reduce N) = v.map (reduce N) := by
  ext i j
  simpa only [Matrix.map_apply, castHom_reduce] using congr(ZMod.castHom dvd (ZMod N) ($congr i j))
theorem ProfiniteInt.map_reduce_eq_one_of_dvd [DecidableEq κ] (dvd : N ∣ N') {u : Matrix κ κ ProfiniteInt}
    (congr : u.map (reduce N') = 1) : u.map (reduce N) = 1 := by
  simpa using map_reduce_eq_of_dvd (u := u) (v := 1) dvd (by simpa using congr)
theorem ProfiniteInt.map_reduce_eq_iff {u v : Matrix κ κ' ProfiniteInt} :
    u.map (reduce N) = v.map (reduce N) ↔ ∃ w : Matrix κ κ' ProfiniteInt, u = v + N • w := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, reduce_eq_iff_exists_add, Classical.skolem]
  rfl
variable (N) in
theorem ProfiniteInt.map_reduce_eq_one_iff [DecidableEq κ] {u : Matrix κ κ ProfiniteInt} :
    u.map (reduce N) = 1 ↔ ∃ w : Matrix κ κ ProfiniteInt, u = 1 + N • w := by
  simpa using map_reduce_eq_iff (N := N) (u := u) (v := 1)
theorem ProfiniteInt.map_reduce_inv_mul [Fintype κ] [DecidableEq κ]
    {u v : Matrix κ κ ProfiniteInt} (unit : IsUnit u)
    (congr : v.map (reduce N) = u.map (reduce N)) : (u⁻¹ * v).map (reduce N) = 1 := by
  rw [Matrix.map_mul, congr, ← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det u).1 unit)]
  simp
section Vectors
variable [Fintype κ]
omit [NeZero N] in
theorem ZMod.ext_iff_mulVec_intCast {U V : Matrix κ' κ (ZMod N)} :
    U = V ↔ ∀ y : κ → ℤ, U *ᵥ (↑) ∘ y = V *ᵥ (↑) ∘ y :=
  ext_iff_mulVec.trans ZMod.intCast_surjective.comp_left.forall
variable (N) in
abbrev ProfiniteInt.MulVecModEq (U : Matrix κ' κ ProfiniteInt) (y : κ → ℤ) (y' : κ' → ℤ) : Prop :=
  U.map (reduce N) *ᵥ (↑) ∘ y = (↑) ∘ y'
variable {U : Matrix κ' κ ProfiniteInt} {x y : κ → ℤ} {x' y' : κ' → ℤ}
variable (N U y) in
theorem ProfiniteInt.exists_mulVecModEq : ∃ y', MulVecModEq N U y y' :=
  (ZMod.intCast_surjective.comp_left _).imp fun _ ↦ .symm
theorem ProfiniteInt.exists_mulVecModEq_of_isUnit [DecidableEq κ] {U : Matrix κ κ ProfiniteInt}
    (unit : IsUnit U) (N : ℕ) [NeZero N] (y' : κ → ℤ) : ∃ y, MulVecModEq N U y y' :=
  ZMod.intCast_surjective.comp_left.exists.1
    (mulVec_surjective_iff_isUnit.2 (unit.map (reduce N).mapMatrix) _)
variable (N y) in
theorem ProfiniteInt.mulVecModEq_map_intCast (A : Matrix κ' κ ℤ) : MulVecModEq N (A.map (↑)) y (A *ᵥ y) := by
  ext i
  simp [mulVec, dotProduct]
namespace ProfiniteInt.MulVecModEq
theorem of_dvd (dvd : N ∣ N') (congr : MulVecModEq N' U y y') : MulVecModEq N U y y' := by
  ext i
  simpa [Matrix.mulVec, dotProduct, castHom_reduce, -ZMod.castHom_apply] using
    congr(ZMod.castHom dvd (ZMod N) ($congr i))
theorem exists_of_dvd (dvd : N ∣ N') (congr : MulVecModEq N U y y') :
    ∃ z, MulVecModEq N' U y z ∧ ((↑) ∘ y' : _ → ZMod N) = (↑) ∘ z :=
  (exists_mulVecModEq N' U y).imp fun _ finer ↦ ⟨finer, congr.symm.trans (finer.of_dvd dvd)⟩
theorem add (hx : MulVecModEq N U x x') (hy : MulVecModEq N U y y') :
    MulVecModEq N U (x + y) (x' + y') := by
  simpa [funext_iff, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib] using
    congr($hx + $hy)
theorem nsmul (hx : MulVecModEq N U x x') (n : ℕ) : MulVecModEq N U (n • x) (n • x') := by
  simpa [funext_iff, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using congr(n • $hx)
theorem mul_iff [Fintype κ'] {μ : Type} {V : Matrix μ κ' ProfiniteInt} {z : μ → ℤ}
    (congr : MulVecModEq N U y y') : MulVecModEq N (V * U) y z ↔ MulVecModEq N V y' z := by
  rw [MulVecModEq, Matrix.map_mul, ← mulVec_mulVec, congr]
end ProfiniteInt.MulVecModEq
theorem ProfiniteInt.mul_eq_mul_iff_forall_mulVecModEq {μ μ' : Type} [Fintype μ] [Fintype κ']
    {V : Matrix μ' μ ProfiniteInt} {A : Matrix μ κ ℤ} {A' : Matrix μ' κ' ℤ} :
    V * A.map ((↑) : ℤ → ProfiniteInt) = A'.map ((↑) : ℤ → ProfiniteInt) * U ↔
      ∀ (N : ℕ) [NeZero N] y y', MulVecModEq N U y y' → MulVecModEq N V (A *ᵥ y) (A' *ᵥ y') := by
  refine ⟨fun comm N _ y y' congr ↦ ?_,
    fun image ↦ ext_map_reduce fun N _ ↦ ZMod.ext_iff_mulVec_intCast.2 fun y ↦ ?_⟩
  ·
    rw [← (mulVecModEq_map_intCast ..).mul_iff, comm, congr.mul_iff]
    exact mulVecModEq_map_intCast ..
  ·
    obtain ⟨y', lifts⟩ := exists_mulVecModEq N U y
    simpa only [Matrix.map_mul, ← mulVec_mulVec, lifts, mulVecModEq_map_intCast] using!
      image N y y' lifts
end Vectors
instance : CompactSpace (Matrix κ κ' ProfiniteInt) := inferInstanceAs (CompactSpace (κ → κ' → _))
theorem ProfiniteInt.exists_clusterPt_map_reduce [Finite κ] [Finite κ'] (u : ℕ+ → Matrix κ κ' ProfiniteInt) :
    ∃ v : Matrix κ κ' ProfiniteInt, ∀ (N : ℕ) [NeZero N],
      ∃ N' : ℕ+, N ∣ N' ∧ (u N').map (reduce N) = v.map (reduce N) := by
  obtain ⟨v, cluster⟩ : ∃ v, MapClusterPt v .atTop fun n : ℕ ↦ u ⟨n.factorial, n.factorial_pos⟩ :=
    exists_clusterPt_of_compactSpace _
  refine ⟨v, fun N _ ↦ ?_⟩
  have near : ∀ᶠ w in nhds v, w.map (reduce N) = v.map (reduce N) :=
    (continuous_id.matrix_map (continuous_reduce N)).continuousAt.eventually
      (p := (· = v.map (reduce N))) (by simp)
  obtain ⟨n, le, congr⟩ := (cluster.frequently near).forall_exists_of_atTop N
  exact ⟨⟨n.factorial, n.factorial_pos⟩, Nat.dvd_factorial (NeZero.pos N) le, congr⟩
end
end
end

-- Lib.Hermitian.Adele.Finite
section
open Matrix Filter Topology RestrictedProduct
noncomputable section
instance PadicInt.fact_isOpen_subring :
    Fact (∀ l : Nat.Primes, IsOpen (PadicInt.subring l : Set ℚ_[l])) :=
  ⟨fun l ↦ by simpa using! (isOpenEmbedding_coe (p := l)).isOpen_range⟩
def FiniteAdele : Type := Πʳ l : Nat.Primes, [ℚ_[l], PadicInt.subring l]
deriving CommRing, TopologicalSpace, IsTopologicalRing, T2Space
section
namespace FiniteAdele
end FiniteAdele
open FiniteAdele
def FiniteAdele.component (l : ℕ) [prime : Fact l.Prime] : FiniteAdele →+* ℚ_[l] :=
  evalRingHom (fun l : Nat.Primes ↦ ℚ_[l]) ⟨l, prime.out⟩
theorem FiniteAdele.ext_component {κ : Type} {A B : Matrix κ κ FiniteAdele}
    (eq : ∀ (l : ℕ) [Fact l.Prime], A.map (component l) = B.map (component l)) : A = B :=
  Matrix.ext fun i j ↦ RestrictedProduct.ext _ _ fun l ↦ congrFun₂ (eq l.1) i j
def FiniteAdele.ofProfinite : ProfiniteInt →+* FiniteAdele where
  toFun := structureMap _ (fun l : Nat.Primes ↦ (PadicInt.subring l : Set ℚ_[l])) cofinite
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem FiniteAdele.isOpenEmbedding_ofProfinite : IsOpenEmbedding ofProfinite :=
  isOpenEmbedding_structureMap PadicInt.fact_isOpen_subring.out
theorem FiniteAdele.continuous_ofProfinite : Continuous ofProfinite := isOpenEmbedding_ofProfinite.continuous
theorem FiniteAdele.ofProfinite_injective : Function.Injective ofProfinite :=
  isOpenEmbedding_ofProfinite.injective
instance : Nontrivial FiniteAdele := ofProfinite_injective.nontrivial
theorem Padic.eventually_norm_rat_le_one (q : ℚ) :
    ∀ᶠ l : Nat.Primes in cofinite, ‖(q : ℚ_[l])‖ ≤ 1 := by
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually
    q.den.primeFactors.eventually_cofinite_notMem] with l notMem
  exact Padic.norm_rat_le_one fun dvd ↦ notMem (l.2.mem_primeFactors dvd q.den_ne_zero)
instance : Algebra ℚ FiniteAdele := RingHom.toAlgebra
  { toFun q := ⟨fun _ ↦ q, Padic.eventually_norm_rat_le_one q⟩
    map_one' := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_one
    map_mul' q r := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_mul q r
    map_zero' := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_zero
    map_add' q r := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_add q r }
abbrev FiniteAdele.ofRat : ℚ →+* FiniteAdele := algebraMap ℚ FiniteAdele
@[simp]
theorem FiniteAdele.component_ofRat (l : ℕ) [Fact l.Prime] (q : ℚ) : component l (ofRat q) = q := rfl
theorem FiniteAdele.exists_common_denominator {κ κ' : Type*} [Finite κ] [Finite κ']
    (a : Matrix κ κ' FiniteAdele) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : Matrix κ κ' ProfiniteInt, d • a = z.map ofProfinite := by
  have small : Tendsto (ofProfinite · • a) (𝓝 0) (𝓝 0) :=
    (continuous_ofProfinite.smul continuous_const).tendsto' 0 0 (by simp)
  have integral : ∀ᶠ x in 𝓝 0, ∃ z : Matrix κ κ' _, z.map ofProfinite = ofProfinite x • a :=
    small.eventually_mem (isOpenEmbedding_ofProfinite.matrix_map.isOpen_range.mem_nhds ⟨0, by simp⟩)
  obtain ⟨d, pos, z, eq⟩ := ((eventually_gt_atTop 0).and_frequently
    ((mapClusterPt_zero_atTop_nsmul 1).frequently integral)).exists
  exact ⟨d, pos, z, by simp [eq, Nat.cast_smul_eq_nsmul]⟩
theorem FiniteAdele.exists_intCast_of_ofRat_eq_ofProfinite {q : ℚ} {z : ProfiniteInt}
    (eq : ofRat q = ofProfinite z) : ∃ m : ℤ, q = m ∧ z = m := by
  obtain ⟨m, rfl⟩ := Rat.exists_intCast_eq_iff_forall_norm_le_one.2 fun l _ ↦
    congr(‖component l $eq‖).trans_le (PadicInt.norm_le_one _)
  exact ⟨m, rfl, ofProfinite_injective (by simp [← eq])⟩
end
end
end

-- Lib.GeometryOfNumbers.Reduction
section
def reductionConstant (g : ℕ) : ℕ := (4 ^ g) ^ (2 * g + 1)
theorem reductionConstant_pos (g : ℕ) : 0 < reductionConstant g := by
  unfold reductionConstant
  positivity
theorem reductionConstant_le (σ : GrowthScale) {s g : ℕ} (hg : g ≤ σ.dim s) :
    reductionConstant g ≤ σ (s + 3) :=
  GrowthScale.pow_le_size_succ_of_le_dim
    (by rw [show 4 = 2 * 2 from rfl, mul_pow]; (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by simp only [two_mul]; (focus (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))
namespace Matrix
variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
theorem IsWeaklyReduced.dotProduct_le_of_mem_cell {C : ℕ} (hQ : Q.IsWeaklyReduced C) {v a}
    (ha : 0 ≤ a) (hv : v ∈ Q.cell √a) : v ⬝ᵥ v ≤ 4 * (Fintype.card ι) * (2 * (Fintype.card ι) * C) ^ (2 * (Fintype.card ι)) * a := by
  grw [dotProduct_self_le_card_mul_norm_sq, hQ.norm_le_of_mem_cell a.sqrt_nonneg hv, mul_pow,
    Real.sq_sqrt ha]
  push_cast
  exact le_of_eq (by ring)
variable [DecidableEq ι] (hQ : Q.PosDef)
include hQ
theorem PosDef.exists_isWeaklyReduced : ∃ U : GL ι ℤ, (Q.gramCols U.1).IsWeaklyReduced (Fintype.card ι) := by
  obtain ⟨c, pos, long⟩ := hQ.exists_pos_le_dotProduct_intCast
  obtain ⟨b, reduced⟩ := (Q.toLinearMap₂' ℤ).exists_basis_apply_le
    (by simp [toLinearMap₂'_int_apply, hQ.isHermitian.isSymm.dotProduct_mulVec_comm]) pos
    (by simpa only [toLinearMap₂'_int_apply] using long) (Module.finrank_fintype_fun_eq_card ℤ)
  let e := Fintype.equivFin ι
  let U := (Pi.basisFun ℤ ι).toMatrix (b.reindex e.symm)
  have : Invertible U := Module.Basis.invertibleToMatrix ..
  have col_eq (j) : U.col j = b (e j) := funext (by simp [U, Module.Basis.toMatrix_apply])
  refine ⟨unitOfInvertible U, hQ.isWeaklyReduced_gramCols fun j m ↦ ?_⟩
  simpa [col_eq, toLinearMap₂'_int_apply] using reduced (e j) m
variable {r : ℝ} (hr : 0 ≤ r)
include hr
theorem PosDef.exists_dotProduct_le
    (long : ∀ a : ι → ℤ, a ≠ 0 → 1 ≤ r * ((↑) ∘ a ⬝ᵥ Q *ᵥ (↑) ∘ a)) :
    ∃ U : GL ι ℤ, ∀ v, v ⬝ᵥ v ≤ r * reductionConstant (Fintype.card ι) * (v ⬝ᵥ Q.gramCols U.1 *ᵥ v) := by
  refine hQ.exists_isWeaklyReduced.imp fun U reduced v ↦ ?_
  set q := v ⬝ᵥ Q.gramCols U.1 *ᵥ v
  have nonneg : 0 ≤ q := reduced.posDef.posSemidef.dotProduct_mulVec_nonneg v
  have square : √(r * q) ^ 2 = r * q := Real.sq_sqrt (by positivity)
  have cell : v ∈ (Q.gramCols U.1).cell √(r * q) :=
    mem_cell_gramCols <| hQ.posSemidef.mem_cell long
      (by simpa only [q, Matrix.gramCols, dotProduct_transpose_mul_mul_mulVec] using square.ge)
      (by positivity)
  have large : 2 * (Fintype.card ι) * (Fintype.card ι) ≤ 4 ^ (Fintype.card ι) := by
    simpa [sq, pow_mul, mul_assoc] using
      Nat.le_of_succ_le (Nat.two_mul_sq_add_one_le_two_pow_two_mul (Fintype.card ι))
  have constant : 4 * (Fintype.card ι) * (2 * (Fintype.card ι) * (Fintype.card ι)) ^ (2 * (Fintype.card ι)) ≤ reductionConstant (Fintype.card ι) := by
    grw [large, Nat.mul_le_pow (a := 4) (by simp), reductionConstant, pow_succ']
  grw [reduced.dotProduct_le_of_mem_cell (by positivity) cell, ← constant]
  push_cast
  exact le_of_eq (by ring)
end Matrix
end

-- Lib.NumberField.Adelic.Matrix
section
open FiniteAdele ProfiniteInt
namespace Matrix
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem GeneralLinearGroup.exists_mul_map_ofRat_eq (a : GL κ FiniteAdele) :
    ∃ (u : GL κ ProfiniteInt) (β : GL κ ℚ), u.map ofProfinite = a * β.map ofRat := by
  let ι : Matrix κ κ _ →+* _ := ofProfinite.mapMatrix
  let e : Matrix κ κ _ →+* _ := (Int.castRingHom ProfiniteInt).mapMatrix
  have injective : Function.Injective ι := map_injective ofProfinite_injective
  obtain ⟨d, d_pos, G, hG⟩ := exists_common_denominator a⁻¹.1
  let b := (d : ℚ)⁻¹ • a.1
  have one : b * ι G = 1 := by
    simp [b, ι, ← hG, ← Nat.cast_smul_eq_nsmul ℚ, d_pos.ne', -coe_units_inv]
  obtain ⟨m, m_pos, F, hF : m • b = ι F⟩ := exists_common_denominator b
  have G_dvd : G ∣ e m := ⟨F, injective (by simp [← hF, mul_eq_one_comm.1 one, -nsmul_eq_mul])⟩
  obtain ⟨ψ, range_eq⟩ := exists_range_mulVecLin_eq
    (G.mulVecLin.range.toAddSubgroup.comap ((Int.castAddHom _).compLeft κ)).toIntSubmodule
  have dvd_iff {A} : ψ ∣ A ↔ G ∣ e A := by
    simp only [dvd_def, exists_eq_mul_iff_forall_col_mem, range_eq]
    rfl
  have := NeZero.of_pos m_pos
  obtain ⟨A, Z, G_eq⟩ : ∃ A Z, G = e A + m • Z :=
    ⟨(G.map (reduce m)).map ZMod.cast, map_reduce_eq_iff.1 (by ext; simp [e])⟩
  rw [nsmul_eq_mul, ← map_natCast e] at G_eq
  have dvd_m : ψ ∣ m := dvd_iff.2 G_dvd
  have dvd_A : ψ ∣ A := dvd_iff.2 ((dvd_add_left (G_dvd.mul_right Z)).1 G_eq.dvd)
  obtain ⟨S, hS⟩ : e ψ ∣ G :=
    G_eq ▸ (map_dvd e dvd_A).add ((map_dvd e dvd_m).mul_right Z)
  obtain ⟨R, hR⟩ : G ∣ e ψ := dvd_iff.1 dvd_rfl
  have R_eq : ι R = b * ι (e ψ) := by rw [hR, map_mul, ← mul_assoc, one, one_mul]
  have inverse : R * S = 1 := injective <| by
    rw [map_mul, R_eq, mul_assoc, ← map_mul, ← hS, one, map_one]
  let u : GL κ _ := .mkOfMulEqOne R S inverse
  have rational (i j) : ofRat (ψ i j / d) = (a⁻¹.1 * ι R) i j := by
    rw [R_eq]
    simp [b, ι, e, Algebra.smul_def (A := FiniteAdele), div_eq_inv_mul]
  obtain ⟨β, hβ⟩ : ∃ β : GL κ ℚ, β.map ofRat = a⁻¹ * u.map ofProfinite :=
    exists_map_eq_of_forall_mem_range ofRat fun i j ↦ ⟨_, rational i j⟩
  exact ⟨u, β, by simp [hβ]⟩
end Matrix
end

-- New.Vojta.TangentVectors.Parameters
section
open WittJet Fintype
namespace LogTangent
structure ShortTangentParameters (κ : Type) [Fintype κ] where
  H : ℕ
  precision : ℕ
  tailExponent : ℕ
  logJetOrder : ℕ
  H_pos : 0 < H
  precision_pos : 0 < precision
  mul_le_logJetOrder : 100 * precision * ((card κ + 1) * (tailExponent + 5)) ≤ logJetOrder
  mul_pow_le : (2 * logJetOrder) ^ (card κ + 1) ≤ 2 ^ tailExponent
  pow_le : ((H * 2 ^ logJetOrder) ^ 3) ^ (card κ + 1) ≤ 2 ^ 2 ^ tailExponent
namespace ShortTangentParameters
variable {κ : Type} [Fintype κ] (P : ShortTangentParameters κ) (s : Bool)
theorem exists_logJetOrder_le {H k L : ℕ} (H_pos : 0 < H) (H_le : H ≤ 2 ^ (2 ^ L * k))
    (le_k : 3 * ((card κ) + 1) ≤ k) : ∃ P : ShortTangentParameters κ,
      P.H = H ∧ P.precision = k ∧ P.logJetOrder ≤ 1000 * k ^ 2 * ((card κ) + 1) ^ 2 * (L + 1) := by
  let b := 5 * k + L + 10
  let l := 100 * k * (((card κ) + 1) * (((card κ) + 1) * b + 5))
  have l_le : l ≤ 1000 * k ^ 2 * ((card κ) + 1) ^ 2 * (L + 1) := by
    have b_le : b + 5 ≤ 10 * k * (L + 1) := by
      unfold b
      nlinarith
    calc l ≤ 100 * k * ((card κ) + 1) ^ 2 * (b + 5) := by lia
      _ ≤ 100 * k * ((card κ) + 1) ^ 2 * (10 * k * (L + 1)) := by grw [b_le]
      _ = _ := by ring
  have l_le_pow : l ≤ 1000 * k ^ 2 * k ^ 2 * 2 ^ L := by
    grw [l_le, show (card κ) + 1 ≤ k by omega, Nat.add_one_le_of_lt L.lt_two_pow_self]
  have log_le : (2 ^ L * k + l) * (3 * ((card κ) + 1)) ≤ 2 ^ b :=
    calc _ ≤ (2 ^ L * k ^ 4 + 1000 * k ^ 2 * k ^ 2 * 2 ^ L) * k := by
          grw [l_le_pow, le_k, ← Nat.le_self_pow four_ne_zero k]
      _ ≤ k ^ 5 * 2 ^ L * 2 ^ 10 := by lia
      _ ≤ (2 ^ k) ^ 5 * 2 ^ L * 2 ^ 10 := by grw [← k.lt_two_pow_self]
      _ = 2 ^ b := by rw [pow_add, pow_add, pow_mul']
  have mul_pow_le : (2 * l) ^ ((card κ) + 1) ≤ 2 ^ (((card κ) + 1) * b) := by
    grw [pow_mul', show 2 * l ≤ 2 ^ b by lia]
  have pow_le : ((H * 2 ^ l) ^ 3) ^ ((card κ) + 1) ≤ 2 ^ 2 ^ (((card κ) + 1) * b) :=
    calc _ ≤ 2 ^ ((2 ^ L * k + l) * (3 * ((card κ) + 1))) := by grw [H_le, ← pow_add, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 2 ^ b := by grw [log_le]
      _ ≤ _ := by grw [← Nat.le_mul_of_pos_left b (card κ).succ_pos]
  exact ⟨{ H, precision := k, tailExponent := ((card κ) + 1) * b, logJetOrder := l, H_pos
           precision_pos := by omega, mul_le_logJetOrder := le_rfl, mul_pow_le, pow_le },
    rfl, rfl, l_le⟩
abbrev degreeGap : ℕ := P.tailExponent + 5
abbrev jetOrder : ℕ := 2 ^ P.logJetOrder
def exponentBound : ℕ := P.H * P.jetOrder
def degreeUnit : ℕ := P.exponentBound ^ 2
def degreeInUnits : ℕ := bif s then P.exponentBound else P.logJetOrder + P.degreeGap
def degree : ℕ := P.degreeInUnits s * P.degreeUnit
abbrev M : ℕ := P.degree false
def leastDegree : ℕ := (P.logJetOrder - P.degreeGap) * P.degreeUnit
abbrev poleOrder : (κ → ℤ) → ℤ := WittJet.poleOrder (P.degree s) P.leastDegree (P.degree s)
def targetOrder (j : ℕ) : ℕ := ((card κ) - j) * P.M + 1
def growthScale : GrowthScale :=
  GrowthScale.slowest.polySameDim ((P.exponentBound ^ 3) ^ ((card κ) + 1))
abbrev atlasSize : ℕ := P.growthScale 10
def jetDegreeBound : ℕ := 2 ^ P.jetOrder ^ 3
abbrev relationDegree (j : ℕ) : ℕ := P.jetDegreeBound ^ (j - 1)
abbrev width (j : ℕ) : ℕ := P.atlasSize + ((P.relationDegree j + 1) ^ (j + 2)) ^ 3
theorem mul_add_degreeGap_le_logJetOrder : 400 * ((card κ) + 1) + P.degreeGap ≤ P.logJetOrder := by
  grw [← P.mul_le_logJetOrder, ← P.precision_pos.nat_succ_le]
  lia
theorem jetOrder_le_exponentBound : P.jetOrder ≤ P.exponentBound := Nat.le_mul_of_pos_left _ P.H_pos
theorem logJetOrder_mul_le : 2 * P.logJetOrder * ((card κ) + 1) ≤ 2 ^ P.tailExponent :=
  (Nat.mul_le_pow (by grind [P.mul_add_degreeGap_le_logJetOrder]) _).trans P.mul_pow_le
theorem two_pow_mul_two_pow_le {j : ℕ} (hj : j ≤ 400) : 2 ^ j * 2 ^ P.tailExponent ≤ P.jetOrder :=
  (pow_add ..).ge.trans <| Nat.pow_le_pow_right two_pos <| by
    grind [P.mul_add_degreeGap_le_logJetOrder]
theorem mul_add_one_le_jetOrder : 400 * ((card κ) + 1) ≤ P.jetOrder := by
  linarith [P.mul_add_degreeGap_le_logJetOrder, P.logJetOrder.lt_two_pow_self]
theorem exponentBound_pos : 0 < P.exponentBound :=
  P.logJetOrder.two_pow_pos.trans_le P.jetOrder_le_exponentBound
theorem two_le_exponentBound : 2 ≤ P.exponentBound := by
  grind [P.mul_add_one_le_jetOrder, P.jetOrder_le_exponentBound]
theorem degreeUnit_pos : 0 < P.degreeUnit := pow_pos P.exponentBound_pos 2
theorem M_eq : P.M = (P.logJetOrder + P.degreeGap) * P.degreeUnit := rfl
theorem leastDegree_add_eq : P.leastDegree + 2 * P.degreeGap * P.degreeUnit = P.M := by
  rw [leastDegree, ← add_mul, M_eq]
  grind [P.mul_add_degreeGap_le_logJetOrder]
theorem mul_add_degreeGap_le_jetOrder : ((card κ) + 1) * (P.logJetOrder + P.degreeGap) ≤ P.jetOrder := by
  grw [← P.two_pow_mul_two_pow_le (j := 0) (by norm_num), ← P.logJetOrder_mul_le]
  nlinarith [P.mul_add_degreeGap_le_logJetOrder]
theorem degreeInUnits_mem :
    P.degreeInUnits s ∈ Set.Icc (P.logJetOrder + P.degreeGap) P.exponentBound := by
  have le : P.logJetOrder + P.degreeGap ≤ P.exponentBound := by
    nlinarith [P.mul_add_degreeGap_le_jetOrder, P.jetOrder_le_exponentBound]
  cases s <;> simpa [degreeInUnits]
theorem M_pos : 0 < P.M := Nat.mul_pos (Nat.succ_pos _) P.degreeUnit_pos
theorem M_le_degree : P.M ≤ P.degree s := Nat.mul_le_mul_right _ (P.degreeInUnits_mem s).1
theorem degree_le_mul : P.degree s ≤ P.exponentBound * P.degreeUnit :=
  Nat.mul_le_mul_right _ (P.degreeInUnits_mem s).2
theorem leastDegree_le_degree : P.leastDegree ≤ P.degree s :=
  le_of_add_le_left (P.leastDegree_add_eq.trans_le (P.M_le_degree s))
theorem mul_lt_degreeUnit : 2 * (2 * P.H + 3) * (P.exponentBound + 1 + P.jetOrder) < P.degreeUnit :=
  calc _ ≤ 2 * (5 * P.H) * (3 * P.exponentBound) := by
        gcongr <;> grind [P.H_pos, P.jetOrder_le_exponentBound, P.exponentBound_pos]
    _ = P.H * 30 * P.exponentBound := by ring
    _ < P.H * P.jetOrder * P.exponentBound := by
        gcongr <;> grind [P.H_pos, P.mul_add_one_le_jetOrder, P.exponentBound_pos]
    _ = P.degreeUnit := (sq _).symm
theorem mul_degreeGap_lt_M :
    P.precision * (9 * (((card κ) + 1) * ((2 * P.degreeGap + 2) * P.degreeUnit)) + 2) < P.M := by
  grw [M_eq, ← P.mul_le_logJetOrder]
  lia [Nat.le_mul_of_pos_right P.precision P.degreeUnit_pos, P.degreeUnit_pos]
theorem exists_mul_pow_le_two_pow : ∃ ϖ ≤ 2 ^ P.tailExponent,
    P.logJetOrder + ϖ ≤ P.degreeInUnits s ∧ 4 * ((card κ) * (4 + P.degreeInUnits s) ^ (card κ)) ≤ 2 ^ ϖ := by
  have le_pow {T c : ℕ} (le : 4 * (card κ) + (4 + T) ≤ c) : 4 * ((card κ) * (4 + T) ^ (card κ)) ≤ c ^ ((card κ) + 1) := by
    grw [← mul_assoc, pow_succ', le_of_add_le_right le, le_of_add_le_left le]
  have le_l : 400 * ((card κ) + 1) + P.degreeGap ≤ P.logJetOrder := P.mul_add_degreeGap_le_logJetOrder
  cases s with
  | false =>
    refine ⟨P.tailExponent, Nat.lt_two_pow_self.le, by simp [degreeInUnits], ?_⟩
    calc 4 * ((card κ) * (4 + (P.logJetOrder + P.degreeGap)) ^ (card κ))
      _ ≤ (2 * P.logJetOrder) ^ ((card κ) + 1) := le_pow (by omega)
      _ ≤ 2 ^ P.tailExponent := P.mul_pow_le
  | true =>
    have l_lt : P.logJetOrder < 2 ^ P.tailExponent := P.logJetOrder_mul_le.trans_lt' (by lia)
    have le_r : P.logJetOrder + 2 ^ P.tailExponent ≤ P.exponentBound :=
      calc _ ≤ 2 ^ 1 * 2 ^ P.tailExponent := by omega
        _ ≤ P.jetOrder := P.two_pow_mul_two_pow_le (by norm_num)
        _ ≤ P.exponentBound := P.jetOrder_le_exponentBound
    have sum_le : 4 * (card κ) + (4 + P.exponentBound) ≤ P.exponentBound ^ 3 :=
      calc _ ≤ P.exponentBound * 3 := by omega
        _ ≤ _ := Nat.mul_le_pow (by omega) 3
    exact ⟨2 ^ P.tailExponent, le_rfl, le_r, (le_pow sum_le).trans P.pow_le⟩
theorem pow_le_growthScale_zero : (P.exponentBound ^ 3) ^ ((card κ) + 1) ≤ P.growthScale 0 := by
  simp [growthScale, GrowthScale.le_polySameDim]
theorem degree_le_growthScale_zero : P.degree s ≤ P.growthScale 0 := by
  grw [← P.pow_le_growthScale_zero, ← Nat.le_self_pow (card κ).succ_ne_zero, P.degree_le_mul,
    degreeUnit, ← pow_succ']
theorem degreeUnit_le_growthScale_zero : P.degreeUnit ≤ P.growthScale 0 :=
  (Nat.le_mul_of_pos_left _ P.exponentBound_pos).trans (P.degree_le_growthScale_zero true)
theorem exponentBound_le_growthScale_zero : P.exponentBound ≤ P.growthScale 0 :=
  (Nat.le_self_pow two_ne_zero _).trans P.degreeUnit_le_growthScale_zero
theorem H_le_growthScale_zero : P.H ≤ P.growthScale 0 :=
  (Nat.le_mul_of_pos_right _ P.logJetOrder.two_pow_pos).trans P.exponentBound_le_growthScale_zero
theorem jetOrder_le_growthScale_zero : P.jetOrder ≤ P.growthScale 0 :=
  P.jetOrder_le_exponentBound.trans P.exponentBound_le_growthScale_zero
theorem card_le_growthScale_zero : (card κ) ≤ P.growthScale 0 := by
  grind [P.mul_add_one_le_jetOrder, P.jetOrder_le_growthScale_zero]
theorem card_right_le_growthScale_zero {ν ι : Type} [Fintype ν] [Fintype ι]
    (P : ShortTangentParameters (ν ⊕ ι)) : card ι ≤ P.growthScale 0 :=
  (card_le_of_embedding .inr).trans P.card_le_growthScale_zero
theorem precision_le_growthScale_zero : P.precision ≤ P.growthScale 0 :=
  (P.degree_le_growthScale_zero false).trans' (P.mul_degreeGap_lt_M.le.trans' (by lia))
theorem targetOrder_le_growthScale_two (j : ℕ) : P.targetOrder j ≤ P.growthScale 2 := by
  grw [targetOrder, Nat.sub_le]
  exact GrowthScale.add_le (GrowthScale.mul_le P.card_le_growthScale_zero (P.degree_le_growthScale_zero false)) (P.growthScale.one_le 1)
theorem natAbs_poleOrder_le {e : κ → ℤ} (he : ∀ j, (e j).natAbs ≤ P.exponentBound) :
    (P.poleOrder s e).natAbs ≤ P.growthScale 3 := by
  calc _ ≤ P.degree s + P.exponentBound * ((card κ) * P.degree s) :=
        WittJet.natAbs_poleOrder_le (P.leastDegree_le_degree s) he
    _ ≤ _ := by
      exact GrowthScale.add_le (GrowthScale.le_size_of_level_le (t := 2) (P.degree_le_growthScale_zero s) (by decide)) (GrowthScale.mul_le (GrowthScale.le_size_of_level_le (t := 1) P.exponentBound_le_growthScale_zero (by decide)) (GrowthScale.mul_le P.card_le_growthScale_zero (P.degree_le_growthScale_zero s)))
theorem growthScale_le_pow (s : ℕ) :
    P.growthScale s ≤ ((P.exponentBound ^ 3) ^ ((card κ) + 1)) ^ 2 ^ (1 + (s + 1) * s) := by
  have two_le : 2 ≤ (P.exponentBound ^ 3) ^ ((card κ) + 1) :=
    Nat.one_lt_pow (card κ).succ_ne_zero (Nat.one_lt_pow three_ne_zero P.two_le_exponentBound)
  rw [pow_add 2, pow_one, pow_mul _ 2, pow_mul 2, growthScale, GrowthScale.slowest]
  exact Nat.pow_le_pow_left (show _ + 2 ≤ _ by nlinarith only [two_le]) _
theorem growthScale_le_two_pow_jetOrder : P.growthScale 17 ≤ 2 ^ P.jetOrder := by
  grw [P.growthScale_le_pow, exponentBound, P.pow_le, ← pow_mul',
    P.two_pow_mul_two_pow_le (by norm_num)]
theorem le_jetDegreeBound {c : ℕ} (hc : c ≤ P.growthScale 17 := by (first | exact GrowthScale.two_le _ _ | with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega) | (apply GrowthScale.mul_le; apply Nat.le_of_lt; exact GrowthScale.le_size_of_level_le (s := 2) (by assumption) (by decide); apply GrowthScale.mul_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) : c ≤ P.jetDegreeBound :=
  hc.trans <| P.growthScale_le_two_pow_jetOrder.trans <|
    Nat.pow_le_pow_right two_pos (Nat.le_self_pow three_ne_zero _)
theorem add_eliminationDegree_lt {j : ℕ} (hj : j ≤ (card κ)) :
    P.atlasSize + eliminationDegree (j * (P.jetOrder + 1)) ((card κ) * P.M + 1) < P.jetDegreeBound := by
  let β := j * (P.jetOrder + 1) * ((card κ) * P.M + 1) + 2
  let E := j * (P.jetOrder + 1) + 2
  have N_le := P.card_le_growthScale_zero
  have base_le : P.atlasSize + β ≤ P.growthScale 17 := by
    (have u := GrowthScale.mul_le (GrowthScale.le_size_of_level_le (t := 1) (hj.trans N_le) (by decide)) (GrowthScale.add_le P.jetOrder_le_growthScale_zero (P.growthScale.one_le 0)); have v := GrowthScale.add_le (GrowthScale.mul_le N_le (P.degree_le_growthScale_zero false)) (P.growthScale.one_le 1); have smallPart := GrowthScale.add_le (GrowthScale.mul_le u v) (P.growthScale.two_le 3); exact GrowthScale.add_le (P.growthScale.mono (show 10 ≤ 16 by decide)) (GrowthScale.le_size_of_level_le smallPart (show 4 ≤ 16 by decide)))
  calc _ ≤ P.atlasSize ^ E + β ^ E := Nat.add_le_add_right (Nat.le_self_pow (by omega) _) _
    _ ≤ (P.atlasSize + β) ^ E := pow_add_pow_le bot_le bot_le (by omega)
    _ ≤ 2 ^ (P.jetOrder * (j * (P.jetOrder + 1) + 2)) := by
        grw [base_le, P.growthScale_le_two_pow_jetOrder, pow_mul]
    _ < P.jetDegreeBound := Nat.pow_lt_pow_right one_lt_two <| by
        have le_m : j + 400 ≤ P.jetOrder := by grind [P.mul_add_one_le_jetOrder]
        nlinarith [Nat.mul_le_mul_left (P.jetOrder ^ 2) le_m]
theorem width_pow_le {j : ℕ} (hj : j ≤ (card κ)) : P.width j ^ 18 ≤ 2 ^ P.jetOrder ^ 5 := by
  set d := P.jetDegreeBound
  let E := ((card κ) + 1) * (((card κ) + 2) * 3)
  have two_le : 2 ≤ d := P.le_jetDegreeBound
  have size_le : P.atlasSize ≤ d ^ E :=
    (P.le_jetDegreeBound (c := P.atlasSize)
      (P.growthScale.mono (show 10 ≤ 17 by decide))).trans (Nat.le_self_pow (by positivity) d)
  have degree_le : P.relationDegree j + 1 ≤ d ^ ((card κ) + 1) := Nat.pow_lt_pow_right two_le (by omega)
  have exponent_le : (E + 1) * 18 ≤ P.jetOrder ^ 2 := by
    grw [← P.mul_add_one_le_jetOrder]
    lia
  calc _ ≤ (d ^ E * 2) ^ 18 := by
        grw [width, size_le, degree_le, hj, ← pow_mul, ← pow_mul, mul_two]
    _ ≤ d ^ P.jetOrder ^ 2 := by grw [two_le, ← pow_succ, ← pow_mul, exponent_le]
    _ = 2 ^ P.jetOrder ^ 5 := by rw [show 5 = 3 + 2 from rfl, pow_add, pow_mul, ← jetDegreeBound]
end ShortTangentParameters
end LogTangent
end
