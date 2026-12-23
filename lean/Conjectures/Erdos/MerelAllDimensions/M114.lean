import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M111

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.Marking.Existence
section
open Matrix ProfiniteInt
noncomputable section
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {M N : ℕ} [NeZero M] [NeZero N]
theorem SiegelSpace.intCast_comp_eq_twistChar {k : ℕ} (inverse : (k : ZMod N) = reduce N (cyclotomic σ⁻¹))
    {l l' : ι ⊕ ι → ℤ} (congr : MulVecModEq N (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) l l') :
    (↑) ∘ l = ((↑) ∘ twistChar k l' : _ → ZMod N) := by
  have entries (i) : (l' (.inl i) : ZMod N) = l (.inl i) ∧
      (l' (.inr i) : ZMod N) = reduce N (cyclotomic σ) * l (.inr i) := by
    simpa [fromBlocks_map, fromBlocks_mulVec, smul_one_eq_diagonal] using
      And.intro (congrFun congr (.inl i)).symm (congrFun congr (.inr i)).symm
  have cancel : k * reduce N (cyclotomic σ) = 1 := by simp [inverse, ← map_mul]
  ext (i | i) <;> simp [twistChar, entries, ← mul_assoc, cancel]
open MvPolynomial in
variable (τ) in
theorem SiegelSpace.exists_map_theta_twistChar_eq_mul_theta (dvd : 4 ∣ M) {k : ℕ} (k_odd : Odd k)
    (root : σ.symm (thetaRootOfUnity M) = thetaRootOfUnity M ^ k) :
    ∃ τ' : SiegelSpace ι, ∃ κ ≠ 0, ∀ l : ι ⊕ ι → ℤ,
      σ (τ.theta (twistChar k l · / M) 0) = κ * τ'.theta (l · / M) 0 := by
  let p (l : ι ⊕ ι → ℤ) := σ (τ.theta (twistChar k l · / M) 0)
  let v (c : ThetaChar ι M) (s) : ℤ := (c s).val
  have level (c) : (v c · / M : _ → ℝ) = c.toReal := rfl
  have relations (P) (zero : P ∈ vanishingIdeal ℂ (thetaNullCone ι M)) : eval (p ∘ v) P = 0 :=
    eval_map_theta_twistChar_eq_zero root v (fun τ => zero _ ⟨τ, trivial, .rfl⟩) τ
  have off : IsOffZeroLocus (cuspSupports ι M) (p ∘ v) := by
    let m : ι ⊕ ι → ℕ := Sum.elim 1 fun _ => k
    have odd : ∀ i, Odd (m i) := by simp [m, k_odd]
    have twist (c) : (twistChar k (v c) · / M : _ → ℝ) = fun i => m i * c.toReal i := by
      ext (i | i) <;> simp [twistChar, m, ← level, mul_div_assoc]
    have parity (s) : ∃ c : ThetaChar ι 4, c.parity = s ∧ p (v (c.raiseLevel M)) ≠ 0 := by
      simpa only [p, map_ne_zero, twist, ThetaChar.toReal_raiseLevel dvd] using
        τ.exists_parity_eq_theta_mul_ne_zero odd s
    exact exists_mem_cuspSupports_iff.2 (by simpa using parity)
  obtain ⟨τ', -, κ, κ_ne, map_eq : p ∘ v = κ • τ'.thetaNull M⟩ :=
    (isModularImmersion_thetaNull dvd).mem_coneOver
      ((isBoundary_thetaNull dvd).isSemiproperAt _ off) relations
  refine ⟨τ', κ, κ_ne, fun l => ?_⟩
  let c : ThetaChar ι M := (↑) ∘ l
  obtain ⟨n, reduction⟩ : ∃ n : ℕ, ∀ τ : SiegelSpace ι,
      τ.theta (l · / M) 0 = thetaRootOfUnity M ^ n * τ.theta c.toReal 0 :=
    (exists_unitaryTheta_eq_pow_mul l).imp fun _ eq τ => by simpa using! eq τ 0
  have conjugate : eval (p ∘ ![l, v c]) (X 0 - C (thetaRootOfUnity M ^ n) * X 1) = 0 :=
    eval_map_theta_twistChar_eq_zero root _ (by simp [reduction, level]) τ
  calc p l = thetaRootOfUnity M ^ n * p (v c) := by simpa [sub_eq_zero] using conjugate
    _ = thetaRootOfUnity M ^ n * (κ * τ'.theta c.toReal 0) := congr(_ * $map_eq c)
    _ = κ * τ'.theta (l · / M) 0 := by rw [reduction, mul_left_comm]
variable (σ τ) in
theorem SiegelSpace.exists_map_theta_eq_mul_theta (dvd : 4 ∣ M) :
    ∃ τ' : SiegelSpace ι, ∃ κ ≠ 0, ∀ (d : ℕ) [NeZero d], d ∣ M → ∀ ⦃l l' : ι ⊕ ι → ℤ⦄,
      MulVecModEq (2 * d ^ 2) (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) l l' →
        σ (τ.theta (l · / d) 0) = κ * τ'.theta (l' · / d) 0 := by
  let k := (reduce (2 * M ^ 2) (cyclotomic σ⁻¹)).val
  have coprime : k.Coprime (2 * M ^ 2) :=
    ZMod.val_coe_unit_coprime ((isUnit_cyclotomic σ⁻¹).map (reduce _)).unit
  have root : σ.symm (thetaRootOfUnity M) = thetaRootOfUnity M ^ k :=
    map_eq_pow_cyclotomic σ⁻¹ isPrimitiveRoot_thetaRootOfUnity.pow_eq_one
  obtain ⟨τ', κ, κ_ne, value⟩ := exists_map_theta_twistChar_eq_mul_theta τ dvd
    coprime.coprime_mul_right_right.odd_of_right root
  refine ⟨τ', κ, κ_ne, fun d _ ⟨m, M_eq⟩ l l' congr => ?_⟩
  have m_ne : m ≠ 0 := right_ne_zero_of_mul (M_eq.symm.trans_ne (NeZero.ne M))
  have scale (x : ι ⊕ ι → ℤ) : (x · / d : _ → ℝ) = ((m • x) · / M : _ → ℝ) :=
    funext (by simp [M_eq, field])
  have modulus_dvd : 2 * d ^ 2 ∣ 2 * M ^ 2 := ⟨m ^ 2, by rw [M_eq]; ring⟩
  have inverse : (k : ZMod (2 * d ^ 2)) = reduce _ (cyclotomic σ⁻¹) := by
    rw [← castHom_reduce modulus_dvd, ZMod.castHom_apply, ZMod.natCast_val]
  calc σ (τ.theta (l · / d) 0) = σ (τ.theta (twistChar k l' · / d) 0) := by
        rw [τ.theta_intCast_div_congr (intCast_comp_eq_twistChar inverse congr)]
    _ = σ (τ.theta (twistChar k (m • l') · / M) 0) :=
        congrArg (σ <| τ.theta · 0) (funext (by simp [twistChar, M_eq, field]))
    _ = κ * τ'.theta (l' · / d) 0 := by rw [value, scale]
theorem Siegel.map_reduce_thetaNullStabilizer {γ} (mem : γ ∈ thetaNullStabilizer ι M) :
    (γ.1.map (↑)).map (reduce (2 * M)) = 1 := by
  simpa [Function.comp_def] using! mem.1
theorem SiegelSpace.exists_isMarking_reduce_eq (σ : ℂ ≃+* ℂ) (τ : SiegelSpace ι) (N : ℕ) [NeZero N] :
    ∃ τ' u, IsMarking σ τ τ' u ∧ u.map (reduce N) = (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt).map (reduce N) := by
  let M := largeThetaLevel (Fintype.card ι) * N
  have large : largeThetaLevel (Fintype.card ι) ∣ M := dvd_mul_right ..
  choose W κ κ_ne map_theta using fun n : ℕ+ =>
    exists_map_theta_eq_mul_theta σ τ ((four_dvd_of_largeThetaLevel_dvd large).mul_right n)
  have nulls (n) : (W n).thetaNull M = (κ 1 / κ n) • (W 1).thetaNull M := funext fun c => by
    have unit : IsUnit (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) := by simp [isUnit_iff_isUnit_det, (isUnit_cyclotomic σ).pow]
    obtain ⟨l, image⟩ := exists_mulVecModEq_of_isUnit unit (2 * M ^ 2) fun s => (c s).val
    have value (n) : σ (τ.theta (l · / M) 0) = κ n * (W n).thetaNull M c :=
      map_theta n M (dvd_mul_right ..) image
    simp [div_mul_eq_mul_div, ← value 1, value n, κ_ne]
  have related (n) : ∃ γ ∈ thetaNullStabilizer ι M, γ • W n = W 1 ∧
      ∀ x, (W n).theta x 0 = κ 1 / κ n * (W 1).theta (γ.1.map (↑) *ᵥ x) 0 :=
    exists_mem_thetaNullStabilizer_theta_eq_mul large (nulls n)
  choose γ mem _ law using related
  let V (n) := (γ n).1.map (↑) * (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt)
  obtain ⟨u, cluster⟩ := exists_clusterPt_map_reduce V
  have similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _ := ext_map_reduce fun d _ => by
    obtain ⟨n, -, near⟩ := cluster d
    have twist : (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt)ᵀ * J ι _ * (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) = cyclotomic σ • J ι _ := by
      simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
    have form : (V n)ᵀ * J ι _ * V n = cyclotomic σ • J ι _ := by
      simp [V, ↓pullback_mul, (τ.isMarking_one_smul (γ n)).similitude, twist]
    simp only [← form, Matrix.map_mul, transpose_map, near]
  have conj : IsConjugateFunction σ u (τ.theta · 0) (κ 1 * (W 1).theta · 0) := by
    intro d _ l l' congr
    obtain ⟨n, dvd, near⟩ := cluster (2 * d ^ 2)
    obtain ⟨m, image⟩ := exists_mulVecModEq (2 * d ^ 2) (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) l
    have product : MulVecModEq (2 * d ^ 2) (V n) l l' := by rwa [MulVecModEq, near]
    have same : (↑) ∘ ((γ n).1 *ᵥ m) = ((↑) ∘ l' : _ → ZMod (2 * d ^ 2)) :=
      (mulVecModEq_map_intCast ..).symm.trans (image.mul_iff.1 product)
    calc σ (τ.theta (l · / d) 0) = κ n * (W n).theta (m · / d) 0 :=
          map_theta n d (.mul_left (.trans ⟨2 * d, by ring⟩ dvd) M) image
      _ = κ 1 * (W 1).theta (((γ n).1 *ᵥ m) · / d) 0 := by
          rw [law, map_intCast_mulVec_div]
          field [κ_ne n]
      _ = κ 1 * (W 1).theta (l' · / d) 0 := by rw [(W 1).theta_intCast_div_congr same]
  have doubled : IsConjugateFunction σ u (τ.thetaBasis 2 · 0) (κ 1 • ((W 1).thetaBasis 2 · 0)) := by
    simpa only [thetaBasis_zero] using! conj.comp_nsmul 2
  obtain ⟨n, -, near⟩ := cluster N
  refine ⟨W 1, u, isMarking_of_isConjugateFunction similitude
    (Submodule.smul_mem _ _ (thetaBasis_mem_thetaFunctions even_two 0)) doubled, ?_⟩
  have trivial : ((γ n).1.map (↑)).map (reduce N) = 1 := map_reduce_eq_one_of_dvd
    ((dvd_mul_left N _).mul_left 2) (Siegel.map_reduce_thetaNullStabilizer (mem n))
  rw [← near, Matrix.map_mul, trivial, one_mul]
theorem SiegelSpace.exists_isMarking_reduce_eq_one (fixes : reduce N (cyclotomic σ) = 1) (τ : SiegelSpace ι) :
    ∃ τ' u, IsMarking σ τ τ' u ∧ u.map (reduce N) = 1 := by
  simpa [fromBlocks_map, map_smul', fixes] using exists_isMarking_reduce_eq σ τ N
theorem SiegelSpace.exists_isMarking_of_map_thetaNull (large : largeThetaLevel (Fintype.card ι) ∣ M)
    (fixed : σ (thetaRootOfUnity M) = thetaRootOfUnity M)
    (nulls : Proportional (τ'.thetaNull M) (σ ∘ τ.thetaNull M)) :
    ∃ u, IsMarking σ τ τ' u ∧ u.map (reduce (2 * M)) = 1 := by
  obtain ⟨W, u, hu, level⟩ := exists_isMarking_reduce_eq_one
    ((reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).2 fixed) τ
  obtain ⟨γ, mem, rfl⟩ :=
    (proportional_thetaNull_iff large).1 ((hu.proportional_thetaNull level).trans nulls.symm)
  refine ⟨γ.1.map (↑) * u, by simpa using hu.trans (W.isMarking_one_smul γ), ?_⟩
  rw [Matrix.map_mul, Siegel.map_reduce_thetaNullStabilizer mem, one_mul]
  exact map_reduce_eq_one_of_dvd ⟨M, by ring⟩ level
theorem SiegelSpace.exists_isMarking (σ : ℂ ≃+* ℂ) (τ : SiegelSpace ι) : ∃ τ' u, IsMarking σ τ τ' u :=
  let ⟨τ', u, hu, _⟩ := exists_isMarking_reduce_eq σ τ 1
  ⟨τ', u, hu⟩
variable (τ N) in
def SiegelSpace.levelStabilizer : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ∃ u, IsMarking σ τ τ u ∧ u.map (reduce N) = 1}
  one_mem' := ⟨1, τ.isMarking_one, by simp⟩
  mul_mem' := fun ⟨u, hu, congr⟩ ⟨v, hv, congr'⟩ => ⟨u * v, hv.trans hu, by simp [congr, congr']⟩
  inv_mem' := fun ⟨u, hu, congr⟩ =>
    ⟨u⁻¹, hu.symm, by simpa using map_reduce_inv_mul (v := 1) hu.isUnit (by simp [congr])⟩
theorem SiegelSpace.IsMarking.inv_mul_mem_levelStabilizer {σ' u'} (hu : IsMarking σ τ τ' u)
    (hu' : IsMarking σ' τ τ' u') (congr : u.map (reduce N) = u'.map (reduce N)) :
    σ'⁻¹ * σ ∈ τ.levelStabilizer N :=
  ⟨_, hu.trans hu'.symm, map_reduce_inv_mul hu'.isUnit congr⟩
theorem SiegelSpace.levelStabilizer_anti (dvd : M ∣ N) : τ.levelStabilizer N ≤ τ.levelStabilizer M :=
  fun _ ⟨u, hu, congr⟩ => ⟨u, hu, map_reduce_eq_one_of_dvd dvd congr⟩
theorem SiegelSpace.IsPolarizedQuotient.levelStabilizer_le {κ : Type} [Fintype κ] [DecidableEq κ]
    {W : SiegelSpace κ}
    {δ m : ℕ} [NeZero δ] [NeZero m] {π} (hπ : W.IsPolarizedQuotient τ π δ) (hm : 3 ≤ m) :
    W.levelStabilizer (δ * m) ≤ τ.levelStabilizer m := by
  rintro g ⟨v, hv, congr⟩
  let e := Int.castRingHom ProfiniteInt
  obtain ⟨y, v_eq : v = 1 + (δ * m) • y⟩ := (map_reduce_eq_one_iff (δ * m)).1 congr
  let u := 1 + m • (π.map e * (y * (SiegelSpace.symplecticAdjoint π).map e))
  have cast_eq : π.map e * (SiegelSpace.symplecticAdjoint π).map e = δ • 1 := by simpa using congr(e.mapMatrix $hπ.mul_adjoint)
  have scaled : π.map e * (v * (SiegelSpace.symplecticAdjoint π).map e) = δ • u := by
    simp [u, v_eq, cast_eq, Matrix.mul_add, Matrix.add_mul, mul_smul, -nsmul_eq_mul, -nsmul_one]
  have commute : Commute v (((SiegelSpace.symplecticAdjoint π) * π).map e) := hv.commute_of_reduce_eq_one
    (hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos δ))) congr hπ.isProjection.hom
  have comm : v * (SiegelSpace.symplecticAdjoint π).map e = (SiegelSpace.symplecticAdjoint π).map e * u := smul_right_injective _ (NeZero.ne (δ : ℤ)) <| by
    simpa [Matrix.mul_assoc, cast_eq, scaled, -nsmul_eq_mul, -nsmul_one] using
      congr($commute.eq * (SiegelSpace.symplecticAdjoint π).map e)
  have form : (SiegelSpace.symplecticAdjoint π)ᵀ * -J κ ℤ * (SiegelSpace.symplecticAdjoint π) = δ • -J ι ℤ := by
    rw [transpose_mul_neg_J_mul, symplecticAdjoint_symplecticAdjoint, hπ.mul_adjoint,
      mul_smul_comm, mul_one]
  have pulled := hv.comap hπ.hom.symplecticAdjoint hπ.hom.symplecticAdjoint comm
  rw [form, IsTorusMarking.nsmul_iff] at pulled
  exact ⟨u, pulled, (map_reduce_eq_one_iff m).2 ⟨_, rfl⟩⟩
variable (τ) in
def SiegelSpace.HasAlgebraicModuli : Prop := (τ.levelStabilizer 1).FiniteIndex
variable (N) in
theorem SiegelSpace.index_levelStabilizer_mem_Icc_pow_mul {d : ℕ}
    (index : (τ.levelStabilizer M).index ∈ Set.Icc 1 d) :
    (τ.levelStabilizer N).index ∈ Set.Icc 1 (N ^ Fintype.card (ι ⊕ ι) ^ 2 * d) := by
  let H := τ.levelStabilizer M
  choose u hu _ using fun σ : H => σ.2
  let residue (σ : H) := (u σ).map (reduce N)
  have fibre (a b : H) (same : residue a = residue b) : b.1⁻¹ * a ∈ τ.levelStabilizer N :=
    (hu a).inv_mul_mem_levelStabilizer (hu b) same
  have count : Nat.card (Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod N)) = N ^ Fintype.card (ι ⊕ ι) ^ 2 := by
    simp [Matrix, ← pow_mul, sq]
  rw [← Subgroup.relIndex_top_right] at index ⊢
  exact Subgroup.relIndex_mem_Icc_trans
    (count ▸ Subgroup.index_mem_Icc_of_fibers residue fibre) index
theorem SiegelSpace.index_levelStabilizer_mem_Icc_size {σ : GrowthScale} {s r : ℕ} (hσ : σ.DimAbsorbs (2 ^ ·))
    (card_le : Fintype.card ι ≤ σ.dim s)
    (index : (τ.levelStabilizer M).index ∈ Set.Icc 1 (σ s)) (N_le : N ≤ σ (s + r)) :
    (τ.levelStabilizer N).index ∈ Set.Icc 1 (σ (s + r + 8)) :=
  Set.Icc_subset_Icc_right (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) (index_levelStabilizer_mem_Icc_pow_mul N index)
theorem SiegelSpace.hasAlgebraicModuli_of_finiteIndex {H : Subgroup (ℂ ≃+* ℂ)} (le : H ≤ τ.levelStabilizer M)
    (pos : 0 < H.index) : τ.HasAlgebraicModuli :=
  have : H.FiniteIndex := ⟨pos.ne'⟩
  Subgroup.finiteIndex_of_le (le.trans (levelStabilizer_anti (one_dvd M)))
end
end
end

-- Lib.Theta.Marking.FieldOfModuli
section
open Matrix ProfiniteInt NumberField Module
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι} {u u' : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  {x x' : ι ⊕ ι → ℝ} {τ₁ : SiegelSpace ι'}
theorem SiegelSpace.IsMarking.eq_of_reduce_eq (hu : IsMarking σ τ τ' u) (hu' : IsMarking σ τ τ' u') {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (congr : u.map (reduce n) = u'.map (reduce n)) : u = u' := by
  have marking : IsMarking 1 τ τ (u'⁻¹ * u) := by simpa using hu.trans hu'.symm
  have eq_one : u'⁻¹ * u = 1 := by
    simpa using τ.isMarking_one.intertwines_of_reduce_eq_one marking hn (by simp)
      (map_reduce_inv_mul hu'.isUnit congr) (isComplexTorusHom_one _)
  rw [← one_mul u, ← hu'.mul_inv, mul_assoc, eq_one, mul_one]
theorem SiegelSpace.IsConjugatePoint.mulVec_of_reduce_eq_one (hx : IsConjugatePoint σ τ τ u x x')
    (hu : IsMarking σ τ τ u) {u₁} (hu₁ : IsMarking σ τ₁ τ₁ u₁) (congr : u.map (reduce 32) = 1)
    (congr₁ : u₁.map (reduce 32) = 1) {φ}
    (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    IsConjugatePoint σ τ₁ τ₁ u₁ (φ.map (↑) *ᵥ x) (φ.map (↑) *ᵥ x') :=
  hx.mulVec hu hφ hφ (hu.intertwines_of_reduce_eq_one hu₁ (by decide) congr congr₁ hφ)
variable {M N : ℕ} [NeZero M] [NeZero N] {k : IntermediateField ℚ ℂ}
theorem SiegelSpace.fixingSubgroup_le_levelStabilizer (large : largeThetaLevel (Fintype.card ι) ∣ M)
    (root : thetaRootOfUnity M ∈ k)
    (ratios : HasRatiosIn k (τ.thetaNull M)) :
    fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ τ.levelStabilizer (2 * M) :=
  fun _ fixes => exists_isMarking_of_map_thetaNull large (fixes ⟨_, root⟩) <|
    ratios.proportional_comp fixes
variable (τ N) in
noncomputable abbrev SiegelSpace.fieldOfModuli : IntermediateField ℚ ℂ :=
  FixedPoints.intermediateField (τ.levelStabilizer N)
theorem SiegelSpace.hasRatiosIn_fieldOfModuli : HasRatiosIn (τ.fieldOfModuli (2 * M ^ 2)) (τ.thetaNull M) :=
  fun c c' ⟨_, _, hu, congr⟩ => (hu.proportional_thetaNull congr).map_div_eq c c'
theorem SiegelSpace.thetaRootOfUnity_mem_fieldOfModuli [Nonempty ι] :
    thetaRootOfUnity M ∈ τ.fieldOfModuli (2 * M ^ 2) := fun ⟨_, _, hu, congr⟩ =>
  (reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).1
    (hu.reduce_cyclotomic_eq_one τ.isRiemannForm_neg_J.det_ne_zero congr)
theorem fixedPoints_le_of_fixingSubgroup_le {H : Subgroup (ℂ ≃+* ℂ)}
    (le : fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ H) :
    FixedPoints.intermediateField H ≤ k := fun _ fixed ↦
  k.mem_of_forall_ringEquiv_eq fun σ fixes ↦ fixed ⟨σ, le ((mem_fixingSubgroup_iff _).2 fixes)⟩
theorem numberField_fixedPoints {H : Subgroup (ℂ ≃+* ℂ)} {d : ℕ}
    (index : H.index ∈ Set.Icc 1 d) :
    NumberField (FixedPoints.intermediateField (F := ℚ) (E := ℂ) H) ∧
      finrank ℚ (FixedPoints.intermediateField (F := ℚ) (E := ℂ) H) ≤ d :=
  have : H.FiniteIndex := ⟨Nat.ne_zero_of_lt index.1⟩
  ⟨{}, (IntermediateField.finrank_fixedPoints_le_index H).trans index.2⟩
theorem SiegelSpace.hasAlgebraicModuli_of_fixingSubgroup_le [FiniteDimensional ℚ k]
    (le : fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ τ.levelStabilizer N) : τ.HasAlgebraicModuli :=
  hasAlgebraicModuli_of_finiteIndex le (finrank_pos.trans_eq (k.finrank_eq_index_fixingSubgroup _))
variable (M) in
theorem SiegelSpace.HasAlgebraicModuli.hasRatiosIn (hτ : τ.HasAlgebraicModuli) :
    HasRatiosIn (algebraicClosure ℚ ℂ) (τ.thetaNull M) :=
  have index :
      (τ.levelStabilizer (2 * M ^ 2)).index ∈ Set.Icc 1 (_ * (τ.levelStabilizer 1).index) :=
    index_levelStabilizer_mem_Icc_pow_mul _ ⟨hτ.index_ne_zero.bot_lt, le_rfl⟩
  have : NumberField (τ.fieldOfModuli (2 * M ^ 2)) := (numberField_fixedPoints index).1
  fun c c' => le_algebraicClosure ℚ ℂ _ (hasRatiosIn_fieldOfModuli c c')
variable {H : Subgroup (ℂ ≃+* ℂ)}
variable (τ H) in
def SiegelSpace.fixedBy : AddSubgroup (ι ⊕ ι → ℝ) :=
  .ofSub
    {x | ∀ σ ∈ H, ∀ u, IsMarking σ τ τ u → u.map (reduce 32) = 1 → IsConjugatePoint σ τ τ u x x}
    ⟨0, fun _ _ _ _ _ => isConjugatePoint_zero⟩
    fun _ hx _ hy σ hσ u hu congr => (hx σ hσ u hu congr).sub hu (hy σ hσ u hu congr)
theorem SiegelSpace.fixedBy_anti {H' : Subgroup (ℂ ≃+* ℂ)} (le : H ≤ H') : τ.fixedBy H' ≤ τ.fixedBy H :=
  fun _ hx σ hσ => hx σ (le hσ)
theorem SiegelSpace.mem_fixedBy_of_exists_isMarking (fixed : ∀ σ ∈ H, ∃ u, IsMarking σ τ τ u ∧
    u.map (reduce 32) = 1 ∧ IsConjugatePoint σ τ τ u x x) : x ∈ τ.fixedBy H := by
  intro σ hσ u hu congr
  obtain ⟨v, hv, level, conj⟩ := fixed σ hσ
  rwa [hu.eq_of_reduce_eq hv (by decide) (congr.trans level.symm)]
theorem SiegelSpace.div_mem_fixedBy (le : H ≤ τ.levelStabilizer N) (dvd : 32 ∣ N) (l : ι ⊕ ι → ℤ) :
    (l · / N : _ → ℝ) ∈ τ.fixedBy H := by
  refine mem_fixedBy_of_exists_isMarking fun σ hσ => ?_
  obtain ⟨u, hu, level⟩ := le hσ
  exact ⟨u, hu, map_reduce_eq_one_of_dvd dvd level,
    hu.isConjugatePoint_div_iff.2 (by rw [MulVecModEq, level, one_mulVec])⟩
theorem SiegelSpace.IsMarking.mem_levelStabilizer_of_conj {ρ} (hu : IsMarking σ τ τ' u)
    (mem : σ⁻¹ * ρ * σ ∈ τ.levelStabilizer N) : ρ ∈ τ'.levelStabilizer N := by
  obtain ⟨w, hw, congr⟩ := mem
  have marking : IsMarking (σ⁻¹ * ρ) τ' τ (w * u⁻¹) := by simpa using hu.symm.trans hw
  simpa using marking.inv_mul_mem_levelStabilizer hu.symm (by simp [congr])
variable (hx : x ∈ τ.fixedBy H)
include hx
theorem SiegelSpace.IsConjugatePoint.mem_fixedBy (conj : IsConjugatePoint σ τ τ' u x x')
    (hu : IsMarking σ τ τ' u) {H'}
    (le : ∀ ρ ∈ H', σ⁻¹ * ρ * σ ∈ H) : x' ∈ τ'.fixedBy H' := by
  intro ρ hρ w hw congr
  have hv : IsMarking (σ⁻¹ * ρ * σ) τ τ (u⁻¹ * (w * u)) := (hu.trans hw).trans hu.symm
  have fixed := hx _ (le ρ hρ) _ hv (map_reduce_inv_mul hu.isUnit (by simp [congr]))
  have back : IsConjugatePoint σ⁻¹ τ' τ u⁻¹ x' x := conj.symm hu.inv_mul
  simpa [mul_assoc, (isUnit_iff_isUnit_det u).1 hu.isUnit] using
    back.trans hu.symm (hv.trans hu) (fixed.trans hv hu conj)
variable (le : H ≤ τ.levelStabilizer 32)
include le
theorem SiegelSpace.hasRatiosIn_of_mem_fixedBy :
    HasRatiosIn (FixedPoints.intermediateField (F := ℚ) (E := ℂ) H) (τ.thetaBasis 4 x) := by
  rintro c c' ⟨σ, hσ⟩
  obtain ⟨u, hu, congr⟩ := le hσ
  exact ((hu.isConjugatePoint_iff_proportional dvd_rfl congr).1 (hx σ hσ u hu congr)).map_div_eq
    c c'
omit hx le in
theorem SiegelSpace.mem_fixedBy_fixingSubgroup_iff
    (le : fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ τ.levelStabilizer 32) :
    x ∈ τ.fixedBy (fixingSubgroup _ (k : Set ℂ)) ↔ HasRatiosIn k (τ.thetaBasis 4 x) := by
  constructor
  ·
    intro fixed
    exact (hasRatiosIn_of_mem_fixedBy fixed le).mono (fixedPoints_le_of_fixingSubgroup_le le_rfl)
  ·
    intro ratios σ fixes u hu congr
    have same : Proportional (τ.thetaBasis 4 x) (σ ∘ τ.thetaBasis 4 x) :=
      ratios.proportional_comp fixes
    exact (hu.isConjugatePoint_iff_proportional dvd_rfl congr).2 same
theorem SiegelSpace.mulVec_mem_fixedBy {φ} (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    φ.map (↑) *ᵥ x ∈ τ₁.fixedBy H := by
  intro σ hσ u₁ hu₁ congr₁
  obtain ⟨u, hu, congr⟩ := le hσ
  exact (hx σ hσ u hu congr).mulVec_of_reduce_eq_one hu hu₁ congr congr₁ hφ
end
end

-- Lib.Theta.Height.GoodReduction
section
open Matrix Real ProfiniteInt NumberField Module
namespace SiegelSpace
variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ]
  {τ τ' : SiegelSpace ι} {v : Valuation ℂ Γ}
variable (τ v) in
structure HasGoodThetaReduction : Prop where
  apply_two : v 2 = 1
  exists_parity_eq : ∀ s, ∃ c, c.parity = s ∧ v (τ.thetaNull 4 c) = maxValue v (τ.thetaNull 4)
variable (v) in
theorem valuation_thetaRootOfUnity : v (thetaRootOfUnity 4) = 1 :=
  map_eq_one_of_pow_eq_one v (NeZero.ne _) isPrimitiveRoot_thetaRootOfUnity.pow_eq_one
variable (τ) in
theorem prod_valuation_le_prod_maxValue (two : v 2 = 1) (c : Fin 4 → ThetaChar ι 4)
    (hc : ∑ j, (c j).parity = 0) (s w z u : ι ⊕ ι → ℝ) :
    ∏ j, v ((unitaryThetaVector τ 4) (![s + w, s - w, z + u, z - u] j) (c j)) ≤
      ∏ j, (maxValue v (unitaryThetaVector τ 4 (![s + z, s - z, w + u, w - u] j))) := by
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum (by decide) hc
  have term (η) : v (thetaRootOfUnity 4 ^ k η *
      ∏ j, (unitaryThetaVector τ 4) (![s + z, s - z, w + u, w - u] j) (e η j)) ≤
        ∏ j, (maxValue v (unitaryThetaVector τ 4 (![s + z, s - z, w + u, w - u] j))) := by
    simpa [valuation_thetaRootOfUnity] using Finset.prod_le_prod fun j _ => le_maxValue v ((unitaryThetaVector τ 4) _) _
  simpa [← relation, two] using v.map_sum_le (s := .univ) fun η _ => term η
namespace HasGoodThetaReduction
variable (good : τ.HasGoodThetaReduction v)
include good
theorem of_sameReduction (same : v.SameReduction (τ.thetaNull 4) (τ'.thetaNull 4)) :
    τ'.HasGoodThetaReduction v :=
  ⟨good.apply_two, fun s => (good.exists_parity_eq s).imp fun _ => .imp_right same.eq_maxValue⟩
theorem maxValue_parallelogram (x y : ι ⊕ ι → ℝ) :
    (maxValue v (unitaryThetaVector τ 4 (x + y))) * (maxValue v (unitaryThetaVector τ 4 (x - y))) * (maxValue v (unitaryThetaVector τ 4 0)) ^ 2 = (maxValue v (unitaryThetaVector τ 4 x)) ^ 2 * (maxValue v (unitaryThetaVector τ 4 y)) ^ 2 := by
  choose c largest using fun p => exists_eq_maxValue v ((unitaryThetaVector τ 4) p)
  choose n parity null using good.exists_parity_eq
  apply le_antisymm
  ·
    simpa [Fin.prod_univ_four, largest, null, sq, mul_assoc] using
      τ.prod_valuation_le_prod_maxValue good.apply_two
        ![c (x + y), c (x - y), n (c (x + y)).parity, n (c (x - y)).parity]
        (by simp [Fin.sum_univ_four, parity, add_assoc, add_left_comm, ZModModule.add_self]) x y 0 0
  ·
    simpa [Fin.prod_univ_four, largest, sq, mul_assoc] using
      τ.prod_valuation_le_prod_maxValue good.apply_two ![c x, c x, c y, c y]
        (by simp [Fin.sum_univ_four, ZModModule.add_self]) x 0 y 0
theorem exists_integral_addition (r c d : ThetaChar ι 4) :
    ∃ (ε : ThetaChar ι 2 → (Valuation.valuationSubring v)) (e : ThetaChar ι 2 → Fin 4 → ThetaChar ι 4), ∀ x y,
      τ.thetaNull 4 r ^ 2 * (unitaryThetaVector τ 4) (x + y) c * (unitaryThetaVector τ 4) (x - y) d =
        ∑ η, ε η * ∏ j, (unitaryThetaVector τ 4) (![x, x, y, y] j) (e η j) := by
  obtain ⟨a, parity, largest⟩ := good.exists_parity_eq (-(c.parity + d.parity + r.parity))
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum (by decide)
    (c := ![c, d, r, a]) (by simp [Fin.sum_univ_four, parity, -neg_add_rev])
  let D := 2 ^ Fintype.card ι * τ.thetaNull 4 a
  have riemann (x y) : D * τ.thetaNull 4 r * (unitaryThetaVector τ 4) (x + y) c * (unitaryThetaVector τ 4) (x - y) d =
      ∑ η, thetaRootOfUnity 4 ^ k η * ∏ j, (unitaryThetaVector τ 4) (![x, x, y, y] j) (e η j) := by
    simpa [D, Fin.prod_univ_four, mul_comm, mul_left_comm, mul_assoc] using relation τ x y 0 0
  have size : v (τ.thetaNull 4 r) ≤ v D := by simp [D, good.apply_two, largest, le_maxValue]
  obtain ⟨ρ, factor⟩ : ∃ ρ : (Valuation.valuationSubring v), ρ * D = τ.thetaNull 4 r :=
    (ValuationSubring.valuation_le_iff ..).1 ((v.isEquiv_valuation_valuationSubring ..).1 size)
  let ζ : (Valuation.valuationSubring v) := ⟨_, (valuation_thetaRootOfUnity v).le⟩
  refine ⟨(ρ * ζ ^ k ·), e, fun x y => ?_⟩
  calc τ.thetaNull 4 r ^ 2 * (unitaryThetaVector τ 4) (x + y) c * (unitaryThetaVector τ 4) (x - y) d
    _ = ρ * (D * τ.thetaNull 4 r * (unitaryThetaVector τ 4) (x + y) c * (unitaryThetaVector τ 4) (x - y) d) := by
      simp only [sq, ← mul_assoc, factor]
    _ = _ := by simp [riemann, Finset.mul_sum, ζ, mul_assoc (ρ : ℂ)]
theorem isDefinedOver_sub {I : Type} [Nonempty I] {A : Subalgebra (Valuation.valuationSubring v) (I → (Valuation.valuationSubring v))} [IsLocalRing A]
    {x y : I → ι ⊕ ι → ℝ} (hx : v.IsDefinedOver A fun T ↦ ⟦(unitaryThetaVector τ 4) (x T)⟧)
    (hy : v.IsDefinedOver A fun T ↦ ⟦(unitaryThetaVector τ 4) (y T)⟧) :
    v.IsDefinedOver A fun T ↦ ⟦(unitaryThetaVector τ 4) (x T - y T)⟧ := by
  obtain ⟨o⟩ := ‹Nonempty I›
  rw [Valuation.isDefinedOver_iff o] at *
  obtain ⟨s, a, hs, size_x : v (a o) * (maxValue v (unitaryThetaVector τ 4 (x o))) = 1⟩ := hx
  obtain ⟨t, b, ht, size_y : v (b o) * (maxValue v (unitaryThetaVector τ 4 (y o))) = 1⟩ := hy
  obtain ⟨c, largest⟩ := exists_eq_maxValue v ((unitaryThetaVector τ 4) (x o + y o))
  obtain ⟨r, null⟩ := exists_eq_maxValue v (τ.thetaNull 4)
  choose ε e formula using good.exists_integral_addition r c
  set ν := τ.thetaNull 4 r ^ 2
  let u (d) : A := ∑ η, ε d η • ∏ j, ![s, s, t, t] j (e d η j)
  refine ⟨u, fun T => (a T * b T) ^ 2 * (ν * (unitaryThetaVector τ 4) (x T + y T) c), fun T d => ?_, ?_⟩
  ·
    calc ((u d).1 T : ℂ)
      _ = (a T * b T) ^ 2 * ∑ η, ε d η * ∏ j, (unitaryThetaVector τ 4) (![x T, x T, y T, y T] j) (e d η j) := by
        simp [u, hs, ht, Finset.mul_sum, Fin.prod_univ_four, sq, mul_comm, mul_left_comm,
          mul_assoc]
      _ = (a T * b T) ^ 2 * (ν * (unitaryThetaVector τ 4) (x T + y T) c * (unitaryThetaVector τ 4) (x T - y T) d) := by rw [formula]
      _ = _ := (mul_assoc ..).symm
  calc _ = v (a o * b o) ^ 2 * ((maxValue v (unitaryThetaVector τ 4 (x o + y o))) * (maxValue v (unitaryThetaVector τ 4 (x o - y o))) * (maxValue v (unitaryThetaVector τ 4 0)) ^ 2) := by
        simp [ν, null, largest, mul_comm, mul_left_comm, mul_assoc]
    _ = (v (a o) * (maxValue v (unitaryThetaVector τ 4 (x o)))) ^ 2 * (v (b o) * (maxValue v (unitaryThetaVector τ 4 (y o)))) ^ 2 := by
        simp only [good.maxValue_parallelogram, map_mul, mul_pow, mul_mul_mul_comm]
    _ = 1 := by simp [size_x, size_y]
theorem sub_mem_intVectors_of_sameReduction {n : ℕ} (unit : v n = 1) {x x' : ι ⊕ ι → ℝ}
    (same : v.SameReduction (τ.thetaBasis 4 x) (τ.thetaBasis 4 x'))
    (torsion : n • (x' - x) ∈ intVectors _) : x' - x ∈ intVectors _ := by
  let U (y) : MulAction.orbitRel.Quotient ℂˣ _ := ⟦τ.thetaBasis 4 y⟧
  have lefschetz {y y'} : U y' = U y ↔ y' - y ∈ intVectors _ :=
    Units.mk_eq_mk_iff.trans (proportional_thetaBasis_iff dvd_rfl)
  refine lefschetz.1 <| same.eq_of_torsion rfl rfl (fun hx hy ↦ ?_) unit <|
    lefschetz.2 (by rwa [add_sub_cancel_left])
  simpa only [← smul_sub] using! good.isDefinedOver_sub hx hy
end HasGoodThetaReduction
theorem outsideFewPlaces_hasGoodThetaReduction_of_hasRatiosIn {k : IntermediateField ℚ ℂ}
    [NumberField k] (mem : HasRatiosIn k (τ.thetaNull 4)) :
    OutsideFewPlaces
      (2 * 2 + (16 ^ Fintype.card ι) ^ 2 * (finrank ℚ k * absLogHeight (τ.thetaNull 4)))
      fun w => τ.HasGoodThetaReduction w.v.valuation := by
  have odd : OutsideFewPlaces (2 * 2) (2 < ·.l) := mod_cast OutsideFewPlaces.natCast_lt 2
  have integral := mem.outsideFewPlaces_apply_le_one
  have card : Fintype.card (ThetaChar ι 4) = 16 ^ Fintype.card ι := by simp [pow_add, ← mul_pow]
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at integral
  refine (odd.and integral).mono fun w ⟨odd, integral⟩ => ⟨?two, fun s => ?nulls⟩
  case two => exact NNReal.eq (w.v.isPadic_abs.apply_two_eq_one_of_ne_two odd.ne')
  case nulls =>
    obtain ⟨c, parity, ne_zero⟩ := τ.exists_parity_eq_thetaNull_ne_zero s
    exact ⟨c, parity, (Valuation.eq_maxValue_iff ne_zero).2 fun a => integral (a, c)⟩
variable {p : ℕ} [Fact p.Prime] {w : PadicPlace p}
variable (τ w) in
theorem coe_maxValue_eq_exp_logMaxTheta (x : ι ⊕ ι → ℝ) :
    maxValue w.valuation ((unitaryThetaVector τ 4) x) = exp (τ.logMaxTheta w.abs 4 x) := by
  simp [τ.exp_logMaxTheta w.abs (by decide : Even 4), maxValue, Finset.sup_univ_eq_ciSup]
theorem exists_localHeightDiff_pos (odd : p ≠ 2) (bad : ¬ τ.HasGoodThetaReduction w.valuation) :
    ∃ l : ι ⊕ ι → ℤ, 0 < τ.localHeightDiff w.abs 2 (l · / (4 : ℕ)) := by
  contrapose! bad with nonpos
  refine ⟨NNReal.eq (w.isPadic_abs.apply_two_eq_one_of_ne_two odd), fun s => ?_⟩
  obtain ⟨c, parity, large⟩ := τ.exists_parity_eq_and_le w.abs even_two dvd_rfl nonpos s
  refine ⟨c, parity, (le_maxValue ..).antisymm (NNReal.coe_le_coe.1 ?_)⟩
  exact large.trans_eq' (by simpa using (τ.coe_maxValue_eq_exp_logMaxTheta w 0).symm)
theorem HasGoodThetaReduction.coe_maxValue_thetaBasis
    (good : τ.HasGoodThetaReduction w.valuation) (x) : maxValue w.valuation (τ.thetaBasis 4 x) =
      exp (τ.logMaxTheta w.abs 4 0 + (4 ^ 2 : ℕ) * τ.canonicalLocalHeight w.abs x) := by
  let L := τ.logMaxTheta w.abs 4
  have law (a b) : L (a + b) + L (a - b) + 2 * L 0 = 2 * L a + 2 * L b := by
    simpa [coe_maxValue_eq_exp_logMaxTheta, sq, two_mul, ← exp_add, -unitaryThetaVector_zero] using
      congrArg NNReal.toReal (good.maxValue_parallelogram a b)
  let q := QuadraticMap.ofParallelogram (L · - L 0) fun a b => by linear_combination law a b
  have value (y) : L y = L 0 + q y := (add_sub_cancel ..).symm
  have canonical : τ.canonicalLocalHeight w.abs = q :=
    τ.canonicalLocalHeight_eq_of_abs_sub_le _ (by decide) fun y =>
      (congrArg abs (sub_eq_of_eq_add (value y))).le
  rw [thetaBasis, coe_maxValue_eq_exp_logMaxTheta, canonical, Nat.cast_pow, ← q.map_nsmul_eq,
    ← value]
variable {x x' : ι ⊕ ι → ℝ} {n : ℕ} {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  (inertial : g ∈ w.inertia) (congr : u.map (reduce 32) = 1)
include inertial congr
theorem IsConjugatePoint.sameReduction (conj : IsConjugatePoint g τ τ' u x x')
    (hu : IsMarking g τ τ' u) :
    w.valuation.SameReduction (τ.thetaBasis 4 x) (τ'.thetaBasis 4 x') := by
  exact w.valuation.sameReduction_of_inertial g.toRingHom (by simpa using! inertial.abs_sub_lt)
    (τ.thetaBasis_four_ne_zero x) ((hu.isConjugatePoint_iff_proportional dvd_rfl congr).1 conj)
variable (good : τ'.HasGoodThetaReduction w.valuation) [NeZero n] (not_dvd : ¬ p ∣ n)
include good not_dvd
theorem IsMarking.mulVecModEq_of_sameReduction (hu : IsMarking g τ τ' u) {a b : ι ⊕ ι → ℤ}
    (same : w.valuation.SameReduction (τ.thetaBasis 4 (a · / n)) (τ'.thetaBasis 4 (b · / n))) :
    MulVecModEq n u a b := by
  obtain ⟨a', ha'⟩ := exists_mulVecModEq n u a
  have alike : w.valuation.SameReduction
      (τ'.thetaBasis 4 (b · / n)) (τ'.thetaBasis 4 (a' · / n)) :=
    same.trans_left ((hu.isConjugatePoint_div_iff.2 ha').sameReduction inertial congr hu)
  have torsion : n • ((a' · / n : _ → ℝ) - (b · / n : _ → ℝ)) ∈ intVectors _ :=
    ⟨a' - b, funext (by simp [mul_sub, mul_div_cancel₀, NeZero.ne n])⟩
  rw [MulVecModEq, ha', eq_comm, ← div_sub_div_mem_intVectors_iff]
  exact good.sub_mem_intVectors_of_sameReduction
    (NNReal.eq (w.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd)) alike torsion
theorem IsMarking.isConjugatePoint_self_of_inertia (hu : IsMarking g τ' τ' u) (a : ι ⊕ ι → ℤ) :
    IsConjugatePoint g τ' τ' u (a · / n) (a · / n) :=
  hu.isConjugatePoint_div_iff.2 <| hu.mulVecModEq_of_sameReduction inertial congr good not_dvd
    (Valuation.sameReduction_refl (τ'.thetaBasis_four_ne_zero _))
end SiegelSpace
end

-- Lib.Theta.Height.Canonical
section
open Matrix ProfiniteInt NumberField Real AbsoluteValue Heisenberg Filter Topology
namespace SiegelSpace
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {τ : SiegelSpace ι} {τ₁ : SiegelSpace ι'} {x y : ι ⊕ ι → ℝ} {x₁ : ι' ⊕ ι' → ℝ}
  {w : AbsoluteValue ℂ ℝ} {s t : ℝ}
theorem logMaxTheta_pair {M : ℕ} [NeZero M] (even : Even M) :
    (τ.prod τ₁).logMaxTheta w M (pair x x₁) = τ.logMaxTheta w M x + τ₁.logMaxTheta w M x₁ := by
  have onto : Function.Surjective fun c : ThetaChar ι M × ThetaChar ι' M => pair c.1 c.2 :=
    fun z => by simpa [eq_comm] using exists_eq_pair z
  apply exp_injective
  simp only [exp_add, exp_logMaxTheta _ w even, ← onto.iSup_comp, unitaryThetaVector_pair]
  exact iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg ..
theorem canonicalLocalHeight_pair : (τ.prod τ₁).canonicalLocalHeight w (pair x x₁) =
    τ.canonicalLocalHeight w x + τ₁.canonicalLocalHeight w x₁ :=
  tendsto_nhds_unique (tendsto_logMaxTheta_div_sq _ w _ even_two) <| by
    simpa only [smul_pair, logMaxTheta_pair even_two, add_div] using
      (τ.tendsto_logMaxTheta_div_sq w x even_two).add (τ₁.tendsto_logMaxTheta_div_sq w x₁ even_two)
section Marking
variable {τ' : SiegelSpace ι} {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  (hu : IsMarking g τ τ' u) {x' : ι ⊕ ι → ℝ} {M : ℕ} [NeZero M]
include hu
theorem IsMarking.exists_logMaxTheta_eq (even : Even M) : ∃ κ, ∀ ⦃a x x'⦄, a ≠ 0 →
    (∀ f ∈ τ.thetaSpace (M ^ 2), ∀ f' ∈ τ'.thetaSpace (M ^ 2),
      IsConjugateFunction g u f f' → g (f x) = a * f' x') → ∀ w : AbsoluteValue ℂ ℝ,
      τ.logMaxTheta (w.comp g.toRingHom.injective) M (M • x) =
        log (w a) + log (w κ) + τ'.logMaxTheta w M (M • x') := by
  have basis {τ : SiegelSpace ι} := τ.thetaBasis_mem_thetaFunctions even
  obtain ⟨κ, κ_ne, n, p, onto, conj⟩ := hu.exists_isConjugateFunction_thetaBasis even
  refine ⟨κ, fun a x x' ne values w => ?_⟩
  have size (c) : w (g (τ.thetaBasis M x c)) = w a * w κ * w (τ'.thetaBasis M x' (p c)) := by
    rw [values _ (basis c) _ (Submodule.smul_mem _ _ (basis _)) (conj c)]
    simp [apply_thetaRootOfUnity, mul_assoc]
  rw [← log_mul (w.ne_zero ne) (w.ne_zero κ_ne)]
  exact τ.logMaxTheta_eq_log_add _ even (mul_pos (w.pos ne) (w.pos κ_ne)) onto size
variable (w) in
theorem IsMarking.canonicalLocalHeight_eq (even : Even M) {a : ℂ} (a_ne : a ≠ 0)
    (values : ∀ t : ℕ, ∀ f ∈ τ.thetaSpace (M ^ 2), ∀ f' ∈ τ'.thetaSpace (M ^ 2),
      IsConjugateFunction g u f f' → g (f (t • x)) = a ^ t ^ 2 * f' (t • x')) :
    τ.canonicalLocalHeight (w.comp g.toRingHom.injective) (M • x) =
      log (w a) + τ'.canonicalLocalHeight w (M • x') := by
  obtain ⟨κ, naive⟩ := hu.exists_logMaxTheta_eq even
  have largest (t : ℕ) : τ.logMaxTheta (w.comp g.toRingHom.injective) M (t • M • x) =
      t ^ 2 * log (w a) + log (w κ) + τ'.logMaxTheta w M (t • M • x') := by
    simpa [smul_comm t, -nsmul_eq_mul] using naive (pow_ne_zero _ a_ne) (values t) w
  refine tendsto_nhds_unique (τ.tendsto_logMaxTheta_div_sq _ _ even) ?_
  simpa only [largest, ← add_div] using
    (Height.tendsto_sq_mul_add_div_sq ..).add (τ'.tendsto_logMaxTheta_div_sq w _ even)
end Marking
variable (τ) in
noncomputable def heightDiffBound : ℝ :=
  4 ^ (Fintype.card ι + 1) * (absLogHeight (τ.thetaNull 4) + 1)
variable (τ x t) in
def CanonicalHeightLE : Prop := arithmeticPlaces.DegreeLE (τ.canonicalLocalHeight · x) t
theorem CanonicalHeightLE.zsmul (hx : τ.CanonicalHeightLE x t) (n : ℤ) :
    τ.CanonicalHeightLE (n • x) (n ^ 2 * t) :=
  (hx.const_mul (n ^ 2)).mono (fun _ => (QuadraticMap.map_zsmul_eq ..).le) le_rfl
theorem CanonicalHeightLE.nsmul (hx : τ.CanonicalHeightLE x t) (n : ℕ) :
    τ.CanonicalHeightLE (n • x) (n ^ 2 * t) := mod_cast hx.zsmul n
theorem CanonicalHeightLE.of_nsmul {n : ℕ} (ne : n ≠ 0)
    (hx : τ.CanonicalHeightLE (n • x) (n ^ 2 * t)) : τ.CanonicalHeightLE x t :=
  (hx.const_mul (n ^ 2)⁻¹).mono (by simp [QuadraticMap.map_nsmul_eq, ne, -nsmul_eq_mul])
    (by simp [ne])
theorem IsTorsionPoint.canonicalHeightLE (torsion : IsTorsionPoint x) :
    τ.CanonicalHeightLE x 0 := by
  simpa [CanonicalHeightLE, torsion.canonicalLocalHeight_eq_zero] using degreeLE_log (1 : ℂ)
theorem CanonicalHeightLE.add_torsion (hx : τ.CanonicalHeightLE x t) (torsion : IsTorsionPoint y) :
    τ.CanonicalHeightLE (x + y) t :=
  ((degreeLE_log (symplecticPhase x y)).add hx).mono
    (fun w => (torsion.canonicalLocalHeight_add τ w x).le) (zero_add t).le
theorem CanonicalHeightLE.pair (hx : τ.CanonicalHeightLE x s)
    (hx₁ : τ₁.CanonicalHeightLE x₁ t) : (τ.prod τ₁).CanonicalHeightLE (pair x x₁) (s + t) :=
  (hx.add hx₁).mono (fun _ => canonicalLocalHeight_pair.le) le_rfl
theorem IsConjugatePoint.canonicalHeightLE {g τ' u x'} (hx : IsConjugatePoint g τ τ' u x x')
    (hu : IsMarking g τ τ' u) (low : τ.CanonicalHeightLE x t) : τ'.CanonicalHeightLE x' t := by
  obtain ⟨a, ne, values⟩ := hx.exists_map_nsmul_eq hu dvd_rfl
  exact .of_nsmul four_ne_zero <| (((low.nsmul 4).comp g).sub_log a).mono
    (fun w => le_sub_iff_add_le'.2 (hu.canonicalLocalHeight_eq w (by decide) ne values).ge) le_rfl
variable (τ x) in
theorem degreeLE_neg_logThetaBound_add :
    arithmeticPlaces.DegreeLE (fun w => -(τ.logThetaBound w + τ.canonicalLocalHeight w x)) 0 := by
  obtain ⟨c, ne⟩ := Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero even_two x)
  refine (degreeLE_log (τ.unitaryThetaVector 2 x c)⁻¹).mono (fun w => ?_) le_rfl
  simpa [log_le_iff_le_exp (w.pos ne), -neg_add_rev] using τ.apply_unitaryThetaVector_le w x c
section Algebraic
variable (hτ : τ.HasAlgebraicModuli)
include hτ
theorem hasDegree_logMaxTheta_zero (M : ℕ) [NeZero M] :
    arithmeticPlaces.HasDegree (τ.logMaxTheta · M 0) (absLogHeight (τ.thetaNull M)) := by
  simpa [logMaxTheta] using hasDegree_log_iSup (hτ.hasRatiosIn M)
theorem degreeLE_heightDiffBound :
    arithmeticPlaces.DegreeLE τ.logThetaBound τ.heightDiffBound ∧
    arithmeticPlaces.DegreeLE (τ.localHeightError · 2) τ.heightDiffBound := by
  set h := absLogHeight (τ.thetaNull 4)
  have h_nonneg : 0 ≤ h := absLogHeight_nonneg _
  let n : ℝ := 4 ^ Fintype.card ι
  have bound_eq : τ.heightDiffBound = 4 * n * (h + 1) := by rw [heightDiffBound, pow_succ']
  have one_le : 1 ≤ n := one_le_pow₀ (by norm_num)
  have nulls : arithmeticPlaces.DegreeLE (τ.logMaxTheta · 4 0) h :=
    (hasDegree_logMaxTheta_zero hτ 4).upper
  have riemann : arithmeticPlaces.DegreeLE (riemannRelationError ι) n :=
    degreeLE_riemannRelationError.trans_le (by grw [← log_pow, log_le_self (by positivity)])
  constructor
  ·
    exact (nulls.add (riemann.div_const 2)).mono (τ.logThetaBound_le · (by decide)) (by nlinarith)
  ·
    choose d parity ne using τ.exists_parity_eq_thetaNull_ne_zero
    let P := ∏ s, τ.thetaNull 4 (d s)
    have P_ne : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => ne s
    have le (w) : τ.localHeightError w 2 ≤
        4 / 3 * (n * τ.logMaxTheta w 4 0 - log (w P) + 2 * riemannRelationError ι w) := by
      linarith [(log_le_iff_le_exp (w.pos P_ne)).2 (τ.apply_prod_thetaNull_le w dvd_rfl parity)]
    exact (((nulls.const_mul n).sub_log P).add (riemann.const_mul 2) |>.const_mul _).mono le
      (by nlinarith)
variable (x) in
theorem degreeGE_canonicalLocalHeight_zero :
    arithmeticPlaces.DegreeGE (τ.canonicalLocalHeight · x) 0 := by
  have multiple (n : ℕ) :
      arithmeticPlaces.DegreeLE (n ^ 2 * -τ.canonicalLocalHeight · x) τ.heightDiffBound := by
    simpa [QuadraticMap.map_nsmul_eq, -nsmul_eq_mul] using
      (τ.degreeLE_neg_logThetaBound_add (n • x)).add (degreeLE_heightDiffBound hτ).1
  rw [PlaceSystem.DegreeGE, neg_zero]
  refine .of_tendsto ((Filter.eventually_ne_atTop 0).mono fun n ne => ?_)
    (tendsto_const_div_pow τ.heightDiffBound 2 two_ne_zero)
  exact ((multiple n).div_const (n ^ 2)).mono (by simp [ne, -mul_neg]) le_rfl
theorem CanonicalHeightLE.nonneg (hx : τ.CanonicalHeightLE x t) : 0 ≤ t :=
  (degreeGE_canonicalLocalHeight_zero x hτ).le hx
theorem CanonicalHeightLE.sum {κ : Type} [Fintype κ] {z : κ → ι ⊕ ι → ℝ}
    (low : ∀ a, τ.CanonicalHeightLE (z a) t) :
    τ.CanonicalHeightLE (∑ a, z a) (Fintype.card κ ^ 2 * t) := by
  let q := τ.canonicalLocalHeight
  have polar (w y y') : (q w).polarBilin y y' = q w y + q w y' - q w (y - y') := by
    simp [sub_eq_add_neg y, QuadraticMap.map_add (q w)]
  have pairing (a b) : arithmeticPlaces.DegreeLE (fun w => (q w).polarBilin (z a) (z b)) (2 * t) :=
    (((low a).add (low b)).add (degreeGE_canonicalLocalHeight_zero (z a - z b) hτ)).mono
      (fun w => (polar ..).le) (by linarith)
  have total :
      arithmeticPlaces.DegreeLE (fun w => 2 * q w (∑ a, z a)) (2 * (Fintype.card κ ^ 2 * t)) := by
    simpa [← QuadraticMap.sum_sum_polarBilin, sq, mul_assoc, mul_left_comm] using
      PlaceSystem.DegreeLE.sum (fun a => .sum (pairing a) .univ) .univ
  simpa using! total.const_mul 2⁻¹
variable {N : ℕ} [NeZero N] (even : Even N)
include even
theorem degree_bounds_canonicalLocalHeight
    (ratios : HasRatiosIn (algebraicClosure ℚ ℂ) (τ.unitaryThetaVector N x)) :
    letI h := absLogHeight (τ.unitaryThetaVector N x)
    arithmeticPlaces.DegreeGE (τ.canonicalLocalHeight · x) (h - τ.heightDiffBound) ∧
      τ.CanonicalHeightLE x (h + τ.heightDiffBound) := by
  obtain ⟨bound, error⟩ := degreeLE_heightDiffBound hτ
  have naive : arithmeticPlaces.HasDegree (τ.logMaxTheta · N x) _ :=
    hasDegree_log_iSup ratios
  constructor
  ·
    refine (naive.lower.add bound).mono (fun w => ?_) (by linarith)
    grind [localHeightDiff, τ.localHeightDiff_nonneg w x even]
  ·
    refine ((naive.upper.add error).add (τ.degreeLE_neg_logThetaBound_add 0)).mono
      (fun w => ?_) (by simp)
    grind [localHeightDiff, τ.localHeightDiff_le_localHeightError_two w x even]
theorem CanonicalHeightLE.absLogHeight_le (hx : τ.CanonicalHeightLE x t) :
    absLogHeight (τ.unitaryThetaVector N x) ≤ τ.heightDiffBound + t :=
  ((degreeLE_heightDiffBound hτ).1.add hx).absLogHeight_le
    (fun w _ => τ.apply_unitaryThetaVector_le w x)
    (τ.unitaryThetaVector_ne_zero even x)
end Algebraic
section Homomorphism
theorem exists_apply_le_exp_canonicalLocalHeight (w : AbsoluteValue ℂ ℝ) {M : ℕ} [NeZero M]
    (even : Even M) {f} (hf : f ∈ τ.thetaSpace (M ^ 2)) :
    ∃ A, ∀ y, w (f y) ≤ exp (A + τ.canonicalLocalHeight w (M • y)) := by
  obtain ⟨α, expand⟩ := exists_eq_sum_thetaBasis even hf
  refine ⟨log (∑ c, w (α c)) + τ.logThetaBound w, fun y ↦ ?_⟩
  grw [expand, dotProduct, w.sum_le, add_assoc, exp_add, ← le_exp_log, Finset.sum_mul]
  gcongr with c
  grw [map_mul, thetaBasis, apply_unitaryThetaVector_le]
variable {φ : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ} {n : ℕ}
  (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ)
  (projection : τ.IsProjection ((SiegelSpace.symplecticAdjoint φ) * φ) n)
include hφ projection
theorem mul_canonicalLocalHeight_add_le (w : AbsoluteValue ℂ ℝ) :
    n * τ₁.canonicalLocalHeight w (φ.map (↑) *ᵥ x) +
      τ.canonicalLocalHeight w ((n • 1 - (SiegelSpace.symplecticAdjoint φ) * φ).map (↑) *ᵥ x) ≤
        n ^ 2 * τ.canonicalLocalHeight w x := by
  have := NeZero.of_pos projection.pos
  set ψ := n • 1 - (SiegelSpace.symplecticAdjoint φ) * φ
  let f (c : _ × _) (y) :=
    τ₁.thetaBasis 2 (φ.map (↑) *ᵥ y) c.1 ^ n * τ.thetaBasis 2 (ψ.map (↑) *ᵥ y) c.2
  have pythagoras : n • ((SiegelSpace.symplecticAdjoint φ) * φ) + (SiegelSpace.symplecticAdjoint ψ) * ψ = (n ^ 2) • 1 := by
    rw [projection.compl.adjoint, projection.compl.mul_self, ← smul_add, add_sub_cancel, sq,
      mul_smul]
  have type : n • 2 ^ 2 • (φᵀ * -J ι' ℤ * φ) + 2 ^ 2 • (ψᵀ * -J ι ℤ * ψ) =
      (2 * n) ^ 2 • -J ι ℤ := by
    rw [transpose_mul_neg_J_mul, transpose_mul_neg_J_mul, smul_comm, ← smul_add, ← mul_smul_comm,
      ← mul_add, pythagoras, mul_smul_one, mul_pow, mul_smul]
  have mem (c) : f c ∈ τ.thetaSpace ((2 * n) ^ 2) := by
    rw [thetaSpace, ← type]
    let V := thetaFunctions τ.complexStructure
    exact SetLike.mul_mem_graded (A := V) (SetLike.pow_mem_graded (A := V) n
      (comp_mem_thetaFunctions_nsmul hφ (thetaBasis_mem_thetaFunctions even_two c.1)))
      (comp_mem_thetaFunctions_nsmul projection.compl.hom
        (thetaBasis_mem_thetaFunctions even_two c.2))
  choose A upper using fun c ↦ exists_apply_le_exp_canonicalLocalHeight w (even_two_mul n) (mem c)
  obtain ⟨A₀, A_le⟩ := Finite.exists_le A
  have naive (z) : n * τ₁.logMaxTheta w 2 (φ.map (↑) *ᵥ z) + τ.logMaxTheta w 2 (ψ.map (↑) *ᵥ z) ≤
      n ^ 2 * τ.canonicalLocalHeight w z + A₀ := by
    obtain ⟨y, rfl⟩ : ∃ y, 2 • y = z := nsmul_surjective 2 z
    choose c₁ largest₁ using τ₁.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two
    choose c largest using τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two
    rw [← exp_le_exp]
    calc _ = w (f (c₁ _, c _) y) := by
          rw [exp_add, exp_nat_mul, ← largest₁, ← largest, ← map_pow, ← map_mul, mulVec_smul,
            mulVec_smul]
          rfl
      _ ≤ exp (A₀ + τ.canonicalLocalHeight w (n • 2 • y)) := by grw [upper, A_le, mul_nsmul]
      _ = _ := by rw [QuadraticMap.map_nsmul_eq, add_comm]
  refine le_of_tendsto_of_tendsto' (((τ₁.tendsto_logMaxTheta_div_sq w _ even_two).const_mul _).add
    (τ.tendsto_logMaxTheta_div_sq w _ even_two)) (Height.tendsto_sq_mul_add_div_sq _ A₀) fun m ↦ ?_
  rw [← mul_div_assoc, ← add_div, ← mulVec_smul, ← mulVec_smul]
  grw [naive (m • x), QuadraticMap.map_nsmul_eq, mul_left_comm]
theorem CanonicalHeightLE.mulVec (hτ : τ.HasAlgebraicModuli) (hx : τ.CanonicalHeightLE x t) :
    τ₁.CanonicalHeightLE (φ.map (↑) *ᵥ x) (n * t) := by
  let y := (n • 1 - (SiegelSpace.symplecticAdjoint φ) * φ).map (↑) *ᵥ x
  have pos : (0 : ℝ) < n := mod_cast projection.pos
  have le (w) : τ₁.canonicalLocalHeight w (φ.map (↑) *ᵥ x) ≤
      (n ^ 2 * τ.canonicalLocalHeight w x + -τ.canonicalLocalHeight w y) / n :=
    (le_div_iff₀' pos).2 (by linarith [mul_canonicalLocalHeight_add_le (x := x) hφ projection w])
  have numerator := (hx.const_mul (n ^ 2)).add (degreeGE_canonicalLocalHeight_zero y hτ)
  exact (numerator.div_const n).mono le (by simp [field])
end Homomorphism
end SiegelSpace
end

-- Lib.Theta.Marking.BundlePoint
section
open Matrix ProfiniteInt Complex Heisenberg
open scoped Real
noncomputable section
namespace SiegelSpace
variable {ι O : Type} [Fintype ι] {τ τ' : SiegelSpace ι} {σ : ℂ ≃+* ℂ}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {r : ℕ} {P P' Q : O → BundlePoint ι}
def conjugatePeriod {N : ℕ} (g : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod N)) (χ : ZMod N)
    (c : O → BundlePeriod ι) (o : O) : BundlePeriod ι :=
  ⟨ZMod.cast ∘ (g *ᵥ (↑) ∘ (c o).vector), (χ * (c o).central).cast⟩
variable [DecidableEq ι]
theorem bundleCoord_divisionPoint [NeZero r] (c : O → BundlePeriod ι) (o i) :
    letI p := multiple (r ^ 2 : ℕ)⁻¹ P o
    letI f := torsionTranslation (r ^ 2) (c o).vector (4 ^ 2 • -J ι ℤ) fun x => τ.thetaBasis 4 (r • x) i
    (bundleCoord τ) (divisionPoint r c P) (o, i) =
      exp (2 * π * I / (r ^ 2 : ℕ)) ^ (c o).central * (exp p.central ^ r ^ 2 * f p.vector) := by
  have point : divisionPoint r c P =
      multiple (r : ℝ)⁻¹ (period c) * multiple r (multiple (r ^ 2 : ℕ)⁻¹ P) := by
    simp [sq (r : ℝ), NeZero.ne]
  have torsion : multiple (r : ℝ)⁻¹ (period c) o =
      ⟨((c o).vector · / r), (c o).central * (2 * π * I / (r ^ 2 : ℕ))⟩ := by
    apply HeisenbergGroup.ext <;> (try ext) <;> simp [multiple, period, field]
  rw [point, bundleCoord_mul, exp_central_multiple, vector_multiple, torsion, exp_int_mul,
    torsionTranslation_comp_nsmul (τ.thetaBasis 4 · i)]
namespace IsMarking
variable (hu : IsMarking σ τ τ' u) (level : u.map (reduce (2 * 4 ^ 2)) = 1)
include hu level
section
variable (carries : IsConjugateBundlePoint σ τ τ' P P')
include carries
theorem isConjugatePoint_vector (o) : IsConjugatePoint σ τ τ' u (P o).vector (P' o).vector :=
  (hu.isConjugatePoint_iff_proportional dvd_rfl level).2 (carries.thetaBasis o).symm
theorem exists_map_homogeneous_eq_pow_mul : ∃ κ ≠ (0 : ℂ), ∃ α ≠ (0 : ℂ),
    (∀ i, IsConjugateFunction σ u (τ.thetaBasis 4 · i) (κ • (τ'.thetaBasis 4 · i))) ∧
    ∀ n : ℕ, ∀ f ∈ thetaFunctions τ.complexStructure (n • (4 ^ 2 • -J ι ℤ)),
      ∀ f' ∈ thetaFunctions τ'.complexStructure (n • (4 ^ 2 • -J ι ℤ)), IsConjugateFunction σ u f (κ • f') → ∀ o,
        σ (exp (P o).central ^ n * f (P o).vector) =
          κ * α ^ n * (exp (P' o).central ^ n * f' (P' o).vector) := by
  obtain ⟨κ, κ_ne, conj⟩ :=
    hu.exists_isConjugateFunction_thetaBasis_of_reduce_eq_one (by decide) level
  obtain ⟨μ, μ_ne, eq⟩ := carries.symm
  obtain ⟨α, rfl⟩ := mul_left_surjective₀ κ_ne μ
  refine ⟨κ, κ_ne, α, right_ne_zero_of_mul μ_ne, conj, fun n f hf f' hf' pair o => ?_⟩
  set e := exp (P o).central
  set e' := exp (P' o).central
  have scale_ne : σ e ≠ 0 := by simp [e]
  have coords (j) : σ (τ.thetaBasis 4 (P o).vector j) =
      α * e' / σ e * (κ * τ'.thetaBasis 4 (P' o).vector j) := by
    have row : σ (e * τ.thetaBasis 4 (P o).vector j) =
        κ * α * (e' * τ'.thetaBasis 4 (P' o).vector j) := congrFun eq (o, j)
    simpa [field, mul_comm, mul_left_comm] using row
  have ample : IsAmpleFamily _ _ (κ • τ'.thetaBasis 4 ·) :=
    τ'.isAmpleFamily_thetaBasis_four.mul_comp (fun _ => κ_ne) Function.surjective_id
  have value : σ (f (P o).vector) = (α * e' / σ e) ^ n * (κ * f' (P' o).vector) :=
    (hu.isConjugatePoint_vector level carries o).map_eq_pow_mul τ.isAmpleFamily_thetaBasis_four
      ample conj (funext coords) hf (Submodule.smul_mem _ κ hf') pair
  rw [map_mul, map_pow, value, div_pow, mul_pow]
  field
theorem exists_map_bundleCoord_multiple : ∃ κ ≠ (0 : ℂ), ∃ α ≠ (0 : ℂ), ∀ r : ℕ,
    σ ∘ (bundleCoord τ) (multiple r P) = (κ * α ^ r ^ 2) • (bundleCoord τ') (multiple r P') := by
  obtain ⟨κ, κ_ne, α, α_ne, conj, law⟩ := hu.exists_map_homogeneous_eq_pow_mul level carries
  refine ⟨κ, κ_ne, α, α_ne, fun r => funext fun (o, i) => ?_⟩
  have basis (τ : SiegelSpace ι) :=
    comp_nsmul_mem_thetaFunctions (τ.isAmpleFamily_thetaBasis_four.mem i) r
  simpa only [← exp_central_multiple, ← vector_multiple] using!
    law _ _ (basis τ) _ (basis τ') ((conj i).comp_nsmul r) o
theorem isConjugateBundlePoint_multiple (r : ℕ) :
    IsConjugateBundlePoint σ τ τ' (multiple r P) (multiple r P') :=
  have ⟨κ, _, α, _, law⟩ := hu.exists_map_bundleCoord_multiple level carries
  .symm ⟨κ * α ^ r ^ 2, by positivity, law r⟩
end
variable (Q) in
theorem exists_isConjugateBundlePoint : ∃ Q', IsConjugateBundlePoint σ τ τ' Q Q' := by
  choose x' torus using fun o => hu.exists_isConjugatePoint (Q o).vector
  have row (o) : Proportional (τ'.thetaBasis 4 (x' o)) (σ ∘ ((bundleCoord τ) Q ⟨o, ·⟩)) :=
    ((hu.isConjugatePoint_iff_proportional dvd_rfl level).1 (torus o)).trans
      ((τ.proportional_bundleCoord Q o).map σ)
  choose b ne eq using row
  let Q' : O → BundlePoint ι := fun o => ⟨x' o, log (b o)⟩
  have coord (o i) : τ'.bundleCoord Q' (o, i) = σ ((bundleCoord τ) Q (o, i)) := by
    rw [bundleCoord, exp_log (ne o)]
    exact congrFun (eq o).symm i
  exact ⟨Q', 1, one_ne_zero, funext fun (o, i) => by simp [coord]⟩
variable [NeZero r]
theorem isConjugateBundlePoint_divisionPoint (carries :
    IsConjugateBundlePoint σ τ τ' (multiple (r ^ 2 : ℕ)⁻¹ P) (multiple (r ^ 2 : ℕ)⁻¹ P')) (c) :
    IsConjugateBundlePoint σ τ τ' (divisionPoint r c P) (divisionPoint r
      (conjugatePeriod (u.map (reduce (2 * r ^ 2))) (reduce _ (cyclotomic σ)) c) P') := by
  set c' := conjugatePeriod (u.map (reduce (2 * r ^ 2))) (reduce _ (cyclotomic σ)) c
  obtain ⟨κ, _, α, _, conj, law⟩ := hu.exists_map_homogeneous_eq_pow_mul level carries
  refine .symm ⟨κ * α ^ r ^ 2, by positivity, funext fun (o, i) => ?_⟩
  let T (τ : SiegelSpace ι) (z) := torsionTranslation (r ^ 2) z (4 ^ 2 • -J ι ℤ) fun x => τ.thetaBasis 4 (r • x) i
  have skew : (4 ^ 2 • -J ι ℤ)ᵀ = -(4 ^ 2 • -J ι ℤ) := by simp [-nsmul_eq_mul]
  have basis (τ : SiegelSpace ι) :=
    comp_nsmul_mem_thetaFunctions (τ.isAmpleFamily_thetaBasis_four.mem i) r
  have mem (τ z) : T τ z ∈ thetaFunctions τ.complexStructure (r ^ 2 • (4 ^ 2 • -J ι ℤ)) :=
    torsionTranslation_mem z (basis τ) skew
  have translates : IsConjugateFunction σ u (T τ (c o).vector) (κ • T τ' (c' o).vector) := by
    rw [← map_smul]
    exact ((conj i).comp_nsmul r).torsionTranslation ((IsTorusMarking.nsmul_iff _).2 hu).map_form
      (Submodule.smul_mem _ κ (basis τ')) skew
      (by simp [c', conjugatePeriod, MulVecModEq, Function.comp_def])
  let value (τ z) (P : O → BundlePoint ι) :=
    exp (multiple (r ^ 2 : ℕ)⁻¹ P o).central ^ r ^ 2 * T τ z (multiple (r ^ 2 : ℕ)⁻¹ P o).vector
  have scaled : σ (value τ (c o).vector P) = κ * α ^ r ^ 2 * value τ' (c' o).vector P' :=
    law _ _ (mem ..) _ (mem ..) translates o
  let ζ := exp (2 * π * I / (r ^ 2 : ℕ))
  have order : ζ ^ (2 * r ^ 2) = 1 :=
    ((isPrimitiveRoot_exp _ (NeZero.ne _)).pow_eq_one_iff_dvd _).2 (dvd_mul_left ..)
  have power : σ (ζ ^ (c o).central) = ζ ^ (c' o).central :=
    map_zpow_of_reduce_cyclotomic_mul_eq σ order (by simp [c', conjugatePeriod])
  calc σ ((bundleCoord τ) (divisionPoint r c P) (o, i))
    _ = κ * α ^ r ^ 2 * (ζ ^ (c' o).central * value τ' (c' o).vector P') := by
        rw [bundleCoord_divisionPoint, map_mul, power, scaled, mul_left_comm]
    _ = κ * α ^ r ^ 2 * (bundleCoord τ') (divisionPoint r c' P') (o, i) := by rw [bundleCoord_divisionPoint]
variable (r) in
theorem exists_isConjugateBundlePoint_divisionPoint (carries : IsConjugateBundlePoint σ τ τ' P P') :
    ∃ k : DivisionClass ι O r,
      IsConjugateBundlePoint σ τ τ' (multiple (r : ℝ)⁻¹ P) (k.divide P') := by
  obtain ⟨Q', image⟩ := hu.exists_isConjugateBundlePoint (multiple (r : ℝ)⁻¹ P) level
  have top : Proportional ((bundleCoord τ') P') ((bundleCoord τ') (multiple r Q')) := carries.symm.trans
    (by simpa [NeZero.ne] using hu.isConjugateBundlePoint_multiple level image r)
  obtain ⟨a, c, eq⟩ := proportional_bundleCoord_iff.1 top
  have scaled : Proportional ((bundleCoord τ') (divisionPoint r c P')) ((bundleCoord τ') Q') :=
    proportional_bundleCoord_iff.2 ⟨(r : ℝ)⁻¹ ^ 2 * a, 1,
      by simpa [NeZero.ne, mul_assoc] using congrArg (multiple (r : ℝ)⁻¹) eq⟩
  exact ⟨⟦c⟧, image.trans ((τ'.proportional_divisionPoint_out r c P').trans scaled).symm⟩
theorem isConjugateBundlePoint_divisionPoint_multiple (keeps : ∀ c,
    IsConjugateBundlePoint σ τ τ' (divisionPoint (r ^ 2) c P) (divisionPoint (r ^ 2) c P'))
    (t : ℕ) (c) : IsConjugateBundlePoint σ τ τ'
      (divisionPoint r c (multiple t P)) (divisionPoint r c (multiple t P')) := by
  let c' := conjugatePeriod (u.map (reduce (2 * r ^ 2))) (reduce _ (cyclotomic σ)) c
  have law (t : ℕ) : IsConjugateBundlePoint σ τ τ'
      (divisionPoint r c (multiple t P)) (divisionPoint r c' (multiple t P')) :=
    hu.isConjugateBundlePoint_divisionPoint level
      (by simpa [mul_comm] using hu.isConjugateBundlePoint_multiple level (keeps 1) t) c
  have one : IsConjugateBundlePoint σ τ τ' (divisionPoint r c P) (divisionPoint r c P') := by
    simpa [sq, NeZero.ne] using hu.isConjugateBundlePoint_multiple level (keeps c) r
  have same : (⟦c'⟧ : DivisionClass ι O r) = ⟦c⟧ :=
    DivisionClass.mk_eq_mk.2 (.trans (.symm (by simpa using law 1)) one)
  exact (law t).trans (DivisionClass.mk_eq_mk.1 same)
end IsMarking
variable (r) [NeZero r]
theorem DivisionClass.surjective_residues : Function.Surjective
    fun c : O → (ι ⊕ ι → ZMod (2 * r ^ 2)) × ZMod (2 * r ^ 2) =>
      (⟦fun o => ⟨ZMod.cast ∘ (c o).1, (c o).2.cast⟩⟧ : DivisionClass ι O r) := by
  rintro ⟨c⟩
  exact ⟨fun o => (_, _), Quotient.sound fun τ P =>
    (τ.isMarking_one.isConjugateBundlePoint_divisionPoint (by simp) .rfl c).symm⟩
instance [Finite O] : Finite (DivisionClass ι O r) :=
  .of_surjective _ (DivisionClass.surjective_residues r)
end SiegelSpace
end
end

-- Lib.Theta.Height.Division
section
open Matrix ProfiniteInt Size
open scoped Complex
noncomputable section
namespace SiegelSpace
variable {ι O : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) (s₀ s : ℂ) {r : ℕ}
def divisionCoord (P : O → BundlePoint ι) (a : DivisionClass ι O r) (d i : O × ThetaChar ι 4) : ℂ :=
  s * (s₀ * (bundleCoord τ) (a.divide P) d) ^ (r ^ 2 - 1) * (bundleCoord τ) (a.divide P) i
theorem continuous_bundleCoord {A : Type} [TopologicalSpace A] {τ : A → SiegelSpace ι}
    (hτ : Continuous τ) {P : A → O → BundlePoint ι}
    (vector : ∀ o, Continuous fun a => (P a o).vector)
    (central : ∀ o, Continuous fun a => (P a o).central) (i) :
    Continuous fun a => (τ a).bundleCoord (P a) i := by
  have series := continuous_theta_comp hτ (((vector i.1).nsmul 4).const_add i.2.toReal)
  simp only [bundleCoord, thetaBasis, unitaryThetaVector, unitaryTheta_eq_symplecticPhase_mul_theta,
    symplecticPhase, bilinForm_apply]
  fun_prop
variable {τ s₀ s} {P P' Q Q' : O → BundlePoint ι}
theorem IsMarking.map_divisionCoord [NeZero r] {τ' σ u s₀' s'} {a a' : DivisionClass ι O r}
    (hu : IsMarking σ τ τ' u) (level : u.map (reduce (2 * 4 ^ 2)) = 1)
    (carries : IsConjugateBundlePoint σ τ τ' (a.divide P) (a'.divide P'))
    (chart : ∀ i, σ (s * (bundleCoord τ) P i) = s' * τ'.bundleCoord P' i)
    (nulls : ∀ c, σ (s₀ * τ.thetaNull 4 c) = s₀' * τ'.thetaNull 4 c) (d i) :
    σ (τ.divisionCoord s₀ s P a d i) = τ'.divisionCoord s₀' s' P' a' d i := by
  obtain ⟨κ, -, α, -, law⟩ := hu.exists_map_bundleCoord_multiple level carries
  have null (c) : σ (τ.thetaNull 4 c) = κ * τ'.thetaNull 4 c := by
    simpa [bundleCoord, multiple, thetaBasis] using congrFun (law 0) (i.1, c)
  have lower (i) : σ ((bundleCoord τ) (a.divide P) i) = κ * α * τ'.bundleCoord (a'.divide P') i := by
    simpa using congrFun (law 1) i
  have upper (i) : σ ((bundleCoord τ) P i) = κ * α ^ r ^ 2 * τ'.bundleCoord P' i := by
    simpa [bundleCoord_multiple_divide] using congrFun (law r) i
  obtain ⟨c, ne⟩ := τ'.exists_bundleCoord_ne_zero P' i.1
  obtain ⟨c₀, -, null_ne⟩ := τ'.exists_parity_eq_thetaNull_ne_zero 0
  obtain rfl : σ s * (κ * α ^ r ^ 2) = s' := by
    simpa [upper, ← mul_assoc, ne] using chart (i.1, c)
  obtain rfl : σ s₀ * κ = s₀' := by simpa [null, ← mul_assoc, null_ne] using nulls c₀
  simp only [divisionCoord, map_mul, map_pow, lower, ← pow_sub_one_mul (NeZero.ne (r ^ 2)) α]
  ring
theorem bundleCoord_row (o) :
    ((bundleCoord τ) P ⟨o, ·⟩) = cexp (P o).central • τ.thetaBasis 4 (P o).vector := rfl
theorem divisionCoord_eq [NeZero r] {b} (root : b ^ r ^ 2 = s * s₀ ^ (r ^ 2 - 1))
    (a : DivisionClass ι O r) (d i) : τ.divisionCoord s₀ s P a d i =
      (b * (bundleCoord τ) (a.divide P) d) ^ (r ^ 2 - 1) * (b * (bundleCoord τ) (a.divide P) i) := by
  rw [divisionCoord, mul_pow, ← mul_assoc, ← root, ← pow_sub_one_mul (NeZero.ne (r ^ 2)) b]
  ring
theorem halving_induction {p : (ThetaChar ι 4 → ℂ) → Prop} {j : ℕ}
    (half : ∀ (e e' : ℂ) x, e ^ 4 = s₀ ^ 3 * e' → p (e' • (unitaryThetaVector τ 4) (x + x)) → p (e • (unitaryThetaVector τ 4) x))
    (top : ∀ o, p (s • ((bundleCoord τ) (multiple (2 ^ j : ℕ) Q) ⟨o, ·⟩))) :
    ∃ b, b ^ (2 ^ j) ^ 2 = s * s₀ ^ ((2 ^ j) ^ 2 - 1) ∧ ∀ o, p (b • ((bundleCoord τ) Q ⟨o, ·⟩)) := by
  induction j generalizing Q with
  | zero => simpa using top
  | succ j ih =>
    obtain ⟨b', power, rows⟩ := ih (Q := multiple (2 : ℕ) Q) (by simpa [pow_succ] using top)
    obtain ⟨b, root⟩ := IsAlgClosed.exists_pow_nat_eq (s₀ ^ 3 * b') four_pos
    refine ⟨b, ?_, fun o ↦ ?_⟩
    ·
      have square : (2 ^ (j + 1)) ^ 2 = 4 * (2 ^ j) ^ 2 := by ring
      rw [square, pow_mul, root, mul_pow, power, show ∀ N, 4 * N - 1 = 3 * N + (N - 1) by lia]
      ring
    ·
      simp only [bundleCoord_row, thetaBasis, exp_central_multiple, vector_multiple, two_nsmul,
        smul_add, smul_smul] at rows ⊢
      exact half _ _ _ (by linear_combination cexp (Q o).central ^ 4 * root) (rows o)
variable {κ : Type} {t : κ → ℂ} {n : ℕ}
theorem isIntegralOfGrowth_mul_unitaryThetaVector_of_add_self (le : 2 * (Fintype.card ι) ≤ n)
    (null : ∀ c, IsIntegralOfGrowth 0 n t (s₀ * τ.thetaNull 4 c)) (a a' x)
    (root : a ^ 4 = (2 ^ (Fintype.card ι) * s₀) ^ 3 * a')
    (top : ∀ c, IsIntegralOfGrowth n n t (a' * (unitaryThetaVector τ 4) (x + x) c)) (c) :
    IsIntegralOfGrowth n n t (a * (unitaryThetaVector τ 4) x c) := by
  obtain ⟨k, e, riemann⟩ := exists_prod_unitaryThetaVector_eq_sum (by decide) (c := fun _ => c)
    (by simp only [Fin.sum_univ_four, ZModModule.add_self, zero_add])
  have duplication : 2 ^ (Fintype.card ι) * (unitaryThetaVector τ 4) x c ^ 4 = ∑ η, thetaRootOfUnity 4 ^ k η *
      ((unitaryThetaVector τ 4) (x + x) (e η 0) * ∏ j : Fin 3, τ.thetaNull 4 (e η j.succ)) := by
    simpa [Fin.prod_univ_succ, pow_succ', -mul_eq_mul_left_iff] using riemann τ x 0 x 0
  let term (η) := thetaRootOfUnity 4 ^ k η *
    (a' * (unitaryThetaVector τ 4) (x + x) (e η 0) * ∏ j : Fin 3, s₀ * τ.thetaNull 4 (e η j.succ))
  have power := calc (a * (unitaryThetaVector τ 4) x c) ^ 4
    _ = (2 ^ (2 * (Fintype.card ι)) : ℕ) * (s₀ ^ 3 * a' * (2 ^ (Fintype.card ι) * (unitaryThetaVector τ 4) x c ^ 4)) := by
      push_cast
      linear_combination (unitaryThetaVector τ 4) x c ^ 4 * root
    _ = (2 ^ (2 * (Fintype.card ι)) : ℕ) * ∑ η, term η := by
      rw [duplication, Finset.mul_sum]
      congr! 2 with η
      simp only [term, Fin.prod_univ_three]
      ring
  have unity : IsIntegralOfGrowth 0 0 t (thetaRootOfUnity 4) := .of_pow (m := 2 * 4 ^ 2) (by decide)
    (by simpa only [isPrimitiveRoot_thetaRootOfUnity.pow_eq_one] using .one)
  have growth (η) : IsIntegralOfGrowth n (n + 3 * n) t (term η) := by
    simpa using (unity.pow (k η)).mul ((top _).mul (.prod (I := .univ) fun (_ : Fin 3) _ => null _))
  have total : IsIntegralOfGrowth (2 * (Fintype.card ι) + (n + 2 * (Fintype.card ι))) (0 + (n + 3 * n)) t ((a * (unitaryThetaVector τ 4) x c) ^ 4) :=
    power ▸ (IntegrallyDominates.natCast le_rfl).mul (.sum (by simp [two_mul]) fun η _ => growth η)
  exact .of_pow four_pos (total.mono (by omega) (by omega))
theorem isIntegralOfGrowth_divisionCoord {j : ℕ} (le : 2 * (Fintype.card ι) ≤ n)
    (null : ∀ c, IsIntegralOfGrowth 0 n t (s₀ * τ.thetaNull 4 c))
    (top : ∀ i, IsIntegralOfGrowth n n t (s * (bundleCoord τ) P i)) (a : DivisionClass ι O (2 ^ j)) (d i) :
    IsIntegralOfGrowth ((2 ^ j) ^ 2 * n) ((2 ^ j) ^ 2 * n) t
      (τ.divisionCoord (2 ^ (Fintype.card ι) * s₀) s P a d i) := by
  rw [← τ.bundleCoord_multiple_divide a] at top
  obtain ⟨b, root, growth⟩ : ∃ b, b ^ (2 ^ j) ^ 2 = s * (2 ^ (Fintype.card ι) * s₀) ^ ((2 ^ j) ^ 2 - 1) ∧
      ∀ o c, IsIntegralOfGrowth n n t (b * (bundleCoord τ) (a.divide P) (o, c)) :=
    halving_induction (p := (∀ c, IsIntegralOfGrowth n n t <| · c))
      (isIntegralOfGrowth_mul_unitaryThetaVector_of_add_self le null) fun _ _ ↦ top _
  rw [divisionCoord_eq root, ← Nat.sub_one_add_one (NeZero.ne ((2 ^ j) ^ 2)), add_one_mul]
  exact ((growth ..).pow _).mul (growth ..)
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  (good : τ.HasGoodThetaReduction v)
include good
theorem HasGoodThetaReduction.exists_rootOfUnity_mul_of_sameReduction (unit : v r = 1) {c o}
    (translate : multiple r Q' = period c * multiple r Q)
    (same : v.SameReduction ((bundleCoord τ) Q ⟨o, ·⟩) ((bundleCoord τ) Q' ⟨o, ·⟩)) :
    ∃ ζ : ℂ, ζ ^ r ^ 2 = 1 ∧ ∀ i, (bundleCoord τ) Q' (o, i) = ζ * (bundleCoord τ) Q (o, i) := by
  obtain ⟨η, rfl⟩ := mul_right_surjective Q Q'
  have torsion : multiple r η = period c := by simpa using translate
  have killed : r • (η o).vector ∈ intVectors _ := by
    rw [← vector_multiple, torsion]
    exact ⟨_, rfl⟩
  have origin : (η o).vector ∈ intVectors _ := by
    rw [bundleCoord_row, bundleCoord_row] at same
    simpa using good.sub_mem_intVectors_of_sameReduction unit same.of_smul (by simpa using killed)
  refine ⟨cexp (η o).central, ?_, τ.bundleCoord_mul_of_mem_intVectors _ origin⟩
  rw [← exp_central_multiple, torsion]
  exact Complex.exp_int_mul_two_pi_mul_I _
variable (null : 1 ≤ maxValue v (s₀ • τ.thetaNull 4))
include null
theorem one_le_maxValue_of_add_self (e e' : ℂ) (x) (root : e ^ 4 = s₀ ^ 3 * e')
    (large : 1 ≤ maxValue v (e' • (unitaryThetaVector τ 4) (x + x))) : 1 ≤ maxValue v (e • (unitaryThetaVector τ 4) x) := by
  have law : maxValue v ((unitaryThetaVector τ 4) (x + x)) * maxValue v (τ.thetaNull 4) ^ 3 = maxValue v ((unitaryThetaVector τ 4) x) ^ 4 := by
    simpa [mul_assoc, ← pow_succ', ← pow_add] using good.maxValue_parallelogram x x
  refine (one_le_pow_iff_of_nonneg zero_le four_ne_zero).1 ?_
  calc 1 ≤ maxValue v (e' • (unitaryThetaVector τ 4) (x + x)) * maxValue v (s₀ • τ.thetaNull 4) ^ 3 :=
        one_le_mul large (one_le_pow₀ null)
    _ = maxValue v (e • (unitaryThetaVector τ 4) x) ^ 4 := by
      simp only [maxValue_smul, mul_pow, ← map_pow, root, map_mul, ← law, mul_assoc, mul_left_comm]
theorem divisionClass_eq_of_divisionCoord_sub_lt [Nonempty O] {j : ℕ}
    (top : ∀ o, 1 ≤ maxValue v (s • ((bundleCoord τ) P ⟨o, ·⟩))) {c k : DivisionClass ι O (2 ^ j)}
    (close : ∀ d i, v (τ.divisionCoord s₀ s P c d i - τ.divisionCoord s₀ s P k d i) < 1) :
    c = k := by
  let r := 2 ^ j
  let Q := k.divide P
  let Q' := c.divide P
  obtain ⟨b, scale, rows⟩ : ∃ b, b ^ r ^ 2 = s * s₀ ^ (r ^ 2 - 1) ∧
      ∀ o, 1 ≤ maxValue v (b • ((bundleCoord τ) Q ⟨o, ·⟩)) :=
    halving_induction (p := (1 ≤ maxValue v ·)) (one_le_maxValue_of_add_self good null)
      (by simpa only [Q, r, bundleCoord_multiple_divide] using top)
  have unit : v r = 1 := by simp [r, good.apply_two]
  choose a largest using fun o ↦ exists_eq_maxValue v (b • ((bundleCoord τ) Q ⟨o, ·⟩))
  have one_le (o) : 1 ≤ v (b * (bundleCoord τ) Q (o, a o)) := (rows o).trans_eq (largest o).symm
  inhabit O
  let d : O × _ := (default, a default)
  let y (c : DivisionClass ι O r) := τ.divisionCoord s₀ s P c d
  have large (o) : 1 ≤ v (y k (o, a o)) := by
    simpa [y, divisionCoord_eq scale] using one_le_mul (one_le_pow₀ (one_le _)) (one_le o)
  have same (o) : v.SameReduction (y k ⟨o, ·⟩) (y c ⟨o, ·⟩) := ⟨1, fun i ↦ by
    grw [one_mul, ← le_maxValue v _ (a o), ← large o, close]⟩
  have translate : multiple r Q' = period (c.out * k.out⁻¹) * multiple r Q := by
    simp [Q, Q', r, DivisionClass.divide, mul_assoc]
  have multiples (o) : ∃ ζ : ℂ, ζ ^ r ^ 2 = 1 ∧ ∀ i, (bundleCoord τ) Q' (o, i) = ζ * (bundleCoord τ) Q (o, i) :=
    good.exists_rootOfUnity_mul_of_sameReduction unit translate (same o).of_smul
  choose ζ root coord using multiples
  let ω := ζ d.1 ^ (r ^ 2 - 1)
  have inverse (o) : ω * ζ o = 1 := by
    have scaled : y c (o, a o) = ω * ζ o * y k (o, a o) := by
      simp only [y, ω, divisionCoord, Q, Q', coord]
      ring
    have fixed : y c (o, a o) = y k (o, a o) :=
      v.eq_of_pow_eq_pow_of_map_sub_lt_one (n := r ^ 2) (by simp [unit]) (large o)
        (by simp [scaled, ω, mul_pow, pow_right_comm _ _ (r ^ 2), root]) (close ..)
    rwa [scaled, mul_eq_right₀ (v.ne_zero_iff.1 (one_pos.trans_le (large o)).ne')] at fixed
  have proportional : Proportional ((bundleCoord τ) Q') ((bundleCoord τ) Q) :=
    ⟨ω, left_ne_zero_of_mul_eq_one (inverse d.1), funext fun ⟨o, i⟩ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, coord, ← mul_assoc, inverse, one_mul]⟩
  simpa using DivisionClass.mk_eq_mk.2 proportional
end SiegelSpace
end
end

-- Lib.Theta.Torus.Power
section
open Matrix
noncomputable section
variable {ι I R : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [CommRing R]
abbrev powerSummand (l : I) : ι ⊕ ι → ι × I ⊕ ι × I := Sum.map (·, l) (·, l)
omit [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] in
theorem map_comp_powerSummand (f : I → I) (l : I) :
    Sum.map (Prod.map id f) (Prod.map id f) ∘ powerSummand (ι := ι) l = powerSummand (f l) :=
  Sum.map_comp_map ..
section
namespace Matrix
end Matrix
open Matrix
variable (I) in
abbrev Matrix.symplecticPower :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₐ[R] Matrix (ι × I ⊕ ι × I) (ι × I ⊕ ι × I) R :=
  tensorOne (.sumProdDistrib ι ι I)
variable (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R)
theorem Matrix.symplecticPower_mulVec_comp (x : ι × I ⊕ ι × I → R) (l : I) :
    (symplecticPower I A *ᵥ x) ∘ powerSummand l = A *ᵥ x ∘ powerSummand l := by
  rw [tensorOne_apply, reindex_apply, submatrix_mulVec_equiv]
  ext (a | a) <;> exact blockDiagonal_mulVec_apply (fun _ => A) _ _ l
theorem bilinForm_neg_J_power (x y : ι × I ⊕ ι × I → R) :
    bilinForm (-J _ ℤ) x y = ∑ l, bilinForm (-J _ ℤ) (x ∘ powerSummand l) (y ∘ powerSummand l) := by
  simp [↓bilinForm_neg_J, dotProduct, Fintype.sum_prod_type_right]
omit [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [CommRing R] in
theorem funext_powerSummand {x y : ι × I ⊕ ι × I → R}
    (eq : ∀ l, x ∘ powerSummand l = y ∘ powerSummand l) : x = y := by
  ext (⟨a, l⟩ | ⟨a, l⟩)
  exacts [congrFun (eq l) (.inl a), congrFun (eq l) (.inr a)]
theorem Matrix.commute_symplecticPower (f : I → I) :
    Commute (symplecticPower I A) ((symplecticComap _ (Prod.map id f)).map (↑)) := by
  refine ext_iff_mulVec.2 fun v => funext_powerSummand fun l => ?_
  simp only [← mulVec_mulVec, symplecticComap_mulVec, symplecticPower_mulVec_comp,
    Function.comp_assoc, map_comp_powerSummand]
theorem Matrix.symplecticPower_J : symplecticPower I (J ι R) = J (ι × I) R := by
  ext (⟨i, l⟩ | ⟨i, l⟩) (⟨j, k⟩ | ⟨j, k⟩)
  all_goals
    obtain rfl | ne := eq_or_ne l k
    · simp [tensorOne_apply, blockDiagonal_apply, J, Matrix.one_apply]
    · simp [tensorOne_apply, blockDiagonal_apply, J, ne]
end
namespace SiegelSpace
variable (τ : SiegelSpace ι)
variable (I) in
def power : SiegelSpace (ι × I) where
  val := blockDiagonal fun _ => τ.val
  isSymm := by simp [Matrix.IsSymm, τ.isSymm.eq]
  posDef_im := by
    rw [blockDiagonal_map _ _ Complex.zero_im, ← kronecker_one]
    exact τ.posDef_im.kronecker .one
theorem complexStructure_power :
    (τ.power I).complexStructure = symplecticPower I τ.complexStructure := by
  have component (x i) (l : I) :
      (τ.power I).periodMap x (i, l) = τ.periodMap (x ∘ powerSummand l) i := by
    simp [periodMap_apply, power, blockDiagonal_mulVec_apply, Function.comp_def]
  refine ext_iff_mulVec.2 fun x => (τ.power I).periodMap.injective (funext fun ⟨i, l⟩ => ?_)
  rw [periodMap_complexStructure_mulVec]
  simp [periodMap_complexStructure_mulVec, component, symplecticPower_mulVec_comp]
theorem isPolarizedQuotient_summand (l : I) :
    (τ.power I).IsPolarizedQuotient τ (symplecticComap _ (·, l)) 1 where
  hom := ext_iff_mulVec.2 fun _ => by
    simp only [← mulVec_mulVec, symplecticComap_mulVec, complexStructure_power,
      symplecticPower_mulVec_comp]
  pos := one_pos
  mul_adjoint := by
    rw [symplecticAdjoint_symplecticComap]
    ext (_ | _) (_ | _) <;> simp [symplecticComap, Matrix.mul_apply, Matrix.one_apply]
omit [DecidableEq ι] in
theorem thetaNull_power (M : ℕ) (c : ThetaChar (ι × I) M) :
    (τ.power I).thetaNull M c = ∏ l, τ.thetaNull M (c ∘ powerSummand l) := by
  let e : (I → ι → ℤ) ≃ (ι × I → ℤ) := (Equiv.piComm _).trans (Equiv.curry ..).symm
  have dot_eq (u w : ι × I → ℂ) : u ⬝ᵥ w = ∑ l, (fun i ↦ u (i, l)) ⬝ᵥ fun i ↦ w (i, l) :=
    Fintype.sum_prod_type_right _
  have term_eq (n : I → ι → ℤ) : (τ.power I).thetaTerm c.toReal 0 (e n) =
      ∏ l, τ.thetaTerm (c.toReal ∘ powerSummand l) 0 (n l) := by
    simp [thetaTerm, e, power, dot_eq, blockDiagonal_mulVec_apply, ← Complex.exp_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [thetaNull, theta, ← e.tsum_eq, tsum_congr term_eq]
  exact (RCLike.hasSum_pi_prod fun l ↦ (τ.summable_thetaTerm _ 0).hasSum).tsum_eq
variable {τ} in
theorem IsMarking.power {σ : ℂ ≃+* ℂ} {τ' : SiegelSpace ι} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
    (hu : IsMarking σ τ τ' u) : IsMarking σ (τ.power I) (τ'.power I) (symplecticPower I u) := by
  rw [IsMarking, complexStructure_power, complexStructure_power, ← symplecticPower_J, ← map_neg]
  exact (hu.one_kronecker I).submatrix _
theorem levelStabilizer_le_power (N : ℕ) [NeZero N] :
    τ.levelStabilizer N ≤ (τ.power I).levelStabilizer N :=
  fun _ ⟨_, hu, congr⟩ => ⟨_, hu.power, map_tensorOne_eq_one congr⟩
end SiegelSpace
end
end

-- Lib.Theta.Estimates.MonomialNulls
section
namespace SiegelSpace
variable {ι ι' A κ : Type} [Fintype ι] [Fintype ι']
  {τ : A → SiegelSpace ι} {τ' : A → SiegelSpace ι'} {θ : A → κ → ℂ} {𝓑 : Set (Finset κ)}
variable (τ θ 𝓑) in
abbrev HasMonomialNulls : Prop := IsMonomialIn 𝓑 ι (τ · |>.thetaNull 4) ThetaChar.parity θ
theorem hasMonomialNulls_thetaNull [DecidableEq ι] {M : ℕ} [NeZero M] (dvd : 4 ∣ M) :
    HasMonomialNulls id (·.thetaNull M) (cuspSupports ι M) := by
  intro B hB
  have classes : ∀ s, ∃ c : ThetaChar ι 4, c.parity = s ∧ c.raiseLevel M ∈ B := hB
  obtain empty | ⟨⟨l⟩⟩ := isEmpty_or_nonempty ι
  ·
    exact ⟨fun _ => isEmptyElim, fun _ => ⟨1, by simp [thetaNull, theta_eq_one]⟩,
      by simp [eq_iff_true_of_subsingleton]⟩
  ·
    obtain ⟨b, -, hb⟩ := classes 0
    let f (c : ThetaChar ι 4) := Function.update (fun _ : ι => b.raiseLevel M) l (c.raiseLevel M)
    have monomial (τ : SiegelSpace ι) (c) :
        τ.thetaNull 4 b ^ (Fintype.card ι - 1) * τ.thetaNull 4 c = ∏ i, τ.thetaNull M (f c i) := by
      simp [f, Function.apply_update fun _ => τ.thetaNull M, Finset.prod_update_of_mem,
        τ.thetaNull_raiseLevel dvd, Finset.card_sdiff, mul_comm]
    refine ⟨f, fun τ => ⟨_, monomial τ⟩, fun s => ?_⟩
    obtain ⟨c, parity, hc⟩ := classes s
    exact ⟨c, parity, by grind⟩
namespace HasMonomialNulls
variable (h : HasMonomialNulls τ θ 𝓑)
include h
theorem prod (h' : HasMonomialNulls τ' θ 𝓑) :
    HasMonomialNulls (fun x => (τ x).prod (τ' x)) θ 𝓑 := by
  intro B hB
  obtain ⟨f, monomial, classes⟩ := h B hB
  obtain ⟨f', monomial', classes'⟩ := h' B hB
  let F (c : ThetaChar (ι ⊕ ι') 4) : ι ⊕ ι' → κ :=
    Sum.elim (f (c ∘ Sum.map .inl .inl)) (f' (c ∘ Sum.map .inr .inr))
  refine ⟨F, fun x => ?_, fun s => ?_⟩
  · obtain ⟨a, eq : ∀ c, a * (τ x).thetaNull 4 c = ∏ i, θ x (f c i)⟩ := monomial x
    obtain ⟨a', eq' : ∀ c, a' * (τ' x).thetaNull 4 c = ∏ i, θ x (f' c i)⟩ := monomial' x
    refine ⟨a * a', fun c => ?_⟩
    show a * a' * ((τ x).prod (τ' x)).thetaNull 4 c = ∏ i, θ x (F c i)
    rw [thetaNull_prod, mul_mul_mul_comm, eq, eq', Fintype.prod_sum_type]
    rfl
  ·
    obtain ⟨s, s', rfl⟩ := exists_eq_pair s
    obtain ⟨c, rfl, mem⟩ := classes s
    obtain ⟨c', rfl, mem'⟩ := classes' s'
    exact ⟨pair c c', comp_pair ZMod.cast c c', by simp [F, mem, mem']⟩
theorem power (I : Type) [Fintype I] [DecidableEq I] :
    HasMonomialNulls (fun x => (τ x).power I) θ 𝓑 := by
  intro B hB
  obtain ⟨f, monomial, classes⟩ := h B hB
  let F (c : ThetaChar (ι × I) 4) (i : ι × I) : κ := f (c ∘ powerSummand i.2) i.1
  refine ⟨F, fun x => ?_, fun s => ?_⟩
  · obtain ⟨a, eq : ∀ c, a * (τ x).thetaNull 4 c = ∏ i, θ x (f c i)⟩ := monomial x
    refine ⟨a ^ Fintype.card I, fun c => ?_⟩
    calc a ^ Fintype.card I * ((τ x).power I).thetaNull 4 c
        = ∏ l, a * (τ x).thetaNull 4 (c ∘ powerSummand l) := by
          simp [thetaNull_power, Finset.prod_mul_distrib]
      _ = ∏ i, θ x (F c i) := by simp only [F, eq, Fintype.prod_prod_type_right]
  ·
    choose c parity mem using fun l => classes (s ∘ powerSummand l)
    let b : ThetaChar (ι × I) 4 := Sum.elim (fun i => c i.2 (.inl i.1)) fun i => c i.2 (.inr i.1)
    have summand (l) : b ∘ powerSummand l = c l := by ext (_ | _) <;> rfl
    have b_parity : b.parity = s :=
      funext_powerSummand fun l => (congrArg ThetaChar.parity (summand l)).trans (parity l)
    exact ⟨b, b_parity, by simp [F, summand, mem]⟩
end HasMonomialNulls
end SiegelSpace
end

-- Lib.Theta.SmallHeight.Determinant
section
open Matrix NumberField Module Submodule AbsoluteValue Heisenberg
noncomputable section
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {w : AbsoluteValue ℂ ℝ}
  {M D D' r : ℕ} [NeZero M] {f g : (ι ⊕ ι → ℝ) → ℂ}
  {Γ Z : AddSubgroup (ι ⊕ ι → ℝ)} {y ξ : ι ⊕ ι → ℝ}
  {A B : Set (ι ⊕ ι → ℝ)} {T : Finset (ι ⊕ ι → ℝ)} {ε ε' : ℝ}
variable (τ w D f) in
abbrev canonicalNorm (x : ι ⊕ ι → ℝ) : ℝ := w (f x) / Real.exp (D * τ.canonicalLocalHeight w x)
variable (τ w D f y A ε) in
structure IsPeakSection : Prop where
  mem : f ∈ τ.thetaSpace D
  ne_zero : f y ≠ 0
  le : ∀ x ∈ A, τ.canonicalNorm w D f x ≤ Real.exp (-ε) * τ.canonicalNorm w D f y
variable (τ w D Γ ξ ε) in
def HasPeakOverCoset : Prop := ∃ f c, τ.IsPeakSection w D f (c + ξ) ((c + ·) '' Γ) ε
theorem IsPeakSection.mono (hf : τ.IsPeakSection w D f y A ε) (subset : ∀ x ∈ B, f x ≠ 0 → x ∈ A) :
    τ.IsPeakSection w D f y B ε where
  __ := hf
  le x hx := by
    by_cases zero : f x = 0
    · simpa [canonicalNorm, zero] using by positivity
    · exact hf.le x (subset x hx zero)
theorem canonicalNorm_mul : τ.canonicalNorm w (D + D') (f * g) y =
    τ.canonicalNorm w D f y * τ.canonicalNorm w D' g y := by
  simp [canonicalNorm, add_mul, Real.exp_add, div_mul_div_comm]
theorem IsPeakSection.mul (hf : τ.IsPeakSection w D f y A ε) (hg : τ.IsPeakSection w D' g y A ε') :
    τ.IsPeakSection w (D + D') (f * g) y A (ε + ε') where
  mem := SetLike.mul_mem_graded hf.mem hg.mem
  ne_zero := mul_ne_zero hf.ne_zero hg.ne_zero
  le x hx := by
    grw [canonicalNorm_mul, canonicalNorm_mul, hf.le x hx, hg.le x hx, neg_add, Real.exp_add,
      mul_mul_mul_comm]
theorem IsPeakSection.pow (hf : τ.IsPeakSection w D f y A ε) (j : ℕ) :
    τ.IsPeakSection w (j * D) (f ^ j) y A (j * ε) where
  mem := SetLike.pow_mem_graded j hf.mem
  ne_zero := pow_ne_zero j hf.ne_zero
  le x hx := by
    simpa [canonicalNorm, mul_pow, div_pow, ← Real.exp_nat_mul, mul_assoc] using
      pow_le_pow_left₀ (by positivity) (hf.le x hx) j
variable (w) in
theorem exists_isPeakSection_zero (finite : A.Finite) (hf : f ∈ τ.thetaSpace D) (hy : y ∈ A)
    (ne : f y ≠ 0) : ∃ z ∈ A, τ.IsPeakSection w D f z A 0 := by
  obtain ⟨z, hz, largest⟩ := A.exists_max_image (τ.canonicalNorm w D f) finite ⟨y, hy⟩
  have pos : 0 < τ.canonicalNorm w D f z :=
    (div_pos (w.pos ne) (Real.exp_pos _)).trans_le (largest y hy)
  exact ⟨z, hz, hf, by simpa [Real.exp_pos] using pos, by simpa using largest⟩
theorem HasPeakOverCoset.sub (coset : τ.HasPeakOverCoset w D Γ ξ ε) (hy : y ∈ Γ) :
    τ.HasPeakOverCoset w D Γ (y - ξ) ε := by
  obtain ⟨f, c, peak⟩ := coset
  have mirror (x) : -(c + y) + x = -(c + (y - x)) := by abel
  refine ⟨fun x => f (-x), -(c + y), comp_neg_mem_thetaFunctions peak.mem, ?_,
    Set.forall_mem_image.2 fun x hx => ?_⟩
  · simpa only [mirror, neg_neg, sub_sub_cancel] using peak.ne_zero
  · simpa only [canonicalNorm, mirror, neg_neg, sub_sub_cancel, QuadraticMap.map_neg] using
      peak.le _ ⟨y - x, sub_mem hy hx, rfl⟩
theorem exists_isPeakSection_of_localHeightDiff_le (even : Even M)
    (le : ∀ x ∈ A, ε + τ.localHeightDiff w 2 (M • y) ≤ τ.localHeightDiff w 2 (M • x)) :
    ∃ g, τ.IsPeakSection w (M ^ 2) g y A ε := by
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two (M • y)
  let g (x) := τ.thetaBasis M x (c.raiseLevel M)
  have g_eq (x) : g x = τ.unitaryThetaVector 2 (M • x) c :=
    τ.unitaryThetaVector_raiseLevel even.two_dvd ..
  let n (x) := τ.logMaxTheta w 2 (M • x) - (M ^ 2 : ℕ) * τ.canonicalLocalHeight w x
  refine ⟨g, thetaBasis_mem_thetaFunctions even _, w.pos_iff.1 ?_, fun x hx => ?_⟩
  · rw [g_eq, largest]
    positivity
  have n_eq (x) : n x = τ.logThetaBound w - τ.localHeightDiff w 2 (M • x) := by
    rw [localHeightDiff, QuadraticMap.map_nsmul_eq]
    grind
  calc _ ≤ Real.exp (n x) := by
        grw [canonicalNorm, g_eq, apply_unitaryThetaVector_le_exp_logMaxTheta, Real.exp_sub]
    _ ≤ Real.exp (-ε + n y) := by
        gcongr
        linarith [n_eq x, n_eq y, le x hx]
    _ = _ := by rw [Real.exp_add, canonicalNorm, g_eq, largest, Real.exp_sub]
theorem IsPeakSection.exists_isPeakSection_translate {a}
    (hf : τ.IsPeakSection w (M ^ 2) f (a + y) ((a + ·) '' A) ε) (even : Even M) :
    ∃ g : _ → ℂ, τ.IsPeakSection w (2 * M ^ 2) (fun x => f (a + x) * g (a - x)) y A
      (ε - τ.localHeightError w 2) := by
  obtain ⟨g, hg⟩ : ∃ g, τ.IsPeakSection w (M ^ 2) g (a - y) .univ (-τ.localHeightError w 2) :=
    exists_isPeakSection_of_localHeightDiff_le even fun x _ => by
      grw [τ.localHeightDiff_le_localHeightError w (M • (a - y)) even_two, neg_add_cancel,
        ← τ.localHeightDiff_nonneg w _ even_two]
  have square : (fun x => f (a + x) * g (a - x)) ∈ τ.thetaSpace (2 * M ^ 2) := by
    simpa only [thetaSpace, mul_smul, div_one] using add_mul_sub_mem_thetaFunctions (by simp [-nsmul_eq_mul]) hf.mem hg.mem a
  refine ⟨g, square, mul_ne_zero hf.ne_zero hg.ne_zero, fun x hx => ?_⟩
  have product (x) : τ.canonicalNorm w (2 * M ^ 2) (fun x => f (a + x) * g (a - x)) x =
      τ.canonicalNorm w (M ^ 2) f (a + x) * τ.canonicalNorm w (M ^ 2) g (a - x) *
        Real.exp (M ^ 2 * (2 * τ.canonicalLocalHeight w a)) := by
    simp only [canonicalNorm, div_mul_div_comm, ← Real.exp_add, ← mul_add,
      QuadraticMap.map_add_add_map_sub]
    simp [mul_add, Real.exp_add, field]
  grw [product, product, hf.le _ ⟨x, hx, rfl⟩, hg.le (a - x) trivial, sub_eq_add_neg ε, neg_add,
    Real.exp_add, mul_mul_mul_comm, mul_assoc]
variable (τ D r) in
structure ThetaMinor where
  point : Fin r → ι ⊕ ι → ℝ
  fn : Matrix (Fin r) (ι ⊕ ι → ℝ) ℂ
  mem (i) : fn i ∈ τ.thetaSpace D
  canonicalNorm_le (w : AbsoluteValue ℂ ℝ) (i x) :
    τ.canonicalNorm w D (fn i) x ≤ Real.exp (τ.logThetaBound w)
  det_ne_zero : fn.maximalMinor point ≠ 0
variable (τ D A) in
def thetaRank : ℕ := finrank ℂ ((τ.thetaSpace D).map (.funLeft ℂ ℂ ((↑) : A → _)))
theorem thetaRank_le : τ.thetaRank (M ^ 2) A ≤ M ^ (2 * Fintype.card ι) := by
  grw [thetaRank, finrank_map_le, finrank_thetaSpace_le, pow_mul]
theorem log_thetaRank_le : Real.log (τ.thetaRank (M ^ 2) A) ≤ 2 * Fintype.card ι * M := by
  obtain zero | pos := (τ.thetaRank (M ^ 2) A).eq_zero_or_pos
  · simpa [zero] using by positivity
  grw [thetaRank_le, Nat.cast_pow, Real.log_pow, Real.log_le_self M.cast_nonneg, Nat.cast_mul,
    Nat.cast_two]
theorem thetaRank_pos (even : Even M) : 0 < τ.thetaRank (M ^ 2) Z :=
  have ⟨f, hf, ne⟩ := (τ.isAmpleFamily_thetaBasis even).exists_apply_ne_zero 0
  one_le_finrank_iff.2 <| (Submodule.ne_bot_iff _).2
    ⟨_, ⟨f, hf, rfl⟩, Function.ne_iff.2 ⟨⟨0, zero_mem Z⟩, ne⟩⟩
theorem thetaRank_le_thetaRank [NeZero D]
    (zero : ∀ f ∈ τ.thetaSpace D, (∀ x ∈ A, f x = 0) → ∀ z ∈ B, f z = 0) :
    τ.thetaRank D B ≤ τ.thetaRank D A := by
  let W (A : Set (ι ⊕ ι → ℝ)) := τ.thetaSpace D ⊓ (LinearMap.funLeft ℂ ℂ ((↑) : A → _)).ker
  have codim (A) : τ.thetaRank D A + finrank ℂ (W A) = finrank ℂ (τ.thetaSpace D) :=
    finrank_map_add_finrank_inf_ker ..
  have le : W A ≤ W B := fun f ⟨hf, on_A⟩ =>
    ⟨hf, funext fun z => zero f hf (congrFun on_A ⟨·, ·⟩) z z.2⟩
  linarith [codim A, codim B, finrank_mono le]
theorem exists_apply_ne_zero_of_card_lt [NeZero D] (few : T.card < τ.thetaRank D B) :
    ∃ f ∈ τ.thetaSpace D, (∀ x ∈ T, f x = 0) ∧ ∃ z ∈ B, f z ≠ 0 := by
  by_contra! zero
  have le : τ.thetaRank D T ≤ T.card := (finrank_le _).trans_eq (by simp)
  exact few.not_ge ((thetaRank_le_thetaRank zero).trans le)
theorem exists_thetaMinor_of_le_thetaRank (even : Even M) (le : r ≤ τ.thetaRank (M ^ 2) A) :
    ∃ X : τ.ThetaMinor (M ^ 2) r, ∀ b, X.point b ∈ A := by
  rw [thetaRank, ← span_thetaBasis even, map_span, ← Set.range_comp] at le
  set restrictions := Set.range _
  have := Module.Finite.span_of_finite ℂ restrictions.toFinite
  obtain ⟨v, mem, -, independent⟩ := exists_fun_fin_finrank_span_eq ℂ restrictions
  choose I eq using fun i => mem (.castLE le i)
  have on_A : LinearIndependent ℂ fun i (x : A) => τ.thetaBasis M x (I i) := by
    simpa only [Function.comp_def, ← eq] using! independent.comp _ (Fin.castLE_injective le)
  obtain ⟨x, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 on_A
  have norm_le (w : AbsoluteValue ℂ ℝ) (i z) :
      τ.canonicalNorm w (M ^ 2) (τ.thetaBasis M · (I i)) z ≤ Real.exp (τ.logThetaBound w) := by
    grw [canonicalNorm, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, thetaBasis,
      apply_unitaryThetaVector_le, QuadraticMap.map_nsmul_eq, Nat.cast_pow]
  exact ⟨⟨(x ·), of fun i z => τ.thetaBasis M z (I i),
    fun _ => thetaBasis_mem_thetaFunctions even _, norm_le, det_ne⟩, fun b => (x b).2⟩
namespace ThetaMinor
variable (X : τ.ThetaMinor D r)
variable (w) in
def deficit : ℝ :=
  ∑ b, (Real.log r * w.arch + τ.logThetaBound w + D * τ.canonicalLocalHeight w (X.point b)) -
    Real.log (w (X.fn.maximalMinor X.point))
theorem degreeLE_deficit (hτ : τ.HasAlgebraicModuli) {t : ℝ}
    (low : ∀ b, τ.CanonicalHeightLE (X.point b) t) :
    arithmeticPlaces.DegreeLE X.deficit (r * (Real.log r + τ.heightDiffBound + D * t)) := by
  have column (b) : arithmeticPlaces.DegreeLE (fun w => Real.log r * w.arch + τ.logThetaBound w +
      D * τ.canonicalLocalHeight w (X.point b)) (Real.log r + τ.heightDiffBound + D * t) :=
    ((degreeLE_mul_arch _).add (degreeLE_heightDiffBound hτ).1).add
      ((low b).const_mul _)
  exact ((PlaceSystem.DegreeLE.sum column .univ).sub_log _).trans_le (by simp [mul_add])
theorem deficit_nonneg : 0 ≤ X.deficit w := by
  rw [deficit, sub_nonneg, Real.log_le_iff_le_exp (w.pos X.det_ne_zero), maximalMinor]
  grw [w.det_le_exp fun i b => by
      simpa only [Real.exp_add, ← div_le_iff₀ (Real.exp_pos _)] using! X.canonicalNorm_le w i _,
    Nat.factorial_le_pow]
  simp [Finset.sum_add_distrib, add_comm, add_assoc, mul_comm, mul_left_comm]
variable [NeZero D]
theorem maximalMinor_mul_apply (rank_le : τ.thetaRank D A ≤ r) (mem : ∀ b, X.point b ∈ A)
    (hf : f ∈ τ.thetaSpace D) (hy : y ∈ A) : X.fn.maximalMinor X.point * f y =
      ∑ b, f (X.point b) * X.fn.maximalMinor (Function.update X.point b y) := by
  let θ (i) (z : A) := X.fn i z
  have independent : LinearIndependent ℂ θ :=
    linearIndependent_iff_exists_det_ne_zero.2 ⟨fun b => ⟨_, mem b⟩, X.det_ne_zero⟩
  have spans : span ℂ (.range θ) = (τ.thetaSpace D).map (.funLeft ℂ ℂ (↑)) :=
    eq_of_le_of_finrank_le (span_le.2 (Set.range_subset_iff.2 fun i => ⟨_, X.mem i, rfl⟩))
      (by simpa [finrank_span_eq_card independent] using! rank_le)
  obtain ⟨α, expand⟩ := (mem_span_range_iff_exists_fun ℂ).1 (spans.ge ⟨f, hf, rfl⟩)
  have value {z} (hz : z ∈ A) : f z = (α ᵥ* X.fn) z := by
    simpa [vecMul_eq_sum] using! (congrFun expand ⟨z, hz⟩).symm
  let B := X.fn.submatrix id X.point
  calc B.det * f y = (α ᵥ* B ᵥ* (B.adjugate * X.fn)) y := by
        simp [← Matrix.mul_assoc, mul_adjugate, vecMul_smul, value hy]
    _ = _ := by
        simp only [value (mem _), ← adjugate_submatrix_mul_apply_eq_maximalMinor]
        rfl
theorem exists_exchange {S} (rank_le : τ.thetaRank D A ≤ r) (subset : insert y S ⊆ A)
    (mem : ∀ b, X.point b ∈ S) (peak : τ.IsPeakSection w D f y S ε) :
    ∃ Y : τ.ThetaMinor D r, (∀ b, Y.point b ∈ insert y S) ∧
      Y.deficit w + ε ≤ X.deficit w + Real.log r * w.arch := by
  let det := X.fn.maximalMinor
  let new (b) := Function.update X.point b y
  let term (b) := f (X.point b) * det (new b)
  have expand : ∑ b, term b = det X.point * f y :=
    (X.maximalMinor_mul_apply rank_le (subset <| .inr <| mem ·) peak.mem (subset (.inl rfl))).symm
  have ne : det X.point * f y ≠ 0 := mul_ne_zero X.det_ne_zero peak.ne_zero
  obtain ⟨b, -, largest⟩ := Finset.univ.exists_max_image (w <| term ·)
    (Finset.nonempty_of_sum_ne_zero (expand.trans_ne ne))
  have le : w (det X.point * f y) ≤ r ^ w.arch * w (term b) := by
    simpa [expand] using w.sum_le_card_pow_arch_mul (w.nonneg _) largest
  obtain ⟨f_ne, det_ne⟩ : f (X.point b) ≠ 0 ∧ det (new b) ≠ 0 :=
    mul_ne_zero_iff.1 fun zero : term b = 0 => (w.pos ne).not_ge (by simpa [zero] using le)
  refine ⟨{ X with point := new b, det_ne_zero := det_ne },
    fun i => by by_cases eq : i = b <;> simp [new, eq, mem], ?_⟩
  let L (z) := Real.log (w z)
  let q (x) := D * τ.canonicalLocalHeight w x
  have large : L (det X.point) + L (f y) ≤
      w.arch * Real.log r + (L (f (X.point b)) + L (det (new b))) := by
    simpa [term, Real.log_mul, mul_ne_zero_iff.1 ne, f_ne, det_ne, b.pos.ne'] using
      Real.log_le_log (w.pos ne) le
  have small : L (f (X.point b)) - q (X.point b) ≤ -ε + (L (f y) - q y) := by
    simpa [Real.log_mul, Real.log_div, f_ne, peak.ne_zero] using
      Real.log_le_log (div_pos (w.pos f_ne) (Real.exp_pos _)) (peak.le _ (mem b))
  have same (i : {i // i ≠ b}) : new b i = X.point i := Function.update_of_ne i.2 ..
  have changed : new b b = y := Function.update_self ..
  simp only [deficit, Fintype.sum_eq_add_sum_subtype_ne _ b, same, changed]
  linarith
theorem mul_le_deficit {S n} (rank_le : τ.thetaRank D A ≤ r) (subset : S ⊆ A)
    (mem : ∀ b, X.point b ∈ S) (peaks : ∀ T : Finset (ι ⊕ ι → ℝ), T.card < n →
      ∃ y ∈ A, ∃ f, τ.IsPeakSection w D f y (S ∪ T) ε) :
    n * (ε - Real.log r * w.arch) ≤ X.deficit w := by
  classical
  induction n generalizing X S with
  | zero => simpa using X.deficit_nonneg
  | succ n ih =>
    obtain ⟨y, hy, f, peak⟩ := peaks ∅ n.succ_pos
    have larger : insert y S ⊆ A := Set.insert_subset hy subset
    obtain ⟨Y, points, drop⟩ := X.exists_exchange rank_le larger mem (by simpa using peak)
    have rest : n * (ε - Real.log r * w.arch) ≤ Y.deficit w :=
      ih Y larger points fun T few => by
        simpa [Set.insert_union] using peaks (insert y T) (by grw [Finset.card_insert_le, few])
    push_cast
    linarith
end ThetaMinor
theorem HasPeakOverCoset.exists_isPeakSection_union (far : τ.HasPeakOverCoset w (M ^ 2) Γ y ε)
    (even : Even M) (subset : A ⊆ Γ) (f : _ → ℂ) (a) (zero : ∀ x ∈ B, f (a + x) = 0)
    (largest : τ.IsPeakSection w (M ^ 2) f (a + y) ((a + ·) '' A) 0) :
    ∃ F, τ.IsPeakSection w ((2 * M) ^ 2) F y (A ∪ B) (ε - 2 * τ.localHeightError w 2) := by
  set E := τ.localHeightError w 2
  obtain ⟨s, c, peak⟩ := far
  obtain ⟨g, f_moved⟩ := largest.exists_isPeakSection_translate even
  obtain ⟨g', s_moved⟩ := peak.exists_isPeakSection_translate even
  let F (x) := f (a + x) * g (a - x) * (s (c + x) * g' (c - x))
  have product : τ.IsPeakSection w (2 * M ^ 2 + 2 * M ^ 2) F y A (0 - E + (ε - E)) :=
    f_moved.mul (s_moved.mono fun x hx _ => subset hx)
  refine ⟨F, .mono ?_ fun x hx ne => hx.resolve_right fun hx => ne (by simp [F, zero x hx])⟩
  convert product using 1 <;> ring
theorem HasPeakOverCoset.exists_isPeakSection (coset : τ.HasPeakOverCoset w (M ^ 2) Γ ξ ε)
    (even : Even M) (le : Γ ≤ Z) (hξ : ξ ∈ Z) (finite : A.Finite) (subset : A ⊆ Γ)
    (few : 2 * T.card < τ.thetaRank (M ^ 2) Γ) :
    ∃ y ∈ Z, ∃ F, τ.IsPeakSection w ((2 * M) ^ 2) F y (A ∪ T) (ε - 2 * τ.localHeightError w 2) := by
  classical
  obtain ⟨u, hu, zero, z, hz, ne⟩ := exists_apply_ne_zero_of_card_lt
    (T := T ∪ T.image (ξ + ·)) (by grw [Finset.card_union_le, Finset.card_image_le, ← two_mul, few])
  obtain ⟨p, hp | ⟨x, hx, rfl⟩, largest⟩ := exists_isPeakSection_zero w
    ((finite.insert z).union (finite.image (ξ + ·))) hu (.inl (.inl rfl)) ne
  ·
    replace hp : p ∈ Γ := Set.insert_subset hz subset hp
    exact ⟨p - ξ, sub_mem (le hp) hξ, (coset.sub hp).exists_isPeakSection_union even subset u ξ
      (by simp +contextual [zero]) (by simpa using largest.mono fun _ mem _ => .inr mem)⟩
  ·
    have far : τ.HasPeakOverCoset w (M ^ 2) Γ (ξ + x) ε := by
      simpa [add_comm] using (coset.sub Γ.zero_mem).sub (subset hx)
    exact ⟨ξ + x, add_mem hξ (le (subset hx)), far.exists_isPeakSection_union even subset u 0
      (by simp +contextual [zero]) (by simpa using largest.mono fun _ mem _ => .inl (.inr mem))⟩
end SiegelSpace
end
end
