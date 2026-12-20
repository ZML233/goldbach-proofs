import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Valuation

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

section Descent

variable {M : Type} [Field M] [CharZero M] [Algebra K M]

private lemma desc_map (σ : M →ₐ[K] L) {x : M} (hx : x ∈ algebraicClosure ℚ M) :
    σ x ∈ algebraicClosure ℚ L :=
  (map_mem_algebraicClosure_iff (σ.restrictScalars ℚ)).2 hx

/-- Interpolate the indicator of a distinguished embedding using only constants. -/
private lemma desc_indicator (i : M →ₐ[K] L)
    (hsep : ∀ σ : M →ₐ[K] L, σ ≠ i →
      ∃ t : M, t ∈ algebraicClosure ℚ M ∧ i t ≠ σ t)
    (s : Finset (M →ₐ[K] L)) (hi : i ∉ s) :
    ∃ (J : Type) (_ : Fintype J) (a : J → L) (b : J → M),
      (∀ j, a j ∈ algebraicClosure ℚ L) ∧ (∀ j, b j ∈ algebraicClosure ℚ M) ∧
      (∑ j, a j * i (b j)) = 1 ∧ ∀ σ ∈ s, (∑ j, a j * σ (b j)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, ?_⟩
    simp
  | @insert τ s _ ih =>
    obtain ⟨t, ht, hne⟩ := hsep τ (fun he => hi (he ▸ Finset.mem_insert_self τ s))
    obtain ⟨J, hJ, a, b, ha, hb, hi', hs⟩ :=
      ih (fun h => hi (Finset.mem_insert_of_mem h))
    let u := (i t - τ t)⁻¹
    have hu : u ∈ algebraicClosure ℚ L :=
      (algebraicClosure ℚ L).inv_mem (sub_mem (desc_map i ht) (desc_map τ ht))
    let a' : J ⊕ J → L := Sum.elim (fun j => u * a j) (fun j => -(τ t) * u * a j)
    let b' : J ⊕ J → M := Sum.elim (fun j => t * b j) b
    have factor (σ : M →ₐ[K] L) :
        (∑ k, a' k * σ (b' k)) = (σ t - τ t) * u * (∑ j, a j * σ (b j)) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [a', b', Sum.elim_inl, Sum.elim_inr, map_mul]
      ring
    refine ⟨J ⊕ J, inferInstance, a', b', ?_, ?_, ?_, ?_⟩
    · rintro (j | j)
      · exact mul_mem hu (ha j)
      · exact mul_mem (mul_mem (neg_mem (desc_map τ ht)) hu) (ha j)
    · rintro (j | j)
      · exact mul_mem ht (hb j)
      · exact hb j
    · rw [factor, hi', mul_one]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hne)
    · intro σ hσ
      rw [factor]
      rcases Finset.mem_insert.mp hσ with rfl | h
      · rw [sub_self, zero_mul, zero_mul]
      · rw [hs σ h, mul_zero]

variable [FiniteDimensional K M]

private lemma desc_trace (i : M →ₐ[K] L)
    (hsep : ∀ σ : M →ₐ[K] L, σ ≠ i →
      ∃ t : M, t ∈ algebraicClosure ℚ M ∧ i t ≠ σ t) :
    ∃ (J : Type) (_ : Fintype J) (a : J → L) (b : J → M),
      (∀ j, a j ∈ algebraicClosure ℚ L) ∧ (∀ j, b j ∈ algebraicClosure ℚ M) ∧
      ∀ z : M, i z = ∑ j, a j * liftK (Algebra.trace K M (b j * z)) := by
  classical
  obtain ⟨J, hJ, a, b, ha, hb, hi, hs⟩ :=
    desc_indicator i hsep (Finset.univ.erase i) (by simp)
  refine ⟨J, hJ, a, b, ha, hb, ?_⟩
  intro z
  symm
  simp only [liftK, trace_eq_sum_embeddings L, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ : M →ₐ[K] L, (∑ j, a j * σ (b j)) * σ z := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    _ = i z := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [hi, one_mul]
      · intro σ _ hσ
        rw [hs σ (Finset.mem_erase.mpr ⟨hσ, Finset.mem_univ _⟩), zero_mul]

private lemma desc_const {V : ValuationSubring L} (hV : Triv V)
    {a : L} (ha : a ∈ algebraicClosure ℚ L) : V.valuation a ≤ 1 :=
  v_const_le hV (algebraicClosure ℚ L).val ⟨a, ha⟩

private lemma desc_trace_bound {V : ValuationSubring L} (hV : Triv V)
    {b z : M} (hb : b ∈ algebraicClosure ℚ M)
    (hz : ∀ σ : M →ₐ[K] L, V.valuation (σ z) ≤ 1) :
    V.valuation (liftK (Algebra.trace K M (b * z))) ≤ 1 := by
  unfold liftK
  rw [trace_eq_sum_embeddings L]
  apply V.valuation.map_sum_le
  intro σ _
  rw [map_mul, map_mul]
  exact le_trans (mul_le_of_le_one_left zero_le (desc_const hV (desc_map σ hb))) (hz σ)

omit [CharZero M] in
/-- A conjugate can exclude at most one of the proposed integral shifts. -/
private lemma desc_shift (w : M) {V : ValuationSubring L} (hV : Triv V) :
    ∃ c : Fin (Fintype.card (M →ₐ[K] L) + 1),
      ∀ σ : M →ₐ[K] L, 1 ≤ V.valuation (σ w - (c.val : L)) := by
  classical
  by_contra! h
  choose σ hb using h
  have hinj : Function.Injective σ := by
    intro c d he
    by_contra hne
    have hlt := V.valuation.map_sub_lt (hb c) (hb d)
    rw [he, sub_sub_sub_cancel_left] at hlt
    have hq : (d.val : ℚ) - (c.val : ℚ) ≠ 0 :=
      sub_ne_zero.mpr (fun he' => hne (Fin.ext (Nat.cast_injective he'.symm)))
    have hunit := v_const_eq hV (Algebra.ofId ℚ L) hq
    rw [map_sub, map_natCast, map_natCast] at hunit
    exact hlt.ne hunit
  have hcard := Fintype.card_le_of_injective σ hinj
  rw [Fintype.card_fin] at hcard
  omega

private lemma desc_shift_deriv (D : Derivation ℚ L L) (w : L) (c : ℕ)
    {V : ValuationSubring L} (hw : V.valuation w ≤ 1)
    (hc : 1 ≤ V.valuation (w - (c : L))) :
    V.valuation (D ((w - (c : L))⁻¹)) = V.valuation (D w) := by
  have hle : V.valuation (c : L) ≤ 1 := by simp
  have hu := le_antisymm (V.valuation.map_sub_le hw hle) hc
  rw [D.leibniz_inv, map_sub, D.map_natCast, sub_zero, smul_eq_mul, map_mul,
    Valuation.map_neg, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul]

private lemma desc_dominates {J : Type} [Fintype J] (a : J → L) (u : J → K)
    (ha : ∀ j, a j ∈ algebraicClosure ℚ L)
    {z : L} (he : z = ∑ j, a j * liftK (u j)) (D : Derivation ℚ L L)
    {V : ValuationSubring L} (hV : Triv V) (hne : V.valuation (D z) ≠ 0) :
    ∃ j, V.valuation (D z) ≤ V.valuation (D (liftK (u j))) := by
  have he' : D z = ∑ j, a j * D (liftK (u j)) := by
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hd := OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic
      D (mem_algebraicClosure_iff.mp (ha j))
    rw [D.leibniz, hd, smul_zero, add_zero, smul_eq_mul]
  by_contra! h
  apply lt_irrefl (V.valuation (D z))
  conv_lhs => rw [he']
  apply V.valuation.map_sum_lt hne
  intro j _
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (desc_const hV (ha j))) (h j)

private lemma desc_finite (i : M →ₐ[K] L)
    (hsep : ∀ σ : M →ₐ[K] L, σ ≠ i →
      ∃ t : M, t ∈ algebraicClosure ℚ M ∧ i t ≠ σ t) (w : M) :
    ∃ S : Finset K, ∀ V : ValuationSubring L, Triv V → V.valuation (i w) ≤ 1 →
      ∀ D : Derivation ℚ L L, ∃ x ∈ S, V.valuation (liftK x) = 1 ∧
        V.valuation (D (i w)) ≤ V.valuation (D (liftK x)) := by
  classical
  obtain ⟨J, hJ, a, b, ha, hb, he⟩ := desc_trace i hsep
  let I := Fin (Fintype.card (M →ₐ[K] L) + 1)
  let u : I → J → K := fun c j => Algebra.trace K M (b j * (w - (c.val : M))⁻¹)
  let T := Finset.univ.image (fun p : I × J => u p.1 p.2)
  refine ⟨insert 1 (T ∪ T.image (fun x => x + 1)), ?_⟩
  intro V hV hw D
  by_cases hzero : V.valuation (D (i w)) = 0
  · refine ⟨1, Finset.mem_insert_self _ _, by simp, ?_⟩
    rw [hzero]
    exact zero_le
  obtain ⟨c, hc⟩ := desc_shift w hV
  let z := (w - (c.val : M))⁻¹
  have hzb (σ : M →ₐ[K] L) : V.valuation (σ z) ≤ 1 := by
    unfold z
    rw [map_inv₀, map_sub, map_natCast, map_inv₀]
    exact inv_le_one_of_one_le₀ (hc σ)
  have hder : V.valuation (D (i z)) = V.valuation (D (i w)) := by
    unfold z
    rw [map_inv₀, map_sub, map_natCast]
    exact desc_shift_deriv D (i w) c.val hw (hc i)
  obtain ⟨j, hj⟩ := desc_dominates a (u c) ha (he z) D hV (hder ▸ hzero)
  rw [hder] at hj
  have hmem : u c j ∈ T := Finset.mem_image.mpr ⟨(c, j), Finset.mem_univ _, rfl⟩
  have hb' : V.valuation (liftK (u c j)) ≤ 1 := desc_trace_bound hV (hb j) hzb
  rcases hb'.eq_or_lt with hunit | hlt
  · exact ⟨u c j, Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem), hunit, hj⟩
  · refine ⟨u c j + 1, Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u c j, hmem, rfl⟩)), ?_, ?_⟩
    · rw [map_add, map_one, V.valuation.map_add_eq_of_lt_right (by rwa [map_one]), map_one]
    · rw [map_add, map_one, map_add, D.map_one_eq_zero, add_zero]
      exact hj

end Descent

theorem descend_coord (ι : C →ₐ[ℚ] L) (D₀ D₁ : Derivation ℚ L L)
    (w : L) (hw : w ∈ IntermediateField.adjoin K (Set.range ι)) :
    ∃ S : Finset K, ∀ V : ValuationSubring L, Triv V → V.valuation w ≤ 1 →
      ∀ A B' : L, ∃ z ∈ S, V.valuation (liftK z) = 1 ∧
        V.valuation (A * D₀ w + B' * D₁ w) ≤
          V.valuation (A * D₀ (liftK z) + B' * D₁ (liftK z)) := by
  classical
  obtain ⟨T, hT, hw'⟩ := IntermediateField.exists_finset_of_mem_adjoin hw
  let M := IntermediateField.adjoin K (T : Set L)
  have hsep : ∀ σ : M →ₐ[K] L, σ ≠ M.val →
      ∃ t : M, t ∈ algebraicClosure ℚ M ∧ M.val t ≠ σ t := by
    intro σ hσ
    by_contra! hf
    apply hσ
    apply IntermediateField.adjoin_algHom_ext K
    intro x hx
    obtain ⟨t, ht⟩ := hT hx
    let y : M := ⟨x, IntermediateField.subset_adjoin K _ hx⟩
    have hy : y ∈ algebraicClosure ℚ M := by
      apply (map_mem_algebraicClosure_iff (M.val.restrictScalars ℚ)).mp
      change x ∈ algebraicClosure ℚ L
      rw [← ht]
      exact mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom ι
        (Algebra.IsAlgebraic.isAlgebraic t))
    exact (hf y hy).symm
  obtain ⟨S, hS⟩ := desc_finite M.val hsep ⟨w, hw'⟩
  refine ⟨S, ?_⟩
  intro V hV hv A B'
  exact hS V hV hv (A • D₀ + B' • D₁)

end Paired
