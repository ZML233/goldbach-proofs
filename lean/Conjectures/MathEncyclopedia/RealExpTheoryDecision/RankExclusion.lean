import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GeneralMask
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankValues

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RankDifferentials.lean
section
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg TarskiLift MvPolynomial
variable {M N : Type} [Field M] [Field N] {n : ℕ}

def masked (s : Fin n → Bool) (e : N → N) (x : Fin n → N) : Coordinates n n → N :=
  Sum.elim x (fun i => if s i then e (x i) else 0)

variable [Algebra M N]

theorem masked_eval (s : Fin n → Bool) (e : N → N) (x : Fin n → N) (p : Poly M n) :
    aeval (masked s e x) p = ev (algebraMap M N) e (prune s p) x := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp]
    cases i with
    | inl i => simp [masked, graph]
    | inr i => cases h : s i <;> simp [masked, graph, h]

theorem span_defects (P : Fin n → Poly M n) (z : Coordinates n n → N)
    (hz : ∀ i, aeval z (P i) = 0) (hreg : aeval z (detPoly P) ≠ 0)
    (hgen : IntermediateField.adjoin M (Set.range z) = ⊤) :
    let D := KaehlerDifferential.D M N
    Submodule.span N (Set.range fun i : Fin n =>
      D (z (.inr i)) - z (.inr i) • D (z (.inl i))) = ⊤ := by
  intro D
  let S := Submodule.span N (Set.range fun i : Fin n =>
    D (z (.inr i)) - z (.inr i) • D (z (.inl i)))
  let J : Matrix (Fin n) (Fin n) N := Matrix.of fun i j => aeval z (gradPoly (P i) j)
  have hJ : J.det ≠ 0 := by
    unfold detPoly at hreg
    rw [AlgHom.map_det] at hreg
    exact hreg
  have he (i : Fin n) : S.mkQ (D (z (.inr i))) = z (.inr i) • S.mkQ (D (z (.inl i))) := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hx : ∀ j : Fin n, S.mkQ (D (z (.inl j))) = 0 := by
    apply Support.matrix_module_kernel_zero J hJ (fun j => S.mkQ (D (z (.inl j))))
    intro k
    have hk : (∑ j, aeval z (pderiv j (P k)) • S.mkQ (D (z j))) = 0 := by
      rw [show (∑ j, aeval z (pderiv j (P k)) • S.mkQ (D (z j))) =
          S.mkQ (∑ j, aeval z (pderiv j (P k)) • D (z j)) by simp only [map_sum, map_smul],
        ← Support.derivation_mv_aeval, hz, map_zero, map_zero]
    rw [Fintype.sum_sum_type] at hk
    simp only [J, Matrix.of_apply, gradPoly, map_add, map_mul, aeval_X, add_smul,
      Finset.sum_add_distrib, mul_smul, ← he]
    exact hk
  have hd : ∀ j, S.mkQ (D (z j)) = 0 := by
    rintro (j|j)
    · exact hx j
    · rw [he, hx, smul_zero]
  have hD : ∀ x : N, D x ∈ S := by
    intro x
    have hx' : x ∈ IntermediateField.adjoin M (Set.range z) := by simp [hgen]
    induction hx' using IntermediateField.adjoin_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact (Submodule.Quotient.mk_eq_zero S).mp (hd i)
    | algebraMap r => rw [D.map_algebraMap]; exact S.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact S.add_mem ihx ihy
    | inv x _ ih => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ih
    | mul x y _ _ ihx ihy =>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ ihy) (S.smul_mem _ ihx)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact hD x

section Logarithmic
variable {ι V : Type} [AddCommGroup V] [Module N V] [Module M V]
    (D : Derivation M N V)

private theorem dlog_prod (s : Finset ι) (y : ι → N) (hy : ∀ i, y i ≠ 0) :
    (∏ i ∈ s, y i)⁻¹ • D (∏ i ∈ s, y i) = ∑ i ∈ s, (y i)⁻¹ • D (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu : (∏ i ∈ s, y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih, D.leibniz, smul_add,
      smul_smul, smul_smul, show (y a * ∏ i ∈ s, y i)⁻¹ * y a = (∏ i ∈ s, y i)⁻¹ by
        field_simp [hy a],
      show (y a * ∏ i ∈ s, y i)⁻¹ * (∏ i ∈ s, y i) = (y a)⁻¹ by
        field_simp [hy a], add_comm]

private theorem dlog_zpow (y : N) (hy : y ≠ 0) (c : ℤ) :
    (y ^ c)⁻¹ • D (y ^ c) = c • (y⁻¹ • D y) := by
  rw [D.leibniz_zpow, smul_comm, smul_smul, zpow_sub₀ hy, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hy), one_mul]

theorem independent_mod_base [Fintype ι] [CharZero N] (x y : ι → N)
    (hy : ∀ i, y i ≠ 0) (hv : LinearIndependent N (fun i => D (y i) - y i • D (x i)))
    (c : ι → ℤ) (a b : M) (hx : ∑ i, c i • x i = algebraMap M N a)
    (hprod : ∏ i, y i ^ c i = algebraMap M N b) : ∀ i, c i = 0 := by
  have hs := dlog_prod D Finset.univ (fun i => y i ^ c i) (fun i => zpow_ne_zero _ (hy i))
  simp only [hprod, D.map_algebraMap, smul_zero, dlog_zpow D _ (hy _)] at hs
  have ht := congrArg D hx
  simp only [map_sum, map_zsmul, D.map_algebraMap] at ht
  have hh := Fintype.linearIndependent_iff.mp hv (fun i => (c i : N) * (y i)⁻¹)
  have hh' : ∀ i, (c i : N) * (y i)⁻¹ = 0 := by
    apply hh
    simp only [mul_smul, smul_sub, inv_smul_smul₀ (hy _), Int.cast_smul_eq_zsmul,
      Finset.sum_sub_distrib, ht, ← hs, sub_zero]
  intro i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hh' i)).resolve_right (inv_ne_zero (hy i)))

end Logarithmic

end TarskiDC.Rank
end
end

-- RankSelection.lean
section
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg TarskiLift MvPolynomial

def generated (M : Type) [Field M] {N : Type} [Field N] [Algebra M N] {n : ℕ}
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) : IntermediateField M N :=
  IntermediateField.adjoin M (Set.range (masked s e x))

variable {M N : Type} [Field M] [Field N] [Algebra M N] {n : ℕ}

theorem finite_generated (M : Type) [Field M] [Algebra M N]
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) :
    Algebra.EssFiniteType M (generated M s e x) :=
  IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range (masked s e x)))

theorem mem_generated (M : Type) [Field M] [Algebra M N]
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) (i : Fin n) :
    x i ∈ generated M s e x :=
  IntermediateField.subset_adjoin M (Set.range (masked s e x))
    (Set.mem_range_self (Sum.inl i : Coordinates n n))

theorem exp_mem_generated (M : Type) [Field M] [Algebra M N]
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) (i : Fin n) (hi : s i = true) :
    e (x i) ∈ generated M s e x := by
  have h : masked s e x (.inr i) ∈ generated M s e x :=
    IntermediateField.subset_adjoin M (Set.range (masked s e x))
      (Set.mem_range_self (Sum.inr i : Coordinates n n))
  simpa only [masked, Sum.elim_inr, hi, ite_true] using h

variable [CharZero M] [LinearOrder N] [IsOrderedRing N] {e : N → N}

omit [IsOrderedRing N] in
theorem regular_selection (he : ExpLaws e) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = e (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) e (P i) x = 0)
    (hreg : (jac (algebraMap M N) e P x).det ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → Fin n),
      (∀ i, s (b i) = true) ∧
      (∀ (c : ι → ℤ) (r : M), lin (x ∘ b) c = algebraMap M N r → ∀ i, c i = 0) ∧
      Algebra.trdeg M (generated M s e x) ≤ Fintype.card ι := by
  classical
  let K := generated M s e x
  let z := masked s e x
  let w : Coordinates n n → K := fun i => ⟨z i, IntermediateField.subset_adjoin M _
    (Set.mem_range_self i)⟩
  have hw (p : Poly M n) (h : Clean s p) :
      K.val (aeval w p) = ev (algebraMap M N) e p x := by
    rw [comp_aeval_apply]
    change aeval (masked s e x) p = _
    rw [masked_eval, show prune s p = p from h]
  have hwz (i : Fin n) : aeval w (P i) = 0 := by
    apply K.val.injective
    change K.val (aeval w (P i)) = K.val 0
    rw [hw _ (hc i), hz, map_zero]
  have hwr : aeval w (detPoly P) ≠ 0 := by
    intro h
    apply hreg
    rw [← ev_detPoly, ← hw _ (clean_det s hc), h, map_zero]
  have hwgen : IntermediateField.adjoin M (Set.range w) = ⊤ := by
    apply top_unique
    rintro ⟨a, ha⟩ hmem
    clear hmem
    change a ∈ IntermediateField.adjoin M (Set.range z) at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r => exact IntermediateField.algebraMap_mem _ r
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | mul a b _ _ iha ihb => exact mul_mem iha ihb
    | inv a _ ih => exact inv_mem ih
  let : Algebra.EssFiniteType M K := finite_generated M s e x
  let D := KaehlerDifferential.D M K
  let v (i : Fin n) := D (w (.inr i)) - w (.inr i) • D (w (.inl i))
  obtain ⟨ι, b, hb, hspan, hli⟩ := exists_linearIndependent' K v
  let : Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let a (i : ι) := w (.inl (b i))
  let y (i : ι) := w (.inr (b i))
  have hy (i) : y i ≠ 0 := by
    intro h
    apply hli.ne_zero i
    change D (y i) - y i • D (a i) = 0
    rw [h, map_zero, zero_smul, sub_zero]
  have hs (i) : s (b i) = true := by
    by_contra h
    apply hy i
    apply K.val.injective
    rw [map_zero]
    change masked s e x (.inr (b i)) = 0
    simp [masked, h]
  have hyval (i) : K.val (y i) = e ((x ∘ b) i) := by
    change masked s e x (.inr (b i)) = _
    simp [masked, hs]
  refine ⟨ι, inferInstance, b, hs, ?_, ?_⟩
  · intro c r hr
    apply independent_mod_base D a y hy hli c r (e₀ r)
    · apply K.val.injective
      change K.val (∑ i, c i • a i) = K.val (algebraMap M K r)
      rw [map_sum, K.val.commutes]
      simp only [map_zsmul]
      exact hr
    · apply K.val.injective
      change K.val (∏ i, y i ^ c i) = K.val (algebraMap M K (e₀ r))
      rw [map_prod, K.val.commutes]
      simp only [map_zpow₀, hyval]
      rw [← exp_lin he, hr, he₀]
  · change Algebra.trdeg M K ≤ _
    rw [← Support.DifferentialDimension.kaehler_rank_eq_trdeg M K, ← rank_top K Ω[K⁄M],
      ← span_defects P w hwz hwr hwgen, ← hspan]
    exact (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype ι))

end TarskiDC.Rank
end
end

-- RankExclusion.lean
section
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg

def StandardForms (M : Type) [Field M] [LinearOrder M]
    {N : Type} [Field N] [LinearOrder N] [Algebra M N] {n : ℕ}
    (s : Fin n → Bool) (x : Fin n → N) : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : ι → Fin n), (∀ i, s (b i) = true) →
    ∀ c : ι → ℤ, Hull M (lin (x ∘ b) c) →
      ∃ r : M, Tiny M (lin (x ∘ b) c - algebraMap M N r)

variable {M N : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] {n : ℕ} {e : N → N}

theorem escape_data (he : ExpLaws e) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = e (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) e (P i) x = 0)
    (hreg : (jac (algebraMap M N) e P x).det ≠ 0)
    (hstd : StandardForms M s x) (hi : ∃ i, ¬ Hull M (x i)) :
    let K := generated M s e x
    ∃ (d m : ℕ) (a : Fin m → N) (t : Option (Fin d) → N),
      Algebra.trdeg M K ≤ (↑(d+m : ℕ) : Cardinal) ∧
      (∀ i, a i ∈ K) ∧ (∀ i, e (a i) ∈ K) ∧ (∀ i, Tiny M (a i)) ∧
      (∀ c : Fin m → ℤ, (∑ i, c i • a i) = 0 → ∀ i, c i = 0) ∧
      (∀ j, t j ∈ K) ∧ (∀ j, t j ≠ 0) ∧
      (∀ c : Option (Fin d) → ℤ, Hull M (∏ j, t j ^ c j) →
        Hull M (∏ j, t j ^ c j)⁻¹ → ∀ j, c j = 0) := by
  intro K
  obtain ⟨j, hj⟩ := hi
  obtain ⟨ι, _, b, hb, hind, hdeg⟩ := regular_selection he e₀ he₀ s P x hc hz hreg
  let y := x ∘ b
  have hy (i) : y i ∈ K := mem_generated M s e x (b i)
  have hey (i) : e (y i) ∈ K := exp_mem_generated M s e x (b i) (hb i)
  obtain ⟨d, m, v, u, hcard, hv, hu, hu'⟩ := split_inputs M y
  choose r hr using fun i => hstd ι b hb (u i) (hu i)
  let a (i : Fin m) := lin y (u i) - algebraMap M N (r i)
  have ha (i) : a i ∈ K := sub_mem (lin_mem K hy (u i)) (K.algebraMap_mem _)
  have hea (i) : e (a i) ∈ K := by
    unfold a
    rw [sub_eq_add_neg, he.add, he.inverse, ← he₀]
    exact mul_mem (exp_lin_mem he K hey (u i)) (inv_mem (K.algebraMap_mem _))
  obtain ⟨t, ht, ht', hti⟩ := extra_value he K (mem_generated M s e x j) hj
    (x := fun i => lin y (v i)) (fun i => lin_mem K hy (v i))
    (fun i => exp_lin_mem he K hey (v i)) hv
  exact ⟨d, m, a, t, by rw [hcard]; exact hdeg, ha, hea, hr,
    independent_shifts y hind u hu' r, ht, ht', hti⟩

theorem regular_bounded (lower : LowerBound M N e) (he : ExpLaws e)
    (hf : StrictMono (algebraMap M N)) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = e (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) e (P i) x = 0)
    (hreg : (jac (algebraMap M N) e P x).det ≠ 0)
    (hstd : (∃ i, ¬ Hull M (x i)) → StandardForms M s x) :
    ∀ i, Hull M (x i) := by
  intro i
  by_contra hi
  obtain ⟨d, m, a, t, hdeg, ha, hea, hsmall, hind, ht, ht', hti⟩ :=
    escape_data he e₀ he₀ s P x hc hz hreg (hstd ⟨i, hi⟩) ⟨i, hi⟩
  let : Algebra.EssFiniteType M (generated M s e x) := finite_generated M s e x
  have hlow := lower he hf (generated M s e x) (Fin m) (Option (Fin d))
    a t ha hea hsmall hind ht ht' hti
  have h := Nat.cast_le.mp (hlow.trans hdeg)
  rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at h
  omega

end TarskiDC.Rank
end
end
