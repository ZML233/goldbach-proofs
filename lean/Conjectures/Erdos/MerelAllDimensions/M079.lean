import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M076

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Specialization.Bounds
section
open Set Polynomial Pointwise
namespace Size
variable {K K' Γ Γ' ι κ : Type*} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] [Fintype ι] {σ : GrowthScale} {s t g g' k m n N : ℕ}
  {G H : Set (K × K')}
theorem taylor_coeff_mem_smallPolyValues {A : Type*} [CommRing A] {S : Set A} {P : A[X]}
    (small : P ∈ smallUnivariatePolys (σ s) S) (α : A) (k : ℕ) :
    (taylor α P).coeff k ∈ smallPolyValues (σ (s + 3)) (insert α S) := by
  refine polynomial_coeff_mem_smallPolyValues (mem_smallPolyValues_trans
    (map_mem_smallPolyValues (taylorAlgHom α) (mapsTo_image ..) (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) ?_) k
  rintro _ ⟨_, rfl | ⟨b, hb, rfl⟩, rfl⟩ <;> simp [-image_insert_eq] <;> (first | (solve | (focus open Size in ((with_reducible apply add_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply polynomial_C_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]))) | (solve | (focus open Size in ((with_reducible apply polynomial_C_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]))))
theorem map_snd_mem_degreeLT {P : (K × K')[X]} (small : P ∈ smallUnivariatePolys g G) :
    (map (RingHom.snd K K')) P ∈ degreeLT K' (g + 1) := by
  grw [mem_degreeLT, degree_map_le, degree_le_natDegree, natDegree_le_of_mem_smallPolyValues small,
    Nat.cast_lt, g.lt_succ_self]
theorem SameSmallRelations.cramer (alike : SameSmallRelations (σ (s + 6)) G)
    {u : Fin n → (K × K')[X]} (hu : ∀ l, u l ∈ smallUnivariatePolys (σ s) G) {w : (K × K')[X]}
    (hw : w ∈ smallUnivariatePolys (σ s) G)
    (independent : LinearIndependent K' fun l ↦ (map (RingHom.snd K K')) (u l)) {y : Fin n → K'}
    (eq : ∑ l, y l • (map (RingHom.snd K K')) (u l) = (map (RingHom.snd K K')) w) :
    ∃ a : Fin n → K × K', (∀ l, a l ∈ smallFractions (σ (s + 6)) G ∧ (a l).2 = y l) ∧
      ∑ l, a l • u l = w := by
  have count : n ≤ σ s + 1 := by
    let u' (l) : degreeLT K' (σ s + 1) := ⟨(map (RingHom.snd K K')) (u l), map_snd_mem_degreeLT (hu l)⟩
    have independent' : LinearIndependent K' u' := .of_comp (Submodule.subtype _) independent
    simpa [(degreeLTEquiv ..).finrank_eq] using independent'.fintype_card_le_finrank
  have few : n < σ (s + 1) :=
    (Nat.succ_le_succ count).trans (GrowthScale.add_le le_rfl (σ.two_le s))
  have rule : HasSmallLinearRelations (σ (s + 1))
      (RingHom.snd K K' '' Size.smallPolyValues (σ (s + 3)) G)
      ((map (RingHom.snd K K')) '' smallUnivariatePolys (σ (s + 1)) G) := by
    rw [image_smallPolyValues, image_polynomialMap_smallPolyValues]
    exact (hasSmallLinearRelations_repr (Polynomial.basisMonomials _) le_rfl
      (σ.two_mul_sq_le _)).mono le_rfl fun _ ↦ polynomial_coeff_mem_smallPolyValues
  obtain ⟨_, ⟨q, hq, rfl⟩, ne : q.2 ≠ 0,
      multiple : ∀ l, ∃ e ∈ Size.smallPolyValues (σ (s + 3)) G, e.2 = q.2 * y l⟩ :=
    rule.exists_mul_mem (c := y) (by simpa) (fun l ↦ ⟨u l, by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), rfl⟩) independent
      ⟨-w, neg_mem_smallPolyValues (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))), by simp [eq]⟩
  choose e he partner using multiple
  have small : ∑ l, e l • u l - q • w ∈ smallUnivariatePolys (σ (s + 6)) G := by
    simp only [smul_eq_C_mul]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply polynomial_C_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply polynomial_C_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have second : (map (RingHom.snd K K')) (∑ l, e l • u l - q • w) = 0 := by
    simp [partner, ← eq, Finset.smul_sum, mul_smul, Polynomial.map_sum]
  have relation : ∑ l, e l • u l = q • w := sub_eq_zero.1 (alike.eq_zero_of_map_snd small second)
  have unit : IsUnit q :=
    alike.isUnit_of_mem_smallPolyValues_of_ne_zero (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (ne_of_apply_ne Prod.snd ne)
  have fraction (l) : e l / q ∈ smallFractions (σ (s + 6)) G :=
    ⟨e l, by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), q, by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), unit, unit.mul_div_cancel _⟩
  refine ⟨(e · / q), fun l ↦ ⟨fraction l, by simp [partner, ne]⟩, unit.smul_left_cancel.1 ?_⟩
  simp only [← relation, Finset.smul_sum, smul_smul, unit.mul_div_cancel]
variable (K K' Γ Γ' N) in
structure PartnerBounds where
  abs : K →*₀ Γ
  abs' : K' →*₀ Γ'
  bounds : Set (K × K')
  finite : bounds.Finite
  ne_zero : ∀ u ∈ bounds, u.2 ≠ 0
  tolerance : Γ'
  one_le : 1 ≤ tolerance
  τ : K
  /-- Quasi-ultrametric inequality on the source. -/ add_le : ∀ a b, abs (a + b) ≤ abs τ * max (abs a) (abs b)
  τ' : K'
  /-- Quasi-ultrametric inequality on the target. -/ add_le' : ∀ a b, abs' (a + b) ≤ abs' τ' * max (abs' a) (abs' b)
  pow_mem : (τ, τ'⁻¹) ^ N ∈ insert 1 bounds
namespace PartnerBounds
variable {ℬ : PartnerBounds K K' Γ Γ' N} {z : K} {p q u x y : K × K'}
variable (ℬ g G) in
structure IsObeyedBy : Prop where
  sameSmallRelations : SameSmallRelations g G
  le : ∀ x ∈ smallFractions g G, ∀ k ≤ g, ∀ u ∈ ℬ.bounds ^ k, ℬ.abs x.1 ≤ ℬ.abs u.1 → ℬ.abs' x.2 ≤ ℬ.tolerance * ℬ.abs' u.2
variable (ℬ m x) in
structure Admits : Prop where
  fst_ne : x.1 ≠ 0
  snd_ne : x.2 ≠ 0
  le : ∀ k ≤ m, ∀ u ∈ ℬ.bounds ^ k, ℬ.abs x.1 ≤ ℬ.abs u.1 → ℬ.abs' x.2 ≤ ℬ.tolerance * ℬ.abs' u.2
theorem snd_ne_zero (hu : u ∈ ℬ.bounds ^ k) : u.2 ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
  simp [Prod.snd_prod, Finset.prod_eq_zero_iff, ℬ.ne_zero _ (hf _)]
theorem Admits.of_mem_pow (h : ℬ.Admits n y) (hu : u ∈ ℬ.bounds ^ k) (ne : x.2 ≠ 0)
    (fst_le : ℬ.abs y.1 ≤ ℬ.abs u.1 * ℬ.abs x.1) (snd_le : ℬ.abs' u.2 * ℬ.abs' x.2 ≤ ℬ.abs' y.2) (le : k + m ≤ n) :
    ℬ.Admits m x where
  fst_ne := ne_zero_of_map_le_mul fst_le h.fst_ne
  snd_ne := ne
  le j hj w hw below := by
    have product : ℬ.abs' y.2 ≤ ℬ.tolerance * ℬ.abs' (u * w).2 := h.le (k + j) (by omega) (u * w)
      (by simpa only [pow_add] using mul_mem_mul hu hw)
      (by grw [fst_le, below, Prod.fst_mul, map_mul])
    have pos : 0 < ℬ.abs' u.2 := by simpa [zero_lt_iff] using snd_ne_zero hu
    refine le_of_mul_le_mul_left ?_ pos
    grw [snd_le, product, Prod.snd_mul, map_mul, mul_left_comm]
theorem Admits.congr (h : ℬ.Admits n x) (fst : ℬ.abs y.1 = ℬ.abs x.1) (snd : ℬ.abs' y.2 = ℬ.abs' x.2)
    (le : m ≤ n := by rfl) : ℬ.Admits m y :=
  h.of_mem_pow (k := 0) rfl (by simpa only [← map_ne_zero ℬ.abs', snd] using h.snd_ne)
    (by simp [fst]) (by simp [snd]) (by simpa)
theorem Admits.of_le_pow_mul (h : ℬ.Admits n y) (first : ℬ.abs y.1 ≤ (ℬ.abs ℬ.τ) ^ N * ℬ.abs x.1)
    (second : ℬ.abs' y.2⁻¹ ≤ (ℬ.abs' ℬ.τ') ^ N * ℬ.abs' x.2⁻¹) (lt : m < n) : ℬ.Admits m x := by
  obtain ⟨k, hk, mem⟩ : ∃ k ≤ 1, (ℬ.τ, ℬ.τ'⁻¹) ^ N ∈ ℬ.bounds ^ k := by
    simpa [Nat.le_one_iff_eq_zero_or_eq_one] using ℬ.pow_mem
  have ne : x.2 ≠ 0 := by simpa using ne_zero_of_map_le_mul second (inv_ne_zero h.snd_ne)
  have pos : 0 < ℬ.abs' y.2 := by simpa [zero_lt_iff] using h.snd_ne
  rw [map_inv₀] at second
  exact h.of_mem_pow mem ne (by simpa using first)
    (by simpa [mul_comm] using inv_le_of_inv_le₀ pos second) (by omega)
theorem Admits.exists_of_prod {I : Finset κ} {x : κ → K × K'}
    (h : ℬ.Admits (I.card * m) (∏ i ∈ I, x i)) (nonempty : I.Nonempty) : ∃ i, ℬ.Admits m (x i) := by
  induction nonempty using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨i, by simpa using h⟩
  | cons i I _ _ ih =>
    rw [Finset.prod_cons] at h
    by_contra! none
    refine none i ⟨left_ne_zero_of_mul h.fst_ne, left_ne_zero_of_mul h.snd_ne,
      fun k hk u hu below ↦ not_lt.1 fun exceeds ↦ ?_⟩
    have above : ℬ.abs' u.2 ≤ ℬ.abs' (x i).2 := by grw [← exceeds, ← ℬ.one_le, one_mul]
    have rest : ℬ.Admits (I.card * m) (∏ i ∈ I, x i) :=
      h.of_mem_pow hu (right_ne_zero_of_mul h.snd_ne) (by grw [Prod.fst_mul, map_mul, below])
        (by grw [Prod.snd_mul, map_mul, above]) (by simpa [add_mul, add_comm])
    exact (ih rest).elim none
theorem IsObeyedBy.admits (h : ℬ.IsObeyedBy g G) (hx : x ∈ smallFractions g G) (ne : x.1 ≠ 0) :
    ℬ.Admits g x :=
  ⟨ne, (h.sameSmallRelations.eq_zero_iff_of_mem_smallFractions hx).not.1 ne, h.le x hx⟩
theorem isObeyedBy_insert (h : ∀ P ∈ smallUnivariatePolys g G, ∀ Q ∈ smallUnivariatePolys g G,
    (Q.eval x).1 ≠ 0 → (P.eval x).2 ≠ 0 → ℬ.Admits g (P.eval x / Q.eval x)) :
    ℬ.IsObeyedBy g (insert x G) := by
  have admits : ∀ p ∈ smallPolyValues g (insert x G), ∀ q ∈ smallPolyValues g (insert x G),
      q.1 ≠ 0 → p.2 ≠ 0 → ℬ.Admits g (p / q) := by
    simpa only [← image_eval_smallUnivariatePolys x, forall_mem_image]
  have alike : SameSmallRelations g (insert x G) := fun p hp ↦ not_iff_not.1
    ⟨fun ne ↦ by simpa using (admits 1 one_mem_smallPolyValues p hp ne one_ne_zero).snd_ne,
      fun ne ↦ by simpa using (admits p hp 1 one_mem_smallPolyValues one_ne_zero ne).fst_ne⟩
  refine ⟨alike, fun y hy ↦ ?_⟩
  obtain zero | ne := eq_or_ne y.2 0
  ·
    simp [zero]
  obtain ⟨p, hp, q, hq, rfl⟩ := alike.smallFractions_eq_div.le hy
  have ⟨p_ne, q_ne⟩ : p.2 ≠ 0 ∧ q.2 ≠ 0 := div_ne_zero_iff.1 ne
  exact (admits p hp q hq ((alike q hq).not.2 q_ne) p_ne).le
theorem IsObeyedBy.mono (h : ℬ.IsObeyedBy g' H) (hg : g ≤ g') (sub : G ⊆ H) : ℬ.IsObeyedBy g G :=
  ⟨h.sameSmallRelations.mono hg sub, fun x hx k hk ↦
    h.le x (smallFractions_mono hg sub hx) k (hk.trans hg)⟩
theorem IsObeyedBy.exists_admits_of_sum_eq (h : ℬ.IsObeyedBy (σ (s + 6)) G)
    (card : Fintype.card ι ≤ N) {u : ι → (K × K')[X]} {w : (K × K')[X]}
    (hu : ∀ i, u i ∈ smallUnivariatePolys (σ s) G) (hw : w ∈ smallUnivariatePolys (σ s) G)
    {x : ι → K'} (eq : ∑ i, x i • (map (RingHom.snd K K')) (u i) = (map (RingHom.snd K K')) w) (ne : (eval₂ (RingHom.fst K K') z) w ≠ 0) :
    ∃ i, ℬ.Admits (σ s) ((eval₂ (RingHom.fst K K') z) (u i) / (eval₂ (RingHom.fst K K') z) w, (x i)⁻¹) := by
  let t (i) := x i • (map (RingHom.snd K K')) (u i)
  obtain ⟨n, ξ, p, best, expand⟩ : ∃ (n : ℕ) (ξ : Fin n → ι → K') (p : Fin n → ι),
      LinearIndependent K' (t ∘ p) ∧
        ∀ i, (∀ l, ℬ.abs' (ξ l i) ≤ 1) ∧ t i = ∑ l, ξ l i • t (p l) :=
    Module.exists_linearIndependent_coeff_le_one ℬ.abs' t
  let y (l) := (∑ i, ξ l i) * x (p l)
  have bounded (l) : ℬ.abs' (y l) ≤ (ℬ.abs' ℬ.τ') ^ N * ℬ.abs' (x (p l)) := by
    have one_le := one_le_of_map_add_le ℬ.add_le'
    grw [map_mul, map_sum_le_pow_card_mul ℬ.add_le' fun i _ ↦ (expand i).1 l, mul_one,
      Finset.card_univ, card]
  have short : ∑ l, y l • (map (RingHom.snd K K')) (u (p l)) = (map (RingHom.snd K K')) w := by
    rw [← eq, Finset.sum_congr rfl fun i _ ↦ (expand i).2, Finset.sum_comm]
    simp only [y, t, mul_smul, Finset.sum_smul]
  have independent : LinearIndependent K' fun l ↦ (map (RingHom.snd K K')) (u (p l)) :=
    (LinearIndependent.units_smul_iff _ fun l ↦
      .mk0 _ (left_ne_zero_of_smul (best.ne_zero l))).1 best
  obtain ⟨a, ha, relation⟩ := h.sameSmallRelations.cramer (hu <| p ·) hw independent short
  have at_z : ∑ l, (a l).1 * (eval₂ (RingHom.fst K K') z) (u (p l)) = (eval₂ (RingHom.fst K K') z) w := by
    simpa [eval₂_finsetSum, eval₂_smul] using congr((eval₂ (RingHom.fst K K') z) $relation)
  obtain ⟨l, -, term_ne, largest : ℬ.abs ((eval₂ (RingHom.fst K K') z) w) ≤ (ℬ.abs ℬ.τ) ^ N * ℬ.abs ((a l).1 * (eval₂ (RingHom.fst K K') z) (u (p l)))⟩ :=
    exists_map_le_pow_mul_of_sum_eq ℬ.add_le at_z ne
      ((Fintype.card_le_of_injective p best.injective.of_comp).trans card)
  have a_ne : (a l).1 ≠ 0 := left_ne_zero_of_mul term_ne
  have first : ℬ.abs (a l).1⁻¹ ≤ (ℬ.abs ℬ.τ) ^ N * ℬ.abs ((eval₂ (RingHom.fst K K') z) (u (p l)) / (eval₂ (RingHom.fst K K') z) w) := by
    simpa [← mul_div_assoc, le_div_iff₀, inv_mul_le_iff₀, zero_lt_iff, a_ne, ne, mul_left_comm]
      using largest
  have admitted : ℬ.Admits (σ (s + 6)) (a l)⁻¹ :=
    h.admits (h.sameSmallRelations.inv_mem_smallFractions (ha l).1) (inv_ne_zero a_ne)
  exact ⟨p l, admitted.of_le_pow_mul first (by simpa [ha] using bounded l) (by (focus (with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))⟩
theorem IsObeyedBy.exists_admits_of_dvd (h : ℬ.IsObeyedBy (σ (s + 9)) G)
    (card : Fintype.card ι + (σ s + 1) ≤ N) {u : ι → (K × K')[X]} {w f : (K × K')[X]}
    (hu : ∀ i, u i ∈ smallUnivariatePolys (σ s) G) (hw : w ∈ smallUnivariatePolys (σ s) G)
    (hf : f ∈ smallUnivariatePolys (σ s) G) (f_ne : (map (RingHom.snd K K')) f ≠ 0) (root : (eval₂ (RingHom.fst K K') z) f = 0)
    {x : ι → K'} (dvd : (map (RingHom.snd K K')) f ∣ (map (RingHom.snd K K')) w - ∑ i, x i • (map (RingHom.snd K K')) (u i)) (ne : (eval₂ (RingHom.fst K K') z) w ≠ 0) :
    ∃ i, ℬ.Admits (σ (s + 3)) ((eval₂ (RingHom.fst K K') z) (u i) / (eval₂ (RingHom.fst K K') z) w, (x i)⁻¹) := by
  obtain ⟨a, eq⟩ := dvd
  have degree : a.degree < (σ s + 1 : ℕ) := by
    grw [degree_le_mul_left a f_ne, mul_comm, ← eq, ← mem_degreeLT]
    exact sub_mem (map_snd_mem_degreeLT hw)
      (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (map_snd_mem_degreeLT (hu i)))
  let u' : ι ⊕ Fin (σ s + 1) → (K × K')[X] := Sum.elim u (f * X ^ ·.1)
  have relation : ∑ i, Sum.elim x (a.coeff ·.1) i • (map (RingHom.snd K K')) (u' i) = (map (RingHom.snd K K')) w := by
    rw [sub_eq_iff_eq_add'.1 eq]
    conv_rhs => rw [← a.sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) degree, Finset.mul_sum]
    simp [u', smul_eq_C_mul, mul_left_comm]
  have small : ∀ i, u' i ∈ smallUnivariatePolys (σ (s + 3)) G := by
    rintro (i | l) <;> simp only [u', Sum.elim_inl, Sum.elim_inr]
    · (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    · (focus have := (l.is_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply pow_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨i | l, admitted⟩ := h.exists_admits_of_sum_eq (by simpa) small (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) relation ne
  · exact ⟨i, admitted⟩
  · simpa [u', root] using admitted.fst_ne
theorem IsObeyedBy.exists_insert_of_mem_smallPolyRoots [IsAlgClosed K']
    (h : ℬ.IsObeyedBy (σ (s + 12)) G) (large : 2 ^ σ (s + 5) ≤ N)
    (root : z ∈ smallPolyRoots (σ s) (Prod.fst '' G)) :
    ∃ z', ℬ.IsObeyedBy (σ s) (insert (z, z') G) := by
  classical
  obtain ⟨f, hf, ne : (map (RingHom.snd K K')) f ≠ 0, root : (eval₂ (RingHom.fst K K') z) f = 0⟩ :=
    (h.sameSmallRelations.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl).exists_lift_root root
  by_contra! none
  have fails (β : ((map (RingHom.snd K K')) f).roots) :
      ∃ p ∈ smallUnivariatePolys (σ s) G, ∃ q ∈ smallUnivariatePolys (σ s) G,
        (q.eval (z, β.1)).1 ≠ 0 ∧ (p.eval (z, β.1)).2 ≠ 0 ∧
          ¬ ℬ.Admits (σ s) (p.eval (z, β.1) / q.eval (z, β.1)) := by
    by_contra! admitted
    exact none β (isObeyedBy_insert admitted)
  choose p hp q hq q_ne p_ne not_admitted using fails
  simp only [eval_prodMk, ← eval_map (RingHom.snd K K')] at q_ne p_ne
  let b (β) := -(((map (RingHom.snd K K')) (q β)).eval β.1 / ((map (RingHom.snd K K')) (p β)).eval β.1)
  let u (I : Finset ((map (RingHom.snd K K')) f).roots) := (∏ β ∈ I, p β) * ∏ β ∈ Iᶜ, q β
  have dvd : (map (RingHom.snd K K')) f ∣ ∏ β, (b β • (map (RingHom.snd K K')) (p β) + (map (RingHom.snd K K')) (q β)) := by
    conv_lhs => rw [(IsAlgClosed.splits ((map (RingHom.snd K K')) f)).eq_prod_roots, ← Multiset.map_univ]
    rw [C_mul_dvd (by simpa)]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun β _ ↦ dvd_iff_isRoot.2 (by simp [b, p_ne])
  have expansion : ∏ β, (b β • (map (RingHom.snd K K')) (p β) + (map (RingHom.snd K K')) (q β)) =
      (map (RingHom.snd K K')) (u ∅) - ∑ I : {I // I ≠ ∅}, (-∏ β ∈ I.1, b β) • (map (RingHom.snd K K')) (u I) := by
    rw [Fintype.prod_add, Fintype.sum_eq_add_sum_subtype_ne _ (∅ : Finset _)]
    simp [u, Finset.prod_smul, Polynomial.map_prod]
  have few (I : Finset ((map (RingHom.snd K K')) f).roots) : I.card ≤ σ s := by
    grw [I.card_le_univ, Multiset.card_coe, card_roots', natDegree_map_le,
      natDegree_le_of_mem_smallPolyValues hf]
  have u_small (I) : u I ∈ smallUnivariatePolys (σ (s + 3)) G := by
    simp only [u]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply prod_mem_smallPolyValues); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply prod_mem_smallPolyValues); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have count :
      Fintype.card {I : Finset ((map (RingHom.snd K K')) f).roots // I ≠ ∅} + (σ (s + 3) + 1) ≤ 2 ^ σ (s + 5) := by
    grw [Fintype.card_subtype_le, Fintype.card_finset, ← Finset.card_univ, few]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  obtain ⟨⟨I, nonempty⟩, admitted⟩ :=
    h.exists_admits_of_dvd (count.trans large) (u_small ·.1) (u_small ∅) (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) ne root
      (by rwa [expansion] at dvd)
      (by simp [u, eval₂_finsetProd, Finset.prod_eq_zero_iff, q_ne])
  have quotient : (eval₂ (RingHom.fst K K') z) (u I) / (eval₂ (RingHom.fst K K') z) (u ∅) = ∏ β ∈ I, (eval₂ (RingHom.fst K K') z) (p β) / (eval₂ (RingHom.fst K K') z) (q β) := by
    simp [u, eval₂_finsetProd, ← I.prod_mul_prod_compl, mul_div_mul_right, q_ne,
      Finset.prod_eq_zero_iff]
  have sign (a : K') : ℬ.abs' (-a) = ℬ.abs' a := ℬ.abs'.toMonoidHom.map_neg a
  have product : ℬ.Admits (I.card * σ s) (∏ β ∈ I, (p β).eval (z, β.1) / (q β).eval (z, β.1)) :=
    admitted.congr (by simp [quotient, eval_prodMk, Prod.fst_prod])
      (by simp [b, sign, eval_prodMk, eval_map, Prod.snd_prod]) (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  exact (product.exists_of_prod (I.nonempty_of_ne_empty nonempty)).elim not_admitted
variable {r : K} {θ : K'} {l : ℕ} {α d : K × K'}
theorem IsObeyedBy.admits_mul_pow (h : ℬ.IsObeyedBy (σ (s + 2)) G) (r_ne : r ≠ 0)
    (hy : y ∈ smallFractions (σ s) G) (y_ne : y.1 ≠ 0) (hm : m ≤ σ s) (hu : u ∈ ℬ.bounds ^ m)
    (pos : 0 < l) (hl : l ≤ σ s) (le : ℬ.abs (y.1 / r ^ l) ≤ ℬ.abs u.1) (eq : y.2 / θ ^ l = u.2) :
    ∀ x ∈ smallFractions (σ s) G, x.1 ≠ 0 → ∀ k ≤ σ s, ℬ.Admits (σ s) (x * (r, θ) ^ k) := by
  intro x hx x_ne k hk
  set w := x * (r, θ) ^ k
  have fraction : y ^ k * x ^ l ∈ smallFractions (σ (s + 2)) G :=
    smallFractions_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl
      (mul_mem_smallFractions (pow_mem_smallFractions hy k) (pow_mem_smallFractions hx l))
  have θ_ne : θ ^ l ≠ 0 := (div_ne_zero_iff.1 (eq.trans_ne (snd_ne_zero hu))).2
  have product : ℬ.Admits (σ (s + 2)) ((y / (r, θ) ^ l) ^ k * w ^ l) := by
    convert h.admits fraction (by simp [y_ne, x_ne]) using 1
    ext <;> simp [w, mul_pow, div_pow, pow_right_comm _ k, field]
  have bound : u ^ k ∈ ℬ.bounds ^ (m * k) := by simpa only [pow_mul] using pow_mem_pow hu
  have power : ℬ.Admits (l * σ s) (w ^ l) :=
    product.of_mem_pow bound (right_ne_zero_of_mul product.snd_ne)
      (by simpa using mul_le_mul_left (pow_le_pow_left' le k) _) (by simp [eq]) (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  simpa using Admits.exists_of_prod (m := σ s) (x := fun _ ↦ w) (by simpa using power)
    (Finset.nonempty_range_iff.2 pos.ne')
variable [IsAlgClosed K']
theorem IsObeyedBy.exists_forall_admits_mul_zpow (h : ℬ.IsObeyedBy (σ (s + 2)) G)
    (finite : G.Finite) (r_ne : r ≠ 0) :
    ∃ ρ, {ρ, ρ⁻¹} ⊆ smallPolyRoots (σ (s + 26)) (Prod.snd '' (G ∪ ℬ.bounds)) ∧
      ∀ x ∈ smallFractions (σ s) G, x.1 ≠ 0 →
        ∀ k : ℤ, k.natAbs ≤ σ s → ℬ.Admits (σ s) (x * (r, ρ) ^ k) := by
  wlog one_le : ℬ.abs r⁻¹ ≤ 1 generalizing r
  · obtain ⟨ρ, small, powers⟩ := this (inv_ne_zero r_ne)
      (by simpa [one_le_inv₀, zero_lt_iff, r_ne] using le_of_not_ge one_le)
    refine ⟨ρ⁻¹, by rwa [inv_inv, pair_comm], fun x hx ne k hk ↦ ?_⟩
    simpa using powers x hx ne (-k) (by simpa)
  let Θ := {θ ∈ smallPolyRoots (σ (s + 24)) (Prod.snd '' (G ∪ ℬ.bounds)) | ∀ x ∈ smallFractions (σ s) G,
    x.1 ≠ 0 → ∀ k ≤ σ s, ℬ.Admits (σ s) (x * (r, θ) ^ k)}
  have one : 1 ∈ Θ := ⟨one_mem_smallPolyRoots, h.admits_mul_pow (y := 1) (u := 1) r_ne (by (focus open Size in (apply mem_smallFractions_of_mem_smallPolyValues; (with_reducible exact one_mem_smallPolyValues))))
    one_ne_zero zero_le rfl one_pos (σ.one_le s) (by simpa using one_le) (by simp)⟩
  obtain ⟨ρ, ⟨small, powers⟩, largest⟩ := exists_max_image Θ ℬ.abs'
    ((finite_smallPolyRoots ((finite.union ℬ.finite).image _)).sep _) ⟨1, one⟩
  have ρ_ne : ρ ≠ 0 := fun zero ↦ by simpa [zero] using largest 1 one
  refine ⟨ρ, pair_subset (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (by (focus open Size in ((with_reducible apply inv_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))), fun x hx x_ne k hk ↦ ?_⟩
  obtain k | k := k
  · simpa using powers x hx x_ne k hk
  ·
    suffices ℬ.Admits (σ s) (x.1 / r ^ (k + 1), x.2 / ρ ^ (k + 1)) by simpa [div_eq_mul_inv]
    have x'_ne : x.2 ≠ 0 := (h.admits (by (focus open Size in ((with_reducible apply mem_smallFractions_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) x_ne).snd_ne
    refine ⟨div_ne_zero x_ne (pow_ne_zero _ r_ne), div_ne_zero x'_ne (pow_ne_zero _ ρ_ne),
      fun m hm u hu below ↦ ?_⟩
    obtain ⟨θ, power⟩ := IsAlgClosed.exists_pow_nat_eq (x.2 / u.2) k.succ_pos
    have quotient : θ ^ (k + 1) ∈ smallPolyRoots (σ (s + 12)) (Prod.snd '' (G ∪ ℬ.bounds)) := by
      obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
      have second {a} (ha : a ∈ smallFractions (σ (s + 1)) (G ∪ ℬ.bounds)) :
          a.2 ∈ smallPolyRoots (σ (s + 2)) (Prod.snd '' (G ∪ ℬ.bounds)) :=
        mem_smallPolyRoots_of_mem_smallFractions
          (map_mem_smallFractions (.snd K K') (mapsTo_image ..) ha)
      exact power ▸ div_mem_smallPolyRoots
        (second (smallFractions_mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_sup_left hx)) (second (by (focus open Size in (apply mem_smallFractions_of_mem_smallPolyValues; (with_reducible apply prod_mem_smallPolyValues); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); refine mem_smallPolyValues_of_mem ?_; simp [*]))))
    have θ_le : ℬ.abs' θ ≤ ℬ.abs' ρ := largest θ
      ⟨mem_smallPolyRoots_of_pow_mem_smallPolyRoots quotient k.succ_pos (by (focus (with_reducible apply GrowthScale.add_le); grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)),
        h.admits_mul_pow r_ne hx x_ne hm hu k.succ_pos hk below
          (by rw [power, div_div_cancel₀ x'_ne])⟩
    calc ℬ.abs' (x.2 / ρ ^ (k + 1)) = ℬ.abs' ((θ / ρ) ^ (k + 1) * u.2) := by
          rw [div_pow, power, div_mul_eq_mul_div, div_mul_cancel₀ _ (snd_ne_zero hu)]
      _ ≤ ℬ.tolerance * ℬ.abs' u.2 := by
          grw [map_mul, map_pow, map_div₀, div_le_one_of_le₀ θ_le zero_le, one_pow, ← ℬ.one_le]
variable [IsAlgClosed K]
theorem isObeyedBy_insert_add (large : σ s * (n + 2) + (σ s + 1) ≤ N)
    (far : ∀ y ∈ smallPolyRoots (σ s) (Prod.fst '' G), ℬ.abs d.1 ≤ (ℬ.abs ℬ.τ) ^ n * ℬ.abs (d.1 + α.1 - y))
    (far' : ∀ y ∈ smallPolyRoots (σ s) (Prod.snd '' G), ℬ.abs' d.2 ≤ (ℬ.abs' ℬ.τ') ^ n * ℬ.abs' (d.2 + α.2 - y))
    (alike : SameSmallRelations (σ (s + 3)) (insert α G))
    (powers : ∀ x ∈ smallFractions (σ (s + 3)) (insert α G), x.1 ≠ 0 →
      ∀ k : ℤ, k.natAbs ≤ σ (s + 3) → ℬ.Admits (σ (s + 3)) (x * d ^ k)) :
    ℬ.IsObeyedBy (σ s) (insert (d + α) G) := by
  refine isObeyedBy_insert fun P hP Q hQ Q_ne P_ne ↦ ?_
  obtain ⟨l, hl, q_ne, first⟩ :=
    exists_forall_map_taylor_div_le ℬ.add_le (.fst K K') far large hQ Q_ne
  obtain ⟨k, hk, p_ne, second⟩ :=
    exists_forall_map_taylor_div_le ℬ.add_le' (.snd K K') far' large hP P_ne
  let term (P : (K × K')[X]) (k : ℕ) := (taylor α P).coeff k * d ^ k
  suffices terms : ℬ.Admits (σ (s + 3)) (term P k / term Q l) from
    terms.of_le_pow_mul (first P hP k) (by simpa [term] using second Q hQ l) (by (focus (with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  obtain ⟨ne, ne', -⟩ : ℬ.Admits (σ (s + 3)) d := by
    simpa using powers 1 (by (focus open Size in (apply mem_smallFractions_of_mem_smallPolyValues; (with_reducible exact one_mem_smallPolyValues)))) one_ne_zero 1 (σ.one_le _)
  have quotient : term P k / term Q l =
      (taylor α P).coeff k / (taylor α Q).coeff l * d ^ (k - l : ℤ) := by
    ext <;> simp [term, zpow_sub₀, ne, ne', field]
  have hp := taylor_coeff_mem_smallPolyValues hP α k
  have hq := taylor_coeff_mem_smallPolyValues hQ α l
  rw [quotient]
  exact powers _ (alike.smallFractions_eq_div.ge (div_mem_div hp hq))
    (div_ne_zero ((alike _ hp).not.2 p_ne) q_ne) _ ((σ.mono (s.le_add_right 3)).trans' (by omega))
section SlowScale
variable {τ : GrowthScale} (hσ : σ.Absorbs id) (large : σ (s + 11) ≤ N)
include hσ large
theorem IsObeyedBy.exists_insert (h : ℬ.IsObeyedBy (τ (k + 17)) G) (level : τ (k + 17) ≤ σ (s + 1))
    (finite : G.Finite) (few : G.ncard ≤ σ s) (z : K) :
    ∃ z' ∈ smallPolyRoots (τ (k + 60)) (Prod.snd '' (G ∪ ℬ.bounds) ∪ smallPolyRoots N ∅),
      ℬ.IsObeyedBy (τ k) (insert (z, z') G) := by
  obtain ⟨a, root, nearest⟩ := exists_min_image _ (ℬ.abs <| z - ·)
    (finite_smallPolyRoots (g := τ k) (finite.image Prod.fst)) ⟨0, zero_mem_smallPolyRoots⟩
  obtain ⟨r, rfl⟩ : ∃ r, z = r + a := ⟨z - a, by simp⟩
  have power : 2 ^ τ (k + 10) ≤ N :=
    large.trans' (by (focus have := ((τ.mono (by omega : k + 10 ≤ _)).trans level); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  obtain ⟨a', obeys⟩ : ∃ a', ℬ.IsObeyedBy (τ (k + 5)) (insert (a, a') G) :=
    h.exists_insert_of_mem_smallPolyRoots power (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have a'_small : a' ∈ smallPolyRoots (τ (k + 5)) (Prod.snd '' (G ∪ ℬ.bounds)) :=
    obeys.sameSmallRelations.mem_smallPolyRoots (.inl rfl)
      (forall_mem_image.2 fun q hq ↦ ⟨_, ⟨q, .inl hq, rfl⟩, .inr hq⟩) (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  obtain rfl | r_ne := eq_or_ne r 0
  · exact ⟨a', by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind)), by simpa using obeys.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl⟩
  obtain ⟨ρ, over_a', powers⟩ := obeys.exists_forall_admits_mul_zpow (finite.insert _) r_ne
  have ρ_small : ρ ∈ smallPolyRoots (τ (k + 39)) (Prod.snd '' (G ∪ ℬ.bounds)) := by
    rw [insert_union, image_insert_eq] at over_a'
    exact mem_smallPolyRoots_insert_trans (over_a' (mem_insert ..)) (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  obtain ⟨finite_roots, count⟩ := ncard_le_of_subset_smallPolyRoots hσ (finite.image Prod.snd)
    (hσ _ _ ((ncard_image_le finite).trans few)) subset_rfl
  obtain ⟨ζ, ζ_small, unit, away⟩ : ∃ ζ ∈ smallPolyRoots (σ (s + 8)) ∅, ℬ.abs' ζ = 1 ∧
      ∀ y ∈ smallPolyRoots (σ (s + 1)) (Prod.snd '' G),
        ℬ.abs' ρ ≤ (ℬ.abs' ℬ.τ') ^ σ (s + 8) * ℬ.abs' (ρ * ζ + a' - y) :=
    exists_forall_radius_le_pow_mul ℬ.add_le' finite_roots
      (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) a' ρ
  replace level : τ k ≤ σ (s + 1) := (τ.mono le_self_add).trans level
  replace ζ_small : ζ ∈ smallPolyRoots N ∅ :=
    smallPolyRoots_mono (large.trans' (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) le_rfl ζ_small
  have partners : ℬ.IsObeyedBy (τ k) (insert ((r, ρ * ζ) + (a, a')) G) :=
    isObeyedBy_insert_add (n := σ (s + 8)) (large.trans' (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)))
      (fun y hy ↦ by simpa using (nearest y hy).trans (le_pow_mul_of_map_add_le ℬ.add_le))
      (fun y hy ↦ by simpa [unit] using away y (smallPolyRoots_mono level le_rfl hy))
      (obeys.sameSmallRelations.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl) fun x hx ne j hj ↦
      (powers x hx ne j hj).congr (by simp) (by simp [unit])
  exact ⟨ρ * ζ + a', by (focus open Size in ((with_reducible apply add_mem_smallPolyRoots); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind; refine mem_smallPolyRoots_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyRoots_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind)), partners⟩
theorem IsObeyedBy.exists_superset_forall_mem (z : κ → K) {I : Finset κ}
    (h : ℬ.IsObeyedBy (τ (17 * I.card)) G) (level : τ (17 * I.card) ≤ σ (s + 1))
    (finite : G.Finite) (few : G.ncard + I.card ≤ σ s) :
    ∃ H ⊇ G, ℬ.IsObeyedBy (τ 0) H ∧ ∀ i ∈ I,
      ∃ z' ∈ smallPolyRoots (τ (17 * I.card + 60)) (Prod.snd '' (G ∪ ℬ.bounds) ∪ smallPolyRoots N ∅),
        (z i, z') ∈ H := by
  induction I using Finset.cons_induction generalizing G with
  | empty => exact ⟨G, le_rfl, h, by simp⟩
  | cons j I _ ih =>
    rw [Finset.card_cons] at h level few ⊢
    obtain ⟨b, b_small, first : ℬ.IsObeyedBy (τ (17 * I.card)) (insert (z j, b) G)⟩ :=
      h.exists_insert (k := 17 * I.card) hσ large level finite (by omega) (z j)
    obtain ⟨H, subset, obeys, partners⟩ := ih first ((τ.mono (by omega)).trans level)
      (finite.insert _) (by grind [ncard_insert_le])
    refine ⟨H, (subset_insert ..).trans subset, obeys,
      (Finset.forall_mem_cons ..).2 ⟨⟨b, by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), subset (mem_insert ..)⟩, fun i hi ↦ ?_⟩⟩
    obtain ⟨z', root, mem⟩ := partners i hi
    rw [insert_union, image_insert_eq, insert_union] at root
    exact ⟨z', by (focus have := (mem_smallPolyRoots_insert_trans root b_small); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), mem⟩
end SlowScale
theorem IsObeyedBy.exists_union_pairs {ℬ : PartnerBounds K K' Γ Γ' (σ (s + 11))}
    (h : ℬ.IsObeyedBy (σ (t + 11)) G) (hσ : σ.Absorbs id) (finite : G.Finite)
    (card : Fintype.card ι ≤ σ t) (le : t + 10 ≤ s) (few : G.ncard + Fintype.card ι ≤ σ s)
    (z : ι → K) : ∃ z', ℬ.IsObeyedBy (σ t) (G ∪ pairs z z') ∧
      range z' ⊆ smallPolyRoots (σ (s + 21)) (Prod.snd '' (G ∪ ℬ.bounds)) := by
  let n := 17 * Fintype.card ι
  have length : n + 60 + 1 ≤ σ (t + 6) :=
    le_trans (by omega) (by (focus (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl) : 17 * (Fintype.card ι + 4) ≤ _)
  have room : 2 ^ (n + 60 + 1) ^ 2 ≤ σ.dim (t + 10) := by
    grw [length]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega)))
  obtain ⟨τ, start, below⟩ :
      ∃ τ : GrowthScale, (∀ k, σ t ≤ τ k) ∧ ∀ k ≤ n + 60, τ k ≤ σ (t + 11) :=
    GrowthScale.exists_growthScale_le_size room
  have slow : τ n ≤ σ (t + 11) := below n le_self_add
  let T := Prod.snd '' (G ∪ ℬ.bounds) ∪ smallPolyRoots (σ (s + 11)) ∅
  obtain ⟨H, subset, obeys, partners⟩ : ∃ H ⊇ G, ℬ.IsObeyedBy (τ 0) H ∧
      ∀ i ∈ Finset.univ, ∃ z' ∈ smallPolyRoots (τ (n + 60)) T, (z i, z') ∈ H :=
    (h.mono slow le_rfl).exists_superset_forall_mem hσ le_rfl z
      (slow.trans (σ.mono (by omega))) finite few
  choose z' roots mem using fun i ↦ partners i (Finset.mem_univ i)
  refine ⟨z', obeys.mono (start 0) (union_subset subset (range_subset_iff.2 mem)), ?_⟩
  rintro _ ⟨i, rfl⟩
  have root : z' i ∈ smallPolyRoots (σ (t + 11)) T :=
    smallPolyRoots_mono (below _ le_rfl) le_rfl (roots i)
  have constants : T ⊆ smallPolyRoots (σ (s + 11)) (Prod.snd '' (G ∪ ℬ.bounds)) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply Set.union_subset); intro _ _; refine mem_smallPolyRoots_of_mem ?_; assumption; intro _ _; (with_reducible apply mem_smallPolyRoots_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))
  exact mem_smallPolyRoots_of_subset_smallPolyRoots hσ root constants
end PartnerBounds
end Size
end
