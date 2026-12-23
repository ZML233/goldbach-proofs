import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M017

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Tactic
section
section
namespace Size
end Size
open Size
section Unfolded
open MvPolynomial Set
variable {R τ : Type*} [CommRing R] {σ : GrowthScale} {s g : ℕ} {S : Set R}
theorem Size.mem_smallPolyValues_of_le_of_subset {T : Set R} {t : ℕ} {a : R}
    (ha : a ∈ smallPolyValues (σ s) S)
    (hst : s ≤ t) (hST : S ⊆ T) : a ∈ smallPolyValues (σ t) T :=
  smallPolyValues_mono (σ.mono hst) hST ha
theorem Size.mem_smallPolyRoots_of_le_of_subset {T : Set R} {t : ℕ} {a : R}
    (ha : a ∈ smallPolyRoots (σ s) S) (hst : s ≤ t) (hST : S ⊆ T) : a ∈ smallPolyRoots (σ t) T :=
  smallPolyRoots_mono (σ.mono hst) hST ha
theorem Size.PolySizeLE.mem_smallPolyValues_of_le {P : MvPolynomial τ ℤ} {t : ℕ}
    (hP : PolySizeLE (σ s) P) (hst : s ≤ t) :
    P ∈ smallPolyValues (σ t) (range X) :=
  mem_smallPolyValues_range_X.2 (hP.mono (σ.mono hst))
theorem Size.subset_smallPolyRoots_of_le {T : Set R} {t : ℕ} (hT : T ⊆ smallPolyRoots (σ s) S)
    (hst : s ≤ t) :
    T ⊆ smallPolyRoots (σ t) S :=
  fun _ ha => mem_smallPolyRoots_of_le (hT ha) hst
theorem GrowthScale.lt_size_succ_of_le_size {a : ℕ} (ha : a ≤ σ s) : a < σ (s + 1) :=
  ha.trans_lt (σ.strictMono s.lt_succ_self)
theorem GrowthScale.size_le_size_or_lt (σ : GrowthScale) (s t : ℕ) : σ s ≤ σ t ∨ t < s :=
  (le_or_gt s t).imp_left fun le => σ.mono le
theorem GrowthScale.dim_le_dim_or_lt (σ : GrowthScale) (s t : ℕ) :
    σ.dim s ≤ σ.dim t ∨ t < s :=
  (le_or_gt s t).imp_left fun le => σ.dim_mono le
theorem Size.of_forall_level {P : ℕ → Prop} {x k : ℕ} (h : ∀ v, x = v → P (v + k)) : P (x + k) :=
  h x rfl
end Unfolded
section Norm
variable {E ι : Type*} {σ : GrowthScale} {s t : ℕ}
theorem Size.norm_sum_le_size [SeminormedAddCommGroup E] {I : Finset ι} {u : ι → E} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, ‖u i‖ ≤ σ s) : ‖∑ i ∈ I, u i‖ ≤ σ (s + 1) := by
  grw [norm_sum_le, I.sum_le_card_nsmul _ _ hu, nsmul_eq_mul]
  exact GrowthScale.mul_le_cast (GrowthScale.cast_le hI) le_rfl (by positivity)
theorem Size.norm_apply_le_size [Fintype ι] [SeminormedAddGroup E] {u : ι → E} {i : ι} (hu : ‖u‖ ≤ σ s)
    (hst : s ≤ t) : ‖u i‖ ≤ σ t :=
  GrowthScale.le_cast_size_of_level_le ((norm_le_pi_norm u i).trans hu) hst
theorem Size.natAbs_le_iff_norm_le {a : ℤ} {g : ℕ} : a.natAbs ≤ g ↔ ‖a‖ ≤ g := by
  simp [← Nat.cast_le (α := ℝ), Int.norm_eq_abs]
end Norm
theorem Size.size_bounds_at_levels (σ : GrowthScale) (s t : ℕ) :
    2 ≤ σ s ∧ (σ s ≤ σ t ∨ t < s) :=
  ⟨σ.two_le s, σ.size_le_size_or_lt s t⟩
theorem Size.dim_bounds_at_levels (σ : GrowthScale) (s t : ℕ) :
    2 ≤ σ.dim s ∧ (σ.dim s ≤ σ.dim t ∨ t < s) :=
  ⟨σ.two_le_dim s, σ.dim_le_dim_or_lt s t⟩
end
end

-- Lib.Elimination.Polynomial.CauchyInequality
section
open Set Polynomial
namespace Size
variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : K →*₀ Γ} {c : Γ}
  {g n N : ℕ} {a b : K}
theorem ne_zero_of_map_le_mul (le : v a ≤ c * v b) (ne : a ≠ 0) : b ≠ 0 := by
  rintro rfl
  simp [ne] at le
variable (add_le : ∀ a b, v (a + b) ≤ c * max (v a) (v b))
include add_le
theorem one_le_of_map_add_le : 1 ≤ c := by
  simpa using add_le 1 0
theorem map_sub_le_mul_max (a b : K) : v (a - b) ≤ c * max (v a) (v b) := by
  have neg : v (-b) = v b := v.toMonoidHom.map_neg b
  simpa [sub_eq_add_neg, neg] using add_le a (-b)
theorem le_pow_mul_of_map_add_le {B : Γ} : B ≤ c ^ n * B :=
  le_mul_of_one_le_left' (one_le_pow₀ (one_le_of_map_add_le add_le))
theorem map_sum_le_pow_card_mul {I : Finset ι} {x : ι → K} {B : Γ} (le : ∀ i ∈ I, v (x i) ≤ B) :
    v (∑ i ∈ I, x i) ≤ c ^ I.card * B := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i I _ ih =>
    obtain ⟨first, rest⟩ := (Finset.forall_mem_cons ..).1 le
    grw [Finset.sum_cons, add_le, first, ih rest, max_eq_right (le_pow_mul_of_map_add_le add_le),
      Finset.card_cons, pow_succ', mul_assoc]
theorem exists_map_le_pow_mul_of_sum_eq {I : Finset ι} {x : ι → K} {y : K} (eq : ∑ j ∈ I, x j = y)
    (ne : y ≠ 0) (few : I.card ≤ n) : ∃ i ∈ I, x i ≠ 0 ∧ v y ≤ c ^ n * v (x i) := by
  subst eq
  obtain ⟨i, hi, largest⟩ := I.exists_max_image (v <| x ·) (Finset.nonempty_of_sum_ne_zero ne)
  have one_le := one_le_of_map_add_le add_le
  have le : v (∑ j ∈ I, x j) ≤ c ^ n * v (x i) := by
    grw [map_sum_le_pow_card_mul add_le largest, few]
  exact ⟨i, hi, ne_zero_of_map_le_mul le ne, le⟩
variable [IsAlgClosed K]
theorem map_coeff_le_pow_mul_eval {P : K[X]} {d : K}
    (far : ∀ y ∈ P.roots, v d ≤ c ^ n * v (d - y)) (k : ℕ) :
    v (P.coeff k * d ^ k) ≤ c ^ (P.natDegree * (n + 2)) * v (P.eval d) := by
  have split := (IsAlgClosed.splits P).eq_prod_roots
  rw [← IsAlgClosed.card_roots_eq_natDegree]
  generalize P.roots = roots, P.leadingCoeff = a at far split
  subst split
  induction roots using Multiset.induction generalizing k with
  | empty => cases k <;> simp
  | cons y roots ih =>
    obtain ⟨near, rest⟩ := Multiset.forall_mem_cons.1 far
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    set Q := C a * (roots.map (X - C ·)).prod
    set B := c ^ (roots.card * (n + 2)) * v (Q.eval d)
    have terms (k : ℕ) : v (Q.coeff k * d ^ k) ≤ B := ih k rest
    set r := c ^ n * v (d - y)
    have linear : v d ≤ c * r := near.trans (le_mul_of_one_le_left' (one_le_of_map_add_le add_le))
    have constant := calc v y = v (d - (d - y)) := by simp
      _ ≤ c * max r (v (d - y)) := by grw [map_sub_le_mul_max add_le, near]
      _ = c * r := by rw [max_eq_left (le_pow_mul_of_map_add_le add_le)]
    have shifted : v ((X * Q).coeff k * d ^ k) ≤ v d * B := by
      obtain _ | k := k
      · simp
      · grw [coeff_X_mul, pow_succ', mul_left_comm, map_mul, terms]
    calc _ = v ((X * Q).coeff k * d ^ k - y * (Q.coeff k * d ^ k)) := by simp [sub_mul, mul_assoc]
      _ ≤ c * (c * r * B) := by
          grw [map_sub_le_mul_max add_le, shifted, map_mul v y, linear, constant, terms, max_self]
      _ = _ := by
          simp [r, B, add_mul, pow_add, pow_two]
          ac_rfl
theorem exists_forall_map_taylor_div_le {A : Type*} [CommRing A] (φ : A →+* K) {S : Set A} {α d : A}
    (far : ∀ y ∈ smallPolyRoots g (φ '' S), v (φ d) ≤ c ^ n * v (φ d + φ α - y))
    (large : g * (n + 2) + (g + 1) ≤ N) {Q : A[X]} (small : Q ∈ smallUnivariatePolys g S)
    (ne : φ (Q.eval (d + α)) ≠ 0) :
    ∃ l ≤ g, φ ((taylor α Q).coeff l) ≠ 0 ∧ ∀ P ∈ smallUnivariatePolys g S, ∀ k : ℕ,
      v (φ ((taylor α P).coeff k * d ^ k) / φ ((taylor α Q).coeff l * d ^ l)) ≤
        c ^ N * v (φ (P.eval (d + α)) / φ (Q.eval (d + α))) := by
  have degree : (taylor α Q).natDegree < g + 1 := by
    simpa [Nat.lt_succ_iff] using natDegree_le_of_mem_smallPolyValues small
  have expand : ∑ k ∈ Finset.range (g + 1), φ ((taylor α Q).coeff k * d ^ k) =
      φ (Q.eval (d + α)) := by rw [← taylor_eval, eval_eq_sum_range' degree, map_sum]
  obtain ⟨l, hl, term_ne, largest⟩ :=
    exists_map_le_pow_mul_of_sum_eq add_le expand ne (Finset.card_range _).le
  refine ⟨l, Finset.mem_range_succ_iff.1 hl, left_ne_zero_of_mul (map_mul φ .. ▸ term_ne),
    fun P hP k ↦ ?_⟩
  have one_le := one_le_of_map_add_le add_le
  have image : P.map φ ∈ smallUnivariatePolys g (φ '' S) :=
    (image_polynomialMap_smallPolyValues φ).le ⟨P, hP, rfl⟩
  have roots (y) (hy : y ∈ (taylor (φ α) (P.map φ)).roots) : v (φ d) ≤ c ^ n * v (φ d - y) := by
    simpa using far (y + φ α) ⟨_, image, by simpa [taylor_eval] using hy⟩
  have cauchy :
      v (φ ((taylor α P).coeff k * d ^ k)) ≤ c ^ (g * (n + 2)) * v (φ (P.eval (d + α))) := by
    grw [← natDegree_le_of_mem_smallPolyValues image]
    simpa [← coeff_map, map_taylor, taylor_eval, ← eval_map_apply] using
      map_coeff_le_pow_mul_eval add_le roots k
  have pos {x : K} (ne : x ≠ 0) : 0 < v x := by simpa [zero_lt_iff]
  rw [map_div₀, map_div₀, ← mul_div_assoc, div_le_div_iff₀ (pos term_ne) (pos ne)]
  grw [largest, cauchy, mul_mul_mul_comm, ← pow_add, large, mul_assoc]
theorem exists_forall_radius_le_pow_mul {Y : Set K} (finite : Y.Finite) (few : Y.ncard + 3 ≤ n)
    (α ρ : K) :
    ∃ ζ ∈ smallPolyRoots n ∅, v ζ = 1 ∧ ∀ y ∈ Y, v ρ ≤ c ^ n * v (ρ * ζ + α - y) := by
  have one_le := one_le_of_map_add_le add_le
  obtain ⟨m, hm, unit⟩ : ∃ m ∈ ({Y.ncard + 1, Y.ncard} : Set ℕ), 1 ≤ c * v (m + 1) := by
    simpa [mul_max] using map_sub_le_mul_max add_le (Y.ncard + 1 + 1) (Y.ncard + 1)
  have : NeZero ((m + 1 : ℕ) : K) := ⟨fun zero ↦ by simp_all⟩
  obtain ⟨ω, primitive⟩ : ∃ ω : K, IsPrimitiveRoot ω (m + 1) := HasEnoughRootsOfUnity.prim
  have size {ζ : K} (hζ : ζ ^ (m + 1) = 1) : v ζ = 1 := by simpa using congr(v $hζ)
  have small {ζ : K} (hζ : ζ ^ (m + 1) = 1) : ζ ∈ smallPolyRoots n ∅ :=
    mem_smallPolyRoots_of_pow_eq_one m.succ_pos (by grind) hζ
  have apart {μ : K} (hμ : μ ^ (m + 1) = 1) (ne : μ ≠ 1) : 1 ≤ c ^ (m + 1) * v (1 - μ) := by
    obtain ⟨_ | i, hi, rfl⟩ := primitive.eq_pow_of_pow_eq_one hμ
    · simp at ne
    have factor (k : ℕ) : v (1 - ω ^ k) ≤ c := by
      simpa [size primitive.pow_eq_one] using map_sub_le_mul_max add_le 1 (ω ^ k)
    have others : v (∏ k ∈ (Finset.range m).erase i, (1 - ω ^ (k + 1))) ≤ c ^ m := by
      grw [map_prod, Finset.prod_le_pow_card _ _ c fun k _ ↦ factor _, Finset.card_erase_le,
        Finset.card_range]
    grw [unit, ← primitive.prod_one_sub_pow_eq_order,
      ← Finset.prod_erase_mul _ _ (a := i) (by grind),
      map_mul, others, pow_succ' c, mul_assoc]
  by_contra! all_fail
  choose! y mem near using fun ζ hζ ↦ all_fail ζ (small hζ) (size hζ)
  have count : Y.ncard < (nthRootsFinset (m + 1) (1 : K) : Set K).ncard := by
    grind [ncard_coe_finset, primitive.card_nthRootsFinset]
  obtain ⟨ζ, hζ, η, hη, ne, same⟩ :
      ∃ ζ, ζ ^ (m + 1) = 1 ∧ ∃ η, η ^ (m + 1) = 1 ∧ ζ ≠ η ∧ y ζ = y η := by
    simpa using exists_ne_map_eq_of_ncard_lt_of_maps_to count (by simpa using mem) finite
  let distance (ζ : K) := ρ * ζ + α - y ζ
  have difference : distance ζ - distance η = ρ * ζ * (1 - η / ζ) := by grind
  refine lt_irrefl (v ρ) ?_
  calc v ρ ≤ c ^ (m + 1) * v (distance ζ - distance η) := by
        simpa [difference, size hζ, mul_left_comm] using mul_le_mul_right
          (apart (μ := η / ζ) (by simp [div_pow, hζ, hη]) (div_ne_one_of_ne ne.symm)) (v ρ)
    _ ≤ c ^ n * max (v (distance ζ)) (v (distance η)) := by
        grw [map_sub_le_mul_max add_le, ← mul_assoc, ← pow_succ, show m + 1 + 1 ≤ n by grind]
    _ < v ρ := by simpa [mul_max] using ⟨near ζ hζ, near η hη⟩
end Size
end

-- Lib.Elimination.Variety.Bezout
section
open MvPolynomial Set
variable {k κ : Type*} [Field k]
namespace Size
variable [Fintype κ] {σ : GrowthScale} {s : ℕ} (card : Fintype.card κ ≤ σ.dim s)
include card
theorem encard_zeroLocus_iteratedSection_le {l : List (MvPolynomial κ k)}
    (deg : ∀ f ∈ l, f.totalDegree ≤ σ s) {T : Finset κ}
    (card_eq : T.card + l.length = Fintype.card κ) {Ω : Type*} [Field Ω] [Algebra k Ω]
    {t : κ → Ω} (ht : AlgebraicIndependent k t) :
    {z | EqOn z t T ∧ z ∈ zeroLocus Ω (.iteratedSection l)}.encard ≤ σ (s + 11) := by
  have small (f) (hf : f ∈ l) : f ∈ smallPolysOver (σ (s + 2)) univ κ :=
    mem_smallPolysOver_univ (by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (deg f hf)
  let e (i : κ) : Option T → κ := (·.elim i (↑))
  have relation (i) : ∃ Δ ∈ smallPolysOver (σ (s + 10)) univ (Option T), Δ ≠ 0 ∧
      rename (e i) Δ ∈ Ideal.iteratedSection l :=
    exists_rename_mem_iteratedSection (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) small (by simp [← card_eq, add_right_comm]) (e i)
  choose Δ Δ_small Δ_ne mem using relation
  have degree (i) : (Δ i).totalDegree ≤ σ (s + 10) :=
    totalDegree_le_of_mem_smallPolysOver (Δ_small i)
  have leading (i) : aeval (t ∘ (↑)) (optionEquivLeft k T (Δ i)).leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (ht.comp _ Subtype.val_injective)).2 (by simp [Δ_ne])
  calc _ ≤ {z : κ → Ω | ∀ i, aeval (Option.elim · (z i) (t ∘ (↑))) (Δ i) = 0}.encard := by
        refine encard_le_encard fun z ⟨values, cut⟩ i ↦ ?_
        have point : z ∘ e i = (·.elim (z i) (t ∘ (↑))) := funext (Option.rec rfl (values ·.2))
        rw [← point, ← aeval_rename, cut _ (mem i)]
    _ ≤ (σ (s + 10) ^ Fintype.card κ :) := encard_setOf_aeval_eq_zero_le_pow_card degree leading
    _ ≤ σ (s + 11) := Nat.cast_le.2 (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
theorem encard_minimalPrimes_le_of_totalDegree_le {F : Set (MvPolynomial κ k)}
    (deg : ∀ f ∈ F, f.totalDegree ≤ σ s) : (Ideal.span F).minimalPrimes.encard ≤ σ (s + 12) := by
  classical
  obtain ⟨Ω, _, _, _, t, ht⟩ := exists_isAlgClosed_algebraicIndependent κ k
  obtain ⟨G, subset, card_le, spans : Ideal.span ↑G = Ideal.span F⟩ := exists_finset_span_eq deg
  let I (z : κ → Ω) := RingHom.ker (aeval (R := k) z)
  let Choice := Σ T : Finset κ, List.Vector G (Fintype.card κ - T.card)
  let Z (c : Choice) :=
    {z | EqOn z t c.1 ∧ z ∈ zeroLocus Ω (.iteratedSection (c.2.1.map Subtype.val))}
  have cover : (Ideal.span F).minimalPrimes ⊆ I '' ⋃ c ∈ Set.univ, Z c := by
    intro p minimal
    have prime := minimal.isPrime
    obtain ⟨z, rfl, T, values : EqOn z t T, dim : pointDim k z ≤ T.card⟩ :=
      ht.exists_ker_aeval_eq p
    obtain ⟨l, length, cut⟩ := exists_mem_zeroLocus_iteratedSection (spans ▸ minimal)
      (by grw [dim, add_tsub_cancel_of_le T.card_le_univ])
    have mem : z ∈ Z ⟨T, l, length⟩ := ⟨values, cut⟩
    exact ⟨z, mem_biUnion trivial mem, rfl⟩
  have few_generators : G.card ≤ σ (s + 2) := card_le.trans (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have few_sets : Fintype.card (Finset κ) ≤ σ (s + 2) := by simpa using by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  have few_choices : Fintype.card Choice ≤ σ (s + 11) := by
    simp only [Choice, Fintype.card_sigma, card_vector, Fintype.card_coe]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.sum_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible refine (Nat.sub_le _ _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have few_points (c) : (Z c).encard ≤ σ (s + 11) :=
    encard_zeroLocus_iteratedSection_le card (List.forall_mem_map.2 fun f _ ↦ deg _ (subset f.2))
      (by grind [c.1.card_le_univ]) ht
  calc (Ideal.span F).minimalPrimes.encard ≤ (⋃ c ∈ Set.univ, Z c).encard :=
        (encard_le_encard cover).trans (encard_image_le ..)
    _ ≤ σ (s + 12) := σ.encard_biUnion_le (by simpa) (fun c _ ↦ few_points c) le_rfl
end Size
end

-- Lib.LinearAlgebra.Small.Matrix
section
theorem Int.natAbs_le_iff_abs_cast_le {a : ℤ} {b : ℕ} : a.natAbs ≤ b ↔ |(a : ℝ)| ≤ b := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
section
namespace Matrix
end Matrix
open Matrix
variable {ι : Type*} [Fintype ι] {σ : GrowthScale} {s : ℕ}
theorem Matrix.natAbs_one_apply_le {ι : Type*} [DecidableEq ι] (i j : ι) :
    ((1 : Matrix ι ι ℤ) i j).natAbs ≤ 1 := by
  simp [Matrix.one_apply, apply_ite Int.natAbs, ite_le_one]
theorem Matrix.natAbs_mul_apply_le {m n : Type*} {A : Matrix m ι ℤ} {B : Matrix ι n ℤ} {a b : ℕ}
    (hA : ∀ i k, (A i k).natAbs ≤ a) (hB : ∀ k j, (B k j).natAbs ≤ b) (i : m) (j : n) :
    ((A * B) i j).natAbs ≤ Fintype.card ι * a * b := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc]
  exact Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (hA i k) (hB k j))
theorem Matrix.exists_finset_card_le_forall_mem_of_natAbs_le (card : Fintype.card ι ≤ σ.dim s) :
    ∃ T : Finset (Matrix ι ι ℤ), T.card ≤ σ (s + 4) ∧
      ∀ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ σ s) → A ∈ T := by
  obtain ⟨T, eq, card_le⟩ := Function.uncurry_injective.injOn.exists_finset_card_le_of_abs_le
    (s := {A : Matrix ι ι ℤ | ∀ i j, (A i j).natAbs ≤ σ s}) (B := σ s)
    fun A small p ↦ by simpa using! Int.ofNat_le.2 (small p.1 p.2)
  have few : ((2 * σ s + 1) ^ Fintype.card ι) ^ Fintype.card ι ≤ σ (s + 4) := by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  exact ⟨T, by grw [card_le, Fintype.card_prod, pow_mul, few], eq.ge⟩
instance Matrix.GeneralLinearGroup.countable {n : ℕ} : Countable (GL (Fin n) ℤ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  Units.val_injective.countable
variable [DecidableEq ι]
theorem Matrix.inv_map_intCast {K : Type*} [Field K] (A : Matrix ι ι ℤ) :
    (A.map ((↑) : ℤ → K))⁻¹ = (A.det : K)⁻¹ • A.adjugate.map (↑) := by
  simp [inv_def, ← Int.cast_det, map_intCast_adjugate]
variable {A : Matrix ι ι ℤ} (card : Fintype.card ι ≤ σ.dim s) (small : ∀ i j, (A i j).natAbs ≤ σ s)
include card small
theorem GrowthScale.natAbs_det_le : A.det.natAbs ≤ σ (s + 2) := by
  zify at small ⊢
  calc |A.det| ≤ ((Fintype.card ι).factorial * σ s ^ Fintype.card ι : ℕ) := by
        simpa using det_le (abv := .abs) small
    _ ≤ σ (s + 2) := mod_cast by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
theorem GrowthScale.natAbs_adjugate_le (i j : ι) : (A.adjugate i j).natAbs ≤ σ (s + 2) := by
  rw [adjugate_apply]
  refine σ.natAbs_det_le card fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [small, σ.one_le]
theorem Matrix.abs_inv_apply_le_growthScale (i j : ι) : |(A.map ((↑) : ℤ → ℝ))⁻¹ i j| ≤ σ (s + 2) :=
  calc _ = (A.det.natAbs : ℝ)⁻¹ * |(A.adjugate i j : ℝ)| := by simp [inv_map_intCast]
    _ ≤ |(A.adjugate i j : ℝ)| := mul_le_of_le_one_left (abs_nonneg _) (Nat.cast_inv_le_one _)
    _ ≤ σ (s + 2) := Int.natAbs_le_iff_abs_cast_le.1 (σ.natAbs_adjugate_le card small i j)
end
end

-- Lib.Elimination.Ideal.Saturation
section
open MvPolynomial Finsupp IsLocalRing Submodule Growth
open Fintype (card)
open scoped MonomialOrder Pointwise Finset
variable {ι : Type}
theorem Growth.exists_gap_ack {τ : Type} [Fintype τ] (a : τ → ℕ) {m s : ℕ} (hm : 4 ≤ m)
    (few : card τ < (s + 1) ^ s) :
    ∃ t ≥ s, ack m t ≤ ack (m + 3) s ∧ ∀ c, a c ≤ ack m t → a c ≤ t := by
  have mono : Monotone fun k ↦ ack (m + 1) (s + k) := fun _ _ le ↦ ack_mono_right _ (by omega)
  obtain ⟨k, k_le, gap⟩ := mono.exists_gap a
  refine ⟨_, le_self_add.trans (lt_ack_right ..).le, ?_, by simpa [← add_assoc] using gap⟩
  have small : s + k + 1 ≤ ack (m + 1) s :=
    calc s + k + 1 ≤ (s + 1) ^ (s + 1) := by
          nlinarith [pow_succ (s + 1) s, k_le.trans_lt few, Nat.one_le_pow' s s]
      _ ≤ ack m (s + 1) := pow_self_le_ack hm _
      _ ≤ ack (m + 1) s := ack_succ_right_le_ack_succ_left ..
  grw [← ack_succ_succ, ack_mono_right _ small]
  simpa using (ack_ack_lt_ack_max_add_two (m + 1) (m + 1) s).le
theorem Finsupp.exists_forall_degree_le_two_mul [Fintype ι] (M : Set (ι →₀ ℕ)) (n : ℕ) {s : ℕ}
    (vars : card ι < s) : ∃ D ≥ s, 2 * D ≤ ack (3 * n + 5) s ∧ ∀ μ ∈ M, μ.degree ≤ 2 * D →
      #{i | s ≤ μ i} < n → ∃ ν ∈ M, ν.degree ≤ D ∧ ν ≤ μ := by
  induction n generalizing s with
  | zero =>
    have le : ack 2 s ≤ ack 5 s := ack_mono_left _ (by omega)
    exact ⟨s, le_rfl, by grind [ack_two], by simp⟩
  | succ n ih =>
  classical
  let cut (μ : ι →₀ ℕ) (i : ι) : Fin (s + 1) := ⟨min (μ i) s, by omega⟩
  let a (c) := sInf (degree '' {μ ∈ M | cut μ = c})
  obtain ⟨t, le_t, t_le, gap⟩ := exists_gap_ack a (m := 3 * n + 5) (by omega)
    (by simpa using Nat.pow_lt_pow_right (by omega) vars)
  obtain ⟨D, lower, upper, above⟩ := ih (vars.trans_le le_t)
  refine ⟨D, by omega, upper.trans t_le, fun μ hμ μ_le few ↦ ?_⟩
  have mem : μ.degree ∈ degree '' {ν ∈ M | cut ν = cut μ} := ⟨μ, ⟨hμ, rfl⟩, rfl⟩
  obtain ⟨ν, ⟨hν, same⟩, least : ν.degree = a (cut μ)⟩ := Nat.sInf_mem ⟨_, mem⟩
  have ν_le : ν.degree ≤ μ.degree := least.trans_le (Nat.sInf_le mem)
  have early : ν.degree ≤ t := least.trans_le (gap _ (by omega))
  by_cases! le : ∀ i, ν i ≤ μ i
  · exact ⟨ν, hν, by omega, le⟩
  obtain ⟨i, lt⟩ := le
  have cut_eq : min (ν i) s = min (μ i) s := congr(($same i).val)
  have between : s ≤ μ i ∧ μ i < t := ⟨by omega, lt.trans_le ((le_degree i ν).trans early)⟩
  have fewer : #{j | t ≤ μ j} < #{j | s ≤ μ j} := Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset fun j ↦ by simpa using le_t.trans).2 ⟨i, by simpa⟩
  exact above μ hμ μ_le (by omega)
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {D t : ℕ} {x : ι → R}
variable (A t x) in
def MvPolynomial.vanishingForms : Set (MvPolynomial ι A) :=
  {f | (∃ e ≤ t, f.IsHomogeneous e) ∧ aeval x f = 0}
theorem MvPolynomial.C_mul_mem_vanishingForms_iff [IsDomain A] [Module.IsTorsionFree A R] {a : A}
    (ne : a ≠ 0) {f : MvPolynomial ι A} :
    C a * f ∈ vanishingForms A t x ↔ f ∈ vanishingForms A t x := by
  simp [vanishingForms, IsHomogeneous, IsWeightedHomogeneous, C_mul', ne]
section
namespace MonomialOrder
end MonomialOrder
open MonomialOrder
variable [IsDomain A] [IsDiscreteValuationRing A] {m : MonomialOrder ι} {f g : MvPolynomial ι A}
  {μ ν : ι →₀ ℕ} {π : A}
variable (m x f μ) in
structure MonomialOrder.LeadsWith : Prop where
  root : aeval x f = 0
  isHomogeneous : f.IsHomogeneous μ.degree
  ne_zero : f.map (residue A) ≠ 0
  degree_eq : m.degree (f.map (residue A)) = μ
theorem MonomialOrder.leadsWith_degree (hf : f ∈ vanishingForms A t x) (ne : f.map (residue A) ≠ 0) :
    (m.degree (f.map (residue A))).degree ≤ t ∧ m.LeadsWith x f (m.degree (f.map (residue A))) := by
  obtain ⟨⟨e, le, form⟩, root⟩ := hf
  obtain rfl := (form.map _).degree_eq_sum_deg_support (m.degree_mem_support ne)
  exact ⟨le, root, form, ne, rfl⟩
theorem MonomialOrder.LeadsWith.monomial_mul (h : m.LeadsWith x f ν) (le : ν ≤ μ) :
    m.LeadsWith x (monomial (μ - ν) 1 * f) μ where
  root := by simp [h.root]
  isHomogeneous := by
    simpa [← map_add, tsub_add_cancel_of_le le] using
      (isHomogeneous_monomial (d := μ - ν) 1 rfl).mul h.isHomogeneous
  ne_zero := by simp [h.ne_zero]
  degree_eq := by
    classical
    simp [degree_mul, h.ne_zero, h.degree_eq, degree_monomial, tsub_add_cancel_of_le le]
theorem MonomialOrder.LeadsWith.exists_sub_eq (hf : m.LeadsWith x f μ) (hg : m.LeadsWith x g μ)
    (low : μ.degree ≤ t) : ∃ c : A, ∃ S ∈ vanishingForms A t x, f - c • g = S ∧
      (S.map (residue A) ≠ 0 → m.degree (S.map (residue A)) ≺[m] μ) := by
  obtain ⟨c, hc⟩ : g.coeff μ ∣ f.coeff μ := IsUnit.dvd <| by
    simpa [← residue_ne_zero_iff_isUnit, ← coeff_map, ← hg.degree_eq] using hg.ne_zero
  have form : (f - c • g).IsHomogeneous μ.degree :=
    sub_mem hf.isHomogeneous (smul_mem (homogeneousSubmodule ..) _ hg.isHomogeneous)
  refine ⟨c, _, ⟨⟨_, low, form⟩, by simp [hf.root, hg.root]⟩, rfl, fun ne ↦ ?_⟩
  have le : m.degree ((f - c • g).map (residue A)) ≼[m] μ := by
    grw [map_sub, degree_sub_le, smul_eq_C_mul, map_mul, degree_mul_le]
    simp [hf.degree_eq, hg.degree_eq, degree_C]
  refine le.lt_of_ne fun eq ↦ ne ?_
  rw [← m.coeff_degree_eq_zero_iff, m.toSyn.injective eq]
  simp [coeff_map, hc, mul_comm]
theorem Irreducible.residue_eq_zero_iff (hπ : Irreducible π) (a : A) :
    residue A a = 0 ↔ π ∣ a := by
  rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
theorem MonomialOrder.linearIndependent_of_injective_degree {k κ : Type} [Field k] {p : κ → MvPolynomial ι k}
    (ne : ∀ i, p i ≠ 0) (distinct : Function.Injective fun i ↦ m.degree (p i)) :
    LinearIndependent k p := by
  refine linearIndependent_iff.2 fun c zero ↦ by_contra fun c_ne ↦ ?_
  have degree (i) (hi : i ∈ c.support) :
      (c i • p i).supDegree m.toSyn = m.toSyn (m.degree (p i)) := by
    rw [← m.degree_smul_of_mem_nonZeroDivisors (r := c i) (by simpa using hi)]
    exact (m.toSyn.apply_symm_apply _).symm
  refine AddMonoidAlgebra.sum_ne_zero_of_injOn_supDegree (D := m.toSyn)
    (support_nonempty_iff.2 c_ne) (fun i hi ↦ by simpa [ne] using hi) (fun i hi j hj eq ↦ ?_) zero
  exact distinct (by simpa [degree i hi, degree j hj] using eq)
theorem MonomialOrder.mem_span_of_smul_mem (hπ : Irreducible π) {κ : Type} {p : κ → MvPolynomial ι A}
    (independent : LinearIndependent (ResidueField A) fun μ ↦ (p μ).map (residue A))
    (mem : π • f ∈ span A (Set.range p)) : f ∈ span A (Set.range p) := by
  obtain ⟨c, eq : ∑ μ ∈ c.support, c μ • p μ = π • f⟩ := mem_span_range_iff_exists_finsupp.1 mem
  have relation : ∑ μ ∈ c.support, residue A (c μ) • (p μ).map (residue A) = 0 := by
    simpa [smul_eq_C_mul, (hπ.residue_eq_zero_iff π).2 dvd_rfl] using congr(($eq).map (residue A))
  choose! c' hc' using fun μ hμ ↦ (hπ.residue_eq_zero_iff _).1
    (linearIndependent_iff'.1 independent _ _ relation μ hμ)
  have quotient : π • ∑ μ ∈ c.support, c' μ • p μ = π • f := by
    simp +contextual only [Finset.smul_sum, smul_smul, ← eq, hc']
  rw [← smul_right_injective _ hπ.ne_zero quotient]
  exact sum_mem fun μ _ ↦ smul_mem _ _ (subset_span ⟨μ, rfl⟩)
variable (A D x m μ) in
def MonomialOrder.reducers : Set (MvPolynomial ι A) :=
  {p | ∃ ν ≤ μ, ν.degree ≤ D ∧ ∃ g, m.LeadsWith x g ν ∧ p = monomial (μ - ν) 1 * g}
variable (reducible : ∀ (f : MvPolynomial ι A) μ, m.LeadsWith x f μ → μ.degree ≤ 2 * D →
  (m.reducers A D x μ).Nonempty)
include reducible
theorem MonomialOrder.buchberger_criterion {N : Submodule A (MvPolynomial ι A)}
    (chosen : ∀ μ, (m.reducers A D x μ).Nonempty → ∃ p ∈ m.reducers A D x μ, p ∈ N)
    (zero_mem : ∀ q, ∀ f ∈ vanishingForms A (2 * D) x, f.map (residue A) = 0 → q * f ∈ N)
    (mem : f ∈ Ideal.span (vanishingForms A (2 * D) x)) : f ∈ N := by
  suffices ∀ a, ∀ f ∈ vanishingForms A (2 * D) x, monomial a 1 * f ∈ N from
    restrictScalars_span_le this mem
  intro a f hf
  induction hμ : m.toSyn (a + m.degree (f.map (residue A)))
    using WellFoundedLT.induction generalizing a f with
  | ind _ ih =>
  subst hμ
  obtain zero | ne := eq_or_ne (f.map (residue A)) 0
  · exact zero_mem _ f hf zero
  set κ := m.degree (f.map (residue A))
  set μ := a + κ
  have pass {g g' ν ν'} (hg : m.LeadsWith x g ν) (hg' : m.LeadsWith x g' ν') (le : ν ⊔ ν' ≤ μ)
      (low : (ν ⊔ ν').degree ≤ 2 * D) (mem : monomial (μ - ν') 1 * g' ∈ N) :
      monomial (μ - ν) 1 * g ∈ N := by
    set l := ν ⊔ ν'
    obtain ⟨c, S, hS, eq : monomial (l - ν) 1 * g - c • (monomial (l - ν') 1 * g') = S,
        cancel : _ → m.degree (S.map (residue A)) ≺[m] l⟩ :=
      (hg.monomial_mul le_sup_left).exists_sub_eq (hg'.monomial_mul le_sup_right) low
    have lower : monomial (μ - l) 1 * S ∈ N := by
      obtain zero | ne := eq_or_ne (S.map (residue A)) 0
      · exact zero_mem _ S hS zero
      · have below : μ - l + m.degree (S.map (residue A)) ≺[m] μ := by
          grw [map_add, cancel ne, ← map_add, tsub_add_cancel_of_le le]
        exact ih _ below _ S hS rfl
    have split : monomial (μ - ν) 1 * g =
        monomial (μ - l) 1 * S + c • (monomial (μ - ν') 1 * g') := by
      simp [l, ← eq, mul_sub, ← mul_assoc, monomial_mul_monomial, tsub_add_tsub_cancel le]
    exact split ▸ add_mem lower (N.smul_mem c mem)
  obtain ⟨κ_le, hf : m.LeadsWith x f κ⟩ := m.leadsWith_degree hf ne
  obtain ⟨_, ν, ν_le, low, g, hg, -⟩ := reducible f κ hf κ_le
  obtain ⟨_, ⟨ν', ν'_le, low', g', hg', rfl⟩, chosen_mem⟩ :=
    chosen μ ⟨_, ν, le_add_left ν_le, low, g, hg, rfl⟩
  have g_mem : monomial (μ - ν) 1 * g ∈ N := pass hg hg' (sup_le (le_add_left ν_le) ν'_le)
    (by grw [degree_mono (sup_le le_self_add le_add_self), map_add, low, low', two_mul]) chosen_mem
  simpa [μ] using pass hf hg (by simp [μ, ν_le]) (by rwa [sup_eq_left.2 ν_le]) g_mem
theorem MonomialOrder.mem_span_of_C_mul_mem [Module.IsTorsionFree A R] (hπ : Irreducible π)
    (mem : C π * f ∈ Ideal.span (vanishingForms A (2 * D) x)) :
    f ∈ Ideal.span (vanishingForms A (2 * D) x) := by
  set Q := Ideal.span (vanishingForms A (2 * D) x)
  choose p hp using fun μ : {μ | (m.reducers A D x μ).Nonempty} ↦ μ.2
  have leads (μ) : m.LeadsWith x (p μ) μ ∧ p μ ∈ Q := by
    obtain ⟨ν, le, low, g, hg, eq⟩ := hp μ
    have generator : g ∈ Q := Ideal.subset_span ⟨⟨_, by omega, hg.isHomogeneous⟩, hg.root⟩
    exact eq ▸ ⟨hg.monomial_mul le, Q.mul_mem_left _ generator⟩
  let W := span A (Set.range p)
  have W_le : W ≤ Q.restrictScalars A := span_le.2 (Set.range_subset_iff.2 (leads · |>.2))
  let N := W ⊔ π • Q.restrictScalars A
  have chosen (μ) (hμ : (m.reducers A D x μ).Nonempty) : ∃ p ∈ m.reducers A D x μ, p ∈ N :=
    ⟨_, hp ⟨μ, hμ⟩, mem_sup_left (subset_span (Set.mem_range_self _))⟩
  have zero_mem (q g) (hg : g ∈ vanishingForms A (2 * D) x) (zero : g.map (residue A) = 0) :
      q * g ∈ N := by
    obtain ⟨g, rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ π hπ.residue_eq_zero_iff g).2 zero
    have generator : g ∈ Q := Ideal.subset_span ((C_mul_mem_vanishingForms_iff hπ.ne_zero).1 hg)
    exact mem_sup_right ⟨q * g, Q.mul_mem_left q generator, by simp [C_mul']⟩
  obtain ⟨w, hw, _, ⟨q, hq, rfl⟩, eq : w + π • q = C π * f⟩ :=
    mem_sup.1 (buchberger_criterion reducible chosen zero_mem mem)
  have independent : LinearIndependent (ResidueField A) fun μ ↦ (p μ).map (residue A) :=
    m.linearIndependent_of_injective_degree (leads · |>.1.ne_zero)
      (by simpa only [(leads _).1.degree_eq] using Subtype.val_injective)
  have multiple : π • (f - q) ∈ W := by rwa [smul_sub, ← C_mul', ← eq, add_sub_cancel_right]
  exact (Q.sub_mem_iff_left hq).1 (W_le (mem_span_of_smul_mem hπ independent multiple))
omit reducible in
theorem MvPolynomial.mem_span_vanishingForms_of_C_mul_mem [Module.IsTorsionFree A R]
    {n d : ℕ} {x : Fin n → R} {f : MvPolynomial (Fin n) A}
    (large : ack (3 * n + 8) (n + d + 2) ≤ t) {a : A} (ne : a ≠ 0)
    (mem : C a * f ∈ Ideal.span (vanishingForms A d x)) :
    f ∈ Ideal.span (vanishingForms A t x) := by
  let m : MonomialOrder (Fin n) := .lex
  obtain ⟨D, lower, upper, above⟩ := exists_forall_degree_le_two_mul
    {μ | ∃ f : MvPolynomial _ A, m.LeadsWith x f μ} (n + 1) (s := n + d + 2) (by simp +arith)
  have reducible (f : MvPolynomial _ A) (μ) (hf : m.LeadsWith x f μ) (le : μ.degree ≤ 2 * D) :
      (m.reducers A D x μ).Nonempty := by
    obtain ⟨ν, ⟨g, hg⟩, low, ν_le⟩ :=
      above μ ⟨f, hf⟩ le (by grw [Finset.card_le_univ, Fintype.card_fin, Nat.lt_succ_iff])
    exact ⟨_, ν, ν_le, low, g, hg, rfl⟩
  have mono : Monotone fun t ↦ Ideal.span (vanishingForms A t x) := fun _ _ le ↦
    Ideal.span_mono fun _ ⟨⟨e, he, form⟩, root⟩ ↦ ⟨⟨e, he.trans le, form⟩, root⟩
  replace mem : C a * f ∈ Ideal.span (vanishingForms A (2 * D) x) := mono (by omega) mem
  suffices f ∈ Ideal.span (vanishingForms A (2 * D) x) from mono (upper.trans large) this
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit a unit => exact (Ideal.unit_mul_mem_iff_mem _ (unit.map C)).1 mem
  | mul a π a_ne hπ ih =>
    rw [map_mul, mul_assoc] at mem
    exact ih a_ne (mem_span_of_C_mul_mem reducible hπ mem)
end
end

-- New.Shimura.GaloisOrbit.Families.SparseTranslates
section
open Submodule Set Function
open scoped Matrix Pointwise
variable {G : Type*} [Group G]
def IsSparse (K : ℕ) (P : G → Prop) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (π : G →* Q), Surjective π →
    ∀ S : Set Q, (∀ γ, π γ ∈ S → P γ) → S.ncard * K ≤ Nat.card Q
variable {K : ℕ} {P P' : G → Prop}
theorem IsSparse.mono (h : IsSparse K P') (imp : ∀ γ, P γ → P' γ) : IsSparse K P :=
  fun Q _ _ π onto S holds ↦ h Q π onto S fun γ mem ↦ imp γ (holds γ mem)
theorem IsSparse.of_mul_right (δ : G) (h : IsSparse K fun γ ↦ P (γ * δ)) : IsSparse K P := by
  intro Q _ _ π onto S holds
  rw [← ncard_image_of_injective S (mul_left_injective (π δ)⁻¹)]
  exact h Q π onto _ fun γ mem ↦ holds _ (by simpa using mem)
open Finset Classical in
theorem Set.ncard_mul_le_of_perm {T Ω : Type*} [Finite T] [Nonempty T] [Finite Ω]
    (π : T → Equiv.Perm Ω) {B : Set Ω} (few : ∀ ω, {t | π t ω ∈ B}.ncard * K ≤ Nat.card T) :
    B.ncard * K ≤ Nat.card Ω := by
  have := Fintype.ofFinite T
  have := Fintype.ofFinite Ω
  have level (t) : #{ω | π t ω ∈ B} = B.ncard :=
    (card_equiv (π t) (by simp)).trans (ncard_eq_toFinset_card' B).symm
  refine le_of_mul_le_mul_left ?_ (Nat.card_pos (α := T))
  calc Nat.card T * (B.ncard * K) = (∑ t, #{ω | π t ω ∈ B}) * K := by simp [level, mul_assoc]
    _ = ∑ ω, #{t | π t ω ∈ B} * K := by simp only [card_filter, ← sum_mul, sum_comm (γ := T)]
    _ ≤ Nat.card T * Nat.card Ω := by
      simpa [mul_comm, ncard_eq_toFinset_card'] using sum_le_sum (s := .univ) fun ω _ ↦ few ω
theorem IsSparse.ncard_mul_le {Ω : Type} [Finite Ω] [MulAction G Ω] {B : Set Ω}
    (rare : ∀ ω ∈ B, IsSparse K fun γ : G ↦ γ • ω ∈ B) : B.ncard * K ≤ Nat.card Ω := by
  let Q := (MulAction.toPermHom G Ω).range
  suffices few : ∀ ω, {u : Q | u.1 ω ∈ B}.ncard * K ≤ Nat.card Q from ncard_mul_le_of_perm _ few
  intro ω
  obtain empty | ⟨⟨_, γ, rfl⟩, mem : γ • ω ∈ B⟩ := {u : Q | u.1 ω ∈ B}.eq_empty_or_nonempty
  · simp [empty]
  have returns : IsSparse K fun g : G ↦ g • ω ∈ B :=
    .of_mul_right γ (by simpa only [mul_smul] using rare _ mem)
  exact returns Q _ (MonoidHom.rangeRestrict_surjective _) _ fun _ ↦ id
open Finset Classical in
theorem IsSparse.of_forall_card_le {s m : ℕ} [NeZero m] (le : K * s ≤ m.totient)
    (few : ∀ g (T : Finset ℕ), (∀ k ∈ T, P (g ^ k)) →
      (T : Set ℕ).Pairwise (¬ · ≡ · [MOD m]) → #T ≤ s) :
    IsSparse K P := fun Q _ _ π onto S holds ↦ by
  have lift (t : (ZMod m)ˣ) : ∃ k : ℕ, (Nat.card Q).Coprime k ∧ (k : ZMod m) = t := by
    obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective (dvd_mul_left m (Nat.card Q)) t
    exact ⟨u.1.val, (ZMod.val_coe_unit_coprime u).coprime_mul_right_right.symm,
      by simp [ZMod.unitsMap]⟩
  choose k coprime residue using lift
  have apart : Pairwise (¬ k · ≡ k · [MOD m]) := fun t t' ↦ by
    simp [← ZMod.natCast_eq_natCast_iff, residue, Units.val_inj]
  refine ncard_mul_le_of_perm (fun t ↦ powCoprime (coprime t)) (onto.forall.2 fun g ↦ ?_)
  have on_line (t) (mem : t ∈ ({t | π g ^ k t ∈ S} : Finset _)) : P (g ^ k t) :=
    holds _ (by simpa using mem)
  have line : #{t | π g ^ k t ∈ S} ≤ s := by
    rw [← card_image_of_injective (f := k) _ fun t t' eq ↦ apart.eq (by simp [eq, Nat.ModEq])]
    exact few g _ (forall_mem_image.2 on_line)
      (by simpa only [coe_image] using (apart.set_pairwise _).image)
  have count : #{t | π g ^ k t ∈ S} * K ≤ m.totient := by grw [line, ← le, mul_comm]
  simpa [ncard_eq_toFinset_card'] using count
open Module in
theorem isSparse_mul_pow_dvd {p : ℕ} [prime : Fact p.Prime] {V : Type} [AddCommGroup V]
    [Free ℤ V] [Module.Finite ℤ V] {ψ : V →ₗ[ℤ] ℤ_[p]} {f : G → V} {δ : G}
    (level : ∀ g, ∃ Z : End ℤ V, ∀ γ, f (g * γ) = (p ^ 2 • Z + 1) (f γ)) (ne : ψ (f δ) ≠ 0)
    {s a : ℕ} (lt : 2 * finrank ℤ V < s) (le : K * s ≤ p ^ a) :
    IsSparse K fun γ ↦ ψ (f δ) * p ^ ((a + 3) * s) ∣ ψ (f γ) := by
  have totient : K * s ≤ (p ^ (a + 1)).totient := by
    rw [Nat.totient_prime_pow_succ prime.1]
    exact le.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt prime.1.one_lt))
  refine .of_mul_right δ (.of_forall_card_le totient fun g T multiple apart ↦ ?_)
  obtain ⟨Z, moves⟩ := level g
  have power (k) : ((p ^ 2 • Z + 1) ^ k) (f δ) = f (g ^ k * δ) := by
    simpa only [pow_apply_eq_iterate, mul_left_iterate] using
      (Semiconj.iterate_right moves k δ).symm
  exact (Z.card_lt_of_mul_pow_dvd ne lt apart (by simpa only [power] using multiple)).le
end
