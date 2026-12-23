import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M090
import Conjectures.Erdos.MerelAllDimensions.M091

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Integral.Growth
section
open Set
variable {R S ι κ κ' : Type} [CommRing R] [CommRing S] {d d' e e' g k l : ℕ} {b : κ → R}
  {t : ι → R} {a a' : R} {ρ : ℝ}
section
namespace Size
end Size
open Size
section
open Polynomial
theorem isIntegral_map_of_mem_integralOver {A : Type*} [CommRing A] [Algebra A S]
    (ha : a ∈ integralOver ℤ (range b)) (φ : R →+* S) (h : ∀ i, IsIntegral A (φ (b i))) :
    IsIntegral A (φ a) :=
  IsIntegral.map_of_generators ha φ (by simpa using isIntegral_intCast) (forall_mem_range.2 h)
variable (b) in
noncomputable def Size.reesClosure : Subalgebra ℤ R[X] := integralOver ℤ (range (monomial 1 ∘ b))
variable (b) in
noncomputable def Size.reesClosure.gen (i : κ) : reesClosure b where
  val := monomial 1 (b i)
  property := subset_integralOver (mem_range_self i)
variable (b) in
@[simp] theorem Size.reesClosure.gen_val (i : κ) :
    (reesClosure.gen b i).val = monomial 1 (b i) := rfl
def Size.IntegrallyDominates (e k : ℕ) (b : κ → R) (a : R) : Prop :=
  ∃ y : reesClosure b, y = monomial k a ∧
    ∀ χ : reesClosure b →+* ℂ, (∀ i, ‖χ (reesClosure.gen b i)‖ ≤ 1) → ‖χ y‖ ≤ 2 ^ e
abbrev Size.IsIntegralOfGrowth (e d : ℕ) (t : ι → R) (a : R) : Prop :=
  IntegrallyDominates e d (Option.elim · 1 t) a
abbrev Size.IsSmallInteger (e : ℕ) (a : R) : Prop := IntegrallyDominates e 0 Empty.elim a
open IntermediateField FunctionField reesClosure
namespace Size.IntegrallyDominates
theorem mono (h : IntegrallyDominates e k b a) (le : e ≤ e') : IntegrallyDominates e' k b a :=
  h.imp fun _ ⟨eq, bound⟩ ↦ ⟨eq, fun χ small ↦ (bound χ small).trans (by bound)⟩
theorem self (b : κ → R) (i : κ) : IntegrallyDominates 0 1 b (b i) :=
  ⟨gen b i, rfl, fun _ small ↦ by simpa using small i⟩
theorem pow_mul_map (h : IntegrallyDominates e k b a) (f : R →+* S) (r : S) :
    IntegrallyDominates e k (fun i ↦ r * f (b i)) (r ^ k * f a) := by
  obtain ⟨y, eq, bound⟩ := h
  let φ := eval₂RingHom (C.comp f) (monomial 1 r)
  have value (m u) : φ (monomial m u) = monomial m (r ^ m * f u) := by simp [φ, mul_comm]
  let b' (i) := r * f (b i)
  have φ_gen (i) : φ (monomial 1 (b i)) = gen b' i := by simp [value, b']
  let ψ := φ.restrict (reesClosure b) (reesClosure b') fun p hp ↦
    isIntegral_map_of_mem_integralOver hp φ fun i ↦ φ_gen i ▸ (gen b' i).2
  have ψ_gen (i) : ψ (gen b i) = gen b' i := Subtype.ext (φ_gen i)
  refine ⟨ψ y, (congrArg φ eq).trans (value k a), fun χ small ↦ ?_⟩
  exact bound (χ.comp ψ) (by simpa [ψ_gen])
theorem map (h : IntegrallyDominates e k b a) (f : R →+* S) :
    IntegrallyDominates e k (f ∘ b) (f a) := by
  simpa using! h.pow_mul_map f 1
theorem monomial_mul (h : IntegrallyDominates e k b a) (l : ℕ) :
    IntegrallyDominates e k (monomial l <| b ·) (monomial (k * l) a) := by
  simpa only [← pow_mul', X_pow_mul_C, C_mul_X_pow_eq_monomial] using h.pow_mul_map C (X ^ l)
theorem of_map {f : R →+* S} (injective : Function.Injective f)
    (h : IntegrallyDominates e k (f ∘ b) (f a)) : IntegrallyDominates e k b a := by
  let O := reesClosure b
  let O' := reesClosure (f ∘ b)
  obtain ⟨y : O', eq : y = monomial k (f a), bound⟩ := h
  have embeds := map_injective f injective
  have mem_iff {p} : p.map f ∈ O' ↔ p ∈ O := by
    have image : monomial 1 ∘ f ∘ b = mapRingHom f ∘ monomial 1 ∘ b := funext (by simp)
    simpa only [O', reesClosure, image] using!
      isIntegral_adjoin_range_comp_iff (mapRingHom f).toIntAlgHom embeds
  let z : O := ⟨monomial k a, mem_iff.1 (by simp [← eq])⟩
  let := ((mapRingHom f).restrict O O' fun _ ↦ mem_iff.2).toAlgebra
  have same_gen (i) : gen _ i = algebraMap O O' (gen b i) := Subtype.ext (map_monomial f).symm
  have same : y = algebraMap O O' z := Subtype.ext (eq.trans (map_monomial f).symm)
  refine ⟨z, rfl, fun χ small ↦ ?_⟩
  have integral (p : O') : p ∈ integralOver ℤ (range (gen _)) :=
    (isIntegral_adjoin_range_comp_iff O'.val Subtype.val_injective).1 p.2
  have : Algebra.IsIntegral O O' := ⟨fun p ↦ isIntegral_map_of_mem_integralOver (integral p) (.id _)
    fun i ↦ same_gen i ▸ isIntegral_algebraMap⟩
  have extension : Function.Injective (algebraMap O O') := fun _ _ eq ↦
    Subtype.ext (embeds (congrArg Subtype.val eq))
  obtain ⟨χ', rfl : χ'.comp (algebraMap O O') = χ⟩ :=
    IsAlgClosed.exists_ringHom_extend_of_isIntegral χ (Ideal.comap_bot_le_of_injective _ extension)
  have le : ‖χ' y‖ ≤ 2 ^ e := bound χ' fun i ↦ same_gen i ▸ small i
  rwa [same] at le
theorem coe_iff [Algebra ℂ R] {U : Subalgebra ℂ R} {b : κ → U} {a : U} :
    IntegrallyDominates e k (fun i ↦ (b i : R)) a ↔ IntegrallyDominates e k b a :=
  ⟨of_map (f := U.val.toRingHom) Subtype.val_injective, (·.map U.val.toRingHom)⟩
theorem isIntegral_of_forall_isIntegral {A : Type*} [CommRing A] [Algebra A R]
    (h : IntegrallyDominates e k b a) (hb : ∀ i, IsIntegral A (b i)) : IsIntegral A a := by
  obtain ⟨y, eq, -⟩ := h
  simpa [eq] using isIntegral_map_of_mem_integralOver (A := A) y.2 (evalRingHom 1) (by simpa)
theorem valuation_le_one (h : IntegrallyDominates e k b a) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation R Γ} (le : ∀ i, v (b i) ≤ 1) : v a ≤ 1 := by
  simp only [← (Valuation.integer.integers v).isIntegral_iff_v_le_one] at le ⊢
  exact h.isIntegral_of_forall_isIntegral le
theorem valuation_le_pow (h : IntegrallyDominates e k b a) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) {γ : Γ} (ne : γ ≠ 0)
    (le : ∀ i, v (b i) ≤ γ) : v a ≤ γ ^ k := by
  let w : Valuation R[X] Γ := v.monoidGauss ⟨(γ⁻¹ ^ ·), pow_zero _, pow_add _⟩
  have value (n u) : w (monomial n u) = v u * γ⁻¹ ^ n := v.supTerms_single _ n u
  have le_one {n u} : w (monomial n u) ≤ 1 ↔ v u ≤ γ ^ n := by
    simp [value, mul_inv_le_iff₀, zero_lt_iff, ne]
  simpa [le_one] using (h.monomial_mul 1).valuation_le_one (v := w) (by simpa [le_one])
theorem norm_map_le_two_pow_mul_pow (h : IntegrallyDominates e k b a) (f : R →+* ℂ) (pos : 0 < ρ)
    (le : ∀ i, ‖f (b i)‖ ≤ ρ) :
    ‖f a‖ ≤ 2 ^ e * ρ ^ k := by
  obtain ⟨y, eq, bound⟩ := h
  simpa [eq, abs_of_pos pos, mul_inv_le_iff₀, pos, le] using
    bound ((eval₂RingHom f (ρ : ℂ)⁻¹).comp (SubringClass.subtype _))
theorem trans {b' : κ' → R} (h : IntegrallyDominates e k b a)
    (h' : ∀ i, IntegrallyDominates e' l b' (b i)) :
    IntegrallyDominates (e + k * e') (k * l) b' a := by
  choose y y_eq y_le using h'
  have scaled : IntegrallyDominates e k (fun i ↦ (y i).1) (monomial (k * l) a) := by
    simpa only [y_eq] using h.monomial_mul l
  let z : reesClosure b' :=
    ⟨monomial (k * l) a, scaled.isIntegral_of_forall_isIntegral fun i ↦ (y i).2⟩
  have within : IntegrallyDominates e k y z := of_map (SubringClass.subtype_injective _) scaled
  refine ⟨z, rfl, fun χ small ↦ ?_⟩
  calc ‖χ z‖ ≤ 2 ^ e * (2 ^ e') ^ k :=
        within.norm_map_le_two_pow_mul_pow χ (by positivity) fun i ↦ y_le i χ small
    _ = 2 ^ (e + k * e') := by ring
theorem of_range_subset {b' : κ' → R} (h : IntegrallyDominates e k b a)
    (subset : range b ⊆ range b') :
    IntegrallyDominates e k b' a := by
  choose j eq using range_subset_iff.1 subset
  have member (i) : IntegrallyDominates 0 1 b' (b i) := eq i ▸ self b' (j i)
  simpa using h.trans member
theorem map_of_empty (h : IsSmallInteger e a) (f : R →+* S) {b : κ → S} :
    IntegrallyDominates e 0 b (f a) :=
  (h.map f).of_range_subset (by simp [range_eq_empty])
theorem isIntegralOfGrowth (h : IntegrallyDominates e k b a) : IsIntegralOfGrowth e k b a :=
  h.of_range_subset (range_subset_iff.2 fun i ↦ ⟨some i, rfl⟩)
theorem intCast {n : ℤ} (le : n.natAbs ≤ 2 ^ e) : IntegrallyDominates e 0 b n :=
  ⟨n, by simp, fun _ _ ↦ by simpa using (Nat.cast_le (α := ℝ)).2 le⟩
theorem natCast {n : ℕ} (le : n ≤ 2 ^ e) : IntegrallyDominates e 0 b n := by
  simpa using intCast (n := n) le
theorem zero : IntegrallyDominates e k b 0 := ⟨0, by simp⟩
theorem one : IntegrallyDominates e 0 b 1 := by simpa using natCast Nat.one_le_two_pow
theorem mul (h : IntegrallyDominates e k b a) (h' : IntegrallyDominates e' l b a') :
    IntegrallyDominates (e + e') (k + l) b (a * a') := by
  obtain ⟨y, eq, le⟩ := h
  obtain ⟨y', eq', le'⟩ := h'
  exact ⟨y * y', by simp [eq, eq', monomial_mul_monomial], fun χ small ↦ by
    grw [map_mul, norm_mul, le χ small, le' χ small, pow_add]⟩
theorem neg_one_pow_mul (h : IntegrallyDominates e k b a) (j : ℕ) :
    IntegrallyDominates e k b ((-1) ^ j * a) := by
  simpa using (intCast (n := (-1) ^ j) (e := 0) (by simp)).mul h
theorem neg (h : IntegrallyDominates e k b a) : IntegrallyDominates e k b (-a) := by
  simpa using h.neg_one_pow_mul 1
theorem prod {I : Finset ι} {u : ι → R} {e k : ι → ℕ}
    (hu : ∀ j ∈ I, IntegrallyDominates (e j) (k j) b (u j)) :
    IntegrallyDominates (∑ j ∈ I, e j) (∑ j ∈ I, k j) b (∏ j ∈ I, u j) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons j I _ ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons, Finset.prod_cons] using hu.1.mul (ih hu.2)
theorem pow (h : IntegrallyDominates e k b a) (m : ℕ) :
    IntegrallyDominates (m * e) (m * k) b (a ^ m) := by
  simpa using prod (I := .range m) fun _ _ ↦ h
theorem mono_degree (h : IntegrallyDominates e k b a) (one_mem : 1 ∈ range b) (le : k ≤ l) :
    IntegrallyDominates e l b a := by
  obtain ⟨i, eq⟩ := one_mem
  simpa [eq, le] using ((self b i).pow (l - k)).mul h
theorem sum {I : Finset ι} {u : ι → R} (card_le : I.card ≤ 2 ^ e')
    (hu : ∀ j ∈ I, IntegrallyDominates e k b (u j)) :
    IntegrallyDominates (e + e') k b (∑ j ∈ I, u j) := by
  choose! y eq le using hu
  refine ⟨∑ j ∈ I, y j, by simp +contextual [eq], fun χ small ↦ ?_⟩
  grw [map_sum, norm_sum_le_of_le _ fun j hj ↦ le j hj χ small, Finset.sum_const, card_le]
  exact le_of_eq (by ring)
theorem sub (h : IntegrallyDominates e k b a) (h' : IntegrallyDominates e k b a') :
    IntegrallyDominates (e + 1) k b (a - a') := by
  have two_terms : IntegrallyDominates (e + 1) k b (∑ j, ![a, -a'] j) :=
    sum le_rfl (by simpa [Fin.forall_fin_two] using ⟨h, h'.neg⟩)
  simpa [sub_eq_add_neg] using two_terms
theorem esymm {s : Multiset R} (card_le : s.card ≤ 2 ^ e')
    (hs : ∀ a ∈ s, IntegrallyDominates e k b a) (j : ℕ) :
    IntegrallyDominates (j * (e + e')) (j * k) b (s.esymm j) := by
  classical
  rw [← s.map_univ_coe, Finset.esymm_map_val, mul_add]
  refine sum ?_ fun I hI ↦ ?_
  · grw [Finset.card_powersetCard, Nat.choose_le_pow, Finset.card_univ, Multiset.card_coe, card_le,
      pow_mul']
  · simpa [Finset.mem_powersetCard_univ.1 hI] using prod (I := I) fun i _ ↦ hs _ Multiset.coe_mem
theorem of_pow {m : ℕ} (pos : 0 < m) (h : IntegrallyDominates (m * e) (m * k) b (a ^ m)) :
    IntegrallyDominates e k b a := by
  obtain ⟨y, eq, le⟩ := h
  rw [mul_comm, ← monomial_pow] at eq
  have power : monomial k a ^ m ∈ reesClosure b := by simpa only [eq] using y.2
  have mem : monomial k a ∈ reesClosure b := IsIntegral.of_pow pos power
  obtain rfl : y = ⟨_, mem⟩ ^ m := Subtype.ext eq
  refine ⟨⟨_, mem⟩, rfl, fun χ small ↦ le_of_pow_le_pow_left₀ pos.ne' (by positivity) ?_⟩
  simpa only [map_pow, norm_pow, pow_mul'] using le χ small
theorem of_monic_of_isRoot {p : R[X]} (monic : p.Monic) (root : p.IsRoot a)
    (coeff : ∀ i < p.natDegree,
    IntegrallyDominates ((p.natDegree - i) * e) ((p.natDegree - i) * k) b (p.coeff i)) :
    IntegrallyDominates (e + 1) k b a := by
  nontriviality R using Subsingleton.eq_zero a, zero
  choose! y eq le using coeff
  set n := p.natDegree
  let q : (reesClosure b)[X] := X ^ n + ∑ i : Fin n, C (y i) * X ^ i.1
  have q_monic : q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have q_degree : q.natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by simpa using degree_sum_fin_lt _), natDegree_X_pow]
  have term (i : Fin n) (u) : y i * monomial (k * i) u = monomial (k * n) (p.coeff i * u) := by
    rw [eq i i.2, monomial_mul_monomial, mul_comm _ k, ← mul_add, Nat.sub_add_cancel i.2.le]
  have q_root : q.eval₂ (algebraMap _ R[X]) (monomial k a) = 0 := by
    rw [monic.as_sum, Finset.sum_range] at root
    simpa [q, eval_finsetSum, eval₂_finsetSum, term] using congrArg (monomial (k * n)) root
  let z : reesClosure b :=
    ⟨monomial k a, mem_integralOver_of_isIntegral ⟨q, q_monic, q_root⟩⟩
  refine ⟨z, rfl, fun χ small ↦ ?_⟩
  have z_root : q.IsRoot z := Subtype.ext ((eval₂_at_apply _ z).symm.trans q_root)
  obtain ⟨j, lt, fujiwara⟩ := (q_monic.map χ).exists_norm_pow_le_of_isRoot (z_root.map χ)
  rw [q_monic.natDegree_map, q_degree] at lt fujiwara
  have q_coeff : q.coeff j = y j := by
    simp [q, ← Finset.sum_range fun i : ℕ ↦ C (y i) * X ^ i, lt, lt.ne]
  refine le_of_pow_le_pow_left₀ (Nat.sub_ne_zero_of_lt lt) (by positivity) ?_
  grw [fujiwara, coeff_map, q_coeff, le j lt χ small]
  exact le_of_eq (by ring)
theorem leadingCoeff_mul {p : R[X]} (root : p.IsRoot a)
    (coeff : ∀ i, IntegrallyDominates e k b (p.coeff i)) :
    IntegrallyDominates (e + 1) k b (p.leadingCoeff * a) := by
  obtain rfl | ne := eq_or_ne p 0
  · simpa using zero
  refine of_monic_of_isRoot (monic_integralNormalization ne)
    (integralNormalization_eval₂_eq_zero (RingHom.id R) root fun _ ↦ id) fun i lt ↦ ?_
  rw [natDegree_integralNormalization] at lt ⊢
  rw [integralNormalization_coeff_ne_natDegree lt.ne,
    show p.natDegree - i = 1 + (p.natDegree - 1 - i) by omega, one_add_mul, one_add_mul]
  exact (coeff i).mul ((coeff _).pow _)
theorem of_esymm {s : Multiset R}
    (h : ∀ j ∈ Ioc 0 s.card, IntegrallyDominates (j * e) (j * k) b (s.esymm j)) (ha : a ∈ s) :
    IntegrallyDominates (e + 1) k b a := by
  nontriviality R using Subsingleton.eq_zero a, zero
  have root : (s.map (X - C ·)).prod.IsRoot a :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ ha))
  refine of_monic_of_isRoot (monic_multisetProd_X_sub_C s) root fun j lt ↦ ?_
  rw [natDegree_multiset_prod_X_sub_C_eq_card] at lt ⊢
  rw [s.prod_X_sub_C_coeff lt.le]
  exact (h _ ⟨by omega, tsub_le_self⟩).neg_one_pow_mul _
end Size.IntegrallyDominates
namespace Size.IsIntegralOfGrowth
theorem mono (h : IsIntegralOfGrowth e d t a) (he : e ≤ e') (hd : d ≤ d') :
    IsIntegralOfGrowth e' d' t a :=
  (IntegrallyDominates.mono h he).mono_degree ⟨none, rfl⟩ hd
theorem self (t : ι → R) (i : ι) :
    IsIntegralOfGrowth 0 1 t (t i) := IntegrallyDominates.self _ (some i)
theorem of_range_subset {u : κ → R} (h : IsIntegralOfGrowth e d t a) (subset : range t ⊆ range u) :
    IsIntegralOfGrowth e d u a :=
  IntegrallyDominates.of_range_subset h
    (by simpa only [Option.range_elim] using insert_subset_insert subset)
theorem isIntegral (h : IsIntegralOfGrowth e d t a) :
    IsIntegral (Algebra.adjoin ℤ (range t)) a :=
  h.isIntegral_of_forall_isIntegral <|
    Option.rec isIntegral_one fun i ↦ subset_integralOver (mem_range_self i)
theorem comp_iff (f : R →+* S) {a : S} :
    IsIntegralOfGrowth e d (f ∘ t) a ↔ IntegrallyDominates e d (f ∘ (Option.elim · 1 t)) a := by
  rw [show f ∘ (Option.elim · 1 t) = (Option.elim · 1 (f ∘ t)) from
    funext (by simp [Option.forall])]
theorem map (h : IsIntegralOfGrowth e d t a) (f : R →+* S) : IsIntegralOfGrowth e d (f ∘ t) (f a) :=
  (comp_iff f).2 (IntegrallyDominates.map h f)
theorem of_map {f : R →+* S} (injective : Function.Injective f)
    (h : IsIntegralOfGrowth e d (f ∘ t) (f a)) :
    IsIntegralOfGrowth e d t a :=
  IntegrallyDominates.of_map injective ((comp_iff f).1 h)
open IsLocalization in
theorem valuation_le_of_div [IsDomain R] {u : ι → R} {b : R}
    (h : let φ := algebraMap R (FractionRing R)
      IsIntegralOfGrowth e d (fun i ↦ φ (t i) / φ (u i)) (φ a / φ b)) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (hb : v b ≠ 0) (hu : ∀ i, v (u i) ≠ 0)
    (le : ∀ i, v (t i) ≤ v (u i)) : v a ≤ v b := by
  let P := v.supp.primeCompl
  let A := Localization P
  have growth : IsIntegralOfGrowth e d (fun i ↦ mk' A (t i) (⟨u i, hu i⟩ : P))
      (mk' A a (⟨b, hb⟩ : P)) := of_map (IsFractionRing.injective A (FractionRing R)) <| by
    simpa [Function.comp_def,
      ← mk'_eq_algebraMap_mk'_of_submonoid_le _ _ v.supp.primeCompl_le_nonZeroDivisors] using h
  let w := v.extendToLocalization le_rfl A
  have le_one {x} {y : P} : w (mk' A x y) ≤ 1 ↔ v x ≤ v y := by
    simp [w, mul_inv_le_iff₀, zero_lt_iff, show v y ≠ 0 from y.2]
  exact le_one.1 (growth.valuation_le_one (Option.rec w.map_one.le fun i ↦ le_one.2 (le i)))
theorem subring (h : IsIntegralOfGrowth e d t a) {A : Subring R} (ht : ∀ i, t i ∈ A) (ha : a ∈ A) :
    IsIntegralOfGrowth e d (⟨t ·, ht _⟩ : ι → A) ⟨a, ha⟩ :=
  of_map A.subtype_injective h
theorem norm_map_le (h : IsIntegralOfGrowth e d t a) (f : R →+* ℂ) (one_le : 1 ≤ ρ)
    (le : ∀ i, ‖f (t i)‖ ≤ ρ) :
    ‖f a‖ ≤ 2 ^ e * ρ ^ d :=
  IntegrallyDominates.norm_map_le_two_pow_mul_pow h f (by positivity) (Option.rec (by simpa) le)
theorem integrallyDominates (h : IsIntegralOfGrowth e d (monomial 1 ∘ t) (monomial k a)) :
    IntegrallyDominates e k t a := by
  have mem : monomial k a ∈ reesClosure t := h.isIntegral
  have within : IsIntegralOfGrowth e d (gen t) ⟨_, mem⟩ :=
    of_map (SubringClass.subtype_injective _) h
  exact ⟨⟨_, mem⟩, rfl, fun χ small ↦ by simpa using within.norm_map_le χ le_rfl small⟩
theorem of_mem_smallPolyValues (ha : a ∈ smallPolyValues g (range t)) :
    IsIntegralOfGrowth g g t a := by
  obtain ⟨P, ⟨degree_le, length_le⟩, rfl⟩ := mem_smallPolyValues_range.1 ha
  let I := P.support.sigma fun ν ↦ Finset.range (P.coeff ν).natAbs
  have few : I.card ≤ 2 ^ g := by simpa [I] using length_le
  have expand : P.aeval t = ∑ p ∈ I, (P.coeff p.1).sign * ∏ i ∈ p.1.support, t i ^ p.1 i := by
    simp [I, Finset.sum_sigma, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← mul_assoc,
      ← Int.cast_mul, mul_comm |_|, Int.sign_mul_abs]
  have term {ν} (mem : ν ∈ P.support) :
      IsIntegralOfGrowth 0 g t ((P.coeff ν).sign * ∏ i ∈ ν.support, t i ^ ν i) := by
    have sign : IsIntegralOfGrowth 0 0 t ((P.coeff ν).sign : R) := .intCast (by grind)
    refine mono (sign.mul (.prod fun i _ ↦ (self t i).pow (ν i))) (by simp) ?_
    simpa using! (MvPolynomial.le_totalDegree mem).trans degree_le
  simpa only [expand, zero_add] using
    IntegrallyDominates.sum few fun p hp ↦ term (Finset.mem_sigma.1 hp).1
end Size.IsIntegralOfGrowth
end
namespace Size.IsIntegralOfGrowth
open MvPolynomial IntermediateField
variable [Fintype ι]
theorem mem_smallPolysOver {P : MvPolynomial ι ℤ} (h : IsIntegralOfGrowth e d X P) :
    P ∈ smallPolysOver ((Fintype.card ι + 2) * (d + e)) ∅ ι := by
  have torus (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 2) :
      ‖eval z (P.map (Int.castRingHom ℂ))‖ ≤ 2 ^ (d + e) := by
    simpa [eval_map, pow_add, mul_comm] using
      h.norm_map_le (eval₂Hom (Int.castRingHom ℂ) z) one_le_two (by simp [hz])
  have cauchy (ν) : (P.coeff ν).natAbs * 2 ^ ν.degree ≤ 2 ^ (d + e) := by
    simpa [← Nat.cast_le (α := ℝ), coeff_map] using norm_coeff_mul_pow_le zero_le_two torus ν
  have degree_le : P.totalDegree ≤ d + e := Finset.sup_le fun ν hν ↦
    (Nat.pow_le_pow_iff_right one_lt_two).1 <|
      (Nat.le_mul_of_pos_left _ (by simpa using hν)).trans (cauchy ν)
  have coeff_mem (ν) : P.coeff ν ∈ smallPolyValues (d + e) ∅ :=
    intCast_mem_smallPolyValues ((Nat.le_mul_of_pos_right _ (by simp)).trans (cauchy ν))
  exact mem_smallPolysOver_of_totalDegree_le degree_le (fun ν _ ↦ coeff_mem ν) (le_of_eq (by ring))
variable {t : ι → ℂ} {a : ℂ} (independent : AlgebraicIndependent ℚ t)
include independent
theorem mem_smallPolyValues (h : IsIntegralOfGrowth e d t a) (mem : a ∈ adjoin ℚ (range t)) :
    a ∈ smallPolyValues ((Fintype.card ι + 2) * (d + e)) (range t) := by
  obtain ⟨P, rfl⟩ := independent.exists_aeval_eq_of_isIntegral h.isIntegral mem
  have growth : IsIntegralOfGrowth e d X P := of_map (f := (aeval t).toRingHom)
    (independent.restrictScalars Int.cast_injective) (by simpa [Function.comp_def] using h)
  exact map_mem_smallPolyValues (aeval t) (by simp [MapsTo]) growth.mem_smallPolysOver
omit [Fintype ι] independent in
theorem isIntegral_adjoin (h : IsIntegralOfGrowth e d t a) : IsIntegral (adjoin ℚ (range t)) a :=
  isIntegral_of_mem_integralOver (intCast_mem _) (subset_adjoin ℚ _) h.isIntegral
omit [Fintype ι] independent in
theorem coeff_minpoly {σ : GrowthScale} {s : ℕ} (h : IsIntegralOfGrowth (σ s) (σ s) t a)
    (degree_le : (minpoly (adjoin ℚ (range t)) a).natDegree ≤ σ s) (i : ℕ) :
    IsIntegralOfGrowth (σ (s + 2)) (σ (s + 2)) t ((minpoly (adjoin ℚ (range t)) a).coeff i) := by
  set E := adjoin ℚ (range t)
  have integral : IsIntegral E a := h.isIntegral_adjoin
  let p := (minpoly E a).map (algebraMap E ℂ)
  have monic : p.Monic := (minpoly.monic integral).map _
  have conjugate (z) (root : z ∈ p.roots) : IsIntegralOfGrowth (σ s) (σ s) t z := by
    obtain ⟨τ, eq : τ a = z⟩ :=
      ((isConjRoot_iff_mem_minpoly_aroots integral).2 root).exists_algEquiv_apply_eq
    have fixes : τ ∘ t = t := funext fun i ↦ τ.commutes ⟨_, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    simpa [eq, fixes] using h.map (τ : ℂ →+* ℂ)
  replace degree_le : p.natDegree ≤ σ s := Polynomial.natDegree_map_le.trans degree_le
  have few : p.roots.card ≤ 2 ^ σ s := by grw [p.card_roots', degree_le, ← Nat.lt_two_pow_self]
  suffices IsIntegralOfGrowth _ _ t (p.coeff i) by simpa [p]
  obtain lt | le := lt_or_ge p.natDegree i
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt lt ▸ .zero
  set j := p.natDegree - i
  have j_le : j ≤ σ s := tsub_le_self.trans degree_le
  have symmetric : IsIntegralOfGrowth (σ (s + 2)) (σ (s + 2)) t (p.roots.esymm j) :=
    mono (.esymm few conjugate j) (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  rw [p.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p) le, monic, one_mul]
  exact symmetric.neg_one_pow_mul j
theorem mem_smallPolyRoots {σ : GrowthScale} {s : ℕ}
    (card_le : Fintype.card ι ≤ σ.dim s) (h : IsIntegralOfGrowth (σ s) (σ s) t a)
    (degree_le : (minpoly (adjoin ℚ (range t)) a).natDegree ≤ σ s) :
    a ∈ smallPolyRoots (σ (s + 10)) (range t) := by
  let p := (minpoly (adjoin ℚ (range t)) a).map (algebraMap _ ℂ)
  have coeff (i) : p.coeff i ∈ smallPolyValues (σ (s + 8)) (range t) := by
    rw [Polynomial.coeff_map]
    exact smallPolyValues_mono (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) subset_rfl
      ((h.coeff_minpoly degree_le i).mem_smallPolyValues independent (by simp))
  have small : p ∈ smallUnivariatePolys (σ (s + 10)) (range t) := smallPolyValues_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
    subset_rfl <|
      polynomial_mem_smallPolyValues_of_coeff (Polynomial.natDegree_map_le.trans degree_le) coeff
  exact ⟨p, small, by simpa [p] using minpoly.ne_zero h.isIntegral_adjoin, by simp [p]⟩
end Size.IsIntegralOfGrowth
end
end

-- Lib.Elimination.Integral.Denominator
section
open MvPolynomial Set
namespace Size
variable {K τ : Type} [Field K] [CharZero K] {σ : GrowthScale} {s g : ℕ}
omit [CharZero K] in
theorem exists_isIntegralOfGrowth_aeval_mul {κ : Type} {I : Finset κ} {t : τ → K} {a : κ → K}
    {d : ℕ} (small : ∀ i ∈ I, a i ∈ smallPolyRoots g (range t)) (le : I.card * g ≤ d) :
    ∃ h, PolySizeLE d h ∧ aeval t h ≠ 0 ∧
      ∀ i ∈ I, IsIntegralOfGrowth (d + 1) d t (aeval t h * a i) := by
  obtain ⟨P, P_small, P_ne, root⟩ := exists_forall_isRoot_of_mem_smallPolyRoots small le
  have coeff := polynomial_coeff_mem_smallPolyValues P_small
  obtain ⟨h, h_small, h_eq : aeval t h = P.leadingCoeff⟩ := mem_smallPolyValues_range.1 (coeff _)
  exact ⟨h, h_small, by simpa [h_eq], fun i hi ↦
    h_eq ▸ .leadingCoeff_mul (root i hi) fun j ↦
      IsIntegralOfGrowth.of_mem_smallPolyValues (coeff j)⟩
omit [CharZero K] in
theorem isIntegralOfGrowth_mul_of_mem_insert_inv {t : τ → K} {a c : K}
    (hc : c ∈ smallPolyValues (σ s) (range t))
    (ha : c * a ∈ smallPolyValues (σ s) (insert a⁻¹ (range t))) :
    IsIntegralOfGrowth (σ (s + 6)) (σ (s + 6)) t (c * a) := by
  obtain zero | ne := eq_or_ne (c * a) 0
  · exact zero ▸ .zero
  obtain ⟨c_ne, a_ne⟩ := mul_ne_zero_iff.1 ne
  obtain ⟨R, small, value⟩ := (image_eval_smallUnivariatePolys a⁻¹).ge ha
  let Q := .C c - .X * R
  have Q_small : Q ∈ smallUnivariatePolys (σ (s + 2)) (range t) := by
    unfold Q
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); (with_reducible apply polynomial_C_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have root : Q.reverse.IsRoot a := by
    have := invertibleOfNonzero (inv_ne_zero a_ne)
    simpa using (Polynomial.eval₂_reverse_eq_zero_iff (.id K) a⁻¹ Q).2 (by simp [Q, value, field])
  have leading : Q.reverse.leadingCoeff = c := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero] <;> simp [Q, c_ne]
  have coeff (i) : IsIntegralOfGrowth (σ (s + 2)) (σ (s + 2)) t (Q.reverse.coeff i) := by
    rw [Polynomial.coeff_reverse]
    exact .of_mem_smallPolyValues (polynomial_coeff_mem_smallPolyValues Q_small _)
  rw [← leading]
  exact .mono (IntegrallyDominates.leadingCoeff_mul root coeff) (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
variable {k : Type} [Field k] [CharZero k] [Algebra k K]
theorem IsSmallFamily.isIntegral_adjoin_rat {Y : Set K} {a : K}
    (family : IsSmallFamily σ s (∅ : Set k) (insert a Y)) (inverse : a⁻¹ ∈ Y)
    (integral : IsIntegral (Algebra.adjoin k Y) a) : IsIntegral (Algebra.adjoin ℚ Y) a := by
  have le : σ s ≤ 𝒮 (σ s) := 𝒮.strictMono.le_apply
  have large := family.of_le (τ := 𝒮) ((σ.dim_le_size s).trans le) le le_rfl le_rfl
  have polynomial :=
    large.mem_smallPolyValues_smallPolyRoots_of_isIntegral absorbs_id inverse integral le_rfl
  refine (mem_integralClosure_iff ..).1 (smallPolyValues_subset_subring ?_ polynomial)
  rintro x (⟨c, hc, rfl⟩ | mem)
  · have algebraic : IsAlgebraic ℚ c :=
      isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (by simp) hc
    exact algebraic.isIntegral.algebraMap.tower_top
  · exact subset_integralOver (A := ℚ) mem
theorem IsSmallFamily.exists_isIntegralOfGrowth_natCast_mul {W : Set K} {a : K} {t : τ → K}
    (family : IsSmallFamily σ s (∅ : Set k) W) (subset : insert a (range t) ⊆ W)
    (integral : IsIntegral (Algebra.adjoin k (range t)) a) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ σ (s + 90) ∧ IsIntegralOfGrowth (σ (s + 90))
      (σ (s + 90)) t (N * a) := by
  let Y := insert a⁻¹ (range t)
  have members : insert a Y ⊆ W ∪ {a⁻¹} := by grind
  have larger : IsSmallFamily σ (s + 12) (∅ : Set k) (insert a Y) :=
    ((family.mono (s.le_add_right 2) le_rfl le_rfl).union_smallPolyRoots (finite_singleton _)
      (by (focus (with_reducible refine (Set.ncard_singleton _).trans_le ?_); exact GrowthScale.le_dim_of_le_add_two (by omega))) (singleton_subset_iff.2 (by (focus have := (subset (mem_insert ..)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply inv_mem_smallPolyRoots); refine mem_smallPolyRoots_of_mem ?_; simp [*]))))).mono
      le_rfl le_rfl members
  have over_rat : IsIntegral (Algebra.adjoin ℚ Y) a :=
    larger.isIntegral_adjoin_rat (mem_insert ..) <|
      integral.of_adjoin_of_forall_isIntegral fun _ mem ↦ subset_integralOver (.inr mem)
  have rational : IsSmallFamily σ (s + 12) (∅ : Set ℚ) (insert a Y) :=
    have ⟨finite, card, n, u, free, few, root⟩ := larger
    ⟨finite, card, n, u, free.restrictScalars (RingHom.injective _), few, by simpa using root⟩
  obtain ⟨n, pos, n_le, multiple⟩ := rational.exists_mul_mem_smallPolyValues le_self_add
    (rational.mem_smallPolyValues_of_isIntegral (mem_insert ..) over_rat)
  have growth : IsIntegralOfGrowth (σ (s + 90)) (σ (s + 90)) t (n * a) :=
    isIntegralOfGrowth_mul_of_mem_insert_inv
      (natCast_mem_smallPolyValues_of_le_two_pow (by (focus (with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) multiple
  exact ⟨n, pos, by (focus (with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega), growth⟩
theorem IsIntegralOfGrowth.natCast_mul_of_dvd {L : Type} [CommRing L] {t : τ → L} {a : L}
    {c n d e e' : ℕ} (h : IsIntegralOfGrowth e d t (c * a)) (dvd : c ∣ n)
    (le : n ≤ 2 ^ e') : IsIntegralOfGrowth (e' + e) d t (n * a) := by
  have cofactor_le : n / c ≤ 2 ^ e' := (n.div_le_self c).trans le
  simpa only [zero_add, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel dvd] using
    (IntegrallyDominates.natCast cofactor_le).mul h
end Size
end

-- Lib.Elimination.ComplexPoints.Siegel
section
open MvPolynomial Module Size
open Set (range mem_range_self)
variable {ι μ κ : Type} {σ : GrowthScale} {s D : ℕ}
variable [Fintype ι] {y : ι → ℂ} (hy : AlgebraicIndependent ℚ y)
include hy
theorem AlgebraicIndependent.exists_totalDegree_le_mul_eq_of_isBigO {P Q : MvPolynomial ι ℂ}
    (ne : Q ≠ 0) (growth : (fun τ : Gal(ℂ/ℚ) ↦ eval (τ ∘ y) P) =O[⊤]
      fun τ ↦ (1 + ‖τ ∘ y‖) ^ D * ‖eval (τ ∘ y) Q‖) :
    ∃ G, G.totalDegree ≤ D ∧ G * Q = P := by
  obtain ⟨K, le⟩ := Asymptotics.isBigO_top.1 growth
  have dense : DenseRange fun τ : Gal(ℂ/ℚ) ↦ τ ∘ y :=
    fun ξ ↦ (hy.specializesOver ξ).mem_closure_conjugates
  have everywhere : ∀ ξ, ‖eval ξ P‖ ≤ K * ‖(1 + ‖ξ‖) ^ D * ‖eval ξ Q‖‖ :=
    have := Q.continuous_eval
    isClosed_property dense (isClosed_le P.continuous_eval.norm (by fun_prop)) le
  obtain ⟨p, rfl⟩ := exists_universalCover ne
  have off := p.eval_discr_ne_zero
  let f (x) := eval (p x) P / eval (p x) p.discr
  have bound : f =O[⊤] fun x ↦ (1 + ‖p x‖) ^ D := Asymptotics.isBigO_top.2
    ⟨K, fun x ↦ by simpa [f, div_le_iff₀, off, mul_assoc] using everywhere (p x)⟩
  have holomorphic : p.Holomorphic f :=
    fun x ↦ (p.holomorphic_aeval P x).div (p.holomorphic_aeval _ x) (by simp [off])
  obtain ⟨G, degree, quotient : ∀ x, f x = eval (p x) G⟩ :=
    p.exists_eq_eval holomorphic bound (by simp [f])
  refine ⟨G, degree, MvPolynomial.funext fun ξ ↦ ?_⟩
  obtain zero | ne := eq_or_ne (eval ξ p.discr) 0
  · simpa [zero, eq_comm] using everywhere ξ
  · obtain ⟨x, rfl⟩ := p.range_eq.ge ne
    simp [← quotient, f, off]
theorem AlgebraicIndependent.exists_small_int_relation [Fintype μ] [Fintype κ] {c : μ → κ → ℂ}
    {α β : MvPolynomial ι ℤ} (hα : α ≠ 0) (hβ : aeval y β ≠ 0)
    (growth : ∀ m j,
      (fun τ : Gal(ℂ/ℚ) ↦ τ (aeval y α * c m j)) =O[⊤] fun τ ↦ (1 + ‖τ ∘ y‖) ^ D)
    (size : ∀ m j, aeval y β * c m j ∈ smallPolyValues (σ s) (range y))
    (card_le : Fintype.card μ ≤ σ s)
    (count : Fintype.card κ * (D + 1) ^ Fintype.card ι < Fintype.card μ) :
    ∃ z : μ → ℤ, z ≠ 0 ∧ (∀ j, ∑ m, z m * c m j = 0) ∧ ∀ m, (z m).natAbs ≤ 2 ^ σ (s + 2) := by
  choose F bounded hF using fun m j ↦ mem_smallPolyValues_range.1 (size m j)
  let i := MvPolynomial.map (σ := ι) (algebraMap ℤ ℂ)
  have value (τ : Gal(ℂ/ℚ)) (P) : eval (τ ∘ y) (i P) = τ (aeval y P) :=
    (aeval_map_algebraMap ℂ ..).trans ((τ : ℂ →+* ℂ).map_aeval ..).symm
  have i_ne {P} : i P ≠ 0 ↔ P ≠ 0 := map_ne_zero_iff i (map_injective _ Int.cast_injective)
  have quotient (m j) : ∃ G, G.totalDegree ≤ D ∧ G * i β = i α * i (F m j) := by
    refine hy.exists_totalDegree_le_mul_eq_of_isBigO (i_ne.2 (ne_zero_of_map hβ)) ?_
    simpa [value, hF, mul_assoc, mul_comm (aeval y β)] using
      (growth m j).mul (Asymptotics.isBigO_refl (· (aeval y β)) ⊤).norm_right
  choose G degree hG using quotient
  lift G to μ → κ → restrictTotalDegree ι ℂ D using by simpa [mem_restrictTotalDegree]
  have dimension : finrank ℂ (κ → restrictTotalDegree ι ℂ D) ≤
      Fintype.card κ * (D + 1) ^ Fintype.card ι := by
    simpa [finrank_pi_fintype] using Nat.mul_le_mul_left _ (finrank_restrictTotalDegree_le ..)
  have dependent : ¬ LinearIndependent ℂ G :=
    fun h ↦ count.not_ge (h.fintype_card_le_finrank.trans dimension)
  obtain ⟨x, low : ∑ m, x m • G m = 0, m₀, x_ne : x m₀ ≠ 0⟩ :=
    Fintype.not_linearIndependent_iff.1 dependent
  let v (m j) := i (F m j)
  have relation : ∑ m, x m • v m = 0 := funext fun j ↦ by
    refine (mul_eq_zero_iff_left (i_ne.2 hα)).1 ?_
    calc i α * (∑ m, x m • v m) j = (∑ m, x m • G m) j * i β := by
          simp [v, Finset.sum_mul, Finset.mul_sum, hG]
      _ = 0 := by rw [low, Pi.zero_apply, Submodule.coe_zero, zero_mul]
  let monomials := Pi.basis fun _ : κ ↦ basisMonomials ι ℂ
  have small (m q) : monomials.repr (v m) q ∈ smallPolyValues (σ s) ∅ :=
    intCast_mem_smallPolyValues ((bounded m q.1).natAbs_coeff_le q.2)
  have cramer : HasSmallLinearRelations (σ s) (smallPolyValues (σ (s + 2)) ∅)
      {w | ∀ q, monomials.repr w q ∈ smallPolyValues (σ s) ∅} :=
    hasSmallLinearRelations_repr monomials le_rfl (σ.two_mul_sq_le s)
  obtain ⟨x', x'_ne : x' m₀ ≠ 0, x'_small, kills : ∑ m, x' m • v m = 0⟩ :=
    cramer.exists_apply_ne_zero card_le small relation m₀ x_ne
  choose z z_le (z_eq : ∀ m, z m = x' m) using fun m ↦ mem_smallPolyValues_empty.1 (x'_small m)
  refine ⟨z, fun zero ↦ x'_ne (by simp [← z_eq, zero]),
    fun j ↦ (mul_eq_zero_iff_left hβ).1 ?_, z_le⟩
  calc aeval y β * ∑ m, z m * c m j = ∑ m, z m * aeval y (F m j) := by
        simp [hF, Finset.mul_sum, mul_left_comm]
    _ = 0 := by simpa [v, i, z_eq] using! congr(aeval y ($kills j))
end

-- Lib.Chevalley.Group.Conjugacy
section
open Matrix
section
namespace ChevalleyLattice
end ChevalleyLattice
open ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {k : Type} [Field k] {ν : Fin H.rank → ℤ}
    {g : GL (Fin n) k}
theorem ChevalleyLattice.exists_eq_coweight [CharZero k] {t : Fin n → k} {S} (ht : t ∈ H.weightSpace k {0})
    (graded : H.IsGradingElement t S) : ∃ ν, t = H.coweight k ν := by
  have eigen (a) : ⁅t, Pi.single (H.simpleRoot a) 1⁆ =
      t (H.ω a) • Pi.single (H.simpleRoot a) 1 := by
    simp [ad_eq_diagonal ht, dotProduct, Pi.single_apply a, ← Pi.single_smul,
      diagonal_mulVec_single, -mulVec_single, ← ad_mulVec]
  choose ν hν using fun a ↦ graded.exists_eq_intCast (by simp) (eigen a)
  exact ⟨ν, eq_of_apply_ω_eq ht (coweight_mem_weightSpace_zero ν) (by simpa)⟩
theorem ChevalleyLattice.IsRegular.exists_add_eq_coweight [CharZero k] {η} (regular : H.IsRegular η)
    {h : Fin n → k} {S} (graded : H.IsGradingElement h S)
    (nonneg : H.coweight k η ∈ H.degreeGE h 0) :
    ∃ m ∈ H.degreeGE h 1, ∃ ν, h + m = H.coweight k ν := by
  have stable (v) (hv : v ∈ H.degreeGE h 1) : ⁅H.coweight k η, v⁆ ∈ H.degreeGE h 1 :=
    H.lie_mem_degrees nonneg hv
  have bracket : ⁅H.coweight k η, h⁆ ∈ H.degreeGE h 1 :=
    Submodule.lie_mem_comm.1 (H.lie_mem_degreeGE_one nonneg)
  obtain ⟨m, hm, toral⟩ := exists_add_mem_cartan (by simpa) stable bracket
  exact ⟨m, hm, exists_eq_coweight toral (graded.add hm)⟩
theorem ChevalleyLattice.exists_mulVec_coweight_eq [CharZero k] {h : Fin n → k} {S}
    (graded : H.IsGradingElement h S) :
    ∃ g ∈ H.elementaryGroup (R := k) ⊤, ∃ ν, g.1 *ᵥ H.coweight k ν = h := by
  have hk : H.IsLargeCharacteristic k := H.isLargeCharacteristic_of_charZero
  obtain ⟨y, orthogonal, hy⟩ := hk.exists_orthogonal_of_isNilpotent isRegular_one
    fun _ ↦ graded.isNilpotent_ad_of_mem_degreeGE_one
  have mem : y ∈ H.degreeGE h 0 := (graded.killingPerp_degrees H.isKilling).le orthogonal
  obtain ⟨u, hu, conj⟩ := hk.exists_mulVec_coweight_one_eq hy
  rw [add_sub_cancel] at conj
  have aut : u⁻¹ ∈ H.autGroup k := H.elementaryGroup_le_autGroup (inv_mem hu)
  have nonneg : H.coweight k 1 ∈ H.degreeGE (u⁻¹.1 *ᵥ h) 0 := by
    simpa [← conj, -coe_units_inv] using aut.mulVec_mem_degrees mem
  replace graded := graded.map aut
  obtain ⟨m, hm, ν, toral : u⁻¹.1 *ᵥ h + m = H.coweight k ν⟩ :=
    isRegular_one.exists_add_eq_coweight graded nonneg
  obtain ⟨v, hv, eq : v.1 *ᵥ u⁻¹.1 *ᵥ h = _⟩ := graded.exists_mulVec_eq_add hm
  refine ⟨u * v⁻¹,
    mul_mem (H.elementaryGroup_mono le_top hu) (inv_mem (H.elementaryGroup_mono le_top hv)), ν, ?_⟩
  simp [← toral, ← eq, mul_assoc, -coe_units_inv]
theorem ChevalleyLattice.exists_coweight_kerAd_eq [CharZero k] [IsAlgClosed k] {x : Fin n → k}
    (hx : x ∈ H.weightSpace k {0}) : ∃ ν, H.IsBoundedGrading (8 ^ n) (H.coweight k ν) ∧
      Algebra.adjoin k {H.ad k (H.coweight k ν)} = Algebra.adjoin k {H.ad k x} ∧
        H.kerAd (H.coweight k ν) = H.kerAd x := by
  have diagonal : (H.ad k x).IsDiagonalizable := by
    simpa [conjDiagonal_apply, (isDiag_ad hx).diagonal_diag] using
      isDiagonalizable_conjDiagonal 1 (H.ad k x).diag
  obtain ⟨h, graded, adjoin_eq, kernel⟩ := H.isKilling.exists_isBoundedGrading diagonal.isSemisimple
  have commute : ⁅h, H.coweight k 1⁆ = 0 :=
    kernel.ge (lie_eq_zero_of_mem_cartan hx (coweight_mem_weightSpace_zero 1))
  have toral : h ∈ H.weightSpace k {0} := mem_weightSpace_zero_of_lie_eq_zero
    (by simpa [IsRegular] using isRegular_one) (lie_eq_zero_comm.1 commute)
  obtain ⟨ν, rfl⟩ := exists_eq_coweight toral graded
  exact ⟨ν, graded, adjoin_eq, kernel⟩
theorem ChevalleyLattice.exists_lie_mulVec_eq_zero_of_isSemisimple [CharZero k] [IsAlgClosed k] {y : Fin n → k}
    (semisimple : Module.End.IsSemisimple (H.ad k y).mulVecLin) :
    ∃ g ∈ H.elementaryGroup (R := k) ⊤, ∀ t ∈ H.weightSpace k {0}, ⁅y, g.1 *ᵥ t⁆ = 0 := by
  obtain ⟨h, graded, -, kernel : H.kerAd h = H.kerAd y⟩ :=
    H.isKilling.exists_isBoundedGrading semisimple
  obtain ⟨g, hg, ν, rfl : g.1 *ᵥ H.coweight k ν = h⟩ := exists_mulVec_coweight_eq graded
  refine ⟨g, hg, fun t ht ↦ kernel.le (?_ : ⁅g.1 *ᵥ H.coweight k ν, g.1 *ᵥ t⁆ = 0)⟩
  rw [← (H.elementaryGroup_le_autGroup hg).mulVec_lie,
    lie_eq_zero_of_mem_cartan (coweight_mem_weightSpace_zero ν) ht, mulVec_zero]
theorem ChevalleyLattice.cocharacter_pow_mem_elementaryGroup [CharZero k] (ν : Fin H.rank → ℤ) (v : kˣ) :
    H.cocharacter ν (v ^ (9 * n).factorial) ∈ H.elementaryGroup ⊤ := by
  set G : Subgroup (GL (Fin n) k) := H.elementaryGroup ⊤
  let A : AddSubgroup (Fin H.rank → ℤ) := G.toAddSubgroup.comap
    (.mk' (fun η ↦ .ofMul (H.cocharacter η v)) fun η η' ↦ cocharacter_add η η' v)
  have commutator (i) : ν - H.reflection i ν ∈ A := by
    change H.cocharacter _ v ∈ G
    obtain ⟨s, hs, induces⟩ := (H.isLargeCharacteristic_of_charZero
      (R := k)).exists_induces_weylGroup (H.reflection i)
    have conj : H.cocharacter ν v * s * (H.cocharacter ν v)⁻¹ ∈ G :=
      H.conj_mem_elementaryGroup (cocharacter_mem_torus v).1 (fun _ _ ↦ trivial) hs
    rw [sub_eq_add_neg, cocharacter_add, cocharacter_neg,
      ← mul_inv_eq_of_eq_mul (induces.mul_cocharacter v)]
    simpa [mul_assoc] using G.mul_mem conj (inv_mem hs)
  obtain ⟨r, -, eq⟩ := H.exists_nsmul_eq_sum_coroot le_rfl
  rw [← zpow_natCast, ← cocharacter_smul, natCast_zsmul, eq]
  change ∑ i, _ ∈ A
  refine sum_mem fun i _ ↦ ?_
  simpa only [reflection_apply, sub_sub_cancel, smul_smul, mul_comm] using
    zsmul_mem (commutator i) (r i)
theorem IsAlgClosed.exists_units_pow_eq [IsAlgClosed k] (u : kˣ) {N : ℕ} (pos : 0 < N) :
    ∃ r : kˣ, r ^ N = u :=
  have ⟨_, root⟩ := IsAlgClosed.exists_pow_nat_eq u.1 pos
  ⟨.ofPow _ _ pos.ne' root, Units.ext root⟩
variable (H) in
theorem ChevalleyLattice.torus_le_elementaryGroup [CharZero k] [IsAlgClosed k] :
    H.torus k ≤ H.elementaryGroup ⊤ := by
  intro t ht
  obtain ⟨u, rfl⟩ := H.isLargeCharacteristic_of_charZero.mem_torus_iff.1 ht
  refine ((H.elementaryGroup ⊤).comap H.torusPoint).pi_mem_of_mulSingle_mem u fun a ↦ ?_
  suffices H.cocharacter (Pi.single a 1) (u a) ∈ H.elementaryGroup ⊤ by
    simpa [cocharacter, MonoidHom.pi, Pi.single_apply, ← Pi.mulSingle_apply]
  obtain ⟨v, power : v ^ (9 * n).factorial = u a⟩ :=
    IsAlgClosed.exists_units_pow_eq (u a) (9 * n).factorial_pos
  exact power ▸ cocharacter_pow_mem_elementaryGroup _ v
end
end

-- Lib.Lie.Subalgebra.Retract
section
open Matrix Submodule
namespace LieLattice
variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {K : Type} [Field K]
  {U : Submodule K (Fin n → K)} {π : Matrix (Fin m) (Fin n) K} {φ : Matrix (Fin n) (Fin m) K}
structure IsRetract (L : LieLattice n) (U : Submodule K (Fin n → K)) (L' : LieLattice m)
    (π : Matrix (Fin m) (Fin n) K) (φ : Matrix (Fin n) (Fin m) K) :
    Prop extends L.IsSemisimpleSubalgebra U where
  isHom : L'.IsHom L φ
  mul_eq_one : π * φ = 1
  mul_eq_proj : φ * π = L.proj U
namespace IsRetract
theorem map {U : Submodule ℚ (Fin n → ℚ)} {π φ} (h : L.IsRetract U L' π φ) (K : Type) [Field K]
    [CharZero K] : L.IsRetract (U.piBaseChange K) L' (π.map (↑)) (φ.map (↑)) where
  toIsSemisimpleSubalgebra := h.piBaseChange
  isHom := h.isHom.map (Rat.castHom K)
  mul_eq_one := by simp [← map_mul_ratCast, h.mul_eq_one]
  mul_eq_proj := by rw [← map_mul_ratCast, h.mul_eq_proj, ← map_proj]; rfl
variable (h : L.IsRetract U L' π φ) {x : Fin n → K}
include h
theorem mulVec_mulVec_eq (z : Fin m → K) : π *ᵥ φ *ᵥ z = z := by
  rw [mulVec_mulVec, h.mul_eq_one, one_mulVec]
theorem proj_mulVec (x : Fin n → K) : L.proj U *ᵥ x = φ *ᵥ π *ᵥ x := by
  rw [mulVec_mulVec, h.mul_eq_proj]
theorem mulVec_mem (z : Fin m → K) : φ *ᵥ z ∈ U := by
  simpa only [h.proj_mulVec, h.mulVec_mulVec_eq] using
    (orthogonalProj_mem _ : L.proj U *ᵥ φ *ᵥ z ∈ U)
theorem range_eq : φ.mulVecLin.range = U :=
  le_antisymm (Set.forall_mem_range.2 h.mulVec_mem) fun x hx ↦
    ⟨π *ᵥ x, (h.proj_mulVec x).symm.trans (h.nondegenerate.orthogonalProj_eq_self_iff.2 hx)⟩
theorem mulVec_eq_zero (central : x ∈ U.centralizer) : π *ᵥ x = 0 := by
  rw [← h.mulVec_mulVec_eq (π *ᵥ x), ← h.proj_mulVec, h.proj_eq_zero central, mulVec_zero]
theorem lie_mulVec (hx : x ∈ U.normalizer) (z : Fin m → K) : ⁅x, φ *ᵥ z⁆ = φ *ᵥ ⁅π *ᵥ x, z⁆ := by
  rw [lie_eq_of_sub_mem_centralizer (h.sub_proj_mem_centralizer hx) (h.mulVec_mem z),
    h.proj_mulVec, h.isHom.mulVec_lie]
theorem mulVec_lie (hx : x ∈ U.normalizer) (z : Fin n → K) : π *ᵥ ⁅x, z⁆ = ⁅π *ᵥ x, π *ᵥ z⁆ := by
  simpa only [h.proj_mulVec, ← h.isHom.mulVec_lie, h.mulVec_mulVec_eq] using
    congrArg π.mulVec (h.proj_mulVec_lie hx z)
theorem isDirectFactor (ideal : U.IsIdeal) : L.IsDirectFactor L' π φ where
  isHom := isHom_iff_mulVec.2 fun x ↦ h.mulVec_lie (ideal.mem_normalizer x)
  mul_eq_one := h.mul_eq_one
  mem_centroid := h.mul_eq_proj ▸ proj_mem_centroid ideal
end IsRetract
end LieLattice
end

-- Lib.Lie.Subalgebra.Generated
section
section
namespace Submodule
end Submodule
open Submodule
variable {R 𝔤 : Type} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] {U V W : Submodule R 𝔤} {a : 𝔤}
variable (U V) in
def Submodule.adLieSpan : Submodule R 𝔤 := sInf {K | K.IsSubalgebra ∧ U ≤ K.normalizer ∧ V ≤ K}
theorem Submodule.isSubalgebra_adLieSpan : (U.adLieSpan V).IsSubalgebra := isSubalgebra_sInf fun _ ↦ And.left
theorem Submodule.le_normalizer_adLieSpan : U ≤ (U.adLieSpan V).normalizer :=
  fun _ hb x hx ↦ mem_sInf.2 fun K hK@⟨_, normal, _⟩ ↦ normal hb x (mem_sInf.1 hx K hK)
theorem Submodule.le_adLieSpan : V ≤ U.adLieSpan V := le_sInf fun _ ⟨_, _, le⟩ ↦ le
theorem Submodule.mem_adLieSpan : a ∈ U.adLieSpan (R ∙ a) := le_adLieSpan (mem_span_singleton_self a)
theorem Submodule.adLieSpan_le (hW : W.IsSubalgebra) (normal : U ≤ W.normalizer) (le : V ≤ W) :
    U.adLieSpan V ≤ W := sInf_le ⟨hW, normal, le⟩
theorem GaloisConnection.l_adLieSpan {S 𝔥 : Type} [CommRing S] [LieRing 𝔥] [LieAlgebra S 𝔥]
    {l : Submodule R 𝔤 → Submodule S 𝔥} {u} (gc : GaloisConnection l u)
    (lie : ∀ A B, ⁅l A, l B⁆ = l ⁅A, B⁆) :
    l (U.adLieSpan V) = (l U).adLieSpan (l V) := by
  have image {A B} (normal : A ≤ B.normalizer) : l A ≤ (l B).normalizer :=
    le_transporter.2 ((lie A B).trans_le (gc.monotone_l (le_transporter.1 normal)))
  have preimage {A W} (normal : l A ≤ W.normalizer) : A ≤ (u W).normalizer :=
    le_transporter.2 <| gc.le_u <|
      calc l ⁅A, u W⁆ = ⁅l A, l (u W)⁆ := (lie ..).symm
        _ ≤ ⁅l A, W⁆ := lie_mono le_rfl (gc.l_u_le W)
        _ ≤ W := le_transporter.1 normal
  refine le_antisymm (gc.l_le ?_) (adLieSpan_le (image isSubalgebra_adLieSpan)
    (image le_normalizer_adLieSpan) (gc.monotone_l le_adLieSpan))
  exact adLieSpan_le (preimage ((gc.l_u_le _).trans isSubalgebra_adLieSpan))
    (preimage le_normalizer_adLieSpan) (gc.le_u le_adLieSpan)
theorem Submodule.IsSubalgebra.adLieSpan_le (hU : U.IsSubalgebra) (ha : a ∈ U) (normal : U ≤ W.normalizer)
    (mem : a ∈ W) : U.adLieSpan (R ∙ a) ≤ W :=
  have ideal : (U ⊓ W).IsIdeal U := hU.isIdeal_inf normal
  (Submodule.adLieSpan_le ideal.isSubalgebra ideal.normalizes
    ((span_singleton_le_iff_mem ..).2 ⟨ha, mem⟩)).trans inf_le_right
theorem Submodule.IsSubalgebra.isIdeal_adLieSpan (hU : U.IsSubalgebra) (ha : a ∈ U) :
    (U.adLieSpan (R ∙ a)).IsIdeal U :=
  ⟨hU.adLieSpan_le ha hU ha, le_normalizer_adLieSpan⟩
theorem Submodule.le_centralizer_adLieSpan (normal : U ≤ W.normalizer) (mem : a ∈ W.centralizer) :
    W ≤ (U.adLieSpan (R ∙ a)).centralizer :=
  le_transporter_comm.1 <| adLieSpan_le isSubalgebra_centralizer
    (normal.trans normalizer_le_normalizer_centralizer) ((span_singleton_le_iff_mem ..).2 mem)
end
namespace LieLattice
open Matrix Submodule
variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {K : Type} [Field K]
  {U V : Submodule K (Fin n → K)} {a : Fin n → K}
theorem IsHom.map_adLieSpan {φ} (hom : L.IsHom L' φ) : (U.adLieSpan V).map φ.mulVecLin =
    (U.map φ.mulVecLin).adLieSpan (V.map φ.mulVecLin) :=
  (gc_map_comap _).l_adLieSpan hom.bracket_map
theorem piBaseChange_adLieSpan (K' : Type) [Field K'] [Algebra K K'] :
    (U.adLieSpan V).piBaseChange K' = (U.piBaseChange K').adLieSpan (V.piBaseChange K') :=
  gc_piBaseChange.l_adLieSpan (L.bracket_piBaseChange K')
theorem adLieSpan_mulVec (hU : U.IsSubalgebra) {g} (hg : g ∈ L.elementaryGroup U) :
    U.adLieSpan (K ∙ g.1 *ᵥ a) = U.adLieSpan (K ∙ a) := by
  rw [← map_eq_of_mem_elementaryGroup hg (le_normalizer_adLieSpan (V := K ∙ a)),
    (elementaryGroup_le_autGroup hg).map_adLieSpan, map_eq_of_mem_elementaryGroup hg hU, map_span,
    Set.image_singleton, mulVecLin_apply]
end LieLattice
end

-- Lib.Lie.Lattice.BaseChange
section
open Matrix Module NumberField
noncomputable section
variable {n f : ℕ}
@[simp] theorem Fin.divNat_finProdFinEquiv (z : Fin n × Fin f) : (finProdFinEquiv z).divNat = z.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply z)
@[simp] theorem Fin.modNat_finProdFinEquiv (z : Fin n × Fin f) : (finProdFinEquiv z).modNat = z.2 :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply z)
namespace Module.Basis
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (b : Basis (Fin f) R A)
variable (n) in
def piFin : Basis (Fin (n * f)) R (Fin n → A) :=
  (b.smulTower' (Pi.basisFun A (Fin n))).reindex finProdFinEquiv
theorem piFin_apply (p i) : b.piFin n p i = if i = p.divNat then b p.modNat else 0 := by
  simp [piFin, smulTower'_apply, Pi.single_apply]
theorem piFin_repr (x p) : (b.piFin n).repr x p = b.repr (x p.divNat) p.modNat := by
  simp [piFin, smulTower'_repr]
theorem mulVec_repr {ι : Type} [Fintype ι] (B : Basis ι ℤ (Fin n → A)) (x : Fin n → A) :
    (of B)ᵀ *ᵥ (↑) ∘ B.repr x = x :=
  calc _ = ∑ p, B.repr x p • B p := funext fun i ↦ by simp [mulVec, dotProduct, mul_comm, -sum_repr]
    _ = x := B.sum_repr x
end Module.Basis
namespace LieLattice
variable (L : LieLattice n) {A : Type} [CommRing A] (b : Basis (Fin f) ℤ A)
abbrev baseChange : LieLattice (n * f) :=
  let B := b.piFin n
  ofLinearIndependent B.linearIndependent fun p r ↦ (B.sum_repr ⁅B p, B r⁆).symm
theorem isHom_baseChange : (L.baseChange b).IsHom L (of (b.piFin n))ᵀ :=
  let B := b.piFin n
  isHom_iff_forall_col.2 fun p ↦ ext_col fun r ↦ B.mulVec_repr ⁅B p, B r⁆
theorem c_baseChange (p q r) : (L.baseChange b).c p q r =
    L.c p.divNat q.divNat r.divNat * b.repr (b p.modNat * b r.modNat) q.modNat := by
  let B := b.piFin n
  have bracket : ⁅B p, B r⁆ q.divNat =
      L.c p.divNat q.divNat r.divNat • (b p.modNat * b r.modNat) := by
    simp [B, lie_apply, Basis.piFin_apply, mul_left_comm, mul_assoc]
  change B.repr ⁅B p, B r⁆ q = _
  rw [Basis.piFin_repr, bracket, map_smul, Finsupp.smul_apply, smul_eq_mul]
variable {L} in
theorem IsAutomorphism.of_map {R S : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing S]
    {g : Matrix (Fin n) (Fin n) R} (hL : L.IsKilling) {f : R →+* S}
    (injective : Function.Injective f)
    (hg : L.IsAutomorphism (g.map f)) : L.IsAutomorphism g := by
  have isometry : gᵀ * L.killing R * g = L.killing R := Matrix.map_injective injective <| by
    simpa only [Matrix.map_mul, transpose_map, map_killing] using
      hg.isHom.transpose_mul_killing_mul hg.isUnit
  exact ⟨isUnit_of_transpose_mul_mul_eq ((isKilling_iff_det_ne_zero R).1 hL) isometry,
    hg.isHom.of_map injective⟩
end LieLattice
end
end
