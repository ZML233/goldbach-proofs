import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleOrbitChar
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBBerlekamp

/- SliceIntPolynomial -/
section
/-!
Interpolation through a Frobenius stable family of prescribed values. The nodal
polynomial parametrizes the affine subspace over the fixed field, including
the case of a unique solution.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Slice

open Finset TgfqtShortProof.Toric Descent
open scoped Classical Polynomial

open Polynomial

abbrev B := Bar 2
abbrev V (m : ℕ) := Fin m → B
abbrev E (d m : ℕ) := Fin m → Ext 2 d 1
abbrev fr (d : ℕ) := iterateFrobenius B 2 d

variable {d m D : ℕ} {S : Type} [Fintype S]

def vals (x : E d m) : V m := fun i ↦ (x i).val

def ev (x : V m) (z : B) : B := (∑ i : Fin m, x i * z ^ (i : ℕ))

def poly (x : V m) : B[X] := ((degreeLTEquiv B m).symm x : B[X])

lemma eval_poly (x : V m) (z : B) : (poly x).eval z = ev x z := by
  rw [poly, eval_eq_sum_degreeLTEquiv ((degreeLTEquiv B m).symm x).2,
    LinearEquiv.apply_symm_apply]
  rfl

lemma deg_poly (x : V m) : (poly x).degree < (m : WithBot ℕ) :=
  mem_degreeLT.mp ((degreeLTEquiv B m).symm x).2

lemma poly_injective : Function.Injective (fun x : E d m ↦ poly (vals x)) := by
  intro x y h
  have hev : vals x = vals y := (degreeLTEquiv B m).symm.injective (Subtype.ext h)
  exact funext fun i ↦ Subtype.ext (congrFun hev i)

lemma poly_of_degree {p : B[X]} (hp : p.degree < (m : WithBot ℕ)) : ∃ x : V m, poly x = p := by
  let q : degreeLT B m := ⟨p, mem_degreeLT.mpr hp⟩
  refine ⟨degreeLTEquiv B m q, ?_⟩
  rw [poly, LinearEquiv.symm_apply_apply]

lemma poly_fixed [NeZero d] (x : E d m) : (poly (vals x)).map (fr d) = poly (vals x) := by
  change (∑ i : Fin m, monomial (i : ℕ) ((x i).val)).map (fr d) =
    ∑ i : Fin m, monomial (i : ℕ) ((x i).val)
  rw [Polynomial.map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_monomial]
  exact congrArg (monomial (i : ℕ)) ((fixed_std (NeZero.pos d)).mp (x i).property)

lemma poly_of_fixed [NeZero d] {p : B[X]} (hp : p.degree < (m : WithBot ℕ))
    (hf : p.map (fr d) = p) : ∃ x : E d m, poly (vals x) = p := by
  obtain ⟨u, hu⟩ := poly_of_degree hp
  have hcoeff (i : Fin m) : p.coeff (i : ℕ) = u i := by
    rw [← hu]
    exact congrFun ((degreeLTEquiv B m).apply_symm_apply u) i
  have hm (i : Fin m) : u i ∈ Dwork.FqSubfield 2 d 1 := by
    apply (fixed_std (NeZero.pos d)).mpr
    have hc := congrArg (fun p : B[X] ↦ p.coeff (i : ℕ)) hf
    rw [coeff_map, hcoeff] at hc
    exact hc
  exact ⟨fun i ↦ ⟨u i, hm i⟩, hu⟩

lemma fixed_eval {p : B[X]} (hf : p.map (fr d) = p) (z : B) :
    p.eval (z ^ (2 ^ d)) = (p.eval z) ^ (2 ^ d) := by
  have h := eval₂_at_apply (p := p) (fr d) z
  rw [eval₂_eq_eval_map, hf] at h
  exact h

lemma ev_fixed [NeZero d] (x : E d m) (z : B) :
    ev (vals x) (z ^ (2 ^ d)) = (ev (vals x) z) ^ (2 ^ d) := by
  rw [← eval_poly, ← eval_poly]
  exact fixed_eval (poly_fixed x) z

def nodal (α : S → B) : B[X] := ∏ j : S, (X - C (α j))
def wt (α : S → B) (z : B) : B := (nodal α).eval z

lemma wt_zero (α : S → B) (k : S) : wt α (α k) = 0 := by
  rw [wt, nodal, Polynomial.eval_prod]
  exact prod_eq_zero (mem_univ k) (by simp)

lemma wt_ne (α : S → B) {z : B} (hz : ∀ k, z ≠ α k) : wt α z ≠ 0 := by
  rw [wt, nodal, Polynomial.eval_prod]
  refine prod_ne_zero_iff.mpr (fun i _ ↦ ?_)
  simpa only [eval_sub, eval_X, eval_C] using sub_ne_zero.mpr (hz i)

lemma nodal_ne (α : S → B) : nodal α ≠ 0 := (monic_prod_X_sub_C α univ).ne_zero

lemma nodal_deg (α : S → B) : (nodal α).natDegree = Fintype.card S := by
  rw [nodal, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

lemma nodal_fixed {α : S → B} (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) : (nodal α).map (fr d) = nodal α := by
  rw [nodal, Polynomial.map_prod]
  refine Fintype.prod_equiv τ _ _ (fun i ↦ ?_)
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hα]
  rfl

lemma product_degree (α : S → B) (hm : Fintype.card S + m = D) {p : B[X]}
    (hp : p.degree < (m : WithBot ℕ)) : (nodal α * p).degree < (D : WithBot ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  rw [degree_eq_natDegree h0, Nat.cast_lt] at hp
  rw [degree_eq_natDegree (mul_ne_zero (nodal_ne α) h0), Nat.cast_lt,
    natDegree_mul (nodal_ne α) h0, nodal_deg]
  omega

lemma divide_degree {α : S → B} (hm : Fintype.card S + m = D) {p : B[X]}
    (hp : (nodal α * p).degree < (D : WithBot ℕ)) : p.degree < (m : WithBot ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  rw [degree_eq_natDegree (mul_ne_zero (nodal_ne α) h0), Nat.cast_lt,
    natDegree_mul (nodal_ne α) h0, nodal_deg] at hp
  rw [degree_eq_natDegree h0, Nat.cast_lt]
  omega

lemma extend_degree (α : S → B) (hm : Fintype.card S + m = D) (x₀ : V D) (y : V m) :
    (poly x₀ + nodal α * poly y).degree < (D : WithBot ℕ) :=
  (degree_add_le ..).trans_lt (max_lt (deg_poly _) (product_degree α hm (deg_poly y)))

/-- Extend the affine parametrization to arbitrary coefficients over the closure. -/
lemma extend_ev (α : S → B) (hm : Fintype.card S + m = D) (x₀ : V D) (y : V m) :
    ∃ x : V D, ∀ z : B, ev x z = ev x₀ z + wt α z * ev y z := by
  obtain ⟨x, hx⟩ := poly_of_degree (extend_degree α hm x₀ y)
  refine ⟨x, fun z ↦ ?_⟩
  rw [← eval_poly, hx, eval_add, eval_mul, eval_poly, eval_poly, wt]

lemma fixed_extension [NeZero d] {α : S → B} (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) (hinj : Function.Injective α)
    (hm : Fintype.card S + m = D) (x₀ : E d D) :
    ∃ e : E d m → E d D, Function.Injective e ∧
      (∀ y z, ev (vals (e y)) z = ev (vals x₀) z + wt α z * ev (vals y) z) ∧
      ∀ x : E d D, (∀ j, ev (vals x) (α j) = ev (vals x₀) (α j)) → ∃ y, e y = x := by
  have hfixed := nodal_fixed τ hα
  have ex (y : E d m) : ∃ x : E d D, poly (vals x) =
      poly (vals x₀) + nodal α * poly (vals y) := by
    apply poly_of_fixed (extend_degree α hm (vals x₀) (vals y))
    rw [Polynomial.map_add, Polynomial.map_mul, poly_fixed, hfixed, poly_fixed]
  choose e he using ex
  refine ⟨e, ?_, ?_, ?_⟩
  · intro y z hy
    have h := congrArg (fun x ↦ poly (vals x)) hy
    rw [he, he] at h
    exact poly_injective (mul_left_cancel₀ (nodal_ne α) (add_left_cancel h))
  · intro y z
    rw [← eval_poly, he, eval_add, eval_mul, eval_poly, eval_poly, wt]
  · intro x hx
    have hd : nodal α ∣ poly (vals x) - poly (vals x₀) := by
      refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj) (fun j ↦ ?_)
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_poly, eval_poly, hx, sub_self]
    obtain ⟨p, hp⟩ := hd
    have hdeg : (nodal α * p).degree < (D : WithBot ℕ) := by
      rw [← hp]
      exact (degree_sub_le ..).trans_lt (max_lt (deg_poly _) (deg_poly _))
    have hpf : p.map (fr d) = p := by
      have h := congrArg (fun p : B[X] ↦ p.map (fr d)) hp
      rw [Polynomial.map_sub, poly_fixed, poly_fixed, Polynomial.map_mul, hfixed, hp] at h
      exact mul_left_cancel₀ (nodal_ne α) h.symm
    obtain ⟨y, hy⟩ := poly_of_fixed (divide_degree hm hdeg) hpf
    refine ⟨y, poly_injective ?_⟩
    change poly (vals (e y)) = poly (vals x)
    rw [he, hy, ← hp]
    abel

end ChowlaAndTwinPrimeOverFqT.Pole.Slice
end
end

/- SliceIntGeometry -/
section
/-!
When a pole lies above a prescribed base point its value is constant.
At the other base points dividing by the nodal polynomial gives an
arrangement in fewer variables with the same separation properties.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Slice

open Finset TgfqtShortProof.Toric Descent
open scoped Classical Polynomial


variable {d D m : ℕ} {J S : Type} [Fintype J] [Fintype S]

abbrev Live (β : J → B) (α : S → B) := {j : J // wt α (β j) ≠ 0}
abbrev Static (β : J → B) (α : S → B) := {j : J // ¬wt α (β j) ≠ 0}

def base (β : J → B) (α : S → B) (j : Live β α) := β j.val

def offset (β u : J → B) (α : S → B) (x₀ : V D) (j : Live β α) :=
  (ev x₀ (β j.val) + u j.val) / wt α (β j.val)

def residue (β γ : J → B) (α : S → B) (j : Live β α) :=
  γ j.val / wt α (β j.val)

def hits (β u : J → B) (x : V D) :=
  (univ.filter (fun j ↦ ev x (β j) + u j = 0)).image β

variable {β u γ : J → B} {α t : S → B} {x₀ : V D}

lemma wt_zero_exists {z : B} (h : ¬wt α z ≠ 0) : ∃ k, z = α k := by
  by_contra! hn
  exact h (wt_ne α hn)

omit [Fintype J] in
lemma static_ne (pair : ∀ j k, (β j, u j) ≠ (α k, t k))
    (sol : ∀ k, ev x₀ (α k) + t k = 0) (j : Static β α) :
    ev x₀ (β j.val) + u j.val ≠ 0 := by
  obtain ⟨k, hk⟩ := wt_zero_exists j.property
  intro hz
  rw [hk] at hz
  exact pair j.val k (Prod.ext hk (add_left_cancel (hz.trans (sol k).symm)))

omit [Fintype J] in
lemma base_ne (β : J → B) (α : S → B) (j : Live β α) (k : S) :
    base β α j ≠ α k := by
  intro h
  apply j.property
  rw [show β j.val = α k from h, wt_zero]

omit [Fintype J] in
lemma pairs_live (hinj : Function.Injective (fun j ↦ (β j, u j))) (α : S → B) (x₀ : V D) :
    Function.Injective (fun j ↦ (base β α j, offset β u α x₀ j)) := by
  intro i j h
  have hβ : β i.val = β j.val := (Prod.mk.inj h).1
  have hu : offset β u α x₀ i = offset β u α x₀ j := (Prod.mk.inj h).2
  unfold offset at hu
  rw [hβ, div_left_inj₀ j.property] at hu
  exact Subtype.ext (hinj (Prod.ext hβ (add_left_cancel hu)))

omit [Fintype J] in
lemma residue_ne (hγ : ∀ j, γ j ≠ 0) (β : J → B) (α : S → B) (j : Live β α) :
    residue β γ α j ≠ 0 := div_ne_zero (hγ j.val) j.property

omit [Fintype J] in
lemma affine_den {x : V D} {y : V m}
    (he : ∀ z, ev x z = ev x₀ z + wt α z * ev y z)
    (u : J → B) (j : Live β α) :
    ev x (β j.val) + u j.val =
      wt α (β j.val) * (ev y (base β α j) + offset β u α x₀ j) := by
  rw [he, offset, base, mul_add, mul_div_cancel₀ _ j.property]
  ring

omit [Fintype J] in
lemma affine_active {x : V D} {y : V m}
    (he : ∀ z, ev x z = ev x₀ z + wt α z * ev y z)
    (pair : ∀ j k, (β j, u j) ≠ (α k, t k))
    (sol : ∀ k, ev x₀ (α k) + t k = 0) :
    (∀ j, ev x (β j) + u j ≠ 0) ↔
      ∀ j, ev y (base β α j) + offset β u α x₀ j ≠ 0 := by
  constructor
  · intro h j heq
    exact h j.val (by rw [affine_den he u j, heq, mul_zero])
  · intro h j
    by_cases hw : wt α (β j) ≠ 0
    · have hj := affine_den he u (show Live β α from ⟨j, hw⟩)
      exact hj ▸ mul_ne_zero hw (h ⟨j, hw⟩)
    · rw [he, not_not.mp hw, zero_mul, add_zero]
      exact static_ne pair sol (show Static β α from ⟨j, hw⟩)

lemma hits_all (sol : ∀ k, ev x₀ (α k) + t k = 0) :
    hits α t x₀ = univ.image α := by
  rw [hits, filter_true_of_mem (fun k _ ↦ sol k)]

lemma cardinal_forced (hinj : Function.Injective α)
    (gap : ∀ x : V D, (hits β u x ∪ hits α t x).card ≤ D)
    (sol : ∀ k, ev x₀ (α k) + t k = 0) :
    Fintype.card S ≤ D := by
  have h := (card_le_card (subset_union_right (s₁ := hits β u x₀) (s₂ := hits α t x₀))).trans (gap x₀)
  rwa [hits_all sol, card_image_of_injective _ hinj, card_univ] at h

lemma cardinal_base (β : J → B) (α : S → B) (hm : Fintype.card S + m = D)
    (hβ : D ≤ (univ.image β).card) : m ≤ (univ.image (base β α)).card := by
  have hs : univ.image β ⊆ univ.image (base β α) ∪ univ.image α := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    by_cases hw : wt α (β j) ≠ 0
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨⟨j, hw⟩, mem_univ _, rfl⟩))
    · obtain ⟨k, hk⟩ := wt_zero_exists hw
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨k, mem_univ _, hk.symm⟩))
  have hc := hβ.trans ((card_le_card hs).trans (card_union_le _ _))
  have ha : (univ.image α).card ≤ Fintype.card S := card_image_le.trans_eq card_univ
  omega

lemma gap_live (hinj : Function.Injective α)
    (gap : ∀ x : V D, (hits β u x ∪ hits α t x).card ≤ D)
    (sol : ∀ k, ev x₀ (α k) + t k = 0) (hm : Fintype.card S + m = D)
    (y : V m) : (hits (base β α) (offset β u α x₀) y).card ≤ m := by
  obtain ⟨x, he⟩ := extend_ev α hm x₀ y
  have hx : ∀ k, ev x (α k) + t k = 0 := by
    intro k
    rw [he, wt_zero, zero_mul, add_zero, sol]
  have hs : hits (base β α) (offset β u α x₀) y ⊆ hits β u x := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨j.val, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [affine_den he u j, (mem_filter.mp hj).2, mul_zero]
  have hd : Disjoint (hits (base β α) (offset β u α x₀) y) (univ.image α) := by
    rw [Finset.disjoint_left]
    intro z hz ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    obtain ⟨k, _, hk⟩ := mem_image.mp ha
    exact base_ne β α j k hk.symm
  have hg := gap x
  rw [hits_all hx] at hg
  have hc := (card_le_card (union_subset_union hs (Subset.refl (univ.image α)))).trans hg
  rw [card_union_of_disjoint hd, card_image_of_injective _ hinj, card_univ] at hc
  omega

end ChowlaAndTwinPrimeOverFqT.Pole.Slice
end
end

/- SliceIntPhase -/
section
/-!
Restriction to the free parameters preserves Frobenius orbits. The other
terms give a constant phase of absolute value one.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Slice

open Finset TgfqtShortProof.Toric Descent
open scoped Classical Polynomial


def forcedSet (D d : ℕ) {J S : Type} [Fintype J] (β u : J → B) (α t : S → B) :=
  univ.filter (fun x : E d D ↦
    (∀ j, ev (vals x) (β j) + u j ≠ 0) ∧ (∀ j, ev (vals x) (α j) + t j = 0))

lemma mem_forcedSet {D d : ℕ} {J S : Type} [Fintype J] {β u : J → B} {α t : S → B}
    {x : E d D} : x ∈ forcedSet D d β u α t ↔
    (∀ j, ev (vals x) (β j) + u j ≠ 0) ∧ (∀ j, ev (vals x) (α j) + t j = 0) := by
  rw [forcedSet, mem_filter, and_iff_right (mem_univ _)]

variable {d D m : ℕ} {J S : Type} [Fintype J] [Fintype S]

def Cycle (d : ℕ) (β u γ : J → B) (σ : Equiv.Perm J) : Prop :=
  ∀ j, β (σ j) = β j ^ (2 ^ d) ∧ u (σ j) = u j ^ (2 ^ d) ∧ γ (σ j) = γ j ^ (2 ^ d)

def value (β u γ : J → B) (x : V D) : B := ∑ j, γ j / (ev x (β j) + u j)

def constTerm (β u γ : J → B) (α : S → B) (x₀ : V D) : B :=
  ∑ j : Static β α, γ j.val / (ev x₀ (β j.val) + u j.val)

variable {β u γ : J → B} {α t : S → B} {σ : Equiv.Perm J} {τ : Equiv.Perm S}

omit [Fintype J] in
lemma wt_move (h : Cycle d β u γ σ) (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) (j : J) :
    wt α (β (σ j)) = wt α (β j) ^ (2 ^ d) := by
  rw [(h j).1]
  exact fixed_eval (nodal_fixed τ hα) (β j)

omit [Fintype J] in
lemma live_move (h : Cycle d β u γ σ) (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) (j : J) :
    wt α (β j) ≠ 0 ↔ wt α (β (σ j)) ≠ 0 := by
  rw [wt_move h τ hα]
  exact ⟨fun hn ↦ pow_ne_zero _ hn, fun hn he ↦ hn (by rw [he, zero_pow (by positivity)])⟩

omit [Fintype J] in
lemma live_cycle [NeZero d] (h : Cycle d β u γ σ) (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) (x₀ : E d D) :
    ∃ ρ : Equiv.Perm (Live β α),
      Cycle d (base β α) (offset β u α (vals x₀)) (residue β γ α) ρ := by
  refine ⟨Equiv.subtypeEquiv σ (live_move h τ hα), fun j ↦ ?_⟩
  change β (σ j.val) = _ ∧
    (ev (vals x₀) (β (σ j.val)) + u (σ j.val)) / wt α (β (σ j.val)) = _ ∧
    γ (σ j.val) / wt α (β (σ j.val)) = _
  rw [offset, residue, wt_move h τ hα, (h j.val).1, (h j.val).2.1, (h j.val).2.2,
    ev_fixed, div_pow, div_pow, add_pow_char_pow]
  exact ⟨rfl, rfl, rfl⟩

lemma value_fixed [NeZero d] (h : Cycle d β u γ σ) (x : E d D) :
    value β u γ (vals x) ^ (2 ^ d) = value β u γ (vals x) := by
  rw [value, sum_pow_char_pow]
  refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
  rw [(h j).1, (h j).2.1, (h j).2.2, ev_fixed, div_pow, add_pow_char_pow]

lemma const_fixed [NeZero d] (h : Cycle d β u γ σ) (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) (x₀ : E d D) :
    constTerm β u γ α (vals x₀) ^ (2 ^ d) = constTerm β u γ α (vals x₀) := by
  let ρ : Equiv.Perm (Static β α) := Equiv.subtypeEquiv σ (fun j ↦ not_congr (live_move h τ hα j))
  rw [constTerm, sum_pow_char_pow]
  refine Fintype.sum_equiv ρ _ _ fun j ↦ ?_
  change _ = γ (σ j.val) / (ev (vals x₀) (β (σ j.val)) + u (σ j.val))
  rw [(h j.val).1, (h j.val).2.1, (h j.val).2.2, ev_fixed, div_pow, add_pow_char_pow]

lemma value_split {x x₀ : V D} {y : V m}
    (he : ∀ z, ev x z = ev x₀ z + wt α z * ev y z) (β u γ : J → B) :
    value β u γ x = value (base β α) (offset β u α x₀) (residue β γ α) y +
      constTerm β u γ α x₀ := by
  unfold value constTerm
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ wt α (β j) ≠ 0)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro j _
    rw [affine_den he u j, residue, div_div]
  · intro j _
    rw [he, not_not.mp j.property, zero_mul, add_zero]

/-- The affine slice has the same absolute sum as the lower-dimensional arrangement. -/
theorem moment_abs [NeZero d] (h : Cycle d β u γ σ) (τ : Equiv.Perm S)
    (hα : ∀ j, α (τ j) = α j ^ (2 ^ d)) (hinj : Function.Injective α)
    (pair : ∀ j k, (β j, u j) ≠ (α k, t k)) (hm : Fintype.card S + m = D)
    {x₀ : E d D} (sol : ∀ k, ev (vals x₀) (α k) + t k = 0) :
    |(ForcedMoment D d β u γ α t : ℝ)| =
      |(SimpleMoment m d (base β α) (offset β u α (vals x₀)) (residue β γ α) : ℝ)| := by
  obtain ⟨e, heinj, he, hsurj⟩ := fixed_extension τ hα hinj hm x₀
  obtain ⟨ρ, hρ⟩ := live_cycle h τ hα x₀
  let c := constTerm β u γ α (vals x₀)
  have hc : c ^ (2 ^ d) = c := const_fixed h τ hα x₀
  have heq : ForcedMoment D d β u γ α t =
      SimpleMoment m d (base β α) (offset β u α (vals x₀)) (residue β γ α) * psi2 d c := by
    unfold ForcedMoment SimpleMoment
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun y _ ↦ e y) ?_ (fun _ _ _ _ hy ↦ heinj hy) ?_ ?_
    · intro y hy
      change e y ∈ forcedSet D d β u α t
      rw [mem_forcedSet]
      refine ⟨(affine_active (he y) pair sol).mpr (mem_filter.mp hy).2, ?_⟩
      intro k
      rw [he, wt_zero, zero_mul, add_zero, sol]
    · intro x hx
      change x ∈ forcedSet D d β u α t at hx
      obtain ⟨ha, hz⟩ := mem_forcedSet.mp hx
      obtain ⟨y, rfl⟩ := hsurj x (fun k ↦ add_right_cancel ((hz k).trans (sol k).symm))
      exact ⟨y, mem_filter.mpr ⟨mem_univ _, (affine_active (he y) pair sol).mp ha⟩, rfl⟩
    · intro y _
      change psi2 d (value (base β α) (offset β u α (vals x₀)) (residue β γ α) (vals y)) *
        psi2 d c = psi2 d (value β u γ (vals (e y)))
      rw [value_split (he y) β u γ]
      exact (psi2_add d _ _ (value_fixed hρ y) hc).symm
  have hc1 : |(psi2 d c : ℝ)| = 1 := by unfold psi2; split <;> simp
  rw [heq, Int.cast_mul, abs_mul, hc1, mul_one]

end ChowlaAndTwinPrimeOverFqT.Pole.Slice
end
end

/- SliceInt -/
section
/-!
Uniform bound on an affine slice. At fixed original dimension, sum the
finitely many possible constants for the dimension of the free parameters.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Slice

open Finset TgfqtShortProof.Toric Descent
open scoped Classical Polynomial


lemma bound_in_dimension (hs : SimpleWeak) (K m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) [NeZero d] {J : Type} [Fintype J], Fintype.card J ≤ K →
      ∀ (β u γ : J → B) (σ : Equiv.Perm J),
        Cycle d β u γ σ → Function.Injective (fun j ↦ (β j, u j)) → (∀ j, γ j ≠ 0) →
        m ≤ (univ.image β).card → (∀ x : V m, (hits β u x).card ≤ m) →
        |(SimpleMoment m d β u γ : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ)^m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst m
    refine ⟨1, by norm_num, ?_⟩
    intro d hd J hJ hK β u γ σ hσ hinj hγ hβ hg
    unfold SimpleMoment
    rw [Finset.sum_filter, Finset.univ_unique, Finset.sum_singleton]
    split
    · unfold psi2
      split <;> norm_num
    · norm_num
  · exact hs m K h

end ChowlaAndTwinPrimeOverFqT.Pole.Slice

namespace ChowlaAndTwinPrimeOverFqT.Pole

open Finset TgfqtShortProof.Toric Slice
open scoped Classical

theorem forcedWeak_of_simpleWeak : SimpleWeak → ForcedWeak := by
  intro hs D K hD
  choose C hC hb using Slice.bound_in_dimension hs K
  let C₀ := ∑ m ∈ range (D + 1), C m
  have hc (m : ℕ) (hm : m ≤ D) : C m ≤ C₀ :=
    single_le_sum (f := C) (fun i _ ↦ (hC i).le) (mem_range.mpr (Nat.lt_succ_of_le hm))
  refine ⟨C₀, (hC D).trans_le (hc D le_rfl), ?_⟩
  intro d hd J S hJ hS hK β u γ α t σ τ hσ hτ hi hα pair hγ hβ gap sol
  obtain ⟨x₀, hx⟩ := sol
  have hsol : ∀ k, ev (vals x₀) (α k) + t k = 0 := hx
  have hgap : ∀ x : Slice.V D, (hits β u x ∪ hits α t x).card ≤ D := gap
  have hsize := cardinal_forced hα hgap hsol
  let m := D - Fintype.card S
  have hm : Fintype.card S + m = D := Nat.add_sub_of_le hsize
  have hσ' : Cycle d β u γ σ := hσ
  have hτ' : ∀ k, α (τ k) = α k ^ (2 ^ d) := fun k ↦ (hτ k).1
  rw [moment_abs hσ' τ hτ' hα pair hm hsol]
  obtain ⟨ρ, hρ⟩ := live_cycle hσ' τ hτ' x₀
  have hk : Fintype.card (Live β α) ≤ K := (Fintype.card_subtype_le _).trans hK
  have hp : 1 ≤ Real.sqrt ((2 ^ d : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) : 1 ≤ 2 ^ d)
  refine (hb m d hk (base β α) (offset β u α (vals x₀)) (residue β γ α) ρ hρ
    (pairs_live hi α (vals x₀)) (residue_ne hγ β α)
    (cardinal_base β α hm hβ) (gap_live hα hgap hsol hm)).trans ?_
  have hmd : m ≤ D := Nat.sub_le _ _
  exact mul_le_mul (hc m hmd) (pow_le_pow_right₀ hp hmd) (by positivity) ((hC m).le.trans (hc m hmd))

end ChowlaAndTwinPrimeOverFqT.Pole
end
end
